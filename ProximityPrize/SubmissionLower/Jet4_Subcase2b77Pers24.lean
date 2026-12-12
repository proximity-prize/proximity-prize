import ProximityPrize.SubmissionLower.Jet4_Subcase2bPers24Tree
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77Pers24_0
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77Pers24_1
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77Pers24_2
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77Pers24_3
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77Pers24_4
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77Pers24_5
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77Pers24_6
import ProximityPrize.SubmissionLower.Jet4_Subcase2b77Pers24_7

/-! Adapted from SinatrasC's graded submission a4fbcd5d. The 69.77 receipt proposals come from the PXI numerical scout. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000

namespace Koala6978.Jet4.Subcase2b77Pers24

open Koala6978.Jet4.Subcase2bCore Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bSound
open Koala6978.Jet4.Subcase2bPers24Base Koala6978.Jet4.Subcase2bPers24Defs Koala6978.Jet4.Subcase2bPers24Tree
open scoped Classical
open Koala6978.Jet4.Subcase2b77Pers24_0 Koala6978.Jet4.Subcase2b77Pers24_1 Koala6978.Jet4.Subcase2b77Pers24_2 Koala6978.Jet4.Subcase2b77Pers24_3 Koala6978.Jet4.Subcase2b77Pers24_4 Koala6978.Jet4.Subcase2b77Pers24_5 Koala6978.Jet4.Subcase2b77Pers24_6 Koala6978.Jet4.Subcase2b77Pers24_7
open Koala6978.Jet4.Row4Bank24000 (maxOrder24000 layerNeed24000 symCount24000)
open Koala6978.Jet4.Case2C (maxPersistentB totalPrice78)
open K1_13 (Shape InBox)

export Koala6978.Jet4.Subcase2bPers24Base (S4_24000 B_MAX24000 J_MAX24000 T_MAX24000 PERS24_SB PERS24_SJ PERS24_PAD PERS24_VSTEP PERS24_NV PERS24_WSTEP PERS24_NW wSubPers24 wSubPers24Get jetSubmodule24000 jetSubmodule24000_finite jetSubmodule24000_finrank)

abbrev PERS_TARGET_24 : ℕ := 27345
abbrev PERS_W_KILL_24 : ℕ := 554
abbrev NEED_EFF_PERS24 : ℕ := layerNeed24000 - 6 * symCount24000

private def persTree_1 : PersTree := (PersTree.split 0 49 pt_1_0 (PersTree.split 0 59 pt_1_10 (PersTree.split 0 61 pt_1_110 (PersTree.split 0 64 pt_1_1110 (PersTree.split 0 71 pt_1_11110 (PersTree.split 0 89 pt_1_111110 (PersTree.split 0 13795 (PersTree.split 0 6942 pt_1_11111100 pt_1_11111101) pt_1_1111111)))))))
private def persTree_2 : PersTree := pt_2_r
private def persTree_3 : PersTree := (PersTree.split 0 49 pt_3_0 (PersTree.split 0 59 pt_3_10 (PersTree.split 0 61 pt_3_110 (PersTree.split 0 64 pt_3_1110 (PersTree.split 0 71 pt_3_11110 (PersTree.split 0 89 pt_3_111110 (PersTree.split 1 13762 (PersTree.split 1 6893 (PersTree.split 1 3459 (PersTree.split 1 1742 (PersTree.split 1 883 (PersTree.split 0 13795 (PersTree.split 0 1099 pt_3_1111110000000 (PersTree.split 0 7447 (PersTree.split 1 454 pt_3_111111000000100 pt_3_111111000000101) pt_3_11111100000011)) pt_3_111111000001) pt_3_11111100001) pt_3_1111110001) pt_3_111111001) pt_3_11111101) pt_3_1111111)))))))
private def persTree_4 : PersTree := pt_4_r
private def persTree_5 : PersTree := (PersTree.split 0 49 pt_5_0 (PersTree.split 0 59 pt_5_10 (PersTree.split 0 61 pt_5_110 (PersTree.split 0 64 pt_5_1110 (PersTree.split 0 71 pt_5_11110 (PersTree.split 0 89 pt_5_111110 (PersTree.split 0 1899 pt_5_1111110 (PersTree.split 0 14700 pt_5_11111110 pt_5_11111111))))))))
private def persTree_6 : PersTree := (PersTree.split 1 849 pt_6_0 pt_6_1)
private def persTree_7 : PersTree := (PersTree.split 0 49 pt_7_0 (PersTree.split 0 59 pt_7_10 (PersTree.split 0 61 pt_7_110 (PersTree.split 0 64 pt_7_1110 (PersTree.split 0 71 pt_7_11110 (PersTree.split 0 89 pt_7_111110 (PersTree.split 0 1899 (PersTree.split 0 994 (PersTree.split 1 13762 (PersTree.split 1 6893 (PersTree.split 2 849 (PersTree.split 2 437 pt_7_111111000000 pt_7_111111000001) pt_7_11111100001) pt_7_1111110001) pt_7_111111001) pt_7_11111101) (PersTree.split 1 849 (PersTree.split 0 7899 (PersTree.split 2 13762 pt_7_1111111000 pt_7_1111111001) pt_7_111111101) pt_7_11111111))))))))
private def persTree_8 : PersTree := pt_8_r
private def persTree_9 : PersTree := (PersTree.split 0 49 pt_9_0 (PersTree.split 0 59 pt_9_10 (PersTree.split 0 61 pt_9_110 (PersTree.split 0 64 pt_9_1110 (PersTree.split 0 71 pt_9_11110 (PersTree.split 0 89 pt_9_111110 (PersTree.split 3 49 pt_9_1111110 (PersTree.split 0 13795 (PersTree.split 0 6942 (PersTree.split 3 849 (PersTree.split 3 449 (PersTree.split 0 3516 (PersTree.split 3 249 (PersTree.split 3 149 (PersTree.split 0 1803 (PersTree.split 3 99 pt_9_1111111000000000 pt_9_1111111000000001) pt_9_111111100000001) pt_9_11111110000001) pt_9_1111111000001) pt_9_111111100001) pt_9_11111110001) pt_9_1111111001) pt_9_111111101) pt_9_11111111))))))))
private def persTree_10 : PersTree := (PersTree.split 3 49 pt_10_0 (PersTree.split 1 13762 (PersTree.split 1 499 pt_10_100 pt_10_101) pt_10_11))
private def persTree_11 : PersTree := (PersTree.split 0 49 pt_11_0 (PersTree.split 0 59 pt_11_10 (PersTree.split 0 61 pt_11_110 (PersTree.split 0 64 pt_11_1110 (PersTree.split 0 71 pt_11_11110 (PersTree.split 0 89 pt_11_111110 (PersTree.split 3 49 pt_11_1111110 (PersTree.split 0 13795 (PersTree.split 1 13762 (PersTree.split 1 6893 (PersTree.split 1 3459 (PersTree.split 3 13775 (PersTree.split 3 649 (PersTree.split 3 164 (PersTree.split 3 71 (PersTree.split 3 60 (PersTree.split 0 1099 pt_11_11111110000000000 (PersTree.split 1 1742 (PersTree.split 3 59 (PersTree.split 3 54 pt_11_11111110000000001000 pt_11_11111110000000001001) pt_11_1111111000000000101) pt_11_111111100000000011)) (PersTree.split 0 6942 (PersTree.split 1 1742 (PersTree.split 0 3516 (PersTree.split 0 499 pt_11_11111110000000010000 pt_11_11111110000000010001) pt_11_1111111000000001001) pt_11_111111100000000101) pt_11_11111110000000011)) pt_11_111111100000001) pt_11_11111110000001) pt_11_1111111000001) pt_11_111111100001) pt_11_11111110001) pt_11_1111111001) pt_11_111111101) pt_11_11111111))))))))
private def persTree_12 : PersTree := pt_12_r
private def persTree_13 : PersTree := (PersTree.split 0 49 pt_13_0 (PersTree.split 0 59 pt_13_10 (PersTree.split 0 61 pt_13_110 (PersTree.split 0 64 pt_13_1110 (PersTree.split 0 71 pt_13_11110 (PersTree.split 0 89 pt_13_111110 (PersTree.split 3 49 pt_13_1111110 (PersTree.split 0 13795 (PersTree.split 0 6942 (PersTree.split 2 849 (PersTree.split 2 437 (PersTree.split 3 13775 (PersTree.split 3 649 pt_13_1111111000000 pt_13_1111111000001) pt_13_111111100001) pt_13_11111110001) pt_13_1111111001) pt_13_111111101) pt_13_11111111))))))))
private def persTree_14 : PersTree := (PersTree.split 3 49 pt_14_0 (PersTree.split 1 13762 (PersTree.split 1 6893 (PersTree.split 1 399 pt_14_1000 pt_14_1001) pt_14_101) pt_14_11))
private def persTree_15 : PersTree := (PersTree.split 0 49 pt_15_0 (PersTree.split 0 59 pt_15_10 (PersTree.split 0 61 pt_15_110 (PersTree.split 0 64 pt_15_1110 (PersTree.split 0 71 pt_15_11110 (PersTree.split 0 89 pt_15_111110 (PersTree.split 3 49 pt_15_1111110 (PersTree.split 1 849 (PersTree.split 2 849 (PersTree.split 3 849 (PersTree.split 3 449 (PersTree.split 3 164 (PersTree.split 2 437 (PersTree.split 0 13795 (PersTree.split 0 6942 (PersTree.split 1 437 (PersTree.split 0 849 pt_15_11111110000000000 (PersTree.split 3 107 pt_15_111111100000000010 pt_15_111111100000000011)) pt_15_1111111000000001) pt_15_111111100000001) pt_15_11111110000001) pt_15_1111111000001) (PersTree.split 2 437 (PersTree.split 3 307 (PersTree.split 3 236 pt_15_111111100001000 pt_15_111111100001001) pt_15_11111110000101) pt_15_1111111000011)) pt_15_11111110001) pt_15_1111111001) pt_15_111111101) (PersTree.split 0 13795 (PersTree.split 0 1099 (PersTree.split 0 594 pt_15_11111111000 pt_15_11111111001) pt_15_1111111101) pt_15_111111111)))))))))

private def persTreeGet (mask : ℕ) : PersTree :=
  match mask with
  | 1 => persTree_1
  | 2 => persTree_2
  | 3 => persTree_3
  | 4 => persTree_4
  | 5 => persTree_5
  | 6 => persTree_6
  | 7 => persTree_7
  | 8 => persTree_8
  | 9 => persTree_9
  | 10 => persTree_10
  | 11 => persTree_11
  | 12 => persTree_12
  | 13 => persTree_13
  | 14 => persTree_14
  | 15 => persTree_15
  | _ => PersTree.leaf 0 0 0 0 0

private theorem persTree_1_chk : checkOnePersTree2 27345 554 687981389684551932 1 persTree_1 = true := by
  dsimp only [checkOnePersTree2, persTree_1]
  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
  ·
    exact pt_1_0_chk
  ·
    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
    ·
      exact pt_1_10_chk
    ·
      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
      ·
        exact pt_1_110_chk
      ·
        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
        ·
          exact pt_1_1110_chk
        ·
          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
          ·
            exact pt_1_11110_chk
          ·
            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
            ·
              exact pt_1_111110_chk
            ·
              refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
              ·
                refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                ·
                  exact pt_1_11111100_chk
                ·
                  exact pt_1_11111101_chk
              ·
                exact pt_1_1111111_chk
private theorem persTree_2_chk : checkOnePersTree2 27345 554 687981389684551932 2 persTree_2 = true := by
  dsimp only [checkOnePersTree2, persTree_2]
  exact pt_2_r_chk
private theorem persTree_3_chk : checkOnePersTree2 27345 554 687981389684551932 3 persTree_3 = true := by
  dsimp only [checkOnePersTree2, persTree_3]
  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
  ·
    exact pt_3_0_chk
  ·
    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
    ·
      exact pt_3_10_chk
    ·
      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
      ·
        exact pt_3_110_chk
      ·
        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
        ·
          exact pt_3_1110_chk
        ·
          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
          ·
            exact pt_3_11110_chk
          ·
            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
            ·
              exact pt_3_111110_chk
            ·
              refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
              ·
                refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                ·
                  refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                  ·
                    refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                    ·
                      refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                      ·
                        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                        ·
                          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                          ·
                            exact pt_3_1111110000000_chk
                          ·
                            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                            ·
                              refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                              ·
                                exact pt_3_111111000000100_chk
                              ·
                                exact pt_3_111111000000101_chk
                            ·
                              exact pt_3_11111100000011_chk
                        ·
                          exact pt_3_111111000001_chk
                      ·
                        exact pt_3_11111100001_chk
                    ·
                      exact pt_3_1111110001_chk
                  ·
                    exact pt_3_111111001_chk
                ·
                  exact pt_3_11111101_chk
              ·
                exact pt_3_1111111_chk
private theorem persTree_4_chk : checkOnePersTree2 27345 554 687981389684551932 4 persTree_4 = true := by
  dsimp only [checkOnePersTree2, persTree_4]
  exact pt_4_r_chk
private theorem persTree_5_chk : checkOnePersTree2 27345 554 687981389684551932 5 persTree_5 = true := by
  dsimp only [checkOnePersTree2, persTree_5]
  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
  ·
    exact pt_5_0_chk
  ·
    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
    ·
      exact pt_5_10_chk
    ·
      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
      ·
        exact pt_5_110_chk
      ·
        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
        ·
          exact pt_5_1110_chk
        ·
          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
          ·
            exact pt_5_11110_chk
          ·
            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
            ·
              exact pt_5_111110_chk
            ·
              refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
              ·
                exact pt_5_1111110_chk
              ·
                refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                ·
                  exact pt_5_11111110_chk
                ·
                  exact pt_5_11111111_chk
private theorem persTree_6_chk : checkOnePersTree2 27345 554 687981389684551932 6 persTree_6 = true := by
  dsimp only [checkOnePersTree2, persTree_6]
  refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
  ·
    exact pt_6_0_chk
  ·
    exact pt_6_1_chk
private theorem persTree_7_chk : checkOnePersTree2 27345 554 687981389684551932 7 persTree_7 = true := by
  dsimp only [checkOnePersTree2, persTree_7]
  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
  ·
    exact pt_7_0_chk
  ·
    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
    ·
      exact pt_7_10_chk
    ·
      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
      ·
        exact pt_7_110_chk
      ·
        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
        ·
          exact pt_7_1110_chk
        ·
          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
          ·
            exact pt_7_11110_chk
          ·
            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
            ·
              exact pt_7_111110_chk
            ·
              refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
              ·
                refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                ·
                  refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                  ·
                    refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                    ·
                      refine checkPersTree2_split_2 (by decide) (by decide) ?_ ?_
                      ·
                        refine checkPersTree2_split_2 (by decide) (by decide) ?_ ?_
                        ·
                          exact pt_7_111111000000_chk
                        ·
                          exact pt_7_111111000001_chk
                      ·
                        exact pt_7_11111100001_chk
                    ·
                      exact pt_7_1111110001_chk
                  ·
                    exact pt_7_111111001_chk
                ·
                  exact pt_7_11111101_chk
              ·
                refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                ·
                  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                  ·
                    refine checkPersTree2_split_2 (by decide) (by decide) ?_ ?_
                    ·
                      exact pt_7_1111111000_chk
                    ·
                      exact pt_7_1111111001_chk
                  ·
                    exact pt_7_111111101_chk
                ·
                  exact pt_7_11111111_chk
private theorem persTree_8_chk : checkOnePersTree2 27345 554 687981389684551932 8 persTree_8 = true := by
  dsimp only [checkOnePersTree2, persTree_8]
  exact pt_8_r_chk
private theorem persTree_9_chk : checkOnePersTree2 27345 554 687981389684551932 9 persTree_9 = true := by
  dsimp only [checkOnePersTree2, persTree_9]
  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
  ·
    exact pt_9_0_chk
  ·
    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
    ·
      exact pt_9_10_chk
    ·
      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
      ·
        exact pt_9_110_chk
      ·
        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
        ·
          exact pt_9_1110_chk
        ·
          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
          ·
            exact pt_9_11110_chk
          ·
            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
            ·
              exact pt_9_111110_chk
            ·
              refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
              ·
                exact pt_9_1111110_chk
              ·
                refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                ·
                  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                  ·
                    refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                    ·
                      refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                      ·
                        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                        ·
                          refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                          ·
                            refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                            ·
                              refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                              ·
                                refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                                ·
                                  exact pt_9_1111111000000000_chk
                                ·
                                  exact pt_9_1111111000000001_chk
                              ·
                                exact pt_9_111111100000001_chk
                            ·
                              exact pt_9_11111110000001_chk
                          ·
                            exact pt_9_1111111000001_chk
                        ·
                          exact pt_9_111111100001_chk
                      ·
                        exact pt_9_11111110001_chk
                    ·
                      exact pt_9_1111111001_chk
                  ·
                    exact pt_9_111111101_chk
                ·
                  exact pt_9_11111111_chk
private theorem persTree_10_chk : checkOnePersTree2 27345 554 687981389684551932 10 persTree_10 = true := by
  dsimp only [checkOnePersTree2, persTree_10]
  refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
  ·
    exact pt_10_0_chk
  ·
    refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
    ·
      refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
      ·
        exact pt_10_100_chk
      ·
        exact pt_10_101_chk
    ·
      exact pt_10_11_chk
private theorem persTree_11_chk : checkOnePersTree2 27345 554 687981389684551932 11 persTree_11 = true := by
  dsimp only [checkOnePersTree2, persTree_11]
  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
  ·
    exact pt_11_0_chk
  ·
    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
    ·
      exact pt_11_10_chk
    ·
      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
      ·
        exact pt_11_110_chk
      ·
        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
        ·
          exact pt_11_1110_chk
        ·
          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
          ·
            exact pt_11_11110_chk
          ·
            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
            ·
              exact pt_11_111110_chk
            ·
              refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
              ·
                exact pt_11_1111110_chk
              ·
                refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                ·
                  refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                  ·
                    refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                    ·
                      refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                      ·
                        refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                        ·
                          refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                          ·
                            refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                            ·
                              refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                              ·
                                refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                                ·
                                  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                                  ·
                                    exact pt_11_11111110000000000_chk
                                  ·
                                    refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                                    ·
                                      refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                                      ·
                                        refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                                        ·
                                          exact pt_11_11111110000000001000_chk
                                        ·
                                          exact pt_11_11111110000000001001_chk
                                      ·
                                        exact pt_11_1111111000000000101_chk
                                    ·
                                      exact pt_11_111111100000000011_chk
                                ·
                                  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                                  ·
                                    refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                                    ·
                                      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                                      ·
                                        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                                        ·
                                          exact pt_11_11111110000000010000_chk
                                        ·
                                          exact pt_11_11111110000000010001_chk
                                      ·
                                        exact pt_11_1111111000000001001_chk
                                    ·
                                      exact pt_11_111111100000000101_chk
                                  ·
                                    exact pt_11_11111110000000011_chk
                              ·
                                exact pt_11_111111100000001_chk
                            ·
                              exact pt_11_11111110000001_chk
                          ·
                            exact pt_11_1111111000001_chk
                        ·
                          exact pt_11_111111100001_chk
                      ·
                        exact pt_11_11111110001_chk
                    ·
                      exact pt_11_1111111001_chk
                  ·
                    exact pt_11_111111101_chk
                ·
                  exact pt_11_11111111_chk
private theorem persTree_12_chk : checkOnePersTree2 27345 554 687981389684551932 12 persTree_12 = true := by
  dsimp only [checkOnePersTree2, persTree_12]
  exact pt_12_r_chk
private theorem persTree_13_chk : checkOnePersTree2 27345 554 687981389684551932 13 persTree_13 = true := by
  dsimp only [checkOnePersTree2, persTree_13]
  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
  ·
    exact pt_13_0_chk
  ·
    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
    ·
      exact pt_13_10_chk
    ·
      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
      ·
        exact pt_13_110_chk
      ·
        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
        ·
          exact pt_13_1110_chk
        ·
          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
          ·
            exact pt_13_11110_chk
          ·
            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
            ·
              exact pt_13_111110_chk
            ·
              refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
              ·
                exact pt_13_1111110_chk
              ·
                refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                ·
                  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                  ·
                    refine checkPersTree2_split_2 (by decide) (by decide) ?_ ?_
                    ·
                      refine checkPersTree2_split_2 (by decide) (by decide) ?_ ?_
                      ·
                        refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                        ·
                          refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                          ·
                            exact pt_13_1111111000000_chk
                          ·
                            exact pt_13_1111111000001_chk
                        ·
                          exact pt_13_111111100001_chk
                      ·
                        exact pt_13_11111110001_chk
                    ·
                      exact pt_13_1111111001_chk
                  ·
                    exact pt_13_111111101_chk
                ·
                  exact pt_13_11111111_chk
private theorem persTree_14_chk : checkOnePersTree2 27345 554 687981389684551932 14 persTree_14 = true := by
  dsimp only [checkOnePersTree2, persTree_14]
  refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
  ·
    exact pt_14_0_chk
  ·
    refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
    ·
      refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
      ·
        refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
        ·
          exact pt_14_1000_chk
        ·
          exact pt_14_1001_chk
      ·
        exact pt_14_101_chk
    ·
      exact pt_14_11_chk
private theorem persTree_15_chk : checkOnePersTree2 27345 554 687981389684551932 15 persTree_15 = true := by
  dsimp only [checkOnePersTree2, persTree_15]
  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
  ·
    exact pt_15_0_chk
  ·
    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
    ·
      exact pt_15_10_chk
    ·
      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
      ·
        exact pt_15_110_chk
      ·
        refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
        ·
          exact pt_15_1110_chk
        ·
          refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
          ·
            exact pt_15_11110_chk
          ·
            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
            ·
              exact pt_15_111110_chk
            ·
              refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
              ·
                exact pt_15_1111110_chk
              ·
                refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                ·
                  refine checkPersTree2_split_2 (by decide) (by decide) ?_ ?_
                  ·
                    refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                    ·
                      refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                      ·
                        refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                        ·
                          refine checkPersTree2_split_2 (by decide) (by decide) ?_ ?_
                          ·
                            refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                            ·
                              refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                              ·
                                refine checkPersTree2_split_1 (by decide) (by decide) ?_ ?_
                                ·
                                  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                                  ·
                                    exact pt_15_11111110000000000_chk
                                  ·
                                    refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                                    ·
                                      exact pt_15_111111100000000010_chk
                                    ·
                                      exact pt_15_111111100000000011_chk
                                ·
                                  exact pt_15_1111111000000001_chk
                              ·
                                exact pt_15_111111100000001_chk
                            ·
                              exact pt_15_11111110000001_chk
                          ·
                            exact pt_15_1111111000001_chk
                        ·
                          refine checkPersTree2_split_2 (by decide) (by decide) ?_ ?_
                          ·
                            refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                            ·
                              refine checkPersTree2_split_3 (by decide) (by decide) ?_ ?_
                              ·
                                exact pt_15_111111100001000_chk
                              ·
                                exact pt_15_111111100001001_chk
                            ·
                              exact pt_15_11111110000101_chk
                          ·
                            exact pt_15_1111111000011_chk
                      ·
                        exact pt_15_11111110001_chk
                    ·
                      exact pt_15_1111111001_chk
                  ·
                    exact pt_15_111111101_chk
                ·
                  refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                  ·
                    refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                    ·
                      refine checkPersTree2_split_0 (by decide) (by decide) ?_ ?_
                      ·
                        exact pt_15_11111111000_chk
                      ·
                        exact pt_15_11111111001_chk
                    ·
                      exact pt_15_1111111101_chk
                  ·
                    exact pt_15_111111111_chk

private theorem allPersTrees_chk : ∀ mask, 1 ≤ mask → mask ≤ 15 → checkOnePersTree2 27345 554 687981389684551932 mask (persTreeGet mask) = true := by
  intro mask h1 h15
  have hcases : mask = 1 ∨ mask = 2 ∨ mask = 3 ∨ mask = 4 ∨ mask = 5 ∨ mask = 6 ∨ mask = 7 ∨ mask = 8 ∨ mask = 9 ∨ mask = 10 ∨ mask = 11 ∨ mask = 12 ∨ mask = 13 ∨ mask = 14 ∨ mask = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [persTreeGet]; exact persTree_1_chk
  · dsimp only [persTreeGet]; exact persTree_2_chk
  · dsimp only [persTreeGet]; exact persTree_3_chk
  · dsimp only [persTreeGet]; exact persTree_4_chk
  · dsimp only [persTreeGet]; exact persTree_5_chk
  · dsimp only [persTreeGet]; exact persTree_6_chk
  · dsimp only [persTreeGet]; exact persTree_7_chk
  · dsimp only [persTreeGet]; exact persTree_8_chk
  · dsimp only [persTreeGet]; exact persTree_9_chk
  · dsimp only [persTreeGet]; exact persTree_10_chk
  · dsimp only [persTreeGet]; exact persTree_11_chk
  · dsimp only [persTreeGet]; exact persTree_12_chk
  · dsimp only [persTreeGet]; exact persTree_13_chk
  · dsimp only [persTreeGet]; exact persTree_14_chk
  · dsimp only [persTreeGet]; exact persTree_15_chk

/-- Persistent bad-curve total mass bound (`h ≤ 2370`, `U_24000`, `s₂ = 1`,
    `NEED_EFF_PERS24 = layerNeed24000 - 6 * symCount24000`):
    total mass `≤ PERS_TARGET_24 * CAP_UNIT` (`27345 * CAP_UNIT`). -/
theorem pers_bad_total_mass_le_24 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (T : Finset ι)
    (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ T, (P i).IsPrime)
    (w : ι → ℕ)
    (vP : ι → MvPolynomial (Fin 4) k → ℕ)
    (hvP_zero : ∀ i ∈ T, ∀ f, f ∉ P i → vP i f = 0)
    (hvP_pos : ∀ i ∈ T, ∀ f, f ∈ P i → f ≠ 0 → 1 ≤ vP i f)
    (hvP_mul : ∀ i ∈ T, ∀ f g, f ≠ 0 → g ≠ 0 → vP i (f * g) = vP i f + vP i g)
    (hvP_deriv3 : ∀ i ∈ T, ∀ f, f ≠ 0 → MvPolynomial.pderiv 3 f ≠ 0 → vP i f - 1 ≤ vP i (MvPolynomial.pderiv 3 f))
    (hvP_sym : ∀ (i : ι) (hi : i ∈ T), ∀ r f, f ≠ 0 → @MemSymbolicPower 4 k _ (P i) (hP i hi) r f → r ≤ vP i f)
    (hbent_sub : ∀ (T' : Finset ι), T' ⊆ T → ∀ (g0_box : Shape) (g0 : MvPolynomial (Fin 4) k),
      Irreducible g0 → 1 ≤ (shape4 g0).t → (shape4 g0).t < K1.p →
      (∀ i ∈ T', g0 ∈ P i) → InBox (shape4 g0) g0_box →
      g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
      ∀ f₁ f₂ : MvPolynomial (Fin 4) k, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
        1920 * (∑ i ∈ T', vP i f₁ * vP i f₂ * w i) ≤
          B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)))
    (badR : List (MvPolynomial (Fin 4) k))
    (hbad_ne : badR ≠ [])
    (hbad_irred : ∀ R ∈ badR, Irreducible R)
    (hbad_pw : badR.Pairwise (fun R₁ R₂ => ¬ Associated R₁ R₂))
    (hbad_pers : ∀ R ∈ badR,
      let s := shape4 R
      1 ≤ s.t ∧ s.t ≤ 3 ∧ 3 * s.t ≤ s.j ∧ s.j ≤ 10 ∧ 1 ≤ s.b ∧ s.b ≤ maxPersistentB s.j)
    (hbad_gt : ∀ R ∈ badR,
      capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT < ∑ i ∈ T.filter (fun i => R ∈ P i), w i)
    (hbad_tp : ∀ R ∈ badR, ∃ kf : Fin 4,
      ∑ i ∈ T.filter (fun i => R ∈ P i), w i ≤ totalPrice78 kf (shape4 R).b (shape4 R).j (shape4 R).t)
    (hgood_cap : ∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ PERS_W_KILL_24 →
      capW8000 (W_cut - 1) * CAP_UNIT < ∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), w i →
      ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 →
        (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), g ∈ P i) →
        W_cut ≤ linWeight 1 5 9 (shape4 g))
    (hgood_r7 : ∀ (r : ℕ) (W_cut : ℕ), 1 ≤ r → 1 ≤ W_cut →
      (∀ g : MvPolynomial (Fin 4) k, g ≠ 0 →
        (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), g ∈ P i) →
        W_cut ≤ linWeight 1 5 9 (shape4 g)) →
      ∀ q : MvPolynomial (Fin 4) k, q ≠ 0 →
        q ∈ symPowSubmodule (T.filter (fun i => ∀ R ∈ badR, R ∉ P i)) P
          (fun i hi => hP i (Finset.filter_subset _ _ hi)) r →
        (if r = 1 then W_cut else (r * W_cut + 1) / 2) ≤ linWeight 1 5 9 (shape4 q))
    (hlayers : NEED_EFF_PERS24 ≤ ∑ r ∈ Finset.Icc 6 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r)) :
    (∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), w i) +
      (badR.map fun R => ∑ i ∈ T.filter (fun i => R ∈ P i), w i).sum ≤ PERS_TARGET_24 * CAP_UNIT :=
  pers_bad_total_mass_le_24_generic 27345 554 687981389684551932 (by decide) persTreeGet allPersTrees_chk
    T P hP w vP hvP_zero hvP_pos hvP_mul hvP_deriv3 hvP_sym
    hbent_sub badR hbad_ne hbad_irred hbad_pw hbad_pers hbad_gt hbad_tp hgood_cap hgood_r7 hlayers

/-- Direct shift-1 wrapper for `kept_pool_layers_ge`: takes
    `layerNeed24000 - 1 * symCount24000 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1), ...`,
    strips `r = 1..5` (`≤ 5 * symCount24000`), and calls `pers_bad_total_mass_le_24`
    (`NEED_EFF_PERS24 = layerNeed24000 - 6 * symCount24000`), giving `≤ PERS_TARGET_24 * CAP_UNIT` (`27345 * CAP_UNIT`). -/
theorem pers_bad_total_mass_le_24_shift1 {k ι : Type*} [Field k] [CharP k K1.p] [Infinite k]
    (T : Finset ι)
    (P : ι → Ideal (MvPolynomial (Fin 4) k))
    (hP : ∀ i ∈ T, (P i).IsPrime)
    (w : ι → ℕ)
    (vP : ι → MvPolynomial (Fin 4) k → ℕ)
    (hvP_zero : ∀ i ∈ T, ∀ f, f ∉ P i → vP i f = 0)
    (hvP_pos : ∀ i ∈ T, ∀ f, f ∈ P i → f ≠ 0 → 1 ≤ vP i f)
    (hvP_mul : ∀ i ∈ T, ∀ f g, f ≠ 0 → g ≠ 0 → vP i (f * g) = vP i f + vP i g)
    (hvP_deriv3 : ∀ i ∈ T, ∀ f, f ≠ 0 → MvPolynomial.pderiv 3 f ≠ 0 → vP i f - 1 ≤ vP i (MvPolynomial.pderiv 3 f))
    (hvP_sym : ∀ (i : ι) (hi : i ∈ T), ∀ r f, f ≠ 0 → @MemSymbolicPower 4 k _ (P i) (hP i hi) r f → r ≤ vP i f)
    (hbent_sub : ∀ (T' : Finset ι), T' ⊆ T → ∀ (g0_box : Shape) (g0 : MvPolynomial (Fin 4) k),
      Irreducible g0 → 1 ≤ (shape4 g0).t → (shape4 g0).t < K1.p →
      (∀ i ∈ T', g0 ∈ P i) → InBox (shape4 g0) g0_box →
      g0_box.j ≤ g0_box.b → 1 ≤ g0_box.t → 3 * g0_box.t + 3 ≤ g0_box.j →
      ∀ f₁ f₂ : MvPolynomial (Fin 4) k, f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
        1920 * (∑ i ∈ T', vP i f₁ * vP i f₂ * w i) ≤
          B_A g0_box (chShape (shape4 f₁)) (chShape (shape4 f₂)))
    (badR : List (MvPolynomial (Fin 4) k))
    (hbad_ne : badR ≠ [])
    (hbad_irred : ∀ R ∈ badR, Irreducible R)
    (hbad_pw : badR.Pairwise (fun R₁ R₂ => ¬ Associated R₁ R₂))
    (hbad_pers : ∀ R ∈ badR,
      let s := shape4 R
      1 ≤ s.t ∧ s.t ≤ 3 ∧ 3 * s.t ≤ s.j ∧ s.j ≤ 10 ∧ 1 ≤ s.b ∧ s.b ≤ maxPersistentB s.j)
    (hbad_gt : ∀ R ∈ badR,
      capW8000 (linWeight 1 5 9 (shape4 R)) * CAP_UNIT < ∑ i ∈ T.filter (fun i => R ∈ P i), w i)
    (hbad_tp : ∀ R ∈ badR, ∃ kf : Fin 4,
      ∑ i ∈ T.filter (fun i => R ∈ P i), w i ≤ totalPrice78 kf (shape4 R).b (shape4 R).j (shape4 R).t)
    (hgood_cap : ∀ (W_cut : ℕ), 1 ≤ W_cut → W_cut ≤ PERS_W_KILL_24 →
      capW8000 (W_cut - 1) * CAP_UNIT < ∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), w i →
      ∀ g : MvPolynomial (Fin 4) k, g ≠ 0 →
        (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), g ∈ P i) →
        W_cut ≤ linWeight 1 5 9 (shape4 g))
    (hgood_r7 : ∀ (r : ℕ) (W_cut : ℕ), 1 ≤ r → 1 ≤ W_cut →
      (∀ g : MvPolynomial (Fin 4) k, g ≠ 0 →
        (∀ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), g ∈ P i) →
        W_cut ≤ linWeight 1 5 9 (shape4 g)) →
      ∀ q : MvPolynomial (Fin 4) k, q ≠ 0 →
        q ∈ symPowSubmodule (T.filter (fun i => ∀ R ∈ badR, R ∉ P i)) P
          (fun i hi => hP i (Finset.filter_subset _ _ hi)) r →
        (if r = 1 then W_cut else (r * W_cut + 1) / 2) ≤ linWeight 1 5 9 (shape4 q))
    (hlayers_shift1 : layerNeed24000 - 1 * symCount24000 ≤ ∑ r ∈ Finset.Icc 1 (maxOrder24000 - 1),
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r)) :
    (∑ i ∈ T.filter (fun i => ∀ R ∈ badR, R ∉ P i), w i) +
      (badR.map fun R => ∑ i ∈ T.filter (fun i => R ∈ P i), w i).sum ≤ PERS_TARGET_24 * CAP_UNIT := by
  have : Module.Finite k (jetSubmodule24000 k) := jetSubmodule24000_finite
  have hle : ∀ r, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r) ≤ symCount24000 :=
    fun _ => (Submodule.finrank_mono inf_le_left).trans (le_of_eq jetSubmodule24000_finrank)
  have hsp : Finset.Icc 1 (maxOrder24000 - 1) = Finset.Icc 1 5 ∪ Finset.Icc 6 (maxOrder24000 - 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; dsimp only [maxOrder24000]; omega
  have hdisj : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 (maxOrder24000 - 1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsp, Finset.sum_union hdisj] at hlayers_shift1
  have hhead : ∑ r ∈ Finset.Icc 1 5,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r) ≤ 5 * symCount24000 := by
    calc ∑ r ∈ Finset.Icc 1 5, Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r)
        ≤ ∑ _ ∈ Finset.Icc 1 5, symCount24000 := Finset.sum_le_sum fun r _ => hle r
      _ = 5 * symCount24000 := by
        have hc : (Finset.Icc 1 5).card = 5 := by decide
        rw [Finset.sum_const, hc, smul_eq_mul]
  have hsub : ∑ r ∈ Finset.Icc 6 (maxOrder24000 - 1),
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r) ≤
      ∑ r ∈ Finset.Icc 6 maxOrder24000,
        Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r) :=
    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
  have hlayers_eff : NEED_EFF_PERS24 ≤ ∑ r ∈ Finset.Icc 6 maxOrder24000,
      Module.finrank k ↥(jetSubmodule24000 k ⊓ symPowSubmodule T P hP r) := by
    dsimp only [NEED_EFF_PERS24, layerNeed24000, symCount24000] at hlayers_shift1 hhead ⊢
    omega
  exact pers_bad_total_mass_le_24 T P hP w vP hvP_zero hvP_pos hvP_mul hvP_deriv3 hvP_sym
    hbent_sub badR hbad_ne hbad_irred hbad_pw hbad_pers hbad_gt hbad_tp hgood_cap hgood_r7 hlayers_eff

end Koala6978.Jet4.Subcase2b77Pers24
