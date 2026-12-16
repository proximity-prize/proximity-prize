import ProximityPrize.SubmissionLower.OrdExtra86
import ProximityPrize.SubmissionLower.CatalogueBase86

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_22 : Book := ⟨135094978200441761, 10881, 5000000000000, 1490000000000⟩
abbrev mWidY_22 : ℕ := 7240
abbrev mDeg_22 : ℕ := 900

namespace Book_22
private abbrev T := Tail env 2401 2575 target book_22 mWidY_22 mDeg_22
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_22 mWidY_22 mDeg_22 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_22 mWidY_22 mDeg_22 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_22 mWidY_22 mDeg_22 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_22) (mWidY := mWidY_22) (g := mDeg_22) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_22 mWidY_22 mDeg_22 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_22 mWidY_22 mDeg_22 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_22) (mWidY := mWidY_22) (g := mDeg_22) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 199,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,200,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 182,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,183,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 243,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,244,some 312,513983,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 54) (join (PL ⟨34,37,15,5,55,some 285,642479,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨34,37,15,5,286,some 410,642479,[os_5_3944, os_5_3608],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 264,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,265,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 451,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,452,some 568,899471,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899471,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 121,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,122,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 109,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,110,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 152,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,153,some 194,513983,[os_4_1405, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 53) (join (PL ⟨38,44,16,5,54,some 174,642479,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨38,44,16,5,175,some 234,642479,[os_5_5067, os_5_176],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 48) (join (PL ⟨38,44,16,6,49,some 155,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,156,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 77,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,78,some 92,385487,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 53) (join (PL ⟨45,51,16,5,54,some 100,642479,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 72,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,73,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 67,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,68,some 76,513983,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 68,642479,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,69,some 78,642479,[os_5_1062, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 65,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,66,some 66,513983,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 50) (join (PL ⟨58,63,20,5,51,some 56,642479,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨58,63,20,5,57,some 61,642479,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642479,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 61,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,62,some 62,385487,[os_3_4400, os_3_4045],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 58,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,59,some 62,513983,[os_4_6114, os_4_6113],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_22 mWidY_22 mDeg_22 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_22


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_23 : Book := ⟨134538088950018832, 10921, 5000000000000, 1490000000000⟩
abbrev mWidY_23 : ℕ := 7280
abbrev mDeg_23 : ℕ := 900

namespace Book_23
private abbrev T := Tail env 2401 2575 target book_23 mWidY_23 mDeg_23
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_23 mWidY_23 mDeg_23 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_23 mWidY_23 mDeg_23 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_23) (mWidY := mWidY_23) (g := mDeg_23) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_23 mWidY_23 mDeg_23 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_23 mWidY_23 mDeg_23 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_23) (mWidY := mWidY_23) (g := mDeg_23) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 200,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,201,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 183,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,184,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 244,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,245,some 312,513983,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 54) (join (PL ⟨34,37,15,5,55,some 286,642479,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨34,37,15,5,287,some 410,642479,[os_5_3944, os_5_3608],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 265,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,266,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 453,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,454,some 568,899471,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899471,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 121,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,122,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 109,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,110,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 153,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,154,some 194,513983,[os_4_1405, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 53) (join (PL ⟨38,44,16,5,54,some 175,642479,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨38,44,16,5,176,some 234,642479,[os_5_5067, os_5_176],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 49) (join (PL ⟨38,44,16,6,50,some 156,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,157,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 77,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,78,some 92,385487,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 53) (join (PL ⟨45,51,16,5,54,some 100,642479,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 72,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,73,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 67,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,68,some 76,513983,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 69,642479,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,70,some 78,642479,[os_5_1062, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 65,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,66,some 66,513983,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 50) (join (PL ⟨58,63,20,5,51,some 56,642479,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨58,63,20,5,57,some 61,642479,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642479,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 61,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,62,some 62,385487,[os_3_4400, os_3_4045],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 58,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,59,some 62,513983,[os_4_6114, os_4_6113],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_23 mWidY_23 mDeg_23 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_23


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_24 : Book := ⟨133530572590859757, 10961, 5000000000000, 1490000000000⟩
abbrev mWidY_24 : ℕ := 7320
abbrev mDeg_24 : ℕ := 900

namespace Book_24
private abbrev T := Tail env 2401 2575 target book_24 mWidY_24 mDeg_24
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_24 mWidY_24 mDeg_24 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_24 mWidY_24 mDeg_24 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_24 mWidY_24 mDeg_24 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_24) (mWidY := mWidY_24) (g := mDeg_24) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_24 mWidY_24 mDeg_24 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_24 mWidY_24 mDeg_24 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_24) (mWidY := mWidY_24) (g := mDeg_24) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 202,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,203,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 184,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,185,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 246,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,247,some 312,513983,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 54) (join (PL ⟨34,37,15,5,55,some 289,642479,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨34,37,15,5,290,some 410,642479,[os_5_3944, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 267,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,268,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 457,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,458,some 568,899471,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899471,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 123,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,124,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 110,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,111,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 154,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,155,some 194,513983,[os_4_3629, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 54) (join (PL ⟨38,44,16,5,55,some 184,642479,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨38,44,16,5,185,some 234,642479,[os_5_5973, os_5_1575],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 49) (join (PL ⟨38,44,16,6,50,some 158,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,159,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 77,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,78,some 92,385487,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 54) (join (PL ⟨45,51,16,5,55,some 100,642479,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 72,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,73,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 68,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,69,some 76,513983,[os_4_615, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 70,642479,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,71,some 78,642479,[os_5_5392, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 65,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,66,some 66,513983,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 50) (join (PL ⟨58,63,20,5,51,some 57,642479,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨58,63,20,5,58,some 63,642479,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642479,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 59,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,60,some 62,513983,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_24 mWidY_24 mDeg_24 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_24


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_25 : Book := ⟨132919988997381812, 11001, 5000000000000, 1490000000000⟩
abbrev mWidY_25 : ℕ := 7360
abbrev mDeg_25 : ℕ := 900

namespace Book_25
private abbrev T := Tail env 2401 2575 target book_25 mWidY_25 mDeg_25
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_25 mWidY_25 mDeg_25 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_25 mWidY_25 mDeg_25 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_25 mWidY_25 mDeg_25 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_25) (mWidY := mWidY_25) (g := mDeg_25) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_25 mWidY_25 mDeg_25 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_25 mWidY_25 mDeg_25 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_25) (mWidY := mWidY_25) (g := mDeg_25) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 203,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,204,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 185,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,186,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 247,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,248,some 312,513983,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 299,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,300,some 410,642479,[os_5_2971, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 269,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,270,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 459,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,460,some 568,899471,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899471,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 123,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,124,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 111,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,112,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 155,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,156,some 194,513983,[os_4_3629, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 54) (join (PL ⟨38,44,16,5,55,some 185,642479,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨38,44,16,5,186,some 234,642479,[os_5_5973, os_5_1575],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 49) (join (PL ⟨38,44,16,6,50,some 159,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,160,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 78,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,79,some 92,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 54) (join (PL ⟨45,51,16,5,55,some 100,642479,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 72,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,73,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 68,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,69,some 76,513983,[os_4_615, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 70,642479,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,71,some 78,642479,[os_5_5392, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 65,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,66,some 66,513983,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 51) (join (PL ⟨58,63,20,5,52,some 58,642479,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,63,20,5,59,some 63,642479,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642479,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 59,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,60,some 62,513983,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_25 mWidY_25 mDeg_25 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_25


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_26 : Book := ⟨132872542306137652, 11041, 5000000000000, 1490000000000⟩
abbrev mWidY_26 : ℕ := 7400
abbrev mDeg_26 : ℕ := 900

namespace Book_26
private abbrev T := Tail env 2401 2575 target book_26 mWidY_26 mDeg_26
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_26 mWidY_26 mDeg_26 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_26 mWidY_26 mDeg_26 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_26 mWidY_26 mDeg_26 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_26) (mWidY := mWidY_26) (g := mDeg_26) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_26 mWidY_26 mDeg_26 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_26 mWidY_26 mDeg_26 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_26) (mWidY := mWidY_26) (g := mDeg_26) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 203,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,204,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 185,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,186,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 247,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,248,some 312,513983,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 299,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,300,some 410,642479,[os_5_2971, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 269,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,270,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 460,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,461,some 568,899471,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899471,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 123,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,124,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 111,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,112,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 155,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,156,some 194,513983,[os_4_3629, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 54) (join (PL ⟨38,44,16,5,55,some 185,642479,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨38,44,16,5,186,some 234,642479,[os_5_5973, os_5_1575],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 49) (join (PL ⟨38,44,16,6,50,some 159,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,160,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 78,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,79,some 92,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 54) (join (PL ⟨45,51,16,5,55,some 100,642479,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 72,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,73,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 68,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,69,some 76,513983,[os_4_615, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 70,642479,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,71,some 78,642479,[os_5_5392, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 65,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,66,some 66,513983,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 51) (join (PL ⟨58,63,20,5,52,some 58,642479,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,63,20,5,59,some 63,642479,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642479,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 59,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,60,some 62,513983,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_26 mWidY_26 mDeg_26 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_26


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_27 : Book := ⟨131424473240237324, 11081, 5000000000000, 1490000000000⟩
abbrev mWidY_27 : ℕ := 7440
abbrev mDeg_27 : ℕ := 900

namespace Book_27
private abbrev T := Tail env 2401 2575 target book_27 mWidY_27 mDeg_27
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_27 mWidY_27 mDeg_27 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_27 mWidY_27 mDeg_27 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_27 mWidY_27 mDeg_27 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_27) (mWidY := mWidY_27) (g := mDeg_27) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_27 mWidY_27 mDeg_27 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_27 mWidY_27 mDeg_27 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_27) (mWidY := mWidY_27) (g := mDeg_27) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 205,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,206,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 188,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,189,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 250,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,251,some 312,513983,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 302,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,303,some 410,642479,[os_5_2971, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 50) (join (PL ⟨34,37,15,6,51,some 273,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,274,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 46) (join (PL ⟨34,37,15,7,47,some 401,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,402,some 568,899471,[os_7_9402],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 125,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,126,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 113,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,114,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 157,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,158,some 194,513983,[os_4_3629, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 54) (join (PL ⟨38,44,16,5,55,some 187,642479,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨38,44,16,5,188,some 234,642479,[os_5_5973, os_5_836],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 49) (join (PL ⟨38,44,16,6,50,some 162,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,163,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 78,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,79,some 92,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 54) (join (PL ⟨45,51,16,5,55,some 100,642479,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 73,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,74,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 68,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,69,some 76,513983,[os_4_615, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 52) (join (PL ⟨52,57,19,5,53,some 76,642479,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨52,57,19,5,77,some 78,642479,[os_5_2474, os_5_5919],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513983,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 51) (join (PL ⟨58,63,20,5,52,some 59,642479,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,63,20,5,60,some 64,642479,[os_5_5590, os_5_9060],.marked⟩) (join (PL ⟨58,63,20,5,65,some 66,642479,[os_5_4707, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 59,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,60,some 62,513983,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 50) (join (PL ⟨45,49,6,6,51,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_27 mWidY_27 mDeg_27 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_27


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_28 : Book := ⟨130467941158605733, 11121, 5000000000000, 1490000000000⟩
abbrev mWidY_28 : ℕ := 7480
abbrev mDeg_28 : ℕ := 900

namespace Book_28
private abbrev T := Tail env 2401 2575 target book_28 mWidY_28 mDeg_28
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_28 mWidY_28 mDeg_28 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_28 mWidY_28 mDeg_28 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_28 mWidY_28 mDeg_28 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_28) (mWidY := mWidY_28) (g := mDeg_28) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_28 mWidY_28 mDeg_28 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_28 mWidY_28 mDeg_28 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_28) (mWidY := mWidY_28) (g := mDeg_28) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 207,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,208,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 189,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,190,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 252,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,253,some 312,513983,[os_4_4346, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 305,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,306,some 410,642479,[os_5_2971, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 50) (join (PL ⟨34,37,15,6,51,some 275,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,276,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 46) (join (PL ⟨34,37,15,7,47,some 405,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,406,some 568,899471,[os_7_9402, os_7_9406],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 126,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,127,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 114,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,115,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 159,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,160,some 194,513983,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 54) (join (PL ⟨38,44,16,5,55,some 189,642479,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨38,44,16,5,190,some 234,642479,[os_5_5973, os_5_836],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 49) (join (PL ⟨38,44,16,6,50,some 163,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,164,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 78,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,79,some 92,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 54) (join (PL ⟨45,51,16,5,55,some 100,642479,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 73,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,74,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 68,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,69,some 76,513983,[os_4_615, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 52) (join (PL ⟨52,57,19,5,53,some 76,642479,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨52,57,19,5,77,some 78,642479,[os_5_2474, os_5_5919],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513983,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 51) (join (PL ⟨58,63,20,5,52,some 59,642479,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,63,20,5,60,some 65,642479,[os_5_5590, os_5_9060],.marked⟩) (join (PL ⟨58,63,20,5,66,some 66,642479,[os_5_4707, os_5_5933],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 59,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,60,some 62,513983,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 50) (join (PL ⟨45,49,6,6,51,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_28 mWidY_28 mDeg_28 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_28


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_29 : Book := ⟨129952432829703687, 11161, 5000000000000, 1490000000000⟩
abbrev mWidY_29 : ℕ := 7520
abbrev mDeg_29 : ℕ := 900

namespace Book_29
private abbrev T := Tail env 2401 2575 target book_29 mWidY_29 mDeg_29
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_29 mWidY_29 mDeg_29 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_29 mWidY_29 mDeg_29 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_29 mWidY_29 mDeg_29 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_29) (mWidY := mWidY_29) (g := mDeg_29) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_29 mWidY_29 mDeg_29 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_29 mWidY_29 mDeg_29 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_29) (mWidY := mWidY_29) (g := mDeg_29) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 208,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,209,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 190,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,191,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 253,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,254,some 312,513983,[os_4_4346, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 306,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,307,some 410,642479,[os_5_2971, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 50) (join (PL ⟨34,37,15,6,51,some 276,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,277,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 46) (join (PL ⟨34,37,15,7,47,some 406,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,407,some 568,899471,[os_7_9402, os_7_9407],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 127,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,128,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 114,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,115,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 159,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,160,some 194,513983,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 196,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,197,some 234,642479,[os_5_5973, os_5_836],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 50) (join (PL ⟨38,44,16,6,51,some 164,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,165,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 79,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,80,some 92,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642479,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 73,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,74,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 68,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,69,some 76,513983,[os_4_615, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 52) (join (PL ⟨52,57,19,5,53,some 77,642479,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨52,57,19,5,78,some 78,642479,[os_5_2474, os_5_5915],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513983,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 51) (join (PL ⟨58,63,20,5,52,some 59,642479,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,63,20,5,60,some 65,642479,[os_5_5590, os_5_9060],.marked⟩) (join (PL ⟨58,63,20,5,66,some 66,642479,[os_5_4707, os_5_5933],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 60,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513983,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 50) (join (PL ⟨45,49,6,6,51,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_29 mWidY_29 mDeg_29 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_29


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_30 : Book := ⟨128890116317606383, 11201, 5000000000000, 1490000000000⟩
abbrev mWidY_30 : ℕ := 7560
abbrev mDeg_30 : ℕ := 900

namespace Book_30
private abbrev T := Tail env 2401 2575 target book_30 mWidY_30 mDeg_30
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_30 mWidY_30 mDeg_30 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_30 mWidY_30 mDeg_30 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_30 mWidY_30 mDeg_30 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_30) (mWidY := mWidY_30) (g := mDeg_30) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_30 mWidY_30 mDeg_30 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_30 mWidY_30 mDeg_30 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_30) (mWidY := mWidY_30) (g := mDeg_30) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 209,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,210,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 192,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,193,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 256,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,257,some 312,513983,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 309,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,310,some 410,642479,[os_5_3754, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 50) (join (PL ⟨34,37,15,6,51,some 279,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,280,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 46) (join (PL ⟨34,37,15,7,47,some 410,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,411,some 568,899471,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 128,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,129,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 116,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,117,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 161,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,162,some 194,513983,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 197,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,198,some 234,642479,[os_5_5973, os_5_836],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 50) (join (PL ⟨38,44,16,6,51,some 166,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,167,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 79,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,80,some 92,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642479,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 73,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,74,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 69,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,70,some 76,513983,[os_4_615, os_4_1962],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 52) (join (PL ⟨52,57,19,5,53,some 78,642479,[os_5_6309, os_5_6308],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513983,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 51) (join (PL ⟨58,63,20,5,52,some 59,642479,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,63,20,5,60,some 66,642479,[os_5_5590, os_5_9060],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 60,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513983,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 50) (join (PL ⟨45,49,6,6,51,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_30 mWidY_30 mDeg_30 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_30


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_31 : Book := ⟨128084287806339956, 11241, 5000000000000, 1490000000000⟩
abbrev mWidY_31 : ℕ := 7600
abbrev mDeg_31 : ℕ := 900

namespace Book_31
private abbrev T := Tail env 2401 2575 target book_31 mWidY_31 mDeg_31
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_31 mWidY_31 mDeg_31 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_31 mWidY_31 mDeg_31 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_31 mWidY_31 mDeg_31 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_31) (mWidY := mWidY_31) (g := mDeg_31) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_31 mWidY_31 mDeg_31 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_31 mWidY_31 mDeg_31 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_31) (mWidY := mWidY_31) (g := mDeg_31) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 211,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,212,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 193,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,194,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 257,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,258,some 312,513983,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 311,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,312,some 410,642479,[os_5_3754, os_5_800],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 51) (join (PL ⟨34,37,15,6,52,some 281,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,282,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 46) (join (PL ⟨34,37,15,7,47,some 413,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,414,some 568,899471,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 129,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,130,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 116,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,117,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 162,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,163,some 194,513983,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 199,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,200,some 234,642479,[os_5_2724, os_5_836],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 50) (join (PL ⟨38,44,16,6,51,some 167,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,168,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 79,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,80,some 92,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642479,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 74,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,75,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 69,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,70,some 76,513983,[os_4_615, os_4_1962],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 52) (join (PL ⟨52,57,19,5,53,some 78,642479,[os_5_6309, os_5_6308],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,64,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513983,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 52) (join (PL ⟨58,63,20,5,53,some 61,642479,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642479,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 60,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513983,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 51) (join (PL ⟨45,49,6,6,52,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_31 mWidY_31 mDeg_31 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_31


end
end Koala6978.Mid80.Books
set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Books
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (L Shape)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open JointLedger (Book)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.OrdinaryBoundsS2 (Source)
open Koala6978.Band78.OrdinaryCellS2 (Row)
open Koala6978.Band78.OrdinaryRouteS2 (Context Done Tail plain power_rect_bank join)
open Koala6978.Band78.OrdinaryCompleteS2 (pricesS2 count_small_s2)

open Koala6978.Mid80.OrdSources
open Koala6978.Mid80
open scoped Classical

def book_32 : Book := ⟨127545480159988209, 11281, 5000000000000, 1490000000000⟩
abbrev mWidY_32 : ℕ := 7640
abbrev mDeg_32 : ℕ := 900

namespace Book_32
private abbrev T := Tail env 2401 2575 target book_32 mWidY_32 mDeg_32
private theorem PL (b : Row env 2401 2575)
    (ok : b.check target book_32 mWidY_32 mDeg_32 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2401 2575 target book_32 mWidY_32 mDeg_32 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) :
    Done env 2401 2575 target book_32 mWidY_32 mDeg_32 r :=
  power_rect_bank (env := env) (first := 2401) (last := 2575) (target := target) (m := book_32) (mWidY := mWidY_32) (g := mDeg_32) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_32 mWidY_32 mDeg_32 e0 c a s1 = true := by decide +kernel) :
    Done env 2401 2575 target book_32 mWidY_32 mDeg_32 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_32) (mWidY := mWidY_32) (g := mDeg_32) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128496 - 1) loS shS)) 2575 2401 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128496 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2575 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2401) ≤ bk.shape.m * 179555 := by decide) (h7 : bk.shape.J < 131071 - 2575 := by decide)
    (h8 : bk.shape.m * 179555 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179555 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128496 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128495,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256991,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 212,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,213,some 216,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 194,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,195,some 266,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 258,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,259,some 312,513983,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 312,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,313,some 410,642479,[os_5_3754, os_5_800],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 51) (join (PL ⟨34,37,15,6,52,some 282,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,283,some 634,770975,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 46) (join (PL ⟨34,37,15,7,47,some 415,899471,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,416,some 568,899471,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128495,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256991,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 129,256991,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,130,some 144,256991,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 117,385487,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,118,some 156,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 163,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,164,some 194,513983,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 200,642479,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,201,some 234,642479,[os_5_2724, os_5_5539],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 50) (join (PL ⟨38,44,16,6,51,some 168,770975,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,169,some 278,770975,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128495,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256991,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 79,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,80,some 92,385487,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513983,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642479,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128495,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256991,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 74,385487,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,75,some 76,385487,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 70,513983,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨52,57,19,4,71,some 76,513983,[os_4_4310, os_4_1962],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 53) (join (PL ⟨52,57,19,5,54,some 78,642479,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128495,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 63,256991,[],.surface⟩) (join (PL ⟨58,63,20,2,64,some 70,256991,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513983,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 52) (join (PL ⟨58,63,20,5,53,some 61,642479,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642479,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128495,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256991,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385487,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 60,513983,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513983,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 51) (join (PL ⟨45,49,6,6,52,some 90,770975,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642479,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_32 mWidY_32 mDeg_32 where
  grp34 a lo hi := by
    interval_cases a
    · exact b34_1
    · exact b34_2
    · exact b34_3
    · exact b34_4
    · exact b34_5
    · exact b34_6
    · exact b34_7
  grp38 a lo hi := by
    interval_cases a
    · exact b38_1
    · exact b38_2
    · exact b38_3
    · exact b38_4
    · exact b38_5
    · exact b38_6
  grp45 a lo hi := by
    interval_cases a
    · exact b45_1
    · exact b45_2
    · exact b45_3
    · exact b45_4
    · exact b45_5
  grp52 a lo hi := by
    interval_cases a
    · exact b52_1
    · exact b52_2
    · exact b52_3
    · exact b52_4
    · exact b52_5
  grp58 a lo hi := by
    interval_cases a
    · exact b58_1
    · exact b58_2
    · exact b58_3
    · exact b58_4
    · exact b58_5
  grpSix := b45_6
  grpTall := b64_5
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_32


end
end Koala6978.Mid80.Books
