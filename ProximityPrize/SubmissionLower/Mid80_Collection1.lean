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

def book_11 : Book := ⟨135847532729929324, 10861, 5000000000000, 1490000000000⟩
abbrev mWidY_11 : ℕ := 7220
abbrev mDeg_11 : ℕ := 900

namespace Book_11
private abbrev T := Tail env 2404 2599 target book_11 mWidY_11 mDeg_11
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_11 mWidY_11 mDeg_11 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_11 mWidY_11 mDeg_11 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_11 mWidY_11 mDeg_11 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_11 mWidY_11 mDeg_11 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 198,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,199,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 181,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,182,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 241,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,242,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 54) (join (PL ⟨34,37,15,5,55,some 283,642359,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨34,37,15,5,284,some 410,642359,[os_5_3944, os_5_3608],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 262,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,263,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 448,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,449,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 120,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,121,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 108,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,109,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 151,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,152,some 194,513887,[os_4_1405, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 53) (join (PL ⟨38,44,16,5,54,some 173,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨38,44,16,5,174,some 234,642359,[os_5_5067, os_5_5806],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 48) (join (PL ⟨38,44,16,6,49,some 154,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,155,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 77,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,78,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 53) (join (PL ⟨45,51,16,5,54,some 100,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 71,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,72,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 67,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,68,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 68,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,69,some 78,642359,[os_5_1062, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 65,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,66,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 50) (join (PL ⟨58,63,20,5,51,some 56,642359,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨58,63,20,5,57,some 61,642359,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 61,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,62,some 62,385415,[os_3_4400, os_3_4045],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 58,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,59,some 62,513887,[os_4_6114, os_4_6113],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_11 mWidY_11 mDeg_11 where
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
end Book_11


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

def book_12 : Book := ⟨132896265651759732, 11021, 5000000000000, 1490000000000⟩
abbrev mWidY_12 : ℕ := 7380
abbrev mDeg_12 : ℕ := 900

namespace Book_12
private abbrev T := Tail env 2404 2599 target book_12 mWidY_12 mDeg_12
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_12 mWidY_12 mDeg_12 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_12 mWidY_12 mDeg_12 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_12 mWidY_12 mDeg_12 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_12) (mWidY := mWidY_12) (g := mDeg_12) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_12 mWidY_12 mDeg_12 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_12 mWidY_12 mDeg_12 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_12) (mWidY := mWidY_12) (g := mDeg_12) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 203,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,204,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 185,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,186,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 247,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,248,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 299,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,300,some 410,642359,[os_5_2971, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 269,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,270,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 459,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,460,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 123,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,124,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 111,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,112,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 155,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,156,some 194,513887,[os_4_3629, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 54) (join (PL ⟨38,44,16,5,55,some 185,642359,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨38,44,16,5,186,some 234,642359,[os_5_5973, os_5_1575],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 49) (join (PL ⟨38,44,16,6,50,some 159,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,160,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 78,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,79,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 54) (join (PL ⟨45,51,16,5,55,some 100,642359,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 72,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,73,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 68,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,69,some 76,513887,[os_4_615, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 70,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,71,some 78,642359,[os_5_5392, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 65,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,66,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 51) (join (PL ⟨58,63,20,5,52,some 58,642359,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,63,20,5,59,some 63,642359,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 59,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,60,some 62,513887,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_12 mWidY_12 mDeg_12 where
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
end Book_12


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

def book_13 : Book := ⟨128862913558470543, 11211, 5000000000000, 1490000000000⟩
abbrev mWidY_13 : ℕ := 7570
abbrev mDeg_13 : ℕ := 900

namespace Book_13
private abbrev T := Tail env 2404 2599 target book_13 mWidY_13 mDeg_13
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_13 mWidY_13 mDeg_13 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_13 mWidY_13 mDeg_13 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_13 mWidY_13 mDeg_13 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_13 mWidY_13 mDeg_13 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 209,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,210,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 192,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,193,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 256,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,257,some 312,513887,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 309,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,310,some 410,642359,[os_5_3754, os_5_1685],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 50) (join (PL ⟨34,37,15,6,51,some 279,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,280,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 46) (join (PL ⟨34,37,15,7,47,some 410,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,411,some 568,899303,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 128,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,129,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 116,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,117,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 161,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,162,some 194,513887,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 197,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,198,some 234,642359,[os_5_5973, os_5_836],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 50) (join (PL ⟨38,44,16,6,51,some 166,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,167,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 79,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,80,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 73,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,74,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 69,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,70,some 76,513887,[os_4_615, os_4_1962],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 52) (join (PL ⟨52,57,19,5,53,some 78,642359,[os_5_6309, os_5_6308],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 51) (join (PL ⟨58,63,20,5,52,some 59,642359,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,63,20,5,60,some 66,642359,[os_5_5590, os_5_9060],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 60,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513887,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 50) (join (PL ⟨45,49,6,6,51,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_13 mWidY_13 mDeg_13 where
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
end Book_13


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

def book_14 : Book := ⟨124250635790453910, 11441, 5000000000000, 1490000000000⟩
abbrev mWidY_14 : ℕ := 7800
abbrev mDeg_14 : ℕ := 900

namespace Book_14
private abbrev T := Tail env 2404 2599 target book_14 mWidY_14 mDeg_14
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_14 mWidY_14 mDeg_14 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_14 mWidY_14 mDeg_14 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_14 mWidY_14 mDeg_14 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_14) (mWidY := mWidY_14) (g := mDeg_14) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_14 mWidY_14 mDeg_14 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_14 mWidY_14 mDeg_14 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_14) (mWidY := mWidY_14) (g := mDeg_14) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 68,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,69,some 216,256943,[os_2_358, os_2_3221],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 199,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,200,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 265,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,266,some 312,513887,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 320,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,321,some 410,642359,[os_5_3754, os_5_3242],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 51) (join (PL ⟨34,37,15,6,52,some 290,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,291,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 47) (join (PL ⟨34,37,15,7,48,some 427,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,428,some 568,899303,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 133,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,134,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 121,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,122,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 167,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,168,some 194,513887,[os_4_6031, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 205,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,206,some 234,642359,[os_5_2724, os_5_2049],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 51) (join (PL ⟨38,44,16,6,52,some 174,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,175,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 80,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,81,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 75,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,76,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 72,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨52,57,19,4,73,some 76,513887,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 53) (join (PL ⟨52,57,19,5,54,some 78,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,64,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 52) (join (PL ⟨58,63,20,5,53,some 61,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 61,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 51) (join (PL ⟨45,49,6,6,52,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_14 mWidY_14 mDeg_14 where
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
end Book_14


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

def book_15 : Book := ⟨140229629027296670, 10591, 5000000000000, 1490000000000⟩
abbrev mWidY_15 : ℕ := 6950
abbrev mDeg_15 : ℕ := 900

namespace Book_15
private abbrev T := Tail env 2404 2599 target book_15 mWidY_15 mDeg_15
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_15 mWidY_15 mDeg_15 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_15 mWidY_15 mDeg_15 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_15 mWidY_15 mDeg_15 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_15) (mWidY := mWidY_15) (g := mDeg_15) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_15 mWidY_15 mDeg_15 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_15 mWidY_15 mDeg_15 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_15) (mWidY := mWidY_15) (g := mDeg_15) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,66,some 190,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,191,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 174,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,175,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 233,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,234,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 53) (join (PL ⟨34,37,15,5,54,some 262,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨34,37,15,5,263,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 48) (join (PL ⟨34,37,15,6,49,some 251,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,252,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 44) (join (PL ⟨34,35,15,7,45,some 430,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,431,some 568,899303,[os_7_698, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 44) (join (PL ⟨36,37,15,7,45,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 115,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,116,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 103,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,104,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 145,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,146,some 194,513887,[os_4_1405, os_4_4275],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 52) (join (PL ⟨38,44,16,5,53,some 160,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨38,44,16,5,161,some 234,642359,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 47) (join (PL ⟨38,44,16,6,48,some 147,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,148,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 75,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,76,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 95,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,96,some 96,513887,[os_4_1475, os_4_1627],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 52) (join (PL ⟨45,51,16,5,53,some 100,642359,[os_5_6309, os_5_6308],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,67,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 50) (join (PL ⟨52,57,19,5,51,some 59,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨52,57,19,5,60,some 78,642359,[os_5_5590, os_5_9060],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 55,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,61,some 62,642359,[os_5_5947, os_5_9061],.surface⟩) (join (PL ⟨58,63,20,5,63,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 57,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,58,some 59,513887,[os_4_6111, os_4_6112],.surface⟩) (join (PL ⟨64,900,20,4,60,some 62,513887,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 48) (join (PL ⟨45,49,6,6,49,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 53) (join (PL ⟨64,100,5,5,54,some 59,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨64,100,5,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61))))
theorem catalogue : Catalogue book_15 mWidY_15 mDeg_15 where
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
end Book_15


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

def book_16 : Book := ⟨139715924380038141, 10641, 5000000000000, 1490000000000⟩
abbrev mWidY_16 : ℕ := 7000
abbrev mDeg_16 : ℕ := 900

namespace Book_16
private abbrev T := Tail env 2404 2599 target book_16 mWidY_16 mDeg_16
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_16 mWidY_16 mDeg_16 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_16 mWidY_16 mDeg_16 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_16 mWidY_16 mDeg_16 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_16 mWidY_16 mDeg_16 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,66,some 191,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,192,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 174,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,175,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 234,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,235,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 53) (join (PL ⟨34,37,15,5,54,some 264,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨34,37,15,5,265,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 48) (join (PL ⟨34,37,15,6,49,some 252,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,253,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 44) (join (PL ⟨34,35,15,7,45,some 432,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,433,some 568,899303,[os_7_698, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 44) (join (PL ⟨36,37,15,7,45,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 116,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,117,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 104,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,105,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 146,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,147,some 194,513887,[os_4_1405, os_4_4275],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 52) (join (PL ⟨38,44,16,5,53,some 161,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨38,44,16,5,162,some 234,642359,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 47) (join (PL ⟨38,44,16,6,48,some 148,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,149,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 76,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,77,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 52) (join (PL ⟨45,51,16,5,53,some 100,642359,[os_5_6309, os_5_6308],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,67,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 50) (join (PL ⟨52,57,19,5,51,some 59,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨52,57,19,5,60,some 78,642359,[os_5_5590, os_5_9060],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 64,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,65,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 55,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,61,some 62,642359,[os_5_5947, os_5_9061],.surface⟩) (join (PL ⟨58,63,20,5,63,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 57,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,58,some 60,513887,[os_4_6111, os_4_6112],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513887,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 48) (join (PL ⟨45,49,6,6,49,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 54) (join (PL ⟨64,100,5,5,55,some 60,642359,[os_5_6312, os_5_6311],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_16 mWidY_16 mDeg_16 where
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
end Book_16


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

def book_17 : Book := ⟨138841086983359157, 10681, 5000000000000, 1490000000000⟩
abbrev mWidY_17 : ℕ := 7040
abbrev mDeg_17 : ℕ := 900

namespace Book_17
private abbrev T := Tail env 2404 2599 target book_17 mWidY_17 mDeg_17
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_17 mWidY_17 mDeg_17 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_17 mWidY_17 mDeg_17 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_17 mWidY_17 mDeg_17 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_17 mWidY_17 mDeg_17 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,66,some 193,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,194,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 176,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,177,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 235,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,236,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 53) (join (PL ⟨34,37,15,5,54,some 266,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨34,37,15,5,267,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 48) (join (PL ⟨34,37,15,6,49,some 254,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,255,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 44) (join (PL ⟨34,35,15,7,45,some 436,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,437,some 568,899303,[os_7_698, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 44) (join (PL ⟨36,37,15,7,45,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 117,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,118,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 105,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,106,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 147,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,148,some 194,513887,[os_4_1405, os_4_4275],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 53) (join (PL ⟨38,44,16,5,54,some 168,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨38,44,16,5,169,some 234,642359,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 48) (join (PL ⟨38,44,16,6,49,some 149,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,150,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 76,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,77,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 53) (join (PL ⟨45,51,16,5,54,some 100,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,67,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 50) (join (PL ⟨52,57,19,5,51,some 60,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨52,57,19,5,61,some 78,642359,[os_5_5947, os_5_9061],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 64,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,65,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 55,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,61,some 63,642359,[os_5_5947, os_5_9061],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 57,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,58,some 60,513887,[os_4_6111, os_4_6112],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513887,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 48) (join (PL ⟨45,49,6,6,49,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 54) (join (PL ⟨64,100,5,5,55,some 60,642359,[os_5_6312, os_5_6311],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_17 mWidY_17 mDeg_17 where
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
end Book_17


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

def book_18 : Book := ⟨138307509427938939, 10721, 5000000000000, 1490000000000⟩
abbrev mWidY_18 : ℕ := 7080
abbrev mDeg_18 : ℕ := 900

namespace Book_18
private abbrev T := Tail env 2404 2599 target book_18 mWidY_18 mDeg_18
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_18 mWidY_18 mDeg_18 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_18 mWidY_18 mDeg_18 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_18 mWidY_18 mDeg_18 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_18) (mWidY := mWidY_18) (g := mDeg_18) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_18 mWidY_18 mDeg_18 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_18 mWidY_18 mDeg_18 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_18) (mWidY := mWidY_18) (g := mDeg_18) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,66,some 194,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,195,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 177,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,178,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 237,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,238,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 53) (join (PL ⟨34,37,15,5,54,some 267,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨34,37,15,5,268,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 48) (join (PL ⟨34,37,15,6,49,some 256,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,257,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 44) (join (PL ⟨34,35,15,7,45,some 438,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,439,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 44) (join (PL ⟨36,37,15,7,45,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 117,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,118,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 105,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,106,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 148,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,149,some 194,513887,[os_4_1405, os_4_1336],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 53) (join (PL ⟨38,44,16,5,54,some 169,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨38,44,16,5,170,some 234,642359,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 48) (join (PL ⟨38,44,16,6,49,some 150,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,151,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 76,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,77,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 53) (join (PL ⟨45,51,16,5,54,some 100,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 71,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,72,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,67,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 50) (join (PL ⟨52,57,19,5,51,some 60,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨52,57,19,5,61,some 78,642359,[os_5_5947, os_5_9061],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 64,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,65,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 55,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,61,some 63,642359,[os_5_5947, os_5_9061],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 61,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,62,some 62,385415,[os_3_4400, os_3_4045],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 58,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,59,some 61,513887,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 48) (join (PL ⟨45,49,6,6,49,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 54) (join (PL ⟨64,100,5,5,55,some 60,642359,[os_5_6312, os_5_6311],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_18 mWidY_18 mDeg_18 where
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
end Book_18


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

def book_19 : Book := ⟨137681793927740259, 10761, 5000000000000, 1490000000000⟩
abbrev mWidY_19 : ℕ := 7120
abbrev mDeg_19 : ℕ := 900

namespace Book_19
private abbrev T := Tail env 2404 2599 target book_19 mWidY_19 mDeg_19
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_19 mWidY_19 mDeg_19 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_19 mWidY_19 mDeg_19 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_19 mWidY_19 mDeg_19 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_19 mWidY_19 mDeg_19 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,66,some 195,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,196,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 178,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,179,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 238,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,239,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 53) (join (PL ⟨34,37,15,5,54,some 268,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨34,37,15,5,269,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 48) (join (PL ⟨34,37,15,6,49,some 257,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,258,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 44) (join (PL ⟨34,35,15,7,45,some 440,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,441,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 44) (join (PL ⟨36,37,15,7,45,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 118,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,119,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 106,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,107,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 149,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,150,some 194,513887,[os_4_1405, os_4_1336],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 53) (join (PL ⟨38,44,16,5,54,some 170,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨38,44,16,5,171,some 234,642359,[os_5_5067, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 48) (join (PL ⟨38,44,16,6,49,some 151,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,152,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 76,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,77,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 53) (join (PL ⟨45,51,16,5,54,some 100,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 71,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,72,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,67,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 50) (join (PL ⟨52,57,19,5,51,some 61,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨52,57,19,5,62,some 78,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 64,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,65,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 50) (join (PL ⟨58,63,20,5,51,some 56,642359,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨58,63,20,5,57,some 61,642359,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 61,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,62,some 62,385415,[os_3_4400, os_3_4045],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 58,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,59,some 61,513887,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 48) (join (PL ⟨45,49,6,6,49,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 54) (join (PL ⟨64,100,5,5,55,some 60,642359,[os_5_6312, os_5_6311],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_19 mWidY_19 mDeg_19 where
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
end Book_19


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

def book_20 : Book := ⟨136742299336280603, 10801, 5000000000000, 1490000000000⟩
abbrev mWidY_20 : ℕ := 7160
abbrev mDeg_20 : ℕ := 900

namespace Book_20
private abbrev T := Tail env 2404 2599 target book_20 mWidY_20 mDeg_20
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_20 mWidY_20 mDeg_20 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_20 mWidY_20 mDeg_20 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_20 mWidY_20 mDeg_20 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_20) (mWidY := mWidY_20) (g := mDeg_20) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_20 mWidY_20 mDeg_20 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_20 mWidY_20 mDeg_20 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_20) (mWidY := mWidY_20) (g := mDeg_20) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 196,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,197,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 179,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,180,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 240,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,241,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 54) (join (PL ⟨34,37,15,5,55,some 281,642359,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨34,37,15,5,282,some 410,642359,[os_5_3944, os_5_3608],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 260,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,261,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 444,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,445,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 119,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,120,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 107,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,108,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 150,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,151,some 194,513887,[os_4_1405, os_4_1336],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 53) (join (PL ⟨38,44,16,5,54,some 171,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨38,44,16,5,172,some 234,642359,[os_5_5067, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 48) (join (PL ⟨38,44,16,6,49,some 153,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,154,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 76,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,77,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 53) (join (PL ⟨45,51,16,5,54,some 100,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 71,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,72,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 67,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,68,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 67,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,68,some 78,642359,[os_5_3663, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 64,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,65,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 50) (join (PL ⟨58,63,20,5,51,some 56,642359,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨58,63,20,5,57,some 61,642359,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 61,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,62,some 62,385415,[os_3_4400, os_3_4045],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 58,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,59,some 61,513887,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 54) (join (PL ⟨64,100,5,5,55,some 60,642359,[os_5_6312, os_5_6311],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_20 mWidY_20 mDeg_20 where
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
end Book_20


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

def book_21 : Book := ⟨135871256075551404, 10841, 5000000000000, 1490000000000⟩
abbrev mWidY_21 : ℕ := 7200
abbrev mDeg_21 : ℕ := 900

namespace Book_21
private abbrev T := Tail env 2404 2599 target book_21 mWidY_21 mDeg_21
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_21 mWidY_21 mDeg_21 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_21 mWidY_21 mDeg_21 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_21 mWidY_21 mDeg_21 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_21 mWidY_21 mDeg_21 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128472 - 1) loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128472 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128472 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 172,128471,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=1) (s0:=173) Leaves.lbank_34_1_14_173 Leaves.lbank_34_1_14_173_ok 468729 22271 Leaves.lf_34_1_14_173))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 198,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,199,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 181,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,182,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 241,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,242,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 54) (join (PL ⟨34,37,15,5,55,some 283,642359,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨34,37,15,5,284,some 410,642359,[os_5_3944, os_5_3608],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 49) (join (PL ⟨34,37,15,6,50,some 262,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,263,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 45) (join (PL ⟨34,35,15,7,46,some 448,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,449,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 45) (join (PL ⟨36,37,15,7,46,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 120,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,121,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 108,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,109,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 151,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,152,some 194,513887,[os_4_1405, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 53) (join (PL ⟨38,44,16,5,54,some 173,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨38,44,16,5,174,some 234,642359,[os_5_5067, os_5_5806],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 48) (join (PL ⟨38,44,16,6,49,some 154,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,155,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 77,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,78,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 53) (join (PL ⟨45,51,16,5,54,some 100,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 71,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,72,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 67,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,68,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 51) (join (PL ⟨52,57,19,5,52,some 68,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨52,57,19,5,69,some 78,642359,[os_5_1062, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 65,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,66,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 50) (join (PL ⟨58,63,20,5,51,some 56,642359,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨58,63,20,5,57,some 61,642359,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 61,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,62,some 62,385415,[os_3_4400, os_3_4045],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 58,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,59,some 62,513887,[os_4_6114, os_4_6113],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 49) (join (PL ⟨45,49,6,6,50,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_21 mWidY_21 mDeg_21 where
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
end Book_21


end
end Koala6978.Mid80.Books
