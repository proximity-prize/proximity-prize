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

def book_0 : Book := ⟨158419635136352333, 4964, 5000000000000, 1490000000000⟩
abbrev mWidY_0 : ℕ := 2482
abbrev mDeg_0 : ℕ := 900

namespace Book_0
private abbrev T := Tail env 2404 2599 target book_0 mWidY_0 mDeg_0
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_0 mWidY_0 mDeg_0 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_0 mWidY_0 mDeg_0 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_0 mWidY_0 mDeg_0 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_0 mWidY_0 mDeg_0 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 216,256943,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 266,385415,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 312,513887,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642359,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,770831,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 568,899303,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 144,256943,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))
private theorem b38_3 : T 38 44 16 3 0 := (join (PL ⟨38,44,16,3,0,some 156,385415,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))
private theorem b38_4 : T 38 44 16 4 0 := (join (PL ⟨38,44,16,4,0,some 194,513887,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))
private theorem b38_5 : T 38 44 16 5 0 := (join (PL ⟨38,44,16,5,0,some 234,642359,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))
private theorem b38_6 : T 38 44 16 6 0 := (join (PL ⟨38,44,16,6,0,some 278,770831,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 85,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,86,some 86,256943,[os_2_496, os_2_4725],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 72,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,73,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 81,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,82,some 96,513887,[os_4_4242, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 49) (join (PL ⟨45,51,16,5,50,some 75,642359,[os_5_6303, os_5_6304],.marked⟩) (join (PL ⟨45,51,16,5,76,some 100,642359,[os_5_6046, os_5_5919],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 78,256943,[],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 69,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,70,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 64,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,65,some 76,513887,[os_4_6117, os_4_6118],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 48) (join (PL ⟨52,57,19,5,49,some 52,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨52,57,19,5,53,some 60,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨52,57,19,5,61,some 78,642359,[os_5_5947, os_5_9061],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 70,256943,[],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 54) (join (PL ⟨58,63,20,4,55,some 61,513887,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨58,63,20,4,62,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=63) (join (O2 58 62 20 5 0 48) (join (PL ⟨58,62,20,5,49,some 51,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨58,62,20,5,52,some 55,642359,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨58,62,20,5,56,some 58,642359,[os_5_6312, os_5_6313],.surface⟩) (join (PL ⟨58,62,20,5,59,some 60,642359,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨58,62,20,5,61,some 61,642359,[os_5_5947, os_5_9061],.surface⟩) (join (PL ⟨58,62,20,5,62,some 65,642359,[os_5_5947, os_5_3916],.marked⟩) (join (PL ⟨58,62,20,5,66,some 66,642359,[os_5_4707, os_5_5933],.marked⟩) (L0 (e0:=58) (e1:=62) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))))))) (join (O2 63 63 20 5 0 48) (join (PL ⟨63,63,20,5,49,some 51,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨63,63,20,5,52,some 55,642359,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨63,63,20,5,56,some 58,642359,[os_5_6312, os_5_6313],.surface⟩) (join (PL ⟨63,63,20,5,59,some 59,642359,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨63,63,20,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=20) (a:=5) (s0:=61) Leaves.lbank_63_5_15_61 Leaves.lbank_63_5_15_61_ok 474689 16311 Leaves.lf_63_5_15_61))))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=85) (join (O2 64 84 20 4 0 54) (join (PL ⟨64,84,20,4,55,some 58,513887,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,84,20,4,59,some 62,513887,[os_4_6114, os_4_6113],.surface⟩) (L0 (e0:=64) (e1:=84) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))) (join (O2 85 900 20 4 0 50) (L0 (e0:=85) (e1:=900) (c:=20) (a:=4) (s0:=51) Leaves.lbank_85_4_16_51 Leaves.lbank_85_4_16_51_ok 478677 12323 Leaves.lf_85_4_16_51)))
private theorem b45_6 : T 45 49 6 6 0 := (join (PL ⟨45,49,6,6,0,some 90,770831,[],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91))
private theorem b64_5 : T 64 100 5 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (O2 64 79 5 5 0 49) (join (PL ⟨64,79,5,5,50,some 53,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨64,79,5,5,54,some 57,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨64,79,5,5,58,some 59,642359,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨64,79,5,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (L0 (e0:=64) (e1:=79) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))))) (join (O2 80 100 5 5 0 48) (L0 (e0:=80) (e1:=100) (c:=5) (a:=5) (s0:=49) Leaves.lbank_80_5_0_49 Leaves.lbank_80_5_0_49_ok 473374 17626 Leaves.lf_80_5_0_49)))
theorem catalogue : Catalogue book_0 mWidY_0 mDeg_0 where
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
end Book_0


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

def book_1 : Book := ⟨155540107766423393, 6100, 5000000000000, 1490000000000⟩
abbrev mWidY_1 : ℕ := 3050
abbrev mDeg_1 : ℕ := 900

namespace Book_1
private abbrev T := Tail env 2404 2599 target book_1 mWidY_1 mDeg_1
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_1 mWidY_1 mDeg_1 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_1 mWidY_1 mDeg_1 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 216,256943,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 266,385415,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 312,513887,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642359,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,770831,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 568,899303,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 144,256943,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))
private theorem b38_3 : T 38 44 16 3 0 := (join (PL ⟨38,44,16,3,0,some 156,385415,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))
private theorem b38_4 : T 38 44 16 4 0 := (join (PL ⟨38,44,16,4,0,some 194,513887,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))
private theorem b38_5 : T 38 44 16 5 0 := (join (PL ⟨38,44,16,5,0,some 234,642359,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))
private theorem b38_6 : T 38 44 16 6 0 := (join (PL ⟨38,44,16,6,0,some 278,770831,[],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 79,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,80,some 86,256943,[os_2_496, os_2_4725],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 72,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,73,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 84,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,85,some 96,513887,[os_4_4242, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 49) (join (PL ⟨45,51,16,5,50,some 77,642359,[os_5_6303, os_5_6304],.marked⟩) (join (PL ⟨45,51,16,5,78,some 100,642359,[os_5_2474, os_5_5915],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 77,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,78,some 78,256943,[os_2_496, os_2_4725],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 69,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,70,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 64,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,65,some 76,513887,[os_4_6117, os_4_6118],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 48) (join (PL ⟨52,57,19,5,49,some 53,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨52,57,19,5,54,some 65,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨52,57,19,5,66,some 78,642359,[os_5_4707, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 70,256943,[],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=63) (join (O2 58 62 20 5 0 48) (join (PL ⟨58,62,20,5,49,some 52,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨58,62,20,5,53,some 56,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,62,20,5,57,some 59,642359,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨58,62,20,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (join (PL ⟨58,62,20,5,61,some 61,642359,[os_5_5947, os_5_9061],.surface⟩) (join (PL ⟨58,62,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=62) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))))) (join (O2 63 63 20 5 0 48) (join (PL ⟨63,63,20,5,49,some 52,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨63,63,20,5,53,some 56,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨63,63,20,5,57,some 59,642359,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨63,63,20,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=20) (a:=5) (s0:=61) Leaves.lbank_63_5_15_61 Leaves.lbank_63_5_15_61_ok 474689 16311 Leaves.lf_63_5_15_61)))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 56,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,57,some 58,513887,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,900,20,4,59,some 60,513887,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513887,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))))
private theorem b45_6 : T 45 49 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=47) (join (PL ⟨45,46,6,6,0,some 90,770831,[],.marked⟩) (L0 (e0:=45) (e1:=46) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)) (join (O2 47 49 6 6 0 45) (join (PL ⟨47,49,6,6,46,some 74,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=47) (e1:=49) (c:=6) (a:=6) (s0:=75) Leaves.lbank_47_6_0_75 Leaves.lbank_47_6_0_75_ok 410785 80215 Leaves.lf_47_6_0_75))))
private theorem b64_5 : T 64 100 5 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=76) (join (O2 64 75 5 5 0 50) (join (PL ⟨64,75,5,5,51,some 55,642359,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨64,75,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=75) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))) (join (O2 76 100 5 5 0 50) (L0 (e0:=76) (e1:=100) (c:=5) (a:=5) (s0:=51) Leaves.lbank_76_5_0_51 Leaves.lbank_76_5_0_51_ok 474207 16793 Leaves.lf_76_5_0_51)))
theorem catalogue : Catalogue book_1 mWidY_1 mDeg_1 where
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
end Book_1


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

def book_2 : Book := ⟨153907942217105177, 7291, 5000000000000, 1490000000000⟩
abbrev mWidY_2 : ℕ := 3650
abbrev mDeg_2 : ℕ := 900

namespace Book_2
private abbrev T := Tail env 2404 2599 target book_2 mWidY_2 mDeg_2
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_2 mWidY_2 mDeg_2 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_2 mWidY_2 mDeg_2 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_2 mWidY_2 mDeg_2 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_2 mWidY_2 mDeg_2 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 216,256943,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 266,385415,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 312,513887,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642359,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,770831,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 568,899303,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 74,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,75,some 144,256943,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 94,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,95,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 131,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,132,some 194,513887,[os_4_1149, os_4_4526],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 50) (join (PL ⟨38,44,16,5,51,some 127,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨38,44,16,5,128,some 234,642359,[os_5_2600, os_5_4084],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 45) (join (PL ⟨38,44,16,6,46,some 125,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,126,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 72,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,73,some 86,256943,[os_2_4186, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 73,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,74,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 85,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,86,some 96,513887,[os_4_4242, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 50) (join (PL ⟨45,51,16,5,51,some 81,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨45,51,16,5,82,some 100,642359,[os_5_5443, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 71,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,72,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 69,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,70,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 64,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,65,some 76,513887,[os_4_6117, os_4_6118],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 48) (join (PL ⟨52,57,19,5,49,some 53,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨52,57,19,5,54,some 65,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨52,57,19,5,66,some 78,642359,[os_5_4707, os_5_5933],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 69,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,70,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 54) (join (PL ⟨58,63,20,4,55,some 61,513887,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨58,63,20,4,62,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=63) (join (O2 58 62 20 5 0 48) (join (PL ⟨58,62,20,5,49,some 52,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨58,62,20,5,53,some 56,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,62,20,5,57,some 59,642359,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨58,62,20,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (join (PL ⟨58,62,20,5,61,some 61,642359,[os_5_5947, os_5_9061],.surface⟩) (join (PL ⟨58,62,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=62) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))))) (join (O2 63 63 20 5 0 48) (join (PL ⟨63,63,20,5,49,some 52,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨63,63,20,5,53,some 56,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨63,63,20,5,57,some 59,642359,[os_5_5590, os_5_6313],.surface⟩) (join (PL ⟨63,63,20,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=20) (a:=5) (s0:=61) Leaves.lbank_63_5_15_61 Leaves.lbank_63_5_15_61_ok 474689 16311 Leaves.lf_63_5_15_61)))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=85) (join (O2 64 84 20 4 0 54) (join (PL ⟨64,84,20,4,55,some 58,513887,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,84,20,4,59,some 62,513887,[os_4_6114, os_4_6113],.surface⟩) (L0 (e0:=64) (e1:=84) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))) (join (O2 85 900 20 4 0 50) (L0 (e0:=85) (e1:=900) (c:=20) (a:=4) (s0:=51) Leaves.lbank_85_4_16_51 Leaves.lbank_85_4_16_51_ok 478677 12323 Leaves.lf_85_4_16_51)))
private theorem b45_6 : T 45 49 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=47) (join (O2 45 46 6 6 0 45) (join (PL ⟨45,46,6,6,46,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=46) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91))) (join (O2 47 49 6 6 0 45) (join (PL ⟨47,49,6,6,46,some 74,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=47) (e1:=49) (c:=6) (a:=6) (s0:=75) Leaves.lbank_47_6_0_75 Leaves.lbank_47_6_0_75_ok 410785 80215 Leaves.lf_47_6_0_75))))
private theorem b64_5 : T 64 100 5 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (O2 64 79 5 5 0 50) (join (PL ⟨64,79,5,5,51,some 55,642359,[os_5_6306, os_5_6305],.surface⟩) (join (PL ⟨64,79,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=79) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))) (join (O2 80 100 5 5 0 48) (L0 (e0:=80) (e1:=100) (c:=5) (a:=5) (s0:=49) Leaves.lbank_80_5_0_49 Leaves.lbank_80_5_0_49_ok 473374 17626 Leaves.lf_80_5_0_49)))
theorem catalogue : Catalogue book_2 mWidY_2 mDeg_2 where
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
end Book_2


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

def book_3 : Book := ⟨151047809137860636, 7891, 5000000000000, 1490000000000⟩
abbrev mWidY_3 : ℕ := 4250
abbrev mDeg_3 : ℕ := 900

namespace Book_3
private abbrev T := Tail env 2404 2599 target book_3 mWidY_3 mDeg_3
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_3 mWidY_3 mDeg_3 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_3 mWidY_3 mDeg_3 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_3 mWidY_3 mDeg_3 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_3) (mWidY := mWidY_3) (g := mDeg_3) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_3 mWidY_3 mDeg_3 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_3 mWidY_3 mDeg_3 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_3) (mWidY := mWidY_3) (g := mDeg_3) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 216,256943,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 266,385415,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 312,513887,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642359,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,770831,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 568,899303,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 72,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,73,some 109,256943,[os_2_4186, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,110,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 96,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,97,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 134,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,135,some 194,513887,[os_4_1149, os_4_5866],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 50) (join (PL ⟨38,44,16,5,51,some 130,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨38,44,16,5,131,some 234,642359,[os_5_208, os_5_4084],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 45) (join (PL ⟨38,44,16,6,46,some 130,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,131,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 70,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,71,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 73,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,74,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 87,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,88,some 96,513887,[os_4_4242, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 50) (join (PL ⟨45,51,16,5,51,some 84,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨45,51,16,5,85,some 100,642359,[os_5_2088, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 69,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,70,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 69,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,70,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 65,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,66,some 76,513887,[os_4_6117, os_4_6118],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 49) (join (PL ⟨52,57,19,5,50,some 55,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨52,57,19,5,56,some 74,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨52,57,19,5,75,some 78,642359,[os_5_6046, os_5_5919],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 68,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,69,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=59) (join (O2 58 58 20 5 0 48) (join (PL ⟨58,58,20,5,49,some 53,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨58,58,20,5,54,some 62,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨58,58,20,5,63,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=58) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))) (join (O2 59 63 20 5 0 48) (join (PL ⟨59,63,20,5,49,some 52,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨59,63,20,5,53,some 57,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨59,63,20,5,58,some 60,642359,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨59,63,20,5,61,some 61,642359,[os_5_5947, os_5_9061],.surface⟩) (join (PL ⟨59,63,20,5,62,some 64,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=59) (e1:=63) (c:=20) (a:=5) (s0:=65) Leaves.lbank_59_5_15_65 Leaves.lbank_59_5_15_65_ok 474435 16565 Leaves.lf_59_5_15_65))))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 57,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,58,some 59,513887,[os_4_6111, os_4_6112],.surface⟩) (join (PL ⟨64,900,20,4,60,some 61,513887,[os_4_6114, os_4_6115],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))))
private theorem b45_6 : T 45 49 6 6 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=47) (join (O2 45 46 6 6 0 46) (join (PL ⟨45,46,6,6,47,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=46) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91))) (join (O2 47 49 6 6 0 46) (join (PL ⟨47,49,6,6,47,some 74,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=47) (e1:=49) (c:=6) (a:=6) (s0:=75) Leaves.lbank_47_6_0_75 Leaves.lbank_47_6_0_75_ok 410785 80215 Leaves.lf_47_6_0_75))))
private theorem b64_5 : T 64 100 5 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (O2 64 83 5 5 0 51) (join (PL ⟨64,83,5,5,52,some 57,642359,[os_5_6306, os_5_6307],.surface⟩) (join (PL ⟨64,83,5,5,58,some 60,642359,[os_5_5590, os_5_4320],.surface⟩) (L0 (e0:=64) (e1:=83) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))) (join (O2 84 100 5 5 0 46) (L0 (e0:=84) (e1:=100) (c:=5) (a:=5) (s0:=47) Leaves.lbank_84_5_0_47 Leaves.lbank_84_5_0_47_ok 455653 35347 Leaves.lf_84_5_0_47)))
theorem catalogue : Catalogue book_3 mWidY_3 mDeg_3 where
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
end Book_3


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

def book_4 : Book := ⟨148523786290177472, 8491, 5000000000000, 1490000000000⟩
abbrev mWidY_4 : ℕ := 4850
abbrev mDeg_4 : ℕ := 900

namespace Book_4
private abbrev T := Tail env 2404 2599 target book_4 mWidY_4 mDeg_4
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_4 mWidY_4 mDeg_4 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_4 mWidY_4 mDeg_4 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_4 mWidY_4 mDeg_4 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_4) (mWidY := mWidY_4) (g := mDeg_4) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_4 mWidY_4 mDeg_4 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_4 mWidY_4 mDeg_4 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_4) (mWidY := mWidY_4) (g := mDeg_4) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 216,256943,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 266,385415,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 312,513887,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642359,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,770831,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 568,899303,[],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 70,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,71,some 110,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,111,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 98,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,99,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 137,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,138,some 194,513887,[os_4_1149, os_4_5866],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 51) (join (PL ⟨38,44,16,5,52,some 143,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨38,44,16,5,144,some 234,642359,[os_5_5967, os_5_3488],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 46) (join (PL ⟨38,44,16,6,47,some 134,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,135,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 68,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,69,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 74,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,75,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 89,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,90,some 96,513887,[os_4_4242, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 51) (join (PL ⟨45,51,16,5,52,some 93,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨45,51,16,5,94,some 100,642359,[os_5_1471, os_5_3173],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,68,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 65,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,66,some 76,513887,[os_4_6117, os_4_6118],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 49) (join (PL ⟨52,57,19,5,50,some 55,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨52,57,19,5,56,some 75,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨52,57,19,5,76,some 78,642359,[os_5_6046, os_5_5919],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,67,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=63) (join (O2 58 62 20 5 0 48) (join (PL ⟨58,62,20,5,49,some 52,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨58,62,20,5,53,some 57,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,62,20,5,58,some 61,642359,[os_5_5590, os_5_4320],.surface⟩) (join (PL ⟨58,62,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=62) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))) (join (O2 63 63 20 5 0 48) (join (PL ⟨63,63,20,5,49,some 52,642359,[os_5_6303, os_5_6302],.surface⟩) (join (PL ⟨63,63,20,5,53,some 57,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨63,63,20,5,58,some 60,642359,[os_5_5590, os_5_4320],.surface⟩) (L0 (e0:=63) (e1:=63) (c:=20) (a:=5) (s0:=61) Leaves.lbank_63_5_15_61 Leaves.lbank_63_5_15_61_ok 474689 16311 Leaves.lf_63_5_15_61))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 57,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,58,some 59,513887,[os_4_6111, os_4_6112],.surface⟩) (join (PL ⟨64,900,20,4,60,some 61,513887,[os_4_6114, os_4_6115],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 46) (join (PL ⟨45,49,6,6,47,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 52) (join (PL ⟨64,100,5,5,53,some 57,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨64,100,5,5,58,some 60,642359,[os_5_5590, os_5_4320],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61))))
theorem catalogue : Catalogue book_4 mWidY_4 mDeg_4 where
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
end Book_4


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

def book_5 : Book := ⟨146371050846756703, 9091, 5000000000000, 1490000000000⟩
abbrev mWidY_5 : ℕ := 5450
abbrev mDeg_5 : ℕ := 900

namespace Book_5
private abbrev T := Tail env 2404 2599 target book_5 mWidY_5 mDeg_5
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_5 mWidY_5 mDeg_5 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_5 mWidY_5 mDeg_5 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_5 mWidY_5 mDeg_5 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_5 mWidY_5 mDeg_5 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 70,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,71,some 184,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,185,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 166,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,167,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 222,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,223,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 52) (join (PL ⟨34,37,15,5,53,some 242,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨34,37,15,5,243,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 47) (join (PL ⟨34,37,15,6,48,some 236,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,237,some 634,770831,[os_6_2843, os_6_5473],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (PL ⟨34,35,15,7,0,some 568,899303,[],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)) (join (O2 36 37 15 7 0 43) (join (PL ⟨36,37,15,7,44,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 68,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,69,some 111,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,112,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 99,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,100,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 139,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,140,some 194,513887,[os_4_1870, os_4_5866],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 51) (join (PL ⟨38,44,16,5,52,some 146,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨38,44,16,5,147,some 234,642359,[os_5_3277, os_5_1810],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 46) (join (PL ⟨38,44,16,6,47,some 137,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,138,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,68,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 74,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,75,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 90,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,91,some 96,513887,[os_4_4242, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 51) (join (PL ⟨45,51,16,5,52,some 95,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨45,51,16,5,96,some 100,642359,[os_5_1413, os_5_3173],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,66,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 65,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,66,some 76,513887,[os_4_6117, os_4_6118],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 49) (join (PL ⟨52,57,19,5,50,some 55,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨52,57,19,5,56,some 76,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨52,57,19,5,77,some 78,642359,[os_5_2474, os_5_5919],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,65,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 54,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,55,some 59,642359,[os_5_6312, os_5_6311],.surface⟩) (join (PL ⟨58,63,20,5,60,some 61,642359,[os_5_5590, os_5_9060],.surface⟩) (join (PL ⟨58,63,20,5,62,some 65,642359,[os_5_5947, os_5_3916],.marked⟩) (join (PL ⟨58,63,20,5,66,some 66,642359,[os_5_4707, os_5_5933],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 57,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,58,some 59,513887,[os_4_6111, os_4_6112],.surface⟩) (join (PL ⟨64,900,20,4,60,some 61,513887,[os_4_6114, os_4_6115],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 47) (join (PL ⟨45,49,6,6,48,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 52) (join (PL ⟨64,100,5,5,53,some 57,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨64,100,5,5,58,some 60,642359,[os_5_5590, os_5_4320],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61))))
theorem catalogue : Catalogue book_5 mWidY_5 mDeg_5 where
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
end Book_5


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

def book_6 : Book := ⟨144883958374686107, 9591, 5000000000000, 1490000000000⟩
abbrev mWidY_6 : ℕ := 5950
abbrev mDeg_6 : ℕ := 900

namespace Book_6
private abbrev T := Tail env 2404 2599 target book_6 mWidY_6 mDeg_6
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_6 mWidY_6 mDeg_6 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_6 mWidY_6 mDeg_6 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_6 mWidY_6 mDeg_6 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_6 mWidY_6 mDeg_6 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 68,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,69,some 185,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,186,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 168,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,169,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 224,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,225,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 52) (join (PL ⟨34,37,15,5,53,some 245,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨34,37,15,5,246,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 47) (join (PL ⟨34,37,15,6,48,some 239,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,240,some 634,770831,[os_6_2843, os_6_5473],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (PL ⟨34,35,15,7,0,some 568,899303,[],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)) (join (O2 36 37 15 7 0 43) (join (PL ⟨36,37,15,7,44,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 112,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,113,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 100,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,101,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 140,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,141,some 194,513887,[os_4_1870, os_4_5866],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 51) (join (PL ⟨38,44,16,5,52,some 147,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨38,44,16,5,148,some 234,642359,[os_5_3277, os_5_1810],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 46) (join (PL ⟨38,44,16,6,47,some 139,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,140,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 74,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,75,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 91,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,92,some 96,513887,[os_4_2061],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 51) (join (PL ⟨45,51,16,5,52,some 96,642359,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨45,51,16,5,97,some 100,642359,[os_5_232, os_5_3173],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 65,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,66,some 76,513887,[os_4_6117, os_4_6118],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 49) (join (PL ⟨52,57,19,5,50,some 56,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨52,57,19,5,57,some 76,642359,[os_5_5590, os_5_6313],.marked⟩) (join (PL ⟨52,57,19,5,77,some 78,642359,[os_5_2474, os_5_5919],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,64,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 54,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,55,some 59,642359,[os_5_6312, os_5_6311],.surface⟩) (join (PL ⟨58,63,20,5,60,some 61,642359,[os_5_5590, os_5_9060],.surface⟩) (join (PL ⟨58,63,20,5,62,some 65,642359,[os_5_5947, os_5_3916],.marked⟩) (join (PL ⟨58,63,20,5,66,some 66,642359,[os_5_4707, os_5_5933],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67)))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 57,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,58,some 59,513887,[os_4_6111, os_4_6112],.surface⟩) (join (PL ⟨64,900,20,4,60,some 61,513887,[os_4_6114, os_4_6115],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 47) (join (PL ⟨45,49,6,6,48,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 52) (join (PL ⟨64,100,5,5,53,some 58,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨64,100,5,5,59,some 60,642359,[os_5_5590, os_5_4320],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61))))
theorem catalogue : Catalogue book_6 mWidY_6 mDeg_6 where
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
end Book_6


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

def book_7 : Book := ⟨142937763266636931, 9991, 5000000000000, 1490000000000⟩
abbrev mWidY_7 : ℕ := 6350
abbrev mDeg_7 : ℕ := 900

namespace Book_7
private abbrev T := Tail env 2404 2599 target book_7 mWidY_7 mDeg_7
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_7 mWidY_7 mDeg_7 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_7 mWidY_7 mDeg_7 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_7 mWidY_7 mDeg_7 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_7 mWidY_7 mDeg_7 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 187,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,188,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 170,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,171,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 228,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,229,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 52) (join (PL ⟨34,37,15,5,53,some 249,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨34,37,15,5,250,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 47) (join (PL ⟨34,37,15,6,48,some 244,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,245,some 634,770831,[os_6_2843, os_6_5473],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 43) (join (PL ⟨34,35,15,7,44,some 419,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,420,some 568,899303,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 43) (join (PL ⟨36,37,15,7,44,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 113,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,114,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 101,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,102,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 142,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,143,some 194,513887,[os_4_1405, os_4_5866],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 52) (join (PL ⟨38,44,16,5,53,some 157,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨38,44,16,5,158,some 234,642359,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 47) (join (PL ⟨38,44,16,6,48,some 142,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,143,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,65,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 75,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,76,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 93,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,94,some 96,513887,[os_4_1475, os_4_1627],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 52) (join (PL ⟨45,51,16,5,53,some 100,642359,[os_5_6309, os_5_6308],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,64,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 65,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,66,some 76,513887,[os_4_6117, os_4_6118],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 50) (join (PL ⟨52,57,19,5,51,some 57,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨52,57,19,5,58,some 78,642359,[os_5_5590, os_5_4320],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,63,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 54,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,55,some 59,642359,[os_5_6312, os_5_6311],.surface⟩) (join (PL ⟨58,63,20,5,60,some 61,642359,[os_5_5590, os_5_9060],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 57,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,58,some 59,513887,[os_4_6111, os_4_6112],.surface⟩) (join (PL ⟨64,900,20,4,60,some 61,513887,[os_4_6114, os_4_6115],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 47) (join (PL ⟨45,49,6,6,48,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 53) (join (PL ⟨64,100,5,5,54,some 59,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨64,100,5,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61))))
theorem catalogue : Catalogue book_7 mWidY_7 mDeg_7 where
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
end Book_7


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

def book_8 : Book := ⟨141502389807581343, 10291, 5000000000000, 1490000000000⟩
abbrev mWidY_8 : ℕ := 6650
abbrev mDeg_8 : ℕ := 900

namespace Book_8
private abbrev T := Tail env 2404 2599 target book_8 mWidY_8 mDeg_8
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_8 mWidY_8 mDeg_8 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_8 mWidY_8 mDeg_8 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_8 mWidY_8 mDeg_8 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_8) (mWidY := mWidY_8) (g := mDeg_8) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_8 mWidY_8 mDeg_8 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_8 mWidY_8 mDeg_8 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_8) (mWidY := mWidY_8) (g := mDeg_8) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,67,some 189,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,190,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 172,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,173,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 230,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,231,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 53) (join (PL ⟨34,37,15,5,54,some 260,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨34,37,15,5,261,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 48) (join (PL ⟨34,37,15,6,49,some 248,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,249,some 634,770831,[os_6_2371, os_6_5473],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 44) (join (PL ⟨34,35,15,7,45,some 425,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,426,some 568,899303,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 44) (join (PL ⟨36,37,15,7,45,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,66,some 114,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,115,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 102,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,103,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 144,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,145,some 194,513887,[os_4_1405, os_4_4275],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 52) (join (PL ⟨38,44,16,5,53,some 159,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨38,44,16,5,160,some 234,642359,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 47) (join (PL ⟨38,44,16,6,48,some 145,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,146,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 75,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,76,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 94,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,95,some 96,513887,[os_4_1475, os_4_1627],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 52) (join (PL ⟨45,51,16,5,53,some 100,642359,[os_5_6309, os_5_6308],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,67,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 50) (join (PL ⟨52,57,19,5,51,some 58,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨52,57,19,5,59,some 78,642359,[os_5_5590, os_5_4320],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 54,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,55,some 59,642359,[os_5_6312, os_5_6311],.surface⟩) (join (PL ⟨58,63,20,5,60,some 61,642359,[os_5_5590, os_5_9060],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=76) (join (O2 64 75 20 4 0 55) (join (PL ⟨64,75,20,4,56,some 62,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=64) (e1:=75) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))) (join (O2 76 900 20 4 0 54) (L0 (e0:=76) (e1:=900) (c:=20) (a:=4) (s0:=55) Leaves.lbank_76_4_16_55 Leaves.lbank_76_4_16_55_ok 478346 12654 Leaves.lf_76_4_16_55)))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 48) (join (PL ⟨45,49,6,6,49,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 53) (join (PL ⟨64,100,5,5,54,some 59,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨64,100,5,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61))))
theorem catalogue : Catalogue book_8 mWidY_8 mDeg_8 where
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
end Book_8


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

def book_9 : Book := ⟨140932120000000000, 10521, 5000000000000, 1490000000000⟩
abbrev mWidY_9 : ℕ := 6880
abbrev mDeg_9 : ℕ := 900

namespace Book_9
private abbrev T := Tail env 2404 2599 target book_9 mWidY_9 mDeg_9
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_9 mWidY_9 mDeg_9 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_9 mWidY_9 mDeg_9 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_9 mWidY_9 mDeg_9 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_9) (mWidY := mWidY_9) (g := mDeg_9) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_9 mWidY_9 mDeg_9 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_9 mWidY_9 mDeg_9 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_9) (mWidY := mWidY_9) (g := mDeg_9) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,66,some 189,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,190,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 173,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,174,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 231,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,232,some 312,513887,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 53) (join (PL ⟨34,37,15,5,54,some 261,642359,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨34,37,15,5,262,some 410,642359,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 48) (join (PL ⟨34,37,15,6,49,some 249,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,250,some 634,770831,[os_6_2371, os_6_5473],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=36) (join (O2 34 35 15 7 0 44) (join (PL ⟨34,35,15,7,45,some 427,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,35,15,7,428,some 568,899303,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=35) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569)))) (join (O2 36 37 15 7 0 44) (join (PL ⟨36,37,15,7,45,some 328,899303,[os_7_1978, os_7_1191],.marked⟩) (L0 (e0:=36) (e1:=37) (c:=15) (a:=7) (s0:=329) Leaves.lbank_36_7_8_329 Leaves.lbank_36_7_8_329_ok 405166 85834 Leaves.lf_36_7_8_329))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,65,some 114,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,115,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 103,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,104,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 144,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,145,some 194,513887,[os_4_1405, os_4_4275],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 52) (join (PL ⟨38,44,16,5,53,some 159,642359,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨38,44,16,5,160,some 234,642359,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 47) (join (PL ⟨38,44,16,6,48,some 146,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,147,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,64,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 75,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,76,some 92,385415,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 94,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨45,51,16,4,95,some 96,513887,[os_4_1475, os_4_1627],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97))))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 52) (join (PL ⟨45,51,16,5,53,some 100,642359,[os_5_6309, os_5_6308],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 62,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,63,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 70,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,71,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨52,57,19,4,67,some 76,513887,[os_4_5692, os_4_911],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 50) (join (PL ⟨52,57,19,5,51,some 58,642359,[os_5_6306, os_5_6305],.marked⟩) (join (PL ⟨52,57,19,5,59,some 78,642359,[os_5_5590, os_5_4320],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 61,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,62,some 70,256943,[os_2_250, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 63,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨58,63,20,4,64,some 66,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 49) (join (PL ⟨58,63,20,5,50,some 54,642359,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨58,63,20,5,55,some 59,642359,[os_5_6312, os_5_6311],.surface⟩) (join (PL ⟨58,63,20,5,60,some 61,642359,[os_5_5590, os_5_9060],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 60,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,20,3,61,some 62,385415,[os_3_4400, os_3_692],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63))))
private theorem b64_4 : T 64 900 20 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=76) (join (O2 64 75 20 4 0 55) (join (PL ⟨64,75,20,4,56,some 62,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=64) (e1:=75) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))) (join (O2 76 900 20 4 0 54) (L0 (e0:=76) (e1:=900) (c:=20) (a:=4) (s0:=55) Leaves.lbank_76_4_16_55 Leaves.lbank_76_4_16_55_ok 478346 12654 Leaves.lf_76_4_16_55)))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 48) (join (PL ⟨45,49,6,6,49,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 53) (join (PL ⟨64,100,5,5,54,some 59,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨64,100,5,5,60,some 60,642359,[os_5_5590, os_5_9060],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61))))
theorem catalogue : Catalogue book_9 mWidY_9 mDeg_9 where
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
end Book_9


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

def book_10 : Book := ⟨138807903301170117, 10701, 5000000000000, 1490000000000⟩
abbrev mWidY_10 : ℕ := 7060
abbrev mDeg_10 : ℕ := 900

namespace Book_10
private abbrev T := Tail env 2404 2599 target book_10 mWidY_10 mDeg_10
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_10 mWidY_10 mDeg_10 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_10 mWidY_10 mDeg_10 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_10 mWidY_10 mDeg_10 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_10) (mWidY := mWidY_10) (g := mDeg_10) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_10 mWidY_10 mDeg_10 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_10 mWidY_10 mDeg_10 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_10) (mWidY := mWidY_10) (g := mDeg_10) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
theorem catalogue : Catalogue book_10 mWidY_10 mDeg_10 where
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
end Book_10


end
end Koala6978.Mid80.Books
