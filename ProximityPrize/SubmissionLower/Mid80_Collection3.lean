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

def book_33 : Book := ⟨126682697504610577, 11321, 5000000000000, 1490000000000⟩
abbrev mWidY_33 : ℕ := 7680
abbrev mDeg_33 : ℕ := 900

namespace Book_33
private abbrev T := Tail env 2404 2599 target book_33 mWidY_33 mDeg_33
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_33 mWidY_33 mDeg_33 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_33 mWidY_33 mDeg_33 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_33 mWidY_33 mDeg_33 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_33) (mWidY := mWidY_33) (g := mDeg_33) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_33 mWidY_33 mDeg_33 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_33 mWidY_33 mDeg_33 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_33) (mWidY := mWidY_33) (g := mDeg_33) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 213,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,214,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 195,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,196,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 260,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,261,some 312,513887,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 314,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,315,some 410,642359,[os_5_3754, os_5_800],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 51) (join (PL ⟨34,37,15,6,52,some 284,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,285,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 46) (join (PL ⟨34,37,15,7,47,some 418,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,419,some 568,899303,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 130,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,131,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 118,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,119,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 164,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,165,some 194,513887,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 201,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,202,some 234,642359,[os_5_2724, os_5_5539],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 50) (join (PL ⟨38,44,16,6,51,some 170,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,171,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 80,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,81,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 74,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,75,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 70,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨52,57,19,4,71,some 76,513887,[os_4_4310, os_4_1962],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 53) (join (PL ⟨52,57,19,5,54,some 78,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,64,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 52) (join (PL ⟨58,63,20,5,53,some 61,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 60,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513887,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 51) (join (PL ⟨45,49,6,6,52,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_33 mWidY_33 mDeg_33 where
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
end Book_33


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

def book_34 : Book := ⟨126011767994674607, 11361, 5000000000000, 1490000000000⟩
abbrev mWidY_34 : ℕ := 7720
abbrev mDeg_34 : ℕ := 900

namespace Book_34
private abbrev T := Tail env 2404 2599 target book_34 mWidY_34 mDeg_34
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_34 mWidY_34 mDeg_34 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_34 mWidY_34 mDeg_34 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_34 mWidY_34 mDeg_34 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_34) (mWidY := mWidY_34) (g := mDeg_34) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_34 mWidY_34 mDeg_34 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_34 mWidY_34 mDeg_34 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_34) (mWidY := mWidY_34) (g := mDeg_34) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 214,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨34,37,15,2,215,some 216,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217))))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 196,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,197,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 261,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,262,some 312,513887,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 316,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,317,some 410,642359,[os_5_3754, os_5_800],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 51) (join (PL ⟨34,37,15,6,52,some 286,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,287,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 47) (join (PL ⟨34,37,15,7,48,some 420,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,421,some 568,899303,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 131,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,132,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 119,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,120,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 165,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,166,some 194,513887,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 202,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,203,some 234,642359,[os_5_2724, os_5_5539],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 50) (join (PL ⟨38,44,16,6,51,some 171,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,172,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 80,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,81,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 74,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,75,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 71,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨52,57,19,4,72,some 76,513887,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 53) (join (PL ⟨52,57,19,5,54,some 78,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,64,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 52) (join (PL ⟨58,63,20,5,53,some 61,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,63,20,5,62,some 66,642359,[os_5_5947, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 60,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,61,some 62,513887,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 51) (join (PL ⟨45,49,6,6,52,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_34 mWidY_34 mDeg_34 where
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
end Book_34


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

def book_35 : Book := ⟨124917441919969654, 11401, 5000000000000, 1490000000000⟩
abbrev mWidY_35 : ℕ := 7760
abbrev mDeg_35 : ℕ := 900

namespace Book_35
private abbrev T := Tail env 2404 2599 target book_35 mWidY_35 mDeg_35
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_35 mWidY_35 mDeg_35 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_35 mWidY_35 mDeg_35 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_35 mWidY_35 mDeg_35 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_35) (mWidY := mWidY_35) (g := mDeg_35) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_35 mWidY_35 mDeg_35 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_35 mWidY_35 mDeg_35 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_35) (mWidY := mWidY_35) (g := mDeg_35) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 216,256943,[os_2_358, os_2_3221],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 198,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,199,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 264,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,265,some 312,513887,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 318,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,319,some 410,642359,[os_5_3754, os_5_3242],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 51) (join (PL ⟨34,37,15,6,52,some 289,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,290,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 47) (join (PL ⟨34,37,15,7,48,some 424,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,425,some 568,899303,[os_7_1495, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 132,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,133,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 120,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,121,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 166,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,167,some 194,513887,[os_4_6031, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 204,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,205,some 234,642359,[os_5_2724, os_5_2049],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 51) (join (PL ⟨38,44,16,6,52,some 173,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,174,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 80,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,81,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 74,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,75,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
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
theorem catalogue : Catalogue book_35 mWidY_35 mDeg_35 where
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
end Book_35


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

def book_37 : Book := ⟨124126155723818374, 11481, 5000000000000, 1490000000000⟩
abbrev mWidY_37 : ℕ := 7840
abbrev mDeg_37 : ℕ := 900

namespace Book_37
private abbrev T := Tail env 2404 2599 target book_37 mWidY_37 mDeg_37
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_37 mWidY_37 mDeg_37 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_37 mWidY_37 mDeg_37 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_37 mWidY_37 mDeg_37 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_37 mWidY_37 mDeg_37 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_37 mWidY_37 mDeg_37 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨34,37,15,2,68,some 216,256943,[os_2_358, os_2_3221],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=2) (s0:=217) Leaves.lbank_34_2_13_217 Leaves.lbank_34_2_13_217_ok 461909 29091 Leaves.lf_34_2_13_217)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 199,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,200,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 265,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,266,some 312,513887,[os_4_4346, os_4_3418],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 320,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,321,some 410,642359,[os_5_3754, os_5_3242],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 51) (join (PL ⟨34,37,15,6,52,some 291,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,292,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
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
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 52) (join (PL ⟨58,63,20,5,53,some 62,642359,[os_5_6309, os_5_6308],.surface⟩) (join (PL ⟨58,63,20,5,63,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 61,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 51) (join (PL ⟨45,49,6,6,52,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_37 mWidY_37 mDeg_37 where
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
end Book_37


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

def book_38 : Book := ⟨122852003504317221, 11521, 5000000000000, 1490000000000⟩
abbrev mWidY_38 : ℕ := 7880
abbrev mDeg_38 : ℕ := 900

namespace Book_38
private abbrev T := Tail env 2404 2599 target book_38 mWidY_38 mDeg_38
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_38 mWidY_38 mDeg_38 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_38 mWidY_38 mDeg_38 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_38 mWidY_38 mDeg_38 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_38) (mWidY := mWidY_38) (g := mDeg_38) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_38 mWidY_38 mDeg_38 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_38 mWidY_38 mDeg_38 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_38) (mWidY := mWidY_38) (g := mDeg_38) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 201,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,202,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 268,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,269,some 312,513887,[os_4_3833, os_4_1136],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 323,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,324,some 410,642359,[os_5_3754, os_5_3242],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 52) (join (PL ⟨34,37,15,6,53,some 294,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,295,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 47) (join (PL ⟨34,37,15,7,48,some 432,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,433,some 568,899303,[os_7_698, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 135,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,136,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 122,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,123,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 169,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,170,some 194,513887,[os_4_6031, os_4_1755],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 207,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,208,some 234,642359,[os_5_2724, os_5_2049],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 51) (join (PL ⟨38,44,16,6,52,some 176,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,177,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 81,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,82,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 75,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,76,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 73,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨52,57,19,4,74,some 76,513887,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 53) (join (PL ⟨52,57,19,5,54,some 78,642359,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,64,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 53) (join (PL ⟨58,63,20,5,54,some 63,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 61,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 52) (join (PL ⟨45,49,6,6,53,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_38 mWidY_38 mDeg_38 where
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
end Book_38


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

def book_39 : Book := ⟨122184687482974471, 11561, 5000000000000, 1490000000000⟩
abbrev mWidY_39 : ℕ := 7920
abbrev mDeg_39 : ℕ := 900

namespace Book_39
private abbrev T := Tail env 2404 2599 target book_39 mWidY_39 mDeg_39
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_39 mWidY_39 mDeg_39 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_39 mWidY_39 mDeg_39 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_39 mWidY_39 mDeg_39 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_39) (mWidY := mWidY_39) (g := mDeg_39) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_39 mWidY_39 mDeg_39 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_39 mWidY_39 mDeg_39 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_39) (mWidY := mWidY_39) (g := mDeg_39) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 203,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,204,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 269,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,270,some 312,513887,[os_4_3833, os_4_1136],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 325,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,326,some 410,642359,[os_5_2006, os_5_3242],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 52) (join (PL ⟨34,37,15,6,53,some 296,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,297,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 47) (join (PL ⟨34,37,15,7,48,some 434,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,435,some 568,899303,[os_7_698, os_7_9408],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,67,some 135,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,136,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 123,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,124,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 170,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,171,some 194,513887,[os_4_6031, os_4_1755],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 208,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,209,some 234,642359,[os_5_2724, os_5_2049],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 51) (join (PL ⟨38,44,16,6,52,some 177,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,178,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 81,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,82,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 75,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,76,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 74,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨52,57,19,4,75,some 76,513887,[os_4_5374, os_4_1117],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 54) (join (PL ⟨52,57,19,5,55,some 78,642359,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 63,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,64,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 53) (join (PL ⟨58,63,20,5,54,some 63,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 61,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 52) (join (PL ⟨45,49,6,6,53,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_39 mWidY_39 mDeg_39 where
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
end Book_39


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

def book_40 : Book := ⟨121390000000000000, 11601, 5000000000000, 1490000000000⟩
abbrev mWidY_40 : ℕ := 7961
abbrev mDeg_40 : ℕ := 900

namespace Book_40
private abbrev T := Tail env 2404 2599 target book_40 mWidY_40 mDeg_40
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_40 mWidY_40 mDeg_40 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_40 mWidY_40 mDeg_40 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_40 mWidY_40 mDeg_40 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_40 mWidY_40 mDeg_40 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_40 mWidY_40 mDeg_40 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 204,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,205,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 271,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,272,some 312,513887,[os_4_3833, os_4_1136],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 327,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,328,some 410,642359,[os_5_2006, os_5_3242],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 52) (join (PL ⟨34,37,15,6,53,some 298,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,299,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 48) (join (PL ⟨34,37,15,7,49,some 437,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,438,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,68,some 136,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,137,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 124,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,125,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 171,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,172,some 194,513887,[os_4_6031, os_4_1755],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 210,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,211,some 234,642359,[os_5_2724, os_5_2049],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 51) (join (PL ⟨38,44,16,6,52,some 179,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,180,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,66,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 81,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,82,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,65,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 75,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨52,57,19,3,76,some 76,385415,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 74,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨52,57,19,4,75,some 76,513887,[os_4_5374, os_4_1117],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 54) (join (PL ⟨52,57,19,5,55,some 78,642359,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,65,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 53) (join (PL ⟨58,63,20,5,54,some 63,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 61,513887,[os_4_6108, os_4_6109],.surface⟩) (join (PL ⟨64,900,20,4,62,some 62,513887,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63))))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 52) (join (PL ⟨45,49,6,6,53,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_40 mWidY_40 mDeg_40 where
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
end Book_40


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

def book_42 : Book := ⟨119849161838470372, 11681, 5000000000000, 1490000000000⟩
abbrev mWidY_42 : ℕ := 8040
abbrev mDeg_42 : ℕ := 900

namespace Book_42
private abbrev T := Tail env 2404 2599 target book_42 mWidY_42 mDeg_42
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_42 mWidY_42 mDeg_42 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_42 mWidY_42 mDeg_42 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_42 mWidY_42 mDeg_42 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_42) (mWidY := mWidY_42) (g := mDeg_42) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_42 mWidY_42 mDeg_42 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_42 mWidY_42 mDeg_42 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_42) (mWidY := mWidY_42) (g := mDeg_42) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 206,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,207,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 274,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,275,some 312,513887,[os_4_3833, os_4_1136],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 330,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,331,some 410,642359,[os_5_2006, os_5_3242],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 52) (join (PL ⟨34,37,15,6,53,some 301,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,302,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 48) (join (PL ⟨34,37,15,7,49,some 442,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,443,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,68,some 138,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,139,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 125,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,126,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 173,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,174,some 194,513887,[os_4_6031, os_4_3749],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 212,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,213,some 234,642359,[os_5_2724, os_5_2049],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 52) (join (PL ⟨38,44,16,6,53,some 181,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,182,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,67,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 82,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,83,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,66,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 76,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 76,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77)))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 54) (join (PL ⟨52,57,19,5,55,some 78,642359,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,65,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 53) (join (PL ⟨58,63,20,5,54,some 63,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨58,63,20,5,64,some 66,642359,[os_5_5910, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 62,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 52) (join (PL ⟨45,49,6,6,53,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_42 mWidY_42 mDeg_42 where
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
end Book_42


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

def book_44 : Book := ⟨118079666385718808, 11761, 5000000000000, 1490000000000⟩
abbrev mWidY_44 : ℕ := 8120
abbrev mDeg_44 : ℕ := 900

namespace Book_44
private abbrev T := Tail env 2404 2599 target book_44 mWidY_44 mDeg_44
private theorem PL (b : Row env 2404 2599)
    (ok : b.check target book_44 mWidY_44 mDeg_44 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2404 2599 target book_44 mWidY_44 mDeg_44 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2404 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2404) ≤ bk.shape.m * 179545 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179545 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179545 := by decide) :
    Done env 2404 2599 target book_44 mWidY_44 mDeg_44 r :=
  power_rect_bank (env := env) (first := 2404) (last := 2599) (target := target) (m := book_44) (mWidY := mWidY_44) (g := mDeg_44) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_44 mWidY_44 mDeg_44 e0 c a s1 = true := by decide +kernel) :
    Done env 2404 2599 target book_44 mWidY_44 mDeg_44 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_44) (mWidY := mWidY_44) (g := mDeg_44) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 209,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨34,37,15,3,210,some 266,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=3) (s0:=267) Leaves.lbank_34_3_12_267 Leaves.lbank_34_3_12_267_ok 452756 38244 Leaves.lf_34_3_12_267))))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 55) (join (PL ⟨34,37,15,4,56,some 277,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨34,37,15,4,278,some 312,513887,[os_4_3833, os_4_1136],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=4) (s0:=313) Leaves.lbank_34_4_11_313 Leaves.lbank_34_4_11_313_ok 438904 52096 Leaves.lf_34_4_11_313))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 55) (join (PL ⟨34,37,15,5,56,some 335,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨34,37,15,5,336,some 410,642359,[os_5_2006, os_5_3242],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=5) (s0:=411) Leaves.lbank_34_5_10_411 Leaves.lbank_34_5_10_411_ok 426564 64436 Leaves.lf_34_5_10_411))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 53) (join (PL ⟨34,37,15,6,54,some 306,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,307,some 634,770831,[os_6_2371, os_6_61],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=6) (s0:=635) Leaves.lbank_34_6_9_635 Leaves.lbank_34_6_9_635_ok 408003 82997 Leaves.lf_34_6_9_635))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 48) (join (PL ⟨34,37,15,7,49,some 448,899303,[os_7_1978, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,449,some 568,899303,[os_7_698, os_7_3050],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=15) (a:=7) (s0:=569) Leaves.lbank_34_7_8_569 Leaves.lbank_34_7_8_569_ok 405665 85335 Leaves.lf_34_7_8_569))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 124,128471,[],.affine⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=1) (s0:=125) Leaves.lbank_38_1_15_125 Leaves.lbank_38_1_15_125_ok 470146 20854 Leaves.lf_38_1_15_125))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 67,256943,[],.surface⟩) (join (PL ⟨38,44,16,2,68,some 140,256943,[os_2_358, os_2_3221],.marked⟩) (join (PL ⟨38,44,16,2,141,some 144,256943,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=2) (s0:=145) Leaves.lbank_38_2_14_145 Leaves.lbank_38_2_14_145_ok 462973 28027 Leaves.lf_38_2_14_145))))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 127,385415,[os_3_1719, os_3_4517],.marked⟩) (join (PL ⟨38,44,16,3,128,some 156,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=3) (s0:=157) Leaves.lbank_38_3_13_157 Leaves.lbank_38_3_13_157_ok 452147 38853 Leaves.lf_38_3_13_157))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 55) (join (PL ⟨38,44,16,4,56,some 176,513887,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨38,44,16,4,177,some 194,513887,[os_4_4418, os_4_3749],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=4) (s0:=195) Leaves.lbank_38_4_12_195 Leaves.lbank_38_4_12_195_ok 442492 48508 Leaves.lf_38_4_12_195))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 55) (join (PL ⟨38,44,16,5,56,some 215,642359,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨38,44,16,5,216,some 234,642359,[os_5_2724, os_5_2049],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=5) (s0:=235) Leaves.lbank_38_5_11_235 Leaves.lbank_38_5_11_235_ok 429995 61005 Leaves.lf_38_5_11_235))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 52) (join (PL ⟨38,44,16,6,53,some 185,770831,[os_6_2499, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,186,some 278,770831,[os_6_3581, os_6_492],.marked⟩) (L0 (e0:=38) (e1:=44) (c:=16) (a:=6) (s0:=279) Leaves.lbank_38_6_10_279 Leaves.lbank_38_6_10_279_ok 412494 78506 Leaves.lf_38_6_10_279))))
private theorem b45_1 : T 45 51 16 1 0 := (join (PL ⟨45,51,16,1,0,some 82,128471,[],.affine⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=1) (s0:=83) Leaves.lbank_45_1_15_83 Leaves.lbank_45_1_15_83_ok 473603 17397 Leaves.lf_45_1_15_83))
private theorem b45_2 : T 45 51 16 2 0 := (join (PL ⟨45,51,16,2,0,some 66,256943,[],.surface⟩) (join (PL ⟨45,51,16,2,67,some 86,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=2) (s0:=87) Leaves.lbank_45_2_14_87 Leaves.lbank_45_2_14_87_ok 472446 18554 Leaves.lf_45_2_14_87)))
private theorem b45_3 : T 45 51 16 3 0 := (join (O2 45 51 16 3 0 55) (join (PL ⟨45,51,16,3,56,some 82,385415,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,51,16,3,83,some 92,385415,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=3) (s0:=93) Leaves.lbank_45_3_13_93 Leaves.lbank_45_3_13_93_ok 470844 20156 Leaves.lf_45_3_13_93))))
private theorem b45_4 : T 45 51 16 4 0 := (join (O2 45 51 16 4 0 55) (join (PL ⟨45,51,16,4,56,some 96,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=4) (s0:=97) Leaves.lbank_45_4_12_97 Leaves.lbank_45_4_12_97_ok 469626 21374 Leaves.lf_45_4_12_97)))
private theorem b45_5 : T 45 51 16 5 0 := (join (O2 45 51 16 5 0 55) (join (PL ⟨45,51,16,5,56,some 100,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=45) (e1:=51) (c:=16) (a:=5) (s0:=101) Leaves.lbank_45_5_11_101 Leaves.lbank_45_5_11_101_ok 468178 22822 Leaves.lf_45_5_11_101)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128471,[],.affine⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=1) (s0:=77) Leaves.lbank_52_1_18_77 Leaves.lbank_52_1_18_77_ok 475660 15340 Leaves.lf_52_1_18_77))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 65,256943,[],.surface⟩) (join (PL ⟨52,57,19,2,66,some 78,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=2) (s0:=79) Leaves.lbank_52_2_17_79 Leaves.lbank_52_2_17_79_ok 474918 16082 Leaves.lf_52_2_17_79)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 76,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=3) (s0:=77) Leaves.lbank_52_3_16_77 Leaves.lbank_52_3_16_77_ok 475013 15987 Leaves.lf_52_3_16_77)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 55) (join (PL ⟨52,57,19,4,56,some 76,513887,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=4) (s0:=77) Leaves.lbank_52_4_15_77 Leaves.lbank_52_4_15_77_ok 474670 16330 Leaves.lf_52_4_15_77)))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 55) (join (PL ⟨52,57,19,5,56,some 78,642359,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=52) (e1:=57) (c:=19) (a:=5) (s0:=79) Leaves.lbank_52_5_14_79 Leaves.lbank_52_5_14_79_ok 473687 17313 Leaves.lf_52_5_14_79)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128471,[],.affine⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=1) (s0:=71) Leaves.lbank_58_1_19_71 Leaves.lbank_58_1_19_71_ok 477678 13322 Leaves.lf_58_1_19_71))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 64,256943,[],.surface⟩) (join (PL ⟨58,63,20,2,65,some 70,256943,[os_2_358, os_2_3221],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=2) (s0:=71) Leaves.lbank_58_2_18_71 Leaves.lbank_58_2_18_71_ok 477393 13607 Leaves.lf_58_2_18_71)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=3) (s0:=67) Leaves.lbank_58_3_17_67 Leaves.lbank_58_3_17_67_ok 477914 13086 Leaves.lf_58_3_17_67)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 55) (join (PL ⟨58,63,20,4,56,some 66,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=4) (s0:=67) Leaves.lbank_58_4_16_67 Leaves.lbank_58_4_16_67_ok 477163 13837 Leaves.lf_58_4_16_67)))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 53) (join (PL ⟨58,63,20,5,54,some 64,642359,[os_5_6309, os_5_6310],.surface⟩) (join (PL ⟨58,63,20,5,65,some 66,642359,[os_5_4707, os_5_3916],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=20) (a:=5) (s0:=67) Leaves.lbank_58_5_15_67 Leaves.lbank_58_5_15_67_ok 474410 16590 Leaves.lf_58_5_15_67))))
private theorem b64_1 : T 64 900 20 1 0 := (join (PL ⟨64,900,20,1,0,some 62,128471,[],.affine⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=1) (s0:=63) Leaves.lbank_64_1_19_63 Leaves.lbank_64_1_19_63_ok 479951 11049 Leaves.lf_64_1_19_63))
private theorem b64_2 : T 64 900 20 2 0 := (join (O2 64 900 20 2 0 55) (join (PL ⟨64,900,20,2,56,some 62,256943,[os_2_594, os_2_811],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=2) (s0:=63) Leaves.lbank_64_2_18_63 Leaves.lbank_64_2_18_63_ok 479718 11282 Leaves.lf_64_2_18_63)))
private theorem b64_3 : T 64 900 20 3 0 := (join (O2 64 900 20 3 0 55) (join (PL ⟨64,900,20,3,56,some 62,385415,[os_3_1719, os_3_4517],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=3) (s0:=63) Leaves.lbank_64_3_17_63 Leaves.lbank_64_3_17_63_ok 479070 11930 Leaves.lf_64_3_17_63)))
private theorem b64_4 : T 64 900 20 4 0 := (join (O2 64 900 20 4 0 55) (join (PL ⟨64,900,20,4,56,some 62,513887,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=64) (e1:=900) (c:=20) (a:=4) (s0:=63) Leaves.lbank_64_4_16_63 Leaves.lbank_64_4_16_63_ok 477625 13375 Leaves.lf_64_4_16_63)))
private theorem b45_6 : T 45 49 6 6 0 := (join (O2 45 49 6 6 0 53) (join (PL ⟨45,49,6,6,54,some 90,770831,[os_6_2499, os_6_3759],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=6) (a:=6) (s0:=91) Leaves.lbank_45_6_0_91 Leaves.lbank_45_6_0_91_ok 461097 29903 Leaves.lf_45_6_0_91)))
private theorem b64_5 : T 64 100 5 5 0 := (join (O2 64 100 5 5 0 55) (join (PL ⟨64,100,5,5,56,some 60,642359,[os_5_6312, os_5_6313],.surface⟩) (L0 (e0:=64) (e1:=100) (c:=5) (a:=5) (s0:=61) Leaves.lbank_64_5_0_61 Leaves.lbank_64_5_0_61_ok 474788 16212 Leaves.lf_64_5_0_61)))
theorem catalogue : Catalogue book_44 mWidY_44 mDeg_44 where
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
end Book_44


end
end Koala6978.Mid80.Books
