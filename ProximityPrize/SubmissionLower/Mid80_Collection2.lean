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

def book_2 : Book := ⟨170946661000000000, 4000, 5000000000000, 1490000000000⟩
abbrev mWidY_2 : ℕ := 2000
abbrev mDeg_2 : ℕ := 900

namespace Book_2
private abbrev T := Tail env 2415 2659 target book_2 mWidY_2 mDeg_2
private theorem PL (b : Row env 2415 2659)
    (ok : b.check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2415 2659 target book_2 mWidY_2 mDeg_2 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2659 2415 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2415) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2659 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2415 2659 target book_2 mWidY_2 mDeg_2 r :=
  power_rect_bank (env := env) (first := 2415) (last := 2659) (target := target) (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_2 mWidY_2 mDeg_2 e0 c a s1 = true := by decide +kernel) :
    Done env 2415 2659 target book_2 mWidY_2 mDeg_2 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128412 - 1) loS shS)) 2659 2415 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128412 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2415) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2659 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128412 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b30_1 : T 30 32 3 1 0 := (join (PL ⟨30,32,3,1,0,some 141,128411,[],.affine⟩) (L0 (e0:=30) (e1:=32) (c:=3) (a:=1) (s0:=142) Leaves.lbank_30_1_2_142 Leaves.lbank_30_1_2_142_ok 475901 15099 Leaves.lf_30_1_2_142))
private theorem b30_2 : T 30 32 4 2 0 := (join (PL ⟨30,32,4,2,0,some 191,256823,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=4) (a:=2) (s0:=192) Leaves.lbank_30_2_2_192 Leaves.lbank_30_2_2_192_ok 471893 19107 Leaves.lf_30_2_2_192))
private theorem b30_3 : T 30 32 5 3 0 := (join (PL ⟨30,32,5,3,0,some 251,385235,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=5) (a:=3) (s0:=252) Leaves.lbank_30_3_2_252 Leaves.lbank_30_3_2_252_ok 466986 24014 Leaves.lf_30_3_2_252))
private theorem b30_4 : T 30 32 6 4 0 := (join (PL ⟨30,32,6,4,0,some 375,513647,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=6) (a:=4) (s0:=376) Leaves.lbank_30_4_2_376 Leaves.lbank_30_4_2_376_ok 458695 32305 Leaves.lf_30_4_2_376))
private theorem b30_5 : T 30 32 7 5 0 := (join (PL ⟨30,32,7,5,0,some 601,642059,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=7) (a:=5) (s0:=602) Leaves.lbank_30_5_2_602 Leaves.lbank_30_5_2_602_ok 444532 46468 Leaves.lf_30_5_2_602))
private theorem b33_1 : T 33 36 7 1 0 := (join (PL ⟨33,36,7,1,0,some 157,128411,[],.affine⟩) (L0 (e0:=33) (e1:=36) (c:=7) (a:=1) (s0:=158) Leaves.lbank_33_1_6_158 Leaves.lbank_33_1_6_158_ok 474328 16672 Leaves.lf_33_1_6_158))
private theorem b33_2 : T 33 36 8 2 0 := (join (PL ⟨33,36,8,2,0,some 191,256823,[],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=8) (a:=2) (s0:=192) Leaves.lbank_33_2_6_192 Leaves.lbank_33_2_6_192_ok 470648 20352 Leaves.lf_33_2_6_192))
private theorem b33_3 : T 33 36 9 3 0 := (join (PL ⟨33,36,9,3,0,some 251,385235,[],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=9) (a:=3) (s0:=252) Leaves.lbank_33_3_6_252 Leaves.lbank_33_3_6_252_ok 464658 26342 Leaves.lf_33_3_6_252))
private theorem b33_4 : T 33 36 10 4 0 := (join (PL ⟨33,36,10,4,0,some 375,513647,[],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=10) (a:=4) (s0:=376) Leaves.lbank_33_4_6_376 Leaves.lbank_33_4_6_376_ok 454993 36007 Leaves.lf_33_4_6_376))
private theorem b33_5 : T 33 36 11 5 0 := (join (PL ⟨33,36,11,5,0,some 520,642059,[],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=11) (a:=5) (s0:=521) Leaves.lbank_33_5_6_521 Leaves.lbank_33_5_6_521_ok 442190 48810 Leaves.lf_33_5_6_521))
private theorem b37_1 : T 37 40 11 1 0 := (join (PL ⟨37,40,11,1,0,some 145,128411,[],.affine⟩) (L0 (e0:=37) (e1:=40) (c:=11) (a:=1) (s0:=146) Leaves.lbank_37_1_10_146 Leaves.lbank_37_1_10_146_ok 473845 17155 Leaves.lf_37_1_10_146))
private theorem b37_2 : T 37 40 12 2 0 := (join (PL ⟨37,40,12,2,0,some 180,256823,[],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=12) (a:=2) (s0:=181) Leaves.lbank_37_2_10_181 Leaves.lbank_37_2_10_181_ok 469178 21822 Leaves.lf_37_2_10_181))
private theorem b37_3 : T 37 40 13 3 0 := (join (PL ⟨37,40,13,3,0,some 216,385235,[],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=13) (a:=3) (s0:=217) Leaves.lbank_37_3_10_217 Leaves.lbank_37_3_10_217_ok 462654 28346 Leaves.lf_37_3_10_217))
private theorem b37_4 : T 37 40 14 4 0 := (join (PL ⟨37,40,14,4,0,some 262,513647,[],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=14) (a:=4) (s0:=263) Leaves.lbank_37_4_10_263 Leaves.lbank_37_4_10_263_ok 450933 40067 Leaves.lf_37_4_10_263))
private theorem b37_5 : T 37 40 15 5 0 := (join (PL ⟨37,40,15,5,0,some 372,642059,[],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=15) (a:=5) (s0:=373) Leaves.lbank_37_5_10_373 Leaves.lbank_37_5_10_373_ok 437715 53285 Leaves.lf_37_5_10_373))
private theorem b41_1 : T 41 43 14 1 0 := (join (PL ⟨41,43,14,1,0,some 123,128411,[],.affine⟩) (L0 (e0:=41) (e1:=43) (c:=14) (a:=1) (s0:=124) Leaves.lbank_41_1_13_124 Leaves.lbank_41_1_13_124_ok 473608 17392 Leaves.lf_41_1_13_124))
private theorem b41_2 : T 41 43 15 2 0 := (join (PL ⟨41,43,15,2,0,some 140,256823,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=15) (a:=2) (s0:=141) Leaves.lbank_41_2_13_141 Leaves.lbank_41_2_13_141_ok 468685 22315 Leaves.lf_41_2_13_141))
private theorem b41_3 : T 41 43 16 3 0 := (join (PL ⟨41,43,16,3,0,some 169,385235,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=16) (a:=3) (s0:=170) Leaves.lbank_41_3_13_170 Leaves.lbank_41_3_13_170_ok 460010 30990 Leaves.lf_41_3_13_170))
private theorem b41_4 : T 41 43 17 4 0 := (join (PL ⟨41,43,17,4,0,some 205,513647,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=17) (a:=4) (s0:=206) Leaves.lbank_41_4_13_206 Leaves.lbank_41_4_13_206_ok 448857 42143 Leaves.lf_41_4_13_206))
private theorem b41_5 : T 41 43 18 5 0 := (join (PL ⟨41,43,18,5,0,some 257,642059,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=18) (a:=5) (s0:=258) Leaves.lbank_41_5_13_258 Leaves.lbank_41_5_13_258_ok 434793 56207 Leaves.lf_41_5_13_258))
private theorem b44_1 : T 44 46 17 1 0 := (join (PL ⟨44,46,17,1,0,some 121,128411,[],.affine⟩) (L0 (e0:=44) (e1:=46) (c:=17) (a:=1) (s0:=122) Leaves.lbank_44_1_16_122 Leaves.lbank_44_1_16_122_ok 472640 18360 Leaves.lf_44_1_16_122))
private theorem b44_2 : T 44 46 18 2 0 := (join (PL ⟨44,46,18,2,0,some 140,256823,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=18) (a:=2) (s0:=141) Leaves.lbank_44_2_16_141 Leaves.lbank_44_2_16_141_ok 466550 24450 Leaves.lf_44_2_16_141))
private theorem b44_3 : T 44 46 19 3 0 := (join (PL ⟨44,46,19,3,0,some 169,385235,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=19) (a:=3) (s0:=170) Leaves.lbank_44_3_16_170 Leaves.lbank_44_3_16_170_ok 456918 34082 Leaves.lf_44_3_16_170))
private theorem b44_4 : T 44 46 20 4 0 := (join (PL ⟨44,46,20,4,0,some 205,513647,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=20) (a:=4) (s0:=206) Leaves.lbank_44_4_16_206 Leaves.lbank_44_4_16_206_ok 445781 45219 Leaves.lf_44_4_16_206))
private theorem b44_5 : T 44 46 21 5 0 := (join (PL ⟨44,46,21,5,0,some 257,642059,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=21) (a:=5) (s0:=258) Leaves.lbank_44_5_16_258 Leaves.lbank_44_5_16_258_ok 437863 53137 Leaves.lf_44_5_16_258))
private theorem b47_1 : T 47 900 18 1 0 := (join (PL ⟨47,900,18,1,0,some 98,128411,[],.affine⟩) (L0 (e0:=47) (e1:=900) (c:=18) (a:=1) (s0:=99) Leaves.lbank_47_1_17_99 Leaves.lbank_47_1_17_99_ok 471760 19240 Leaves.lf_47_1_17_99))
private theorem b47_2 : T 47 900 15 2 0 := (join (O2 47 900 15 2 0 77) (join (PL ⟨47,900,15,2,78,some 87,256823,[os_2_496, os_2_4725],.surface⟩) (join (PL ⟨47,900,15,2,88,some 100,256823,[os_2_496, os_2_4725],.surface⟩) (L0 (e0:=47) (e1:=900) (c:=15) (a:=2) (s0:=101) Leaves.lbank_47_2_13_101 Leaves.lbank_47_2_13_101_ok 470399 20601 Leaves.lf_47_2_13_101))))
private theorem b47_3 : T 47 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=54) (join (O2 47 53 12 3 0 63) (join (PL ⟨47,53,12,3,64,some 104,385235,[],.marked⟩) (L0 (e0:=47) (e1:=53) (c:=12) (a:=3) (s0:=105) Leaves.lbank_47_3_9_105 Leaves.lbank_47_3_9_105_ok 470129 20871 Leaves.lf_47_3_9_105))) (join (O2 54 900 12 3 0 63) (join (PL ⟨54,900,12,3,64,some 73,385235,[os_3_4400, os_3_2355],.surface⟩) (join (PL ⟨54,900,12,3,74,some 80,385235,[os_3_1659, os_3_4305],.surface⟩) (join (PL ⟨54,900,12,3,81,some 84,385235,[os_3_2158, os_3_345],.surface⟩) (L0 (e0:=54) (e1:=900) (c:=12) (a:=3) (s0:=85) Leaves.lbank_54_3_9_85 Leaves.lbank_54_3_9_85_ok 475329 15671 Leaves.lf_54_3_9_85))))))
private theorem b47_4 : T 47 59 9 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=51) (join (PL ⟨47,50,9,4,0,some 104,513647,[],.marked⟩) (L0 (e0:=47) (e1:=50) (c:=9) (a:=4) (s0:=105) Leaves.lbank_47_4_5_105 Leaves.lbank_47_4_5_105_ok 470432 20568 Leaves.lf_47_4_5_105)) (join (O2 51 59 9 4 0 53) (join (PL ⟨51,59,9,4,54,some 96,513647,[],.marked⟩) (L0 (e0:=51) (e1:=59) (c:=9) (a:=4) (s0:=97) Leaves.lbank_51_4_5_97 Leaves.lbank_51_4_5_97_ok 472701 18299 Leaves.lf_51_4_5_97))))
private theorem b60_4 : T 60 69 9 4 0 := (join (O2 60 69 9 4 0 53) (join (PL ⟨60,69,9,4,54,some 73,513647,[],.surface⟩) (join (PL ⟨60,69,9,4,74,some 76,513647,[],.surface⟩) (L0 (e0:=60) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_60_4_5_77 Leaves.lbank_60_4_5_77_ok 476827 14173 Leaves.lf_60_4_5_77))))
private theorem b70_4 : T 70 900 8 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=95) (join (O2 70 94 8 4 0 53) (join (PL ⟨70,94,8,4,54,some 67,513647,[],.surface⟩) (join (PL ⟨70,94,8,4,68,some 71,513647,[],.surface⟩) (L0 (e0:=70) (e1:=94) (c:=8) (a:=4) (s0:=72) Leaves.lbank_70_4_4_72 Leaves.lbank_70_4_4_72_ok 477495 13505 Leaves.lf_70_4_4_72)))) (join (O2 95 900 8 4 0 53) (join (PL ⟨95,900,8,4,54,some 56,513647,[os_4_6105, os_4_6106],.surface⟩) (L0 (e0:=95) (e1:=900) (c:=8) (a:=4) (s0:=57) Leaves.lbank_95_4_4_57 Leaves.lbank_95_4_4_57_ok 478720 12280 Leaves.lf_95_4_4_57))))
private theorem b47_5 : T 47 59 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=51) (join (PL ⟨47,50,8,5,0,some 109,642059,[],.marked⟩) (L0 (e0:=47) (e1:=50) (c:=8) (a:=5) (s0:=110) Leaves.lbank_47_5_3_110 Leaves.lbank_47_5_3_110_ok 469735 21265 Leaves.lf_47_5_3_110)) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=54) (join (PL ⟨51,53,8,5,0,some 94,642059,[],.marked⟩) (L0 (e0:=51) (e1:=53) (c:=8) (a:=5) (s0:=95) Leaves.lbank_51_5_3_95 Leaves.lbank_51_5_3_95_ok 473134 17866 Leaves.lf_51_5_3_95)) (join (O2 54 59 8 5 0 46) (join (PL ⟨54,59,8,5,47,some 54,642059,[],.surface⟩) (join (PL ⟨54,59,8,5,55,some 89,642059,[],.marked⟩) (L0 (e0:=54) (e1:=59) (c:=8) (a:=5) (s0:=90) Leaves.lbank_54_5_3_90 Leaves.lbank_54_5_3_90_ok 473770 17230 Leaves.lf_54_5_3_90))))))
private theorem b60_5 : T 60 65 6 5 0 := (join (O2 60 65 6 5 0 46) (join (PL ⟨60,65,6,5,47,some 61,642059,[],.surface⟩) (join (PL ⟨60,65,6,5,62,some 79,642059,[],.surface⟩) (L0 (e0:=60) (e1:=65) (c:=6) (a:=5) (s0:=80) Leaves.lbank_60_5_1_80 Leaves.lbank_60_5_1_80_ok 474605 16395 Leaves.lf_60_5_1_80))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 46) (join (PL ⟨66,70,6,5,47,some 60,642059,[],.surface⟩) (join (PL ⟨66,70,6,5,61,some 70,642059,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=71) Leaves.lbank_66_5_1_71 Leaves.lbank_66_5_1_71_ok 475211 15789 Leaves.lf_66_5_1_71))))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 46) (join (PL ⟨71,75,6,5,47,some 59,642059,[],.surface⟩) (join (PL ⟨71,75,6,5,60,some 69,642059,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=70) Leaves.lbank_71_5_1_70 Leaves.lbank_71_5_1_70_ok 475561 15439 Leaves.lf_71_5_1_70))))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 46) (join (PL ⟨76,80,6,5,47,some 59,642059,[],.surface⟩) (join (PL ⟨76,80,6,5,60,some 64,642059,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=65) Leaves.lbank_76_5_1_65 Leaves.lbank_76_5_1_65_ok 475839 15161 Leaves.lf_76_5_1_65))))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 46) (join (PL ⟨81,99,6,5,47,some 56,642059,[],.surface⟩) (join (PL ⟨81,99,6,5,57,some 59,642059,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=60) Leaves.lbank_81_5_1_60 Leaves.lbank_81_5_1_60_ok 475988 15012 Leaves.lf_81_5_1_60))))
private theorem b100_5 : T 100 900 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=110) (join (O2 100 109 6 5 0 46) (join (PL ⟨100,109,6,5,47,some 54,642059,[],.surface⟩) (L0 (e0:=100) (e1:=109) (c:=6) (a:=5) (s0:=55) Leaves.lbank_100_5_1_55 Leaves.lbank_100_5_1_55_ok 476628 14372 Leaves.lf_100_5_1_55))) (join (O2 110 900 6 5 0 46) (join (PL ⟨110,900,6,5,47,some 49,642059,[os_5_6300, os_5_6299],.surface⟩) (L0 (e0:=110) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_110_5_1_50 Leaves.lbank_110_5_1_50_ok 476336 14664 Leaves.lf_110_5_1_50))))
private theorem b47_6 : T 47 59 7 6 0 := (join (O2 47 59 7 6 0 41) (join (PL ⟨47,59,7,6,42,some 112,770471,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=7) (a:=6) (s0:=113) Leaves.lbank_47_6_1_113 Leaves.lbank_47_6_1_113_ok 467873 23127 Leaves.lf_47_6_1_113)))
theorem catalogue : Catalogue book_2 mWidY_2 mDeg_2 where
  p30_1 := b30_1
  p30_2 := b30_2
  p30_3 := b30_3
  p30_4 := b30_4
  p30_5 := b30_5
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p37_1 := b37_1
  p37_2 := b37_2
  p37_3 := b37_3
  p37_4 := b37_4
  p37_5 := b37_5
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p44_1 := b44_1
  p44_2 := b44_2
  p44_3 := b44_3
  p44_4 := b44_4
  p44_5 := b44_5
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p60_4 := b60_4
  p70_4 := b70_4
  p47_5 := b47_5
  p60_5 := b60_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p47_6 := b47_6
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

def book_21 : Book := ⟨157686474000000000, 12280, 5000000000000, 1490000000000⟩
abbrev mWidY_21 : ℕ := 8100
abbrev mDeg_21 : ℕ := 900

namespace Book_21
private abbrev T := Tail env 2415 2659 target book_21 mWidY_21 mDeg_21
private theorem PL (b : Row env 2415 2659)
    (ok : b.check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2415 2659 target book_21 mWidY_21 mDeg_21 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2659 2415 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2415) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2659 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2415 2659 target book_21 mWidY_21 mDeg_21 r :=
  power_rect_bank (env := env) (first := 2415) (last := 2659) (target := target) (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_21 mWidY_21 mDeg_21 e0 c a s1 = true := by decide +kernel) :
    Done env 2415 2659 target book_21 mWidY_21 mDeg_21 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128412 - 1) loS shS)) 2659 2415 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128412 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2415) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2659 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128412 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b30_1 : T 30 32 3 1 0 := (join (PL ⟨30,32,3,1,0,some 141,128411,[],.affine⟩) (L0 (e0:=30) (e1:=32) (c:=3) (a:=1) (s0:=142) Leaves.lbank_30_1_2_142 Leaves.lbank_30_1_2_142_ok 475901 15099 Leaves.lf_30_1_2_142))
private theorem b30_2 : T 30 32 4 2 0 := (join (O2 30 32 4 2 0 80) (join (PL ⟨30,32,4,2,81,some 191,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=4) (a:=2) (s0:=192) Leaves.lbank_30_2_2_192 Leaves.lbank_30_2_2_192_ok 471893 19107 Leaves.lf_30_2_2_192)))
private theorem b30_3 : T 30 32 5 3 0 := (join (O2 30 32 5 3 0 67) (join (PL ⟨30,32,5,3,68,some 251,385235,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=5) (a:=3) (s0:=252) Leaves.lbank_30_3_2_252 Leaves.lbank_30_3_2_252_ok 466986 24014 Leaves.lf_30_3_2_252)))
private theorem b30_4 : T 30 32 6 4 0 := (join (O2 30 32 6 4 0 56) (join (PL ⟨30,32,6,4,57,some 375,513647,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=6) (a:=4) (s0:=376) Leaves.lbank_30_4_2_376 Leaves.lbank_30_4_2_376_ok 458695 32305 Leaves.lf_30_4_2_376)))
private theorem b30_5 : T 30 32 7 5 0 := (join (O2 30 32 7 5 0 49) (join (PL ⟨30,32,7,5,50,some 174,642059,[os_5_6303, os_5_6304],.marked⟩) (join (PL ⟨30,32,7,5,175,some 601,642059,[os_5_5067, os_5_176],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=7) (a:=5) (s0:=602) Leaves.lbank_30_5_2_602 Leaves.lbank_30_5_2_602_ok 444532 46468 Leaves.lf_30_5_2_602))))
private theorem b33_1 : T 33 36 7 1 0 := (join (PL ⟨33,36,7,1,0,some 157,128411,[],.affine⟩) (L0 (e0:=33) (e1:=36) (c:=7) (a:=1) (s0:=158) Leaves.lbank_33_1_6_158 Leaves.lbank_33_1_6_158_ok 474328 16672 Leaves.lf_33_1_6_158))
private theorem b33_2 : T 33 36 8 2 0 := (join (O2 33 36 8 2 0 80) (join (PL ⟨33,36,8,2,81,some 191,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=8) (a:=2) (s0:=192) Leaves.lbank_33_2_6_192 Leaves.lbank_33_2_6_192_ok 470648 20352 Leaves.lf_33_2_6_192)))
private theorem b33_3 : T 33 36 9 3 0 := (join (O2 33 36 9 3 0 67) (join (PL ⟨33,36,9,3,68,some 200,385235,[os_3_4167, os_3_4305],.marked⟩) (join (PL ⟨33,36,9,3,201,some 251,385235,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=9) (a:=3) (s0:=252) Leaves.lbank_33_3_6_252 Leaves.lbank_33_3_6_252_ok 464658 26342 Leaves.lf_33_3_6_252))))
private theorem b33_4 : T 33 36 10 4 0 := (join (O2 33 36 10 4 0 56) (join (PL ⟨33,36,10,4,57,some 146,513647,[os_4_6111, os_4_6110],.marked⟩) (join (PL ⟨33,36,10,4,147,some 375,513647,[os_4_1405, os_4_4275],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=10) (a:=4) (s0:=376) Leaves.lbank_33_4_6_376 Leaves.lbank_33_4_6_376_ok 454993 36007 Leaves.lf_33_4_6_376))))
private theorem b33_5 : T 33 36 11 5 0 := (join (O2 33 36 11 5 0 49) (join (PL ⟨33,36,11,5,50,some 125,642059,[os_5_6303, os_5_6304],.marked⟩) (join (PL ⟨33,36,11,5,126,some 520,642059,[os_5_2093, os_5_3515],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=11) (a:=5) (s0:=521) Leaves.lbank_33_5_6_521 Leaves.lbank_33_5_6_521_ok 442190 48810 Leaves.lf_33_5_6_521))))
private theorem b37_1 : T 37 40 11 1 0 := (join (PL ⟨37,40,11,1,0,some 145,128411,[],.affine⟩) (L0 (e0:=37) (e1:=40) (c:=11) (a:=1) (s0:=146) Leaves.lbank_37_1_10_146 Leaves.lbank_37_1_10_146_ok 473845 17155 Leaves.lf_37_1_10_146))
private theorem b37_2 : T 37 40 12 2 0 := (join (O2 37 40 12 2 0 80) (join (PL ⟨37,40,12,2,81,some 164,256823,[os_2_496, os_2_4725],.marked⟩) (join (PL ⟨37,40,12,2,165,some 180,256823,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=12) (a:=2) (s0:=181) Leaves.lbank_37_2_10_181 Leaves.lbank_37_2_10_181_ok 469178 21822 Leaves.lf_37_2_10_181))))
private theorem b37_3 : T 37 40 13 3 0 := (join (O2 37 40 13 3 0 67) (join (PL ⟨37,40,13,3,68,some 149,385235,[os_3_4167, os_3_4305],.marked⟩) (join (PL ⟨37,40,13,3,150,some 216,385235,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=13) (a:=3) (s0:=217) Leaves.lbank_37_3_10_217 Leaves.lbank_37_3_10_217_ok 462654 28346 Leaves.lf_37_3_10_217))))
private theorem b37_4 : T 37 40 14 4 0 := (join (O2 37 40 14 4 0 56) (join (PL ⟨37,40,14,4,57,some 107,513647,[os_4_6111, os_4_6110],.marked⟩) (join (PL ⟨37,40,14,4,108,some 262,513647,[os_4_1773, os_4_2349],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=14) (a:=4) (s0:=263) Leaves.lbank_37_4_10_263 Leaves.lbank_37_4_10_263_ok 450933 40067 Leaves.lf_37_4_10_263))))
private theorem b37_5 : T 37 40 15 5 0 := (join (O2 37 40 15 5 0 48) (join (PL ⟨37,40,15,5,49,some 80,642059,[],.marked⟩) (join (PL ⟨37,40,15,5,81,some 250,642059,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨37,40,15,5,251,some 372,642059,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=15) (a:=5) (s0:=373) Leaves.lbank_37_5_10_373 Leaves.lbank_37_5_10_373_ok 437715 53285 Leaves.lf_37_5_10_373)))))
private theorem b41_1 : T 41 43 14 1 0 := (join (PL ⟨41,43,14,1,0,some 123,128411,[],.affine⟩) (L0 (e0:=41) (e1:=43) (c:=14) (a:=1) (s0:=124) Leaves.lbank_41_1_13_124 Leaves.lbank_41_1_13_124_ok 473608 17392 Leaves.lf_41_1_13_124))
private theorem b41_2 : T 41 43 15 2 0 := (join (O2 41 43 15 2 0 78) (join (PL ⟨41,43,15,2,79,some 125,256823,[os_2_496, os_2_4725],.marked⟩) (join (PL ⟨41,43,15,2,126,some 140,256823,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=15) (a:=2) (s0:=141) Leaves.lbank_41_2_13_141 Leaves.lbank_41_2_13_141_ok 468685 22315 Leaves.lf_41_2_13_141))))
private theorem b41_3 : T 41 43 16 3 0 := (join (O2 41 43 16 3 0 63) (join (PL ⟨41,43,16,3,64,some 169,385235,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=16) (a:=3) (s0:=170) Leaves.lbank_41_3_13_170 Leaves.lbank_41_3_13_170_ok 460010 30990 Leaves.lf_41_3_13_170)))
private theorem b41_4 : T 41 43 17 4 0 := (join (O2 41 43 17 4 0 53) (join (PL ⟨41,43,17,4,54,some 205,513647,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=17) (a:=4) (s0:=206) Leaves.lbank_41_4_13_206 Leaves.lbank_41_4_13_206_ok 448857 42143 Leaves.lf_41_4_13_206)))
private theorem b41_5 : T 41 43 18 5 0 := (join (O2 41 43 18 5 0 46) (join (PL ⟨41,43,18,5,47,some 80,642059,[],.marked⟩) (join (PL ⟨41,43,18,5,81,some 194,642059,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨41,43,18,5,195,some 257,642059,[os_5_5973, os_5_1575],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=18) (a:=5) (s0:=258) Leaves.lbank_41_5_13_258 Leaves.lbank_41_5_13_258_ok 434793 56207 Leaves.lf_41_5_13_258)))))
private theorem b44_1 : T 44 46 17 1 0 := (join (PL ⟨44,46,17,1,0,some 121,128411,[],.affine⟩) (L0 (e0:=44) (e1:=46) (c:=17) (a:=1) (s0:=122) Leaves.lbank_44_1_16_122 Leaves.lbank_44_1_16_122_ok 472640 18360 Leaves.lf_44_1_16_122))
private theorem b44_2 : T 44 46 18 2 0 := (join (O2 44 46 18 2 0 72) (join (PL ⟨44,46,18,2,73,some 79,256823,[os_2_4186, os_2_3221],.surface⟩) (join (PL ⟨44,46,18,2,80,some 94,256823,[os_2_496, os_2_4725],.surface⟩) (join (PL ⟨44,46,18,2,95,some 140,256823,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=18) (a:=2) (s0:=141) Leaves.lbank_44_2_16_141 Leaves.lbank_44_2_16_141_ok 466550 24450 Leaves.lf_44_2_16_141)))))
private theorem b44_3 : T 44 46 19 3 0 := (join (O2 44 46 19 3 0 59) (join (PL ⟨44,46,19,3,60,some 169,385235,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=19) (a:=3) (s0:=170) Leaves.lbank_44_3_16_170 Leaves.lbank_44_3_16_170_ok 456918 34082 Leaves.lf_44_3_16_170)))
private theorem b44_4 : T 44 46 20 4 0 := (join (O2 44 46 20 4 0 49) (join (PL ⟨44,46,20,4,50,some 205,513647,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=20) (a:=4) (s0:=206) Leaves.lbank_44_4_16_206 Leaves.lbank_44_4_16_206_ok 445781 45219 Leaves.lf_44_4_16_206)))
private theorem b44_5 : T 44 46 21 5 0 := (join (O2 44 46 21 5 0 42) (join (PL ⟨44,46,21,5,43,some 80,642059,[],.marked⟩) (join (PL ⟨44,46,21,5,81,some 142,642059,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨44,46,21,5,143,some 257,642059,[os_5_5967, os_5_3488],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=21) (a:=5) (s0:=258) Leaves.lbank_44_5_16_258 Leaves.lbank_44_5_16_258_ok 437863 53137 Leaves.lf_44_5_16_258)))))
private theorem b47_1 : T 47 900 18 1 0 := (join (PL ⟨47,900,18,1,0,some 98,128411,[],.affine⟩) (L0 (e0:=47) (e1:=900) (c:=18) (a:=1) (s0:=99) Leaves.lbank_47_1_17_99 Leaves.lbank_47_1_17_99_ok 471760 19240 Leaves.lf_47_1_17_99))
private theorem b47_2 : T 47 900 15 2 0 := (join (O2 47 900 15 2 0 78) (join (PL ⟨47,900,15,2,79,some 88,256823,[os_2_496, os_2_4725],.surface⟩) (join (PL ⟨47,900,15,2,89,some 100,256823,[os_2_496, os_2_4725],.surface⟩) (L0 (e0:=47) (e1:=900) (c:=15) (a:=2) (s0:=101) Leaves.lbank_47_2_13_101 Leaves.lbank_47_2_13_101_ok 470399 20601 Leaves.lf_47_2_13_101))))
private theorem b47_3 : T 47 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=54) (join (O2 47 53 12 3 0 67) (join (PL ⟨47,53,12,3,68,some 104,385235,[],.marked⟩) (L0 (e0:=47) (e1:=53) (c:=12) (a:=3) (s0:=105) Leaves.lbank_47_3_9_105 Leaves.lbank_47_3_9_105_ok 470129 20871 Leaves.lf_47_3_9_105))) (join (O2 54 900 12 3 0 67) (join (PL ⟨54,900,12,3,68,some 84,385235,[os_3_4167, os_3_4305],.surface⟩) (L0 (e0:=54) (e1:=900) (c:=12) (a:=3) (s0:=85) Leaves.lbank_54_3_9_85 Leaves.lbank_54_3_9_85_ok 475329 15671 Leaves.lf_54_3_9_85))))
private theorem b47_4 : T 47 59 9 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=54) (join (O2 47 53 9 4 0 56) (join (PL ⟨47,53,9,4,57,some 104,513647,[],.marked⟩) (L0 (e0:=47) (e1:=53) (c:=9) (a:=4) (s0:=105) Leaves.lbank_47_4_5_105 Leaves.lbank_47_4_5_105_ok 470432 20568 Leaves.lf_47_4_5_105))) (join (O2 54 59 9 4 0 56) (join (PL ⟨54,59,9,4,57,some 86,513647,[],.marked⟩) (L0 (e0:=54) (e1:=59) (c:=9) (a:=4) (s0:=87) Leaves.lbank_54_4_5_87 Leaves.lbank_54_4_5_87_ok 475071 15929 Leaves.lf_54_4_5_87))))
private theorem b60_4 : T 60 69 9 4 0 := (join (O2 60 69 9 4 0 56) (join (PL ⟨60,69,9,4,57,some 76,513647,[],.surface⟩) (L0 (e0:=60) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_60_4_5_77 Leaves.lbank_60_4_5_77_ok 476827 14173 Leaves.lf_60_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 56) (join (PL ⟨70,900,8,4,57,some 64,513647,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨70,900,8,4,65,some 71,513647,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=72) Leaves.lbank_70_4_4_72 Leaves.lbank_70_4_4_72_ok 477495 13505 Leaves.lf_70_4_4_72))))
private theorem b47_5 : T 47 59 8 5 0 := (join (O2 47 59 8 5 0 49) (join (PL ⟨47,59,8,5,50,some 52,642059,[],.surface⟩) (join (PL ⟨47,59,8,5,53,some 109,642059,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=8) (a:=5) (s0:=110) Leaves.lbank_47_5_3_110 Leaves.lbank_47_5_3_110_ok 469735 21265 Leaves.lf_47_5_3_110))))
private theorem b60_5 : T 60 65 6 5 0 := (join (O2 60 65 6 5 0 49) (join (PL ⟨60,65,6,5,50,some 67,642059,[],.surface⟩) (join (PL ⟨60,65,6,5,68,some 79,642059,[],.surface⟩) (L0 (e0:=60) (e1:=65) (c:=6) (a:=5) (s0:=80) Leaves.lbank_60_5_1_80 Leaves.lbank_60_5_1_80_ok 474605 16395 Leaves.lf_60_5_1_80))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 49) (join (PL ⟨66,70,6,5,50,some 66,642059,[],.surface⟩) (join (PL ⟨66,70,6,5,67,some 70,642059,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=71) Leaves.lbank_66_5_1_71 Leaves.lbank_66_5_1_71_ok 475211 15789 Leaves.lf_66_5_1_71))))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 49) (join (PL ⟨71,75,6,5,50,some 65,642059,[],.surface⟩) (join (PL ⟨71,75,6,5,66,some 69,642059,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=70) Leaves.lbank_71_5_1_70 Leaves.lbank_71_5_1_70_ok 475561 15439 Leaves.lf_71_5_1_70))))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 49) (join (PL ⟨76,80,6,5,50,some 64,642059,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=65) Leaves.lbank_76_5_1_65 Leaves.lbank_76_5_1_65_ok 475839 15161 Leaves.lf_76_5_1_65)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 49) (join (PL ⟨81,99,6,5,50,some 59,642059,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=60) Leaves.lbank_81_5_1_60 Leaves.lbank_81_5_1_60_ok 475988 15012 Leaves.lf_81_5_1_60)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (join (PL ⟨100,900,6,5,50,some 50,642059,[os_5_6303, os_5_6304],.surface⟩) (join (PL ⟨100,900,6,5,51,some 54,642059,[os_5_6306, os_5_6305],.surface⟩) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=55) Leaves.lbank_100_5_1_55 Leaves.lbank_100_5_1_55_ok 476628 14372 Leaves.lf_100_5_1_55))))
private theorem b47_6 : T 47 59 7 6 0 := (join (O2 47 59 7 6 0 44) (join (PL ⟨47,59,7,6,45,some 112,770471,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=7) (a:=6) (s0:=113) Leaves.lbank_47_6_1_113 Leaves.lbank_47_6_1_113_ok 467873 23127 Leaves.lf_47_6_1_113)))
theorem catalogue : Catalogue book_21 mWidY_21 mDeg_21 where
  p30_1 := b30_1
  p30_2 := b30_2
  p30_3 := b30_3
  p30_4 := b30_4
  p30_5 := b30_5
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p37_1 := b37_1
  p37_2 := b37_2
  p37_3 := b37_3
  p37_4 := b37_4
  p37_5 := b37_5
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p44_1 := b44_1
  p44_2 := b44_2
  p44_3 := b44_3
  p44_4 := b44_4
  p44_5 := b44_5
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p60_4 := b60_4
  p70_4 := b70_4
  p47_5 := b47_5
  p60_5 := b60_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p47_6 := b47_6
end Book_21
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

def book_40 : Book := ⟨144904025000000000, 13180, 5000000000000, 1490000000000⟩
abbrev mWidY_40 : ℕ := 9000
abbrev mDeg_40 : ℕ := 900

namespace Book_40
private abbrev T := Tail env 2415 2659 target book_40 mWidY_40 mDeg_40
private theorem PL (b : Row env 2415 2659)
    (ok : b.check target book_40 mWidY_40 mDeg_40 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2415 2659 target book_40 mWidY_40 mDeg_40 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2659 2415 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2415) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2659 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2415 2659 target book_40 mWidY_40 mDeg_40 r :=
  power_rect_bank (env := env) (first := 2415) (last := 2659) (target := target) (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_40 mWidY_40 mDeg_40 e0 c a s1 = true := by decide +kernel) :
    Done env 2415 2659 target book_40 mWidY_40 mDeg_40 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128412 - 1) loS shS)) 2659 2415 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128412 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2415) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2659 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128412 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b30_1 : T 30 32 3 1 0 := (join (PL ⟨30,32,3,1,0,some 141,128411,[],.affine⟩) (L0 (e0:=30) (e1:=32) (c:=3) (a:=1) (s0:=142) Leaves.lbank_30_1_2_142 Leaves.lbank_30_1_2_142_ok 475901 15099 Leaves.lf_30_1_2_142))
private theorem b30_2 : T 30 32 4 2 0 := (join (O2 30 32 4 2 0 80) (join (PL ⟨30,32,4,2,81,some 191,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=4) (a:=2) (s0:=192) Leaves.lbank_30_2_2_192 Leaves.lbank_30_2_2_192_ok 471893 19107 Leaves.lf_30_2_2_192)))
private theorem b30_3 : T 30 32 5 3 0 := (join (O2 30 32 5 3 0 71) (join (PL ⟨30,32,5,3,72,some 251,385235,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=5) (a:=3) (s0:=252) Leaves.lbank_30_3_2_252 Leaves.lbank_30_3_2_252_ok 466986 24014 Leaves.lf_30_3_2_252)))
private theorem b30_4 : T 30 32 6 4 0 := (join (O2 30 32 6 4 0 60) (join (PL ⟨30,32,6,4,61,some 375,513647,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=6) (a:=4) (s0:=376) Leaves.lbank_30_4_2_376 Leaves.lbank_30_4_2_376_ok 458695 32305 Leaves.lf_30_4_2_376)))
private theorem b30_5 : T 30 32 7 5 0 := (join (O2 30 32 7 5 0 52) (join (PL ⟨30,32,7,5,53,some 239,642059,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨30,32,7,5,240,some 601,642059,[os_5_2574, os_5_5539],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=7) (a:=5) (s0:=602) Leaves.lbank_30_5_2_602 Leaves.lbank_30_5_2_602_ok 444532 46468 Leaves.lf_30_5_2_602))))
private theorem b33_1 : T 33 36 7 1 0 := (join (PL ⟨33,36,7,1,0,some 157,128411,[],.affine⟩) (L0 (e0:=33) (e1:=36) (c:=7) (a:=1) (s0:=158) Leaves.lbank_33_1_6_158 Leaves.lbank_33_1_6_158_ok 474328 16672 Leaves.lf_33_1_6_158))
private theorem b33_2 : T 33 36 8 2 0 := (join (O2 33 36 8 2 0 80) (join (PL ⟨33,36,8,2,81,some 191,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=8) (a:=2) (s0:=192) Leaves.lbank_33_2_6_192 Leaves.lbank_33_2_6_192_ok 470648 20352 Leaves.lf_33_2_6_192)))
private theorem b33_3 : T 33 36 9 3 0 := (join (O2 33 36 9 3 0 71) (join (PL ⟨33,36,9,3,72,some 226,385235,[os_3_1659, os_3_4305],.marked⟩) (join (PL ⟨33,36,9,3,227,some 251,385235,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=9) (a:=3) (s0:=252) Leaves.lbank_33_3_6_252 Leaves.lbank_33_3_6_252_ok 464658 26342 Leaves.lf_33_3_6_252))))
private theorem b33_4 : T 33 36 10 4 0 := (join (O2 33 36 10 4 0 60) (join (PL ⟨33,36,10,4,61,some 210,513647,[os_4_6117, os_4_6116],.marked⟩) (join (PL ⟨33,36,10,4,211,some 375,513647,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=10) (a:=4) (s0:=376) Leaves.lbank_33_4_6_376 Leaves.lbank_33_4_6_376_ok 454993 36007 Leaves.lf_33_4_6_376))))
private theorem b33_5 : T 33 36 11 5 0 := (join (O2 33 36 11 5 0 52) (join (PL ⟨33,36,11,5,53,some 175,642059,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨33,36,11,5,176,some 520,642059,[os_5_5067, os_5_176],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=11) (a:=5) (s0:=521) Leaves.lbank_33_5_6_521 Leaves.lbank_33_5_6_521_ok 442190 48810 Leaves.lf_33_5_6_521))))
private theorem b37_1 : T 37 40 11 1 0 := (join (PL ⟨37,40,11,1,0,some 145,128411,[],.affine⟩) (L0 (e0:=37) (e1:=40) (c:=11) (a:=1) (s0:=146) Leaves.lbank_37_1_10_146 Leaves.lbank_37_1_10_146_ok 473845 17155 Leaves.lf_37_1_10_146))
private theorem b37_2 : T 37 40 12 2 0 := (join (O2 37 40 12 2 0 80) (join (PL ⟨37,40,12,2,81,some 180,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=12) (a:=2) (s0:=181) Leaves.lbank_37_2_10_181 Leaves.lbank_37_2_10_181_ok 469178 21822 Leaves.lf_37_2_10_181)))
private theorem b37_3 : T 37 40 13 3 0 := (join (O2 37 40 13 3 0 70) (join (PL ⟨37,40,13,3,71,some 170,385235,[os_3_1659, os_3_4305],.marked⟩) (join (PL ⟨37,40,13,3,171,some 216,385235,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=13) (a:=3) (s0:=217) Leaves.lbank_37_3_10_217 Leaves.lbank_37_3_10_217_ok 462654 28346 Leaves.lf_37_3_10_217))))
private theorem b37_4 : T 37 40 14 4 0 := (join (O2 37 40 14 4 0 59) (join (PL ⟨37,40,14,4,60,some 148,513647,[os_4_6114, os_4_6115],.marked⟩) (join (PL ⟨37,40,14,4,149,some 262,513647,[os_4_1405, os_4_1336],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=14) (a:=4) (s0:=263) Leaves.lbank_37_4_10_263 Leaves.lbank_37_4_10_263_ok 450933 40067 Leaves.lf_37_4_10_263))))
private theorem b37_5 : T 37 40 15 5 0 := (join (O2 37 40 15 5 0 51) (join (PL ⟨37,40,15,5,52,some 120,642059,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨37,40,15,5,121,some 372,642059,[os_5_6152, os_5_3053],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=15) (a:=5) (s0:=373) Leaves.lbank_37_5_10_373 Leaves.lbank_37_5_10_373_ok 437715 53285 Leaves.lf_37_5_10_373))))
private theorem b41_1 : T 41 43 14 1 0 := (join (PL ⟨41,43,14,1,0,some 123,128411,[],.affine⟩) (L0 (e0:=41) (e1:=43) (c:=14) (a:=1) (s0:=124) Leaves.lbank_41_1_13_124 Leaves.lbank_41_1_13_124_ok 473608 17392 Leaves.lf_41_1_13_124))
private theorem b41_2 : T 41 43 15 2 0 := (join (O2 41 43 15 2 0 80) (join (PL ⟨41,43,15,2,81,some 140,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=15) (a:=2) (s0:=141) Leaves.lbank_41_2_13_141 Leaves.lbank_41_2_13_141_ok 468685 22315 Leaves.lf_41_2_13_141)))
private theorem b41_3 : T 41 43 16 3 0 := (join (O2 41 43 16 3 0 67) (join (PL ⟨41,43,16,3,68,some 169,385235,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=16) (a:=3) (s0:=170) Leaves.lbank_41_3_13_170 Leaves.lbank_41_3_13_170_ok 460010 30990 Leaves.lf_41_3_13_170)))
private theorem b41_4 : T 41 43 17 4 0 := (join (O2 41 43 17 4 0 56) (join (PL ⟨41,43,17,4,57,some 205,513647,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=17) (a:=4) (s0:=206) Leaves.lbank_41_4_13_206 Leaves.lbank_41_4_13_206_ok 448857 42143 Leaves.lf_41_4_13_206)))
private theorem b41_5 : T 41 43 18 5 0 := (join (O2 41 43 18 5 0 48) (join (PL ⟨41,43,18,5,49,some 80,642059,[],.marked⟩) (join (PL ⟨41,43,18,5,81,some 220,642059,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨41,43,18,5,221,some 257,642059,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=18) (a:=5) (s0:=258) Leaves.lbank_41_5_13_258 Leaves.lbank_41_5_13_258_ok 434793 56207 Leaves.lf_41_5_13_258)))))
private theorem b44_1 : T 44 46 17 1 0 := (join (PL ⟨44,46,17,1,0,some 121,128411,[],.affine⟩) (L0 (e0:=44) (e1:=46) (c:=17) (a:=1) (s0:=122) Leaves.lbank_44_1_16_122 Leaves.lbank_44_1_16_122_ok 472640 18360 Leaves.lf_44_1_16_122))
private theorem b44_2 : T 44 46 18 2 0 := (join (O2 44 46 18 2 0 76) (join (PL ⟨44,46,18,2,77,some 103,256823,[os_2_496, os_2_4725],.marked⟩) (join (PL ⟨44,46,18,2,104,some 140,256823,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=18) (a:=2) (s0:=141) Leaves.lbank_44_2_16_141 Leaves.lbank_44_2_16_141_ok 466550 24450 Leaves.lf_44_2_16_141))))
private theorem b44_3 : T 44 46 19 3 0 := (join (O2 44 46 19 3 0 62) (join (PL ⟨44,46,19,3,63,some 169,385235,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=19) (a:=3) (s0:=170) Leaves.lbank_44_3_16_170 Leaves.lbank_44_3_16_170_ok 456918 34082 Leaves.lf_44_3_16_170)))
private theorem b44_4 : T 44 46 20 4 0 := (join (O2 44 46 20 4 0 52) (join (PL ⟨44,46,20,4,53,some 205,513647,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=20) (a:=4) (s0:=206) Leaves.lbank_44_4_16_206 Leaves.lbank_44_4_16_206_ok 445781 45219 Leaves.lf_44_4_16_206)))
private theorem b44_5 : T 44 46 21 5 0 := (join (O2 44 46 21 5 0 45) (join (PL ⟨44,46,21,5,46,some 80,642059,[],.marked⟩) (join (PL ⟨44,46,21,5,81,some 163,642059,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨44,46,21,5,164,some 257,642059,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=21) (a:=5) (s0:=258) Leaves.lbank_44_5_16_258 Leaves.lbank_44_5_16_258_ok 437863 53137 Leaves.lf_44_5_16_258)))))
private theorem b47_1 : T 47 900 18 1 0 := (join (PL ⟨47,900,18,1,0,some 98,128411,[],.affine⟩) (L0 (e0:=47) (e1:=900) (c:=18) (a:=1) (s0:=99) Leaves.lbank_47_1_17_99 Leaves.lbank_47_1_17_99_ok 471760 19240 Leaves.lf_47_1_17_99))
private theorem b47_2 : T 47 900 15 2 0 := (join (O2 47 900 15 2 0 80) (join (PL ⟨47,900,15,2,81,some 93,256823,[os_2_496, os_2_4725],.surface⟩) (join (PL ⟨47,900,15,2,94,some 100,256823,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=47) (e1:=900) (c:=15) (a:=2) (s0:=101) Leaves.lbank_47_2_13_101 Leaves.lbank_47_2_13_101_ok 470399 20601 Leaves.lf_47_2_13_101))))
private theorem b47_3 : T 47 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=60) (join (O2 47 59 12 3 0 71) (join (PL ⟨47,59,12,3,72,some 104,385235,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=12) (a:=3) (s0:=105) Leaves.lbank_47_3_9_105 Leaves.lbank_47_3_9_105_ok 470129 20871 Leaves.lf_47_3_9_105))) (join (O2 60 900 12 3 0 71) (join (PL ⟨60,900,12,3,72,some 74,385235,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=60) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_60_3_9_75 Leaves.lbank_60_3_9_75_ok 477889 13111 Leaves.lf_60_3_9_75))))
private theorem b47_4 : T 47 59 9 4 0 := (join (O2 47 59 9 4 0 60) (join (PL ⟨47,59,9,4,61,some 104,513647,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=9) (a:=4) (s0:=105) Leaves.lbank_47_4_5_105 Leaves.lbank_47_4_5_105_ok 470432 20568 Leaves.lf_47_4_5_105)))
private theorem b60_4 : T 60 69 9 4 0 := (join (O2 60 69 9 4 0 60) (join (PL ⟨60,69,9,4,61,some 76,513647,[],.surface⟩) (L0 (e0:=60) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_60_4_5_77 Leaves.lbank_60_4_5_77_ok 476827 14173 Leaves.lf_60_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 60) (join (PL ⟨70,900,8,4,61,some 71,513647,[os_4_6117, os_4_6116],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=72) Leaves.lbank_70_4_4_72 Leaves.lbank_70_4_4_72_ok 477495 13505 Leaves.lf_70_4_4_72)))
private theorem b47_5 : T 47 59 8 5 0 := (join (O2 47 59 8 5 0 52) (join (PL ⟨47,59,8,5,53,some 109,642059,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=8) (a:=5) (s0:=110) Leaves.lbank_47_5_3_110 Leaves.lbank_47_5_3_110_ok 469735 21265 Leaves.lf_47_5_3_110)))
private theorem b60_5 : T 60 65 6 5 0 := (join (O2 60 65 6 5 0 52) (join (PL ⟨60,65,6,5,53,some 78,642059,[],.surface⟩) (join (PL ⟨60,65,6,5,79,some 79,642059,[],.surface⟩) (L0 (e0:=60) (e1:=65) (c:=6) (a:=5) (s0:=80) Leaves.lbank_60_5_1_80 Leaves.lbank_60_5_1_80_ok 474605 16395 Leaves.lf_60_5_1_80))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 52) (join (PL ⟨66,70,6,5,53,some 70,642059,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=71) Leaves.lbank_66_5_1_71 Leaves.lbank_66_5_1_71_ok 475211 15789 Leaves.lf_66_5_1_71)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 52) (join (PL ⟨71,75,6,5,53,some 69,642059,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=70) Leaves.lbank_71_5_1_70 Leaves.lbank_71_5_1_70_ok 475561 15439 Leaves.lf_71_5_1_70)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 52) (join (PL ⟨76,80,6,5,53,some 64,642059,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=65) Leaves.lbank_76_5_1_65 Leaves.lbank_76_5_1_65_ok 475839 15161 Leaves.lf_76_5_1_65)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 52) (join (PL ⟨81,99,6,5,53,some 59,642059,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=60) Leaves.lbank_81_5_1_60 Leaves.lbank_81_5_1_60_ok 475988 15012 Leaves.lf_81_5_1_60)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 52) (join (PL ⟨100,900,6,5,53,some 54,642059,[os_5_6309, os_5_6308],.surface⟩) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=55) Leaves.lbank_100_5_1_55 Leaves.lbank_100_5_1_55_ok 476628 14372 Leaves.lf_100_5_1_55)))
private theorem b47_6 : T 47 59 7 6 0 := (join (O2 47 59 7 6 0 47) (join (PL ⟨47,59,7,6,48,some 112,770471,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=7) (a:=6) (s0:=113) Leaves.lbank_47_6_1_113 Leaves.lbank_47_6_1_113_ok 467873 23127 Leaves.lf_47_6_1_113)))
theorem catalogue : Catalogue book_40 mWidY_40 mDeg_40 where
  p30_1 := b30_1
  p30_2 := b30_2
  p30_3 := b30_3
  p30_4 := b30_4
  p30_5 := b30_5
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p37_1 := b37_1
  p37_2 := b37_2
  p37_3 := b37_3
  p37_4 := b37_4
  p37_5 := b37_5
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p44_1 := b44_1
  p44_2 := b44_2
  p44_3 := b44_3
  p44_4 := b44_4
  p44_5 := b44_5
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p60_4 := b60_4
  p70_4 := b70_4
  p47_5 := b47_5
  p60_5 := b60_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p47_6 := b47_6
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

def book_59 : Book := ⟨129738431000000000, 14230, 5000000000000, 1490000000000⟩
abbrev mWidY_59 : ℕ := 10050
abbrev mDeg_59 : ℕ := 900

namespace Book_59
private abbrev T := Tail env 2415 2659 target book_59 mWidY_59 mDeg_59
private theorem PL (b : Row env 2415 2659)
    (ok : b.check target book_59 mWidY_59 mDeg_59 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2415 2659 target book_59 mWidY_59 mDeg_59 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2659 2415 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2415) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2659 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2415 2659 target book_59 mWidY_59 mDeg_59 r :=
  power_rect_bank (env := env) (first := 2415) (last := 2659) (target := target) (m := book_59) (mWidY := mWidY_59) (g := mDeg_59) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 80 := by decide)
    (h5 : order2Check book_59 mWidY_59 mDeg_59 e0 c a s1 = true := by decide +kernel) :
    Done env 2415 2659 target book_59 mWidY_59 mDeg_59 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_59) (mWidY := mWidY_59) (g := mDeg_59) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128412 - 1) loS shS)) 2659 2415 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128412 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2659 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2415) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2659 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128412 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b30_1 : T 30 32 3 1 0 := (join (PL ⟨30,32,3,1,0,some 141,128411,[],.affine⟩) (L0 (e0:=30) (e1:=32) (c:=3) (a:=1) (s0:=142) Leaves.lbank_30_1_2_142 Leaves.lbank_30_1_2_142_ok 475901 15099 Leaves.lf_30_1_2_142))
private theorem b30_2 : T 30 32 4 2 0 := (join (O2 30 32 4 2 0 80) (join (PL ⟨30,32,4,2,81,some 191,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=4) (a:=2) (s0:=192) Leaves.lbank_30_2_2_192 Leaves.lbank_30_2_2_192_ok 471893 19107 Leaves.lf_30_2_2_192)))
private theorem b30_3 : T 30 32 5 3 0 := (join (O2 30 32 5 3 0 76) (join (PL ⟨30,32,5,3,77,some 251,385235,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=5) (a:=3) (s0:=252) Leaves.lbank_30_3_2_252 Leaves.lbank_30_3_2_252_ok 466986 24014 Leaves.lf_30_3_2_252)))
private theorem b30_4 : T 30 32 6 4 0 := (join (O2 30 32 6 4 0 63) (join (PL ⟨30,32,6,4,64,some 375,513647,[],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=6) (a:=4) (s0:=376) Leaves.lbank_30_4_2_376 Leaves.lbank_30_4_2_376_ok 458695 32305 Leaves.lf_30_4_2_376)))
private theorem b30_5 : T 30 32 7 5 0 := (join (O2 30 32 7 5 0 55) (join (PL ⟨30,32,7,5,56,some 310,642059,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨30,32,7,5,311,some 601,642059,[os_5_3754, os_5_800],.marked⟩) (L0 (e0:=30) (e1:=32) (c:=7) (a:=5) (s0:=602) Leaves.lbank_30_5_2_602 Leaves.lbank_30_5_2_602_ok 444532 46468 Leaves.lf_30_5_2_602))))
private theorem b33_1 : T 33 36 7 1 0 := (join (PL ⟨33,36,7,1,0,some 157,128411,[],.affine⟩) (L0 (e0:=33) (e1:=36) (c:=7) (a:=1) (s0:=158) Leaves.lbank_33_1_6_158 Leaves.lbank_33_1_6_158_ok 474328 16672 Leaves.lf_33_1_6_158))
private theorem b33_2 : T 33 36 8 2 0 := (join (O2 33 36 8 2 0 80) (join (PL ⟨33,36,8,2,81,some 191,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=8) (a:=2) (s0:=192) Leaves.lbank_33_2_6_192 Leaves.lbank_33_2_6_192_ok 470648 20352 Leaves.lf_33_2_6_192)))
private theorem b33_3 : T 33 36 9 3 0 := (join (O2 33 36 9 3 0 76) (join (PL ⟨33,36,9,3,77,some 251,385235,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=9) (a:=3) (s0:=252) Leaves.lbank_33_3_6_252 Leaves.lbank_33_3_6_252_ok 464658 26342 Leaves.lf_33_3_6_252)))
private theorem b33_4 : T 33 36 10 4 0 := (join (O2 33 36 10 4 0 63) (join (PL ⟨33,36,10,4,64,some 247,513647,[os_4_6117, os_4_6118],.marked⟩) (join (PL ⟨33,36,10,4,248,some 375,513647,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=10) (a:=4) (s0:=376) Leaves.lbank_33_4_6_376 Leaves.lbank_33_4_6_376_ok 454993 36007 Leaves.lf_33_4_6_376))))
private theorem b33_5 : T 33 36 11 5 0 := (join (O2 33 36 11 5 0 55) (join (PL ⟨33,36,11,5,56,some 231,642059,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨33,36,11,5,232,some 520,642059,[os_5_2574, os_5_5539],.marked⟩) (L0 (e0:=33) (e1:=36) (c:=11) (a:=5) (s0:=521) Leaves.lbank_33_5_6_521 Leaves.lbank_33_5_6_521_ok 442190 48810 Leaves.lf_33_5_6_521))))
private theorem b37_1 : T 37 40 11 1 0 := (join (PL ⟨37,40,11,1,0,some 145,128411,[],.affine⟩) (L0 (e0:=37) (e1:=40) (c:=11) (a:=1) (s0:=146) Leaves.lbank_37_1_10_146 Leaves.lbank_37_1_10_146_ok 473845 17155 Leaves.lf_37_1_10_146))
private theorem b37_2 : T 37 40 12 2 0 := (join (O2 37 40 12 2 0 80) (join (PL ⟨37,40,12,2,81,some 180,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=12) (a:=2) (s0:=181) Leaves.lbank_37_2_10_181 Leaves.lbank_37_2_10_181_ok 469178 21822 Leaves.lf_37_2_10_181)))
private theorem b37_3 : T 37 40 13 3 0 := (join (O2 37 40 13 3 0 75) (join (PL ⟨37,40,13,3,76,some 194,385235,[os_3_1659, os_3_4305],.marked⟩) (join (PL ⟨37,40,13,3,195,some 216,385235,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=13) (a:=3) (s0:=217) Leaves.lbank_37_3_10_217 Leaves.lbank_37_3_10_217_ok 462654 28346 Leaves.lf_37_3_10_217))))
private theorem b37_4 : T 37 40 14 4 0 := (join (O2 37 40 14 4 0 63) (join (PL ⟨37,40,14,4,64,some 187,513647,[os_4_6117, os_4_6118],.marked⟩) (join (PL ⟨37,40,14,4,188,some 262,513647,[os_4_4418, os_4_1005],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=14) (a:=4) (s0:=263) Leaves.lbank_37_4_10_263 Leaves.lbank_37_4_10_263_ok 450933 40067 Leaves.lf_37_4_10_263))))
private theorem b37_5 : T 37 40 15 5 0 := (join (O2 37 40 15 5 0 55) (join (PL ⟨37,40,15,5,56,some 173,642059,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨37,40,15,5,174,some 372,642059,[os_5_5067, os_5_5806],.marked⟩) (L0 (e0:=37) (e1:=40) (c:=15) (a:=5) (s0:=373) Leaves.lbank_37_5_10_373 Leaves.lbank_37_5_10_373_ok 437715 53285 Leaves.lf_37_5_10_373))))
private theorem b41_1 : T 41 43 14 1 0 := (join (PL ⟨41,43,14,1,0,some 123,128411,[],.affine⟩) (L0 (e0:=41) (e1:=43) (c:=14) (a:=1) (s0:=124) Leaves.lbank_41_1_13_124 Leaves.lbank_41_1_13_124_ok 473608 17392 Leaves.lf_41_1_13_124))
private theorem b41_2 : T 41 43 15 2 0 := (join (O2 41 43 15 2 0 80) (join (PL ⟨41,43,15,2,81,some 140,256823,[os_2_496, os_2_4725],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=15) (a:=2) (s0:=141) Leaves.lbank_41_2_13_141 Leaves.lbank_41_2_13_141_ok 468685 22315 Leaves.lf_41_2_13_141)))
private theorem b41_3 : T 41 43 16 3 0 := (join (O2 41 43 16 3 0 71) (join (PL ⟨41,43,16,3,72,some 169,385235,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=16) (a:=3) (s0:=170) Leaves.lbank_41_3_13_170 Leaves.lbank_41_3_13_170_ok 460010 30990 Leaves.lf_41_3_13_170)))
private theorem b41_4 : T 41 43 17 4 0 := (join (O2 41 43 17 4 0 59) (join (PL ⟨41,43,17,4,60,some 205,513647,[],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=17) (a:=4) (s0:=206) Leaves.lbank_41_4_13_206 Leaves.lbank_41_4_13_206_ok 448857 42143 Leaves.lf_41_4_13_206)))
private theorem b41_5 : T 41 43 18 5 0 := (join (O2 41 43 18 5 0 52) (join (PL ⟨41,43,18,5,53,some 113,642059,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨41,43,18,5,114,some 257,642059,[os_5_2317, os_5_1315],.marked⟩) (L0 (e0:=41) (e1:=43) (c:=18) (a:=5) (s0:=258) Leaves.lbank_41_5_13_258 Leaves.lbank_41_5_13_258_ok 434793 56207 Leaves.lf_41_5_13_258))))
private theorem b44_1 : T 44 46 17 1 0 := (join (PL ⟨44,46,17,1,0,some 121,128411,[],.affine⟩) (L0 (e0:=44) (e1:=46) (c:=17) (a:=1) (s0:=122) Leaves.lbank_44_1_16_122 Leaves.lbank_44_1_16_122_ok 472640 18360 Leaves.lf_44_1_16_122))
private theorem b44_2 : T 44 46 18 2 0 := (join (O2 44 46 18 2 0 80) (join (PL ⟨44,46,18,2,81,some 120,256823,[os_2_496, os_2_4725],.marked⟩) (join (PL ⟨44,46,18,2,121,some 140,256823,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=18) (a:=2) (s0:=141) Leaves.lbank_44_2_16_141 Leaves.lbank_44_2_16_141_ok 466550 24450 Leaves.lf_44_2_16_141))))
private theorem b44_3 : T 44 46 19 3 0 := (join (O2 44 46 19 3 0 66) (join (PL ⟨44,46,19,3,67,some 169,385235,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=19) (a:=3) (s0:=170) Leaves.lbank_44_3_16_170 Leaves.lbank_44_3_16_170_ok 456918 34082 Leaves.lf_44_3_16_170)))
private theorem b44_4 : T 44 46 20 4 0 := (join (O2 44 46 20 4 0 55) (join (PL ⟨44,46,20,4,56,some 205,513647,[],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=20) (a:=4) (s0:=206) Leaves.lbank_44_4_16_206 Leaves.lbank_44_4_16_206_ok 445781 45219 Leaves.lf_44_4_16_206)))
private theorem b44_5 : T 44 46 21 5 0 := (join (O2 44 46 21 5 0 48) (join (PL ⟨44,46,21,5,49,some 80,642059,[],.marked⟩) (join (PL ⟨44,46,21,5,81,some 187,642059,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨44,46,21,5,188,some 257,642059,[os_5_5973, os_5_1575],.marked⟩) (L0 (e0:=44) (e1:=46) (c:=21) (a:=5) (s0:=258) Leaves.lbank_44_5_16_258 Leaves.lbank_44_5_16_258_ok 437863 53137 Leaves.lf_44_5_16_258)))))
private theorem b47_1 : T 47 900 18 1 0 := (join (PL ⟨47,900,18,1,0,some 98,128411,[],.affine⟩) (L0 (e0:=47) (e1:=900) (c:=18) (a:=1) (s0:=99) Leaves.lbank_47_1_17_99 Leaves.lbank_47_1_17_99_ok 471760 19240 Leaves.lf_47_1_17_99))
private theorem b47_2 : T 47 900 15 2 0 := (join (O2 47 900 15 2 0 80) (join (PL ⟨47,900,15,2,81,some 99,256823,[os_2_496, os_2_4725],.surface⟩) (join (PL ⟨47,900,15,2,100,some 100,256823,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=47) (e1:=900) (c:=15) (a:=2) (s0:=101) Leaves.lbank_47_2_13_101 Leaves.lbank_47_2_13_101_ok 470399 20601 Leaves.lf_47_2_13_101))))
private theorem b47_3 : T 47 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=60) (join (O2 47 59 12 3 0 76) (join (PL ⟨47,59,12,3,77,some 104,385235,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=12) (a:=3) (s0:=105) Leaves.lbank_47_3_9_105 Leaves.lbank_47_3_9_105_ok 470129 20871 Leaves.lf_47_3_9_105))) (join (O2 60 900 12 3 0 74) (L0 (e0:=60) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_60_3_9_75 Leaves.lbank_60_3_9_75_ok 477889 13111 Leaves.lf_60_3_9_75)))
private theorem b47_4 : T 47 59 9 4 0 := (join (O2 47 59 9 4 0 63) (join (PL ⟨47,59,9,4,64,some 104,513647,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=9) (a:=4) (s0:=105) Leaves.lbank_47_4_5_105 Leaves.lbank_47_4_5_105_ok 470432 20568 Leaves.lf_47_4_5_105)))
private theorem b60_4 : T 60 69 9 4 0 := (join (O2 60 69 9 4 0 63) (join (PL ⟨60,69,9,4,64,some 76,513647,[],.surface⟩) (L0 (e0:=60) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_60_4_5_77 Leaves.lbank_60_4_5_77_ok 476827 14173 Leaves.lf_60_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 63) (join (PL ⟨70,900,8,4,64,some 71,513647,[os_4_6117, os_4_6118],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=72) Leaves.lbank_70_4_4_72 Leaves.lbank_70_4_4_72_ok 477495 13505 Leaves.lf_70_4_4_72)))
private theorem b47_5 : T 47 59 8 5 0 := (join (O2 47 59 8 5 0 55) (join (PL ⟨47,59,8,5,56,some 109,642059,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=8) (a:=5) (s0:=110) Leaves.lbank_47_5_3_110 Leaves.lbank_47_5_3_110_ok 469735 21265 Leaves.lf_47_5_3_110)))
private theorem b60_5 : T 60 65 6 5 0 := (join (O2 60 65 6 5 0 55) (join (PL ⟨60,65,6,5,56,some 79,642059,[],.surface⟩) (L0 (e0:=60) (e1:=65) (c:=6) (a:=5) (s0:=80) Leaves.lbank_60_5_1_80 Leaves.lbank_60_5_1_80_ok 474605 16395 Leaves.lf_60_5_1_80)))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 55) (join (PL ⟨66,70,6,5,56,some 70,642059,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=71) Leaves.lbank_66_5_1_71 Leaves.lbank_66_5_1_71_ok 475211 15789 Leaves.lf_66_5_1_71)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 55) (join (PL ⟨71,75,6,5,56,some 69,642059,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=70) Leaves.lbank_71_5_1_70 Leaves.lbank_71_5_1_70_ok 475561 15439 Leaves.lf_71_5_1_70)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 55) (join (PL ⟨76,80,6,5,56,some 64,642059,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=65) Leaves.lbank_76_5_1_65 Leaves.lbank_76_5_1_65_ok 475839 15161 Leaves.lf_76_5_1_65)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 55) (join (PL ⟨81,99,6,5,56,some 59,642059,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=60) Leaves.lbank_81_5_1_60 Leaves.lbank_81_5_1_60_ok 475988 15012 Leaves.lf_81_5_1_60)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 54) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=55) Leaves.lbank_100_5_1_55 Leaves.lbank_100_5_1_55_ok 476628 14372 Leaves.lf_100_5_1_55))
private theorem b47_6 : T 47 59 7 6 0 := (join (O2 47 59 7 6 0 50) (join (PL ⟨47,59,7,6,51,some 112,770471,[],.marked⟩) (L0 (e0:=47) (e1:=59) (c:=7) (a:=6) (s0:=113) Leaves.lbank_47_6_1_113 Leaves.lbank_47_6_1_113_ok 467873 23127 Leaves.lf_47_6_1_113)))
theorem catalogue : Catalogue book_59 mWidY_59 mDeg_59 where
  p30_1 := b30_1
  p30_2 := b30_2
  p30_3 := b30_3
  p30_4 := b30_4
  p30_5 := b30_5
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
  p37_1 := b37_1
  p37_2 := b37_2
  p37_3 := b37_3
  p37_4 := b37_4
  p37_5 := b37_5
  p41_1 := b41_1
  p41_2 := b41_2
  p41_3 := b41_3
  p41_4 := b41_4
  p41_5 := b41_5
  p44_1 := b44_1
  p44_2 := b44_2
  p44_3 := b44_3
  p44_4 := b44_4
  p44_5 := b44_5
  p47_1 := b47_1
  p47_2 := b47_2
  p47_3 := b47_3
  p47_4 := b47_4
  p60_4 := b60_4
  p70_4 := b70_4
  p47_5 := b47_5
  p60_5 := b60_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p47_6 := b47_6
end Book_59
end
end Koala6978.Mid80.Books
