import ProximityPrize.SubmissionLower.OrdAxis2407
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

def book_5 : Book := ⟨155855699873736862, 9851, 5000000000000, 1490000000000⟩
abbrev mWidY_5 : ℕ := 6210
abbrev mDeg_5 : ℕ := 900

namespace Book_5
private abbrev T := Tail env 2407 2599 target book_5 mWidY_5 mDeg_5
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_5 mWidY_5 mDeg_5 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_5 mWidY_5 mDeg_5 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_5 mWidY_5 mDeg_5 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_5 mWidY_5 mDeg_5 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_5 mWidY_5 mDeg_5 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 62,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=117) (PL ⟨34,37,9,2,63,some 116,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,117,some 136,256903,[os_2_991141],.marked⟩)) (join (PL ⟨34,37,9,2,137,some 162,256903,[os_2_991141],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163))))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=111) (PL ⟨34,37,9,3,56,some 110,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,111,some 118,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,119,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=147) (PL ⟨34,37,9,4,56,some 146,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,147,some 171,513807,[os_4_1405, os_4_4275],.marked⟩)) (join (PL ⟨34,37,9,4,172,some 216,513807,[os_4_6031, os_4_1755],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 50) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=147) (PL ⟨34,37,9,5,51,some 146,642259,[os_5_6306, os_5_6305],.marked⟩) (PL ⟨34,37,9,5,147,some 166,642259,[os_5_3277, os_5_1810],.marked⟩)) (join (PL ⟨34,37,9,5,167,some 270,642259,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 61,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=97) (PL ⟨38,41,13,2,62,some 96,256903,[os_2_250, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,97,some 100,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,101,some 144,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=82) (PL ⟨38,41,13,3,56,some 81,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,82,some 86,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨38,41,13,3,87,some 162,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=112) (PL ⟨38,41,13,4,56,some 111,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,112,some 129,513807,[os_4_2267, os_4_1605],.marked⟩)) (join (PL ⟨38,41,13,4,130,some 180,513807,[os_4_1149, os_4_4526],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 50) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=110) (PL ⟨38,41,13,5,51,some 109,642259,[os_5_6306, os_5_6305],.marked⟩) (PL ⟨38,41,13,5,110,some 125,642259,[os_5_1495, os_5_1315],.marked⟩)) (join (PL ⟨38,41,13,5,126,some 180,642259,[os_5_2093, os_5_3515],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181))))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 61,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=92) (PL ⟨42,44,16,2,62,some 91,256903,[os_2_250, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,92,some 94,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,95,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨42,44,16,3,56,some 65,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨42,44,16,3,66,some 66,385355,[os_3_895, os_3_2778],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=119) (PL ⟨42,44,16,3,67,some 118,385355,[os_3_4167, os_3_4112],.marked⟩) (PL ⟨42,44,16,3,119,some 126,385355,[os_3_99971],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=87) (PL ⟨42,44,16,4,56,some 86,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,87,some 102,513807,[os_4_1864, os_4_2386],.marked⟩)) (join (PL ⟨42,44,16,4,103,some 126,513807,[os_4_1475, os_4_2349],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 49) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=80) (PL ⟨42,44,16,5,50,some 79,642259,[os_5_6303, os_5_6304],.marked⟩) (PL ⟨42,44,16,5,80,some 92,642259,[os_5_2474, os_5_1302],.marked⟩)) (join (PL ⟨42,44,16,5,93,some 126,642259,[os_5_1471, os_5_725],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127))))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨45,900,15,2,56,some 64,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,65,some 67,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=78) (PL ⟨45,900,15,2,68,some 77,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨45,900,15,2,78,some 79,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=95) (PL ⟨45,900,15,2,80,some 94,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,95,some 96,256903,[os_2_41, os_2_87],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=115) (PL ⟨45,900,15,2,97,some 114,256903,[os_2_41, os_2_87],.marked⟩) (PL ⟨45,900,15,2,115,some 117,256903,[os_2_991141],.marked⟩)) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118))))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨45,57,12,3,56,some 66,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,67,some 67,385355,[os_3_4167, os_3_4112],.surface⟩)) (join (PL ⟨45,57,12,3,68,some 83,385355,[os_3_4167, os_3_4305],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=98) (PL ⟨45,57,12,3,84,some 97,385355,[os_3_2158, os_3_345],.marked⟩) (PL ⟨45,57,12,3,98,some 104,385355,[os_3_99971],.marked⟩)) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=58) (PL ⟨58,900,12,3,56,some 57,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,58,some 58,385355,[os_3_1526, os_3_2996],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨58,900,12,3,59,some 62,385355,[os_3_3185, os_3_9059],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨58,900,12,3,63,some 64,385355,[os_3_4400, os_3_692],.surface⟩) (PL ⟨58,900,12,3,65,some 65,385355,[os_3_895, os_3_2778],.surface⟩))) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨58,900,12,3,66,some 69,385355,[os_3_895, os_3_2778],.surface⟩) (PL ⟨58,900,12,3,70,some 71,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,72,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (PL ⟨45,57,9,4,56,some 60,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,61,some 63,513807,[os_4_6117, os_4_99601],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨45,57,9,4,64,some 67,513807,[os_4_6117, os_4_6118],.surface⟩) (PL ⟨45,57,9,4,68,some 69,513807,[os_4_5692, os_4_911],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=82) (PL ⟨45,57,9,4,70,some 81,513807,[os_4_615, os_4_1962],.marked⟩) (PL ⟨45,57,9,4,82,some 90,513807,[os_4_1864, os_4_2386],.marked⟩)) (join (PL ⟨45,57,9,4,91,some 101,513807,[os_4_1864, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))))
private theorem b58_4 : T 58 69 9 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=60) (join (O2 58 59 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨58,59,9,4,56,some 59,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,59,9,4,60,some 76,513807,[os_4_6108, os_4_99601],.marked⟩)) (L0 (e0:=58) (e1:=59) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77))) (join (O2 60 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=59) (PL ⟨60,69,9,4,56,some 58,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨60,69,9,4,59,some 71,513807,[os_4_6108, os_4_99591],.surface⟩)) (L0 (e0:=60) (e1:=69) (c:=9) (a:=4) (s0:=72) Leaves.lbank_60_4_5_72 Leaves.lbank_60_4_5_72_ok 477094 13906 Leaves.lf_60_4_5_72))))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=51) (join (O2 45 50 8 5 0 50) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=59) (PL ⟨45,50,8,5,51,some 58,642259,[os_5_6306, os_5_6305],.marked⟩) (PL ⟨45,50,8,5,59,some 68,642259,[os_5_2171, os_5_4320],.marked⟩)) (join (PL ⟨45,50,8,5,69,some 104,642259,[os_5_1062, os_5_5933],.marked⟩) (L0 (e0:=45) (e1:=50) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105)))) (join (O2 51 57 8 5 0 50) (join (PL ⟨51,57,8,5,51,some 84,642259,[],.marked⟩) (L0 (e0:=51) (e1:=57) (c:=8) (a:=5) (s0:=85) Leaves.lbank_51_5_3_85 Leaves.lbank_51_5_3_85_ok 473486 17514 Leaves.lf_51_5_3_85))))
private theorem b58_5 : T 58 65 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=64) (join (O2 58 63 6 5 0 50) (join (PL ⟨58,63,6,5,51,some 60,642259,[],.surface⟩) (join (PL ⟨58,63,6,5,61,some 74,642259,[],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75)))) (join (O2 64 65 6 5 0 50) (join (PL ⟨64,65,6,5,51,some 60,642259,[],.surface⟩) (join (PL ⟨64,65,6,5,61,some 64,642259,[],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=6) (a:=5) (s0:=65) Leaves.lbank_64_5_1_65 Leaves.lbank_64_5_1_65_ok 475000 16000 Leaves.lf_64_5_1_65)))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 50) (join (PL ⟨66,70,6,5,51,some 59,642259,[],.surface⟩) (join (PL ⟨66,70,6,5,60,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65))))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 50) (join (PL ⟨71,75,6,5,51,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 50) (join (PL ⟨76,80,6,5,51,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 50) (join (PL ⟨81,99,6,5,51,some 54,642259,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 44) (join (PLA ⟨45,57,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_5 mWidY_5 mDeg_5 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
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

def book_11 : Book := ⟨148953207114841342, 10211, 5000000000000, 1490000000000⟩
abbrev mWidY_11 : ℕ := 6570
abbrev mDeg_11 : ℕ := 900

namespace Book_11
private abbrev T := Tail env 2407 2599 target book_11 mWidY_11 mDeg_11
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_11 mWidY_11 mDeg_11 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_11 mWidY_11 mDeg_11 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_11 mWidY_11 mDeg_11 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_11 mWidY_11 mDeg_11 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_11 mWidY_11 mDeg_11 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 63,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=126) (PL ⟨34,37,9,2,64,some 125,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,126,some 146,256903,[os_2_991141],.marked⟩)) (join (PL ⟨34,37,9,2,147,some 162,256903,[os_2_991141],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163))))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=120) (PL ⟨34,37,9,3,56,some 119,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,120,some 127,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,128,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=158) (PL ⟨34,37,9,4,56,some 157,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,158,some 183,513807,[os_4_3629, os_4_741],.marked⟩)) (join (PL ⟨34,37,9,4,184,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 51) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=167) (PL ⟨34,37,9,5,52,some 166,642259,[os_5_6306, os_5_6307],.marked⟩) (PL ⟨34,37,9,5,167,some 192,642259,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨34,37,9,5,193,some 270,642259,[os_5_5973, os_5_836],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 63,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=100) (PL ⟨38,41,13,2,64,some 99,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,100,some 108,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,109,some 144,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=89) (PL ⟨38,41,13,3,56,some 88,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,89,some 93,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨38,41,13,3,94,some 162,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=120) (PL ⟨38,41,13,4,56,some 119,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,120,some 139,513807,[os_4_2267, os_4_1605],.marked⟩)) (join (PL ⟨38,41,13,4,140,some 180,513807,[os_4_1870, os_4_5866],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 51) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=126) (PL ⟨38,41,13,5,52,some 125,642259,[os_5_6306, os_5_6307],.marked⟩) (PL ⟨38,41,13,5,126,some 146,642259,[os_5_2093, os_5_3515],.marked⟩)) (join (PL ⟨38,41,13,5,147,some 180,642259,[os_5_3277, os_5_1810],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181))))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 62,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=95) (PL ⟨42,44,16,2,63,some 94,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,95,some 97,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,98,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨42,44,16,3,56,some 67,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨42,44,16,3,68,some 70,385355,[os_3_4167, os_3_4305],.marked⟩)) (join (PL ⟨42,44,16,3,71,some 126,385355,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=95) (PL ⟨42,44,16,4,56,some 94,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,95,some 110,513807,[os_4_1475, os_4_1627],.marked⟩)) (join (PL ⟨42,44,16,4,111,some 126,513807,[os_4_2267, os_4_1605],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 50) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=95) (PL ⟨42,44,16,5,51,some 94,642259,[os_5_6306, os_5_6305],.marked⟩) (PL ⟨42,44,16,5,95,some 108,642259,[os_5_1413, os_5_3173],.marked⟩)) (join (PL ⟨42,44,16,5,109,some 126,642259,[os_5_1495, os_5_1315],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127))))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨45,900,15,2,56,some 66,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,67,some 69,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=80) (PL ⟨45,900,15,2,70,some 79,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨45,900,15,2,80,some 82,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=97) (PL ⟨45,900,15,2,83,some 96,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,97,some 99,256903,[os_2_41, os_2_87],.surface⟩)) (join (PL ⟨45,900,15,2,100,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118))))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (PL ⟨45,57,12,3,56,some 69,385355,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨45,57,12,3,70,some 85,385355,[os_3_1659, os_3_4305],.surface⟩) (join (PL ⟨45,57,12,3,86,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨58,900,12,3,56,some 59,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,60,some 60,385355,[os_3_3185, os_3_9059],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨58,900,12,3,61,some 66,385355,[os_3_4400, os_3_692],.surface⟩) (PL ⟨58,900,12,3,67,some 69,385355,[os_3_4167, os_3_4112],.surface⟩)) (join (PL ⟨58,900,12,3,70,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨45,57,9,4,56,some 62,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,63,some 65,513807,[os_4_6117, os_4_6118],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨45,57,9,4,66,some 69,513807,[os_4_6117, os_4_6118],.surface⟩) (PL ⟨45,57,9,4,70,some 74,513807,[os_4_615, os_4_1962],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=95) (PL ⟨45,57,9,4,75,some 94,513807,[os_4_5374, os_4_1117],.marked⟩) (PL ⟨45,57,9,4,95,some 101,513807,[os_4_1475, os_4_1627],.marked⟩)) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102)))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (PL ⟨58,69,9,4,56,some 60,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,61,some 76,513807,[os_4_6117, os_4_99601],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 51) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨45,57,8,5,52,some 53,642259,[os_5_6306, os_5_6307],.surface⟩) (PL ⟨45,57,8,5,54,some 56,642259,[os_5_6309, os_5_6310],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨45,57,8,5,57,some 62,642259,[os_5_6312, os_5_99571],.marked⟩) (PL ⟨45,57,8,5,63,some 66,642259,[os_5_5910, os_5_3916],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=91) (PL ⟨45,57,8,5,67,some 90,642259,[os_5_3663, os_5_5933],.marked⟩) (PL ⟨45,57,8,5,91,some 99,642259,[os_5_316, os_5_725],.marked⟩)) (join (PL ⟨45,57,8,5,100,some 104,642259,[os_5_232, os_5_3173],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))))
private theorem b58_5 : T 58 65 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=60) (join (O2 58 59 6 5 0 51) (join (PL ⟨58,59,6,5,52,some 74,642259,[],.marked⟩) (L0 (e0:=58) (e1:=59) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))) (join (O2 60 65 6 5 0 51) (join (PL ⟨60,65,6,5,52,some 63,642259,[],.surface⟩) (join (PL ⟨60,65,6,5,64,some 69,642259,[],.surface⟩) (L0 (e0:=60) (e1:=65) (c:=6) (a:=5) (s0:=70) Leaves.lbank_60_5_1_70 Leaves.lbank_60_5_1_70_ok 474672 16328 Leaves.lf_60_5_1_70)))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 51) (join (PL ⟨66,70,6,5,52,some 62,642259,[],.surface⟩) (join (PL ⟨66,70,6,5,63,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65))))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 51) (join (PL ⟨71,75,6,5,52,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 51) (join (PL ⟨76,80,6,5,52,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 51) (join (PL ⟨81,99,6,5,52,some 54,642259,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 46) (join (PLA ⟨45,57,7,6,47,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_11 mWidY_11 mDeg_11 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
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

def book_17 : Book := ⟨142951873132801626, 10524, 5000000000000, 1490000000000⟩
abbrev mWidY_17 : ℕ := 6883
abbrev mDeg_17 : ℕ := 900

namespace Book_17
private abbrev T := Tail env 2407 2599 target book_17 mWidY_17 mDeg_17
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_17 mWidY_17 mDeg_17 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_17 mWidY_17 mDeg_17 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_17 mWidY_17 mDeg_17 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_17 mWidY_17 mDeg_17 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_17 mWidY_17 mDeg_17 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=133) (PL ⟨34,37,9,2,65,some 132,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,133,some 154,256903,[os_2_991141],.marked⟩)) (join (PL ⟨34,37,9,2,155,some 162,256903,[os_2_991141],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163))))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=127) (PL ⟨34,37,9,3,56,some 126,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,127,some 135,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,136,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=167) (PL ⟨34,37,9,4,56,some 166,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,167,some 193,513807,[os_4_6031, os_4_1480],.marked⟩)) (join (PL ⟨34,37,9,4,194,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 53) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=195) (PL ⟨34,37,9,5,54,some 194,642259,[os_5_6309, os_5_6310],.marked⟩) (PL ⟨34,37,9,5,195,some 221,642259,[os_5_5973, os_5_836],.marked⟩)) (join (PL ⟨34,37,9,5,222,some 270,642259,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=102) (PL ⟨38,41,13,2,65,some 101,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,102,some 115,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,116,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=95) (PL ⟨38,41,13,3,56,some 94,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,95,some 100,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨38,41,13,3,101,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=128) (PL ⟨38,41,13,4,56,some 127,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,128,some 148,513807,[os_4_1149, os_4_4526],.marked⟩)) (join (PL ⟨38,41,13,4,149,some 180,513807,[os_4_1405, os_4_1336],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 53) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=149) (PL ⟨38,41,13,5,54,some 148,642259,[os_5_6309, os_5_6310],.marked⟩) (PL ⟨38,41,13,5,149,some 170,642259,[os_5_3277, os_5_1810],.marked⟩)) (join (PL ⟨38,41,13,5,171,some 180,642259,[os_5_5067, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181))))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 63,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=97) (PL ⟨42,44,16,2,64,some 96,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,97,some 99,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,100,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨42,44,16,3,56,some 72,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,73,some 76,385355,[os_3_1659, os_3_4305],.marked⟩)) (join (PL ⟨42,44,16,3,77,some 126,385355,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=101) (PL ⟨42,44,16,4,56,some 100,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,101,some 117,513807,[os_4_1475, os_4_2349],.marked⟩)) (join (PL ⟨42,44,16,4,118,some 126,513807,[os_4_2267, os_4_1605],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 52) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=114) (PL ⟨42,44,16,5,53,some 113,642259,[os_5_6309, os_5_6308],.marked⟩) (PL ⟨42,44,16,5,114,some 126,642259,[os_5_2317, os_5_1315],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨45,900,15,2,56,some 67,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,68,some 71,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=82) (PL ⟨45,900,15,2,72,some 81,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨45,900,15,2,82,some 84,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=100) (PL ⟨45,900,15,2,85,some 99,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,100,some 102,256903,[os_2_41, os_2_87],.surface⟩)) (join (PL ⟨45,900,15,2,103,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118))))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨45,57,12,3,56,some 70,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,71,some 71,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=88) (PL ⟨45,57,12,3,72,some 87,385355,[os_3_1659, os_3_4305],.surface⟩) (PL ⟨45,57,12,3,88,some 88,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨45,57,12,3,89,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨58,900,12,3,56,some 61,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,62,some 62,385355,[os_3_4400, os_3_692],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨58,900,12,3,63,some 68,385355,[os_3_4400, os_3_692],.surface⟩) (PL ⟨58,900,12,3,69,some 71,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,72,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨45,57,9,4,56,some 63,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,64,some 66,513807,[os_4_6117, os_4_6118],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=90) (PL ⟨45,57,9,4,67,some 89,513807,[os_4_5692, os_4_911],.marked⟩) (PL ⟨45,57,9,4,90,some 94,513807,[os_4_1864, os_4_2386],.marked⟩)) (join (PL ⟨45,57,9,4,95,some 101,513807,[os_4_1475, os_4_1627],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102)))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨58,69,9,4,56,some 62,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,63,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 53) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=58) (PL ⟨45,57,8,5,54,some 57,642259,[os_5_6309, os_5_6310],.surface⟩) (PL ⟨45,57,8,5,58,some 64,642259,[os_5_6312, os_5_4320],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=83) (PL ⟨45,57,8,5,65,some 82,642259,[os_5_4707, os_5_3916],.marked⟩) (PL ⟨45,57,8,5,83,some 90,642259,[os_5_5212, os_5_725],.marked⟩)) (join (PL ⟨45,57,8,5,91,some 104,642259,[os_5_316, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105)))))
private theorem b58_5 : T 58 65 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=64) (join (O2 58 63 6 5 0 53) (join (PL ⟨58,63,6,5,54,some 65,642259,[],.surface⟩) (join (PL ⟨58,63,6,5,66,some 74,642259,[],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75)))) (join (O2 64 65 6 5 0 53) (join (PL ⟨64,65,6,5,54,some 64,642259,[],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=6) (a:=5) (s0:=65) Leaves.lbank_64_5_1_65 Leaves.lbank_64_5_1_65_ok 475000 16000 Leaves.lf_64_5_1_65))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 53) (join (PL ⟨66,70,6,5,54,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 53) (join (PL ⟨71,75,6,5,54,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 53) (join (PL ⟨76,80,6,5,54,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 53) (join (PL ⟨81,99,6,5,54,some 54,642259,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 47) (join (PLA ⟨45,57,7,6,48,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_17 mWidY_17 mDeg_17 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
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

def book_23 : Book := ⟨138599467976498062, 10751, 5000000000000, 1490000000000⟩
abbrev mWidY_23 : ℕ := 7110
abbrev mDeg_23 : ℕ := 900

namespace Book_23
private abbrev T := Tail env 2407 2599 target book_23 mWidY_23 mDeg_23
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_23 mWidY_23 mDeg_23 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_23 mWidY_23 mDeg_23 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_23 mWidY_23 mDeg_23 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_23) (mWidY := mWidY_23) (g := mDeg_23) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_23 mWidY_23 mDeg_23 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_23 mWidY_23 mDeg_23 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_23) (mWidY := mWidY_23) (g := mDeg_23) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=139) (PL ⟨34,37,9,2,66,some 138,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,139,some 161,256903,[os_2_991141],.marked⟩)) (join (PL ⟨34,37,9,2,162,some 162,256903,[os_2_991141],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163))))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=133) (PL ⟨34,37,9,3,56,some 132,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,133,some 141,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,142,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=174) (PL ⟨34,37,9,4,56,some 173,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,174,some 201,513807,[os_4_6031, os_4_3749],.marked⟩)) (join (PL ⟨34,37,9,4,202,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=214) (PL ⟨34,37,9,5,55,some 213,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨34,37,9,5,214,some 241,642259,[os_5_2724, os_5_2049],.marked⟩)) (join (PL ⟨34,37,9,5,242,some 270,642259,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=104) (PL ⟨38,41,13,2,65,some 103,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,104,some 120,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,121,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=99) (PL ⟨38,41,13,3,56,some 98,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,99,some 104,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,105,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=133) (PL ⟨38,41,13,4,56,some 132,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,133,some 154,513807,[os_4_1149, os_4_5866],.marked⟩)) (join (PL ⟨38,41,13,4,155,some 180,513807,[os_4_3629, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=164) (PL ⟨38,41,13,5,55,some 163,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨38,41,13,5,164,some 180,642259,[os_5_3277, os_5_6079],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=99) (PL ⟨42,44,16,2,65,some 98,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,99,some 101,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,102,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=77) (PL ⟨42,44,16,3,56,some 76,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,77,some 80,385355,[os_3_1659, os_3_4305],.marked⟩)) (join (PL ⟨42,44,16,3,81,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=105) (PL ⟨42,44,16,4,56,some 104,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,105,some 122,513807,[os_4_1475, os_4_2349],.marked⟩)) (join (PL ⟨42,44,16,4,123,some 126,513807,[os_4_1149, os_4_4526],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 52) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=119) (PL ⟨42,44,16,5,53,some 118,642259,[os_5_6309, os_5_6308],.marked⟩) (PL ⟨42,44,16,5,119,some 126,642259,[os_5_1202, os_5_3053],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨45,900,15,2,56,some 69,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,70,some 72,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=89) (PL ⟨45,900,15,2,73,some 88,256903,[os_2_4186, os_2_3221],.surface⟩) (PL ⟨45,900,15,2,89,some 91,256903,[os_2_496, os_2_4725],.surface⟩)) (join (PL ⟨45,900,15,2,92,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨45,57,12,3,56,some 72,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,73,some 73,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨45,57,12,3,74,some 89,385355,[os_3_1659, os_3_4305],.surface⟩) (join (PL ⟨45,57,12,3,90,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨58,900,12,3,56,some 62,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,63,some 63,385355,[os_3_4400, os_3_692],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (PL ⟨58,900,12,3,64,some 71,385355,[os_3_4400, os_3_2355],.surface⟩) (PL ⟨58,900,12,3,72,some 73,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,74,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨45,57,9,4,56,some 64,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,65,some 68,513807,[os_4_6117, os_4_6118],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=94) (PL ⟨45,57,9,4,69,some 93,513807,[os_4_615, os_4_911],.marked⟩) (PL ⟨45,57,9,4,94,some 99,513807,[os_4_1475, os_4_1627],.marked⟩)) (join (PL ⟨45,57,9,4,100,some 101,513807,[os_4_1475, os_4_2349],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102)))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨58,69,9,4,56,some 63,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,64,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨45,57,8,5,55,some 62,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨45,57,8,5,63,some 72,642259,[os_5_5910, os_5_3916],.marked⟩)) (join (PL ⟨45,57,8,5,73,some 104,642259,[os_5_6046, os_5_5919],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=64) (join (O2 58 63 6 5 0 54) (join (PL ⟨58,63,6,5,55,some 74,642259,[],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))) (join (O2 64 65 6 5 0 54) (join (PL ⟨64,65,6,5,55,some 64,642259,[],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=6) (a:=5) (s0:=65) Leaves.lbank_64_5_1_65 Leaves.lbank_64_5_1_65_ok 475000 16000 Leaves.lf_64_5_1_65))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 54) (join (PL ⟨66,70,6,5,55,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 54) (join (PL ⟨71,75,6,5,55,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 54) (join (PL ⟨76,80,6,5,55,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 54) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 48) (join (PLA ⟨45,57,7,6,49,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_23 mWidY_23 mDeg_23 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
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

def book_29 : Book := ⟨135148221597050302, 10931, 5000000000000, 1490000000000⟩
abbrev mWidY_29 : ℕ := 7290
abbrev mDeg_29 : ℕ := 900

namespace Book_29
private abbrev T := Tail env 2407 2599 target book_29 mWidY_29 mDeg_29
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_29 mWidY_29 mDeg_29 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_29 mWidY_29 mDeg_29 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_29 mWidY_29 mDeg_29 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_29 mWidY_29 mDeg_29 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_29 mWidY_29 mDeg_29 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_29) (mWidY := mWidY_29) (g := mDeg_29) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_29 mWidY_29 mDeg_29 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_29 mWidY_29 mDeg_29 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_29) (mWidY := mWidY_29) (g := mDeg_29) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=143) (PL ⟨34,37,9,2,67,some 142,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,143,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=137) (PL ⟨34,37,9,3,56,some 136,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,137,some 146,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,147,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=179) (PL ⟨34,37,9,4,56,some 178,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,179,some 207,513807,[os_4_4418, os_4_3749],.marked⟩)) (join (PL ⟨34,37,9,4,208,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=220) (PL ⟨34,37,9,5,55,some 219,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨34,37,9,5,220,some 248,642259,[os_5_2574, os_5_2049],.marked⟩)) (join (PL ⟨34,37,9,5,249,some 270,642259,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=106) (PL ⟨38,41,13,2,66,some 105,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,106,some 124,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,125,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=102) (PL ⟨38,41,13,3,56,some 101,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,102,some 108,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,109,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=137) (PL ⟨38,41,13,4,56,some 136,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,137,some 159,513807,[os_4_1149, os_4_5866],.marked⟩)) (join (PL ⟨38,41,13,4,160,some 180,513807,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=169) (PL ⟨38,41,13,5,55,some 168,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨38,41,13,5,169,some 180,642259,[os_5_3277, os_5_6079],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=100) (PL ⟨42,44,16,2,65,some 99,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,100,some 103,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,104,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=79) (PL ⟨42,44,16,3,56,some 78,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,79,some 83,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,84,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=109) (PL ⟨42,44,16,4,56,some 108,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,109,some 126,513807,[os_4_2267, os_4_2349],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 53) (join (PL ⟨42,44,16,5,54,some 126,642259,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨45,900,15,2,56,some 70,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,71,some 73,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=102) (PL ⟨45,900,15,2,74,some 101,256903,[os_2_4186, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,102,some 102,256903,[os_2_41, os_2_87],.surface⟩)) (join (PL ⟨45,900,15,2,103,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (PL ⟨45,57,12,3,56,some 73,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,74,some 74,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨45,57,12,3,75,some 90,385355,[os_3_1659, os_3_4305],.surface⟩) (join (PL ⟨45,57,12,3,91,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨58,900,12,3,56,some 63,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,64,some 64,385355,[os_3_4400, os_3_2355],.surface⟩)) (join (PL ⟨58,900,12,3,65,some 74,385355,[os_3_895, os_3_2778],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨45,57,9,4,56,some 65,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,66,some 69,513807,[os_4_6117, os_4_6118],.surface⟩)) (join (PL ⟨45,57,9,4,70,some 101,513807,[os_4_615, os_4_1962],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨58,69,9,4,56,some 64,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,65,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨45,57,8,5,55,some 65,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨45,57,8,5,66,some 75,642259,[os_5_4707, os_5_5933],.marked⟩)) (join (PL ⟨45,57,8,5,76,some 104,642259,[os_5_6046, os_5_5919],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 54) (join (PL ⟨58,65,6,5,55,some 68,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,69,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 54) (join (PL ⟨66,70,6,5,55,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 54) (join (PL ⟨71,75,6,5,55,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 54) (join (PL ⟨76,80,6,5,55,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 54) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 49) (join (PLA ⟨45,57,7,6,50,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_29 mWidY_29 mDeg_29 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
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

def book_35 : Book := ⟨131428544943645494, 11125, 5000000000000, 1490000000000⟩
abbrev mWidY_35 : ℕ := 7484
abbrev mDeg_35 : ℕ := 900

namespace Book_35
private abbrev T := Tail env 2407 2599 target book_35 mWidY_35 mDeg_35
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_35 mWidY_35 mDeg_35 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_35 mWidY_35 mDeg_35 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_35 mWidY_35 mDeg_35 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_35 mWidY_35 mDeg_35 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_35 mWidY_35 mDeg_35 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_35) (mWidY := mWidY_35) (g := mDeg_35) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_35 mWidY_35 mDeg_35 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_35 mWidY_35 mDeg_35 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_35) (mWidY := mWidY_35) (g := mDeg_35) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=148) (PL ⟨34,37,9,2,67,some 147,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,148,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=141) (PL ⟨34,37,9,3,56,some 140,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,141,some 151,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,152,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=185) (PL ⟨34,37,9,4,56,some 184,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,185,some 214,513807,[os_4_4418, os_4_4607],.marked⟩)) (join (PL ⟨34,37,9,4,215,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=239) (PL ⟨34,37,9,5,56,some 238,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,239,some 265,642259,[os_5_2574, os_5_2049],.marked⟩)) (join (PL ⟨34,37,9,5,266,some 270,642259,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=110) (PL ⟨38,41,13,2,66,some 109,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,110,some 128,256903,[os_2_991101],.marked⟩)) (join (PL ⟨38,41,13,2,129,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=106) (PL ⟨38,41,13,3,56,some 105,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,106,some 112,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,113,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=142) (PL ⟨38,41,13,4,56,some 141,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,142,some 164,513807,[os_4_1870, os_4_5866],.marked⟩)) (join (PL ⟨38,41,13,4,165,some 180,513807,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=102) (PL ⟨42,44,16,2,66,some 101,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,102,some 104,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,105,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=82) (PL ⟨42,44,16,3,56,some 81,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,82,some 86,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,87,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=113) (PL ⟨42,44,16,4,56,some 112,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,113,some 126,513807,[os_4_2267, os_4_1605],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 54) (join (PL ⟨42,44,16,5,55,some 126,642259,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨45,900,15,2,56,some 70,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,71,some 74,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=104) (PL ⟨45,900,15,2,75,some 103,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,104,some 106,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,107,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,57,12,3,56,some 74,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,75,some 75,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=92) (PL ⟨45,57,12,3,76,some 91,385355,[os_3_1659, os_3_4305],.surface⟩) (PL ⟨45,57,12,3,92,some 92,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨45,57,12,3,93,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨58,900,12,3,56,some 63,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,64,some 65,385355,[os_3_4400, os_3_2355],.surface⟩)) (join (PL ⟨58,900,12,3,66,some 74,385355,[os_3_895, os_3_2778],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨45,57,9,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,67,some 70,513807,[os_4_5692, os_4_911],.marked⟩)) (join (PL ⟨45,57,9,4,71,some 101,513807,[os_4_4310, os_4_1962],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨58,69,9,4,56,some 65,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,66,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨45,57,8,5,56,some 72,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,73,some 82,642259,[os_5_6046, os_5_5919],.marked⟩)) (join (PL ⟨45,57,8,5,83,some 104,642259,[os_5_5212, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 69,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,70,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 55) (join (PL ⟨66,70,6,5,56,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 55) (join (PL ⟨71,75,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 55) (join (PL ⟨76,80,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 54) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 49) (join (PLA ⟨45,57,7,6,50,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_35 mWidY_35 mDeg_35 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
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

def book_41 : Book := ⟨127555479562265230, 11327, 5000000000000, 1490000000000⟩
abbrev mWidY_41 : ℕ := 7686
abbrev mDeg_41 : ℕ := 900

namespace Book_41
private abbrev T := Tail env 2407 2599 target book_41 mWidY_41 mDeg_41
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_41 mWidY_41 mDeg_41 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_41 mWidY_41 mDeg_41 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_41 mWidY_41 mDeg_41 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_41 mWidY_41 mDeg_41 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_41 mWidY_41 mDeg_41 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_41) (mWidY := mWidY_41) (g := mDeg_41) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_41 mWidY_41 mDeg_41 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_41 mWidY_41 mDeg_41 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_41) (mWidY := mWidY_41) (g := mDeg_41) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=153) (PL ⟨34,37,9,2,68,some 152,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,153,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=146) (PL ⟨34,37,9,3,56,some 145,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,146,some 156,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,157,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=191) (PL ⟨34,37,9,4,56,some 190,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,191,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=247) (PL ⟨34,37,9,5,56,some 246,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,247,some 270,642259,[os_5_2574, os_5_2049],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=114) (PL ⟨38,41,13,2,67,some 113,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,114,some 132,256903,[os_2_991141],.marked⟩)) (join (PL ⟨38,41,13,2,133,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=110) (PL ⟨38,41,13,3,56,some 109,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,110,some 116,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,117,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=147) (PL ⟨38,41,13,4,56,some 146,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,147,some 170,513807,[os_4_1405, os_4_4275],.marked⟩)) (join (PL ⟨38,41,13,4,171,some 180,513807,[os_4_6031, os_4_1755],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=103) (PL ⟨42,44,16,2,66,some 102,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,103,some 105,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,106,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=86) (PL ⟨42,44,16,3,56,some 85,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,86,some 90,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,91,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=117) (PL ⟨42,44,16,4,56,some 116,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,117,some 126,513807,[os_4_2267, os_4_1605],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 55) (join (PL ⟨42,44,16,5,56,some 126,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (PL ⟨45,900,15,2,56,some 71,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,72,some 75,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=106) (PL ⟨45,900,15,2,76,some 105,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,106,some 108,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,109,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=76) (PL ⟨45,57,12,3,56,some 75,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,76,some 76,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=95) (PL ⟨45,57,12,3,77,some 94,385355,[os_3_1659, os_3_4305],.marked⟩) (PL ⟨45,57,12,3,95,some 96,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨45,57,12,3,97,some 104,385355,[os_3_99971],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨58,900,12,3,56,some 64,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,65,some 66,385355,[os_3_895, os_3_2778],.surface⟩)) (join (PL ⟨58,900,12,3,67,some 74,385355,[os_3_4167, os_3_4112],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨45,57,9,4,56,some 67,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,68,some 71,513807,[os_4_5692, os_4_911],.marked⟩)) (join (PL ⟨45,57,9,4,72,some 101,513807,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨58,69,9,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,67,some 76,513807,[os_4_5692, os_4_911],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=76) (PL ⟨45,57,8,5,56,some 75,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,76,some 85,642259,[os_5_6046, os_5_5919],.marked⟩)) (join (PL ⟨45,57,8,5,86,some 104,642259,[os_5_2088, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 71,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,72,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 55) (join (PL ⟨66,70,6,5,56,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 55) (join (PL ⟨71,75,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 55) (join (PL ⟨76,80,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 54) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 50) (join (PLA ⟨45,57,7,6,51,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_41 mWidY_41 mDeg_41 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
end Book_41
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

def book_47 : Book := ⟨123644066998891102, 11531, 5000000000000, 1490000000000⟩
abbrev mWidY_47 : ℕ := 7890
abbrev mDeg_47 : ℕ := 900

namespace Book_47
private abbrev T := Tail env 2407 2599 target book_47 mWidY_47 mDeg_47
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_47 mWidY_47 mDeg_47 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_47 mWidY_47 mDeg_47 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_47 mWidY_47 mDeg_47 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_47 mWidY_47 mDeg_47 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_47 mWidY_47 mDeg_47 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_47) (mWidY := mWidY_47) (g := mDeg_47) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_47 mWidY_47 mDeg_47 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_47 mWidY_47 mDeg_47 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_47) (mWidY := mWidY_47) (g := mDeg_47) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=158) (PL ⟨34,37,9,2,68,some 157,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,158,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=151) (PL ⟨34,37,9,3,56,some 150,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,151,some 161,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,162,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=197) (PL ⟨34,37,9,4,56,some 196,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,197,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=254) (PL ⟨34,37,9,5,56,some 253,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,254,some 270,642259,[os_5_2574, os_5_2049],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=118) (PL ⟨38,41,13,2,68,some 117,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,118,some 137,256903,[os_2_991141],.marked⟩)) (join (PL ⟨38,41,13,2,138,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=114) (PL ⟨38,41,13,3,56,some 113,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,114,some 120,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,121,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=152) (PL ⟨38,41,13,4,56,some 151,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,152,some 175,513807,[os_4_1405, os_4_741],.marked⟩)) (join (PL ⟨38,41,13,4,176,some 180,513807,[os_4_6031, os_4_3749],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=104) (PL ⟨42,44,16,2,67,some 103,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,104,some 107,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,108,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=89) (PL ⟨42,44,16,3,56,some 88,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,89,some 93,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,94,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=121) (PL ⟨42,44,16,4,56,some 120,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,121,some 126,513807,[os_4_1149, os_4_1605],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 55) (join (PL ⟨42,44,16,5,56,some 126,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨45,900,15,2,56,some 72,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,73,some 76,256903,[os_2_4186, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨45,900,15,2,77,some 106,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,107,some 109,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,110,some 117,256903,[os_2_991101],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=51) (join (O2 45 50 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=78) (PL ⟨45,50,12,3,56,some 77,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,50,12,3,78,some 78,385355,[os_3_1659, os_3_4305],.marked⟩)) (join (PL ⟨45,50,12,3,79,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=50) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105)))) (join (O2 51 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨51,900,12,3,56,some 65,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨51,900,12,3,66,some 67,385355,[os_3_895, os_3_2778],.surface⟩)) (join (PL ⟨51,900,12,3,68,some 84,385355,[os_3_4167, os_3_4305],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=12) (a:=3) (s0:=85) Leaves.lbank_51_3_9_85 Leaves.lbank_51_3_9_85_ok 474810 16190 Leaves.lf_51_3_9_85)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨45,57,9,4,56,some 68,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,69,some 72,513807,[os_4_615, os_4_911],.marked⟩)) (join (PL ⟨45,57,9,4,73,some 101,513807,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨58,69,9,4,56,some 67,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,68,some 76,513807,[os_4_5692, os_4_911],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=79) (PL ⟨45,57,8,5,56,some 78,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,79,some 88,642259,[os_5_2474, os_5_5915],.marked⟩)) (join (PL ⟨45,57,8,5,89,some 104,642259,[os_5_316, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 72,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,73,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 55) (join (PL ⟨66,70,6,5,56,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 55) (join (PL ⟨71,75,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 55) (join (PL ⟨76,80,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 54) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 51) (join (PLA ⟨45,57,7,6,52,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_47 mWidY_47 mDeg_47 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
end Book_47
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

def book_53 : Book := ⟨119866869572495498, 11728, 5000000000000, 1490000000000⟩
abbrev mWidY_53 : ℕ := 8087
abbrev mDeg_53 : ℕ := 900

namespace Book_53
private abbrev T := Tail env 2407 2599 target book_53 mWidY_53 mDeg_53
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_53 mWidY_53 mDeg_53 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_53 mWidY_53 mDeg_53 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_53 mWidY_53 mDeg_53 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_53 mWidY_53 mDeg_53 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_53 mWidY_53 mDeg_53 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_53) (mWidY := mWidY_53) (g := mDeg_53) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_53 mWidY_53 mDeg_53 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_53 mWidY_53 mDeg_53 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_53) (mWidY := mWidY_53) (g := mDeg_53) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 68,256903,[],.surface⟩) (join (PL ⟨34,37,9,2,69,some 162,256903,[os_2_358, os_2_3221],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=156) (PL ⟨34,37,9,3,56,some 155,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,156,some 166,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,167,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=203) (PL ⟨34,37,9,4,56,some 202,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,203,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=262) (PL ⟨34,37,9,5,56,some 261,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,262,some 270,642259,[os_5_2574, os_5_2049],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=122) (PL ⟨38,41,13,2,68,some 121,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,122,some 141,256903,[os_2_991141],.marked⟩)) (join (PL ⟨38,41,13,2,142,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=117) (PL ⟨38,41,13,3,56,some 116,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,117,some 124,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,125,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=156) (PL ⟨38,41,13,4,56,some 155,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,156,some 180,513807,[os_4_3629, os_4_741],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=106) (PL ⟨42,44,16,2,68,some 105,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,106,some 110,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,111,some 126,256903,[os_2_991101],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=92) (PL ⟨42,44,16,3,56,some 91,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,92,some 96,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,97,some 126,385355,[os_3_99971],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=125) (PL ⟨42,44,16,4,56,some 124,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,125,some 126,513807,[os_4_1149, os_4_4526],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 55) (join (PL ⟨42,44,16,5,56,some 126,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (PL ⟨45,900,15,2,56,some 73,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,74,some 77,256903,[os_2_4186, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=108) (PL ⟨45,900,15,2,78,some 107,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,108,some 111,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,112,some 117,256903,[os_2_991121],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=78) (PL ⟨45,57,12,3,56,some 77,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,78,some 78,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨45,57,12,3,79,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105)))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨58,900,12,3,56,some 66,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,67,some 67,385355,[os_3_4167, os_3_4112],.surface⟩)) (join (PL ⟨58,900,12,3,68,some 74,385355,[os_3_4167, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨45,57,9,4,56,some 69,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,70,some 73,513807,[os_4_615, os_4_1962],.marked⟩)) (join (PL ⟨45,57,9,4,74,some 101,513807,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨58,69,9,4,56,some 68,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,69,some 76,513807,[os_4_615, os_4_911],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=82) (PL ⟨45,57,8,5,56,some 81,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,82,some 92,642259,[os_5_5443, os_5_725],.marked⟩)) (join (PL ⟨45,57,8,5,93,some 104,642259,[os_5_1471, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75)))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 55) (join (PL ⟨66,70,6,5,56,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 55) (join (PL ⟨71,75,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 55) (join (PL ⟨76,80,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 54) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 52) (join (PLA ⟨45,57,7,6,53,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_53 mWidY_53 mDeg_53 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
end Book_53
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

def book_59 : Book := ⟨114440743320363742, 12011, 5000000000000, 1490000000000⟩
abbrev mWidY_59 : ℕ := 8370
abbrev mDeg_59 : ℕ := 900

namespace Book_59
private abbrev T := Tail env 2407 2599 target book_59 mWidY_59 mDeg_59
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_59 mWidY_59 mDeg_59 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_59 mWidY_59 mDeg_59 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_59 mWidY_59 mDeg_59 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_59 mWidY_59 mDeg_59 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_59 mWidY_59 mDeg_59 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_59) (mWidY := mWidY_59) (g := mDeg_59) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_59 mWidY_59 mDeg_59 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_59 mWidY_59 mDeg_59 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_59) (mWidY := mWidY_59) (g := mDeg_59) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 9 1 0 := (join (PL ⟨34,37,9,1,0,some 144,128451,[],.affine⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=1) (s0:=145) Leaves.lbank_34_1_8_145 Leaves.lbank_34_1_8_145_ok 474150 16850 Leaves.lf_34_1_8_145))
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 69,256903,[],.surface⟩) (join (PL ⟨34,37,9,2,70,some 162,256903,[os_2_358, os_2_3221],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=162) (PL ⟨34,37,9,3,56,some 161,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,162,some 174,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,175,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=211) (PL ⟨34,37,9,4,56,some 210,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,211,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (PL ⟨34,37,9,5,56,some 270,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 68,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=127) (PL ⟨38,41,13,2,69,some 126,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,127,some 144,256903,[os_2_991141],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=123) (PL ⟨38,41,13,3,56,some 122,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,123,some 130,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,131,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=163) (PL ⟨38,41,13,4,56,some 162,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,163,some 180,513807,[os_4_2093, os_4_1480],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=108) (PL ⟨42,44,16,2,68,some 107,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,108,some 115,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,116,some 126,256903,[os_2_991141],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=96) (PL ⟨42,44,16,3,56,some 95,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,96,some 101,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,102,some 126,385355,[os_3_99971],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (PL ⟨42,44,16,4,56,some 126,513807,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 55) (join (PL ⟨42,44,16,5,56,some 126,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=76) (PL ⟨45,900,15,2,56,some 75,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,76,some 79,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=110) (PL ⟨45,900,15,2,80,some 109,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,110,some 113,256903,[os_2_991101],.marked⟩)) (join (PL ⟨45,900,15,2,114,some 117,256903,[os_2_991141],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=79) (PL ⟨45,57,12,3,56,some 78,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,79,some 80,385355,[os_3_2158, os_3_345],.surface⟩)) (join (PL ⟨45,57,12,3,81,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105)))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨58,900,12,3,56,some 67,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,68,some 69,385355,[os_3_4167, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,70,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (PL ⟨45,57,9,4,56,some 71,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,72,some 75,513807,[os_4_4310, os_4_1117],.marked⟩)) (join (PL ⟨45,57,9,4,76,some 101,513807,[os_4_5374, os_4_1117],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨58,69,9,4,56,some 69,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,70,some 76,513807,[os_4_615, os_4_1962],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=86) (PL ⟨45,57,8,5,56,some 85,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,86,some 96,642259,[os_5_2088, os_5_725],.marked⟩)) (join (PL ⟨45,57,8,5,97,some 104,642259,[os_5_232, os_5_3173],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75)))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 55) (join (PL ⟨66,70,6,5,56,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 55) (join (PL ⟨71,75,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 55) (join (PL ⟨76,80,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 54) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 53) (join (PLA ⟨45,57,7,6,54,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_59 mWidY_59 mDeg_59 where
  p34_1 := b34_1
  p34_2 := b34_2
  p34_3 := b34_3
  p34_4 := b34_4
  p34_5 := b34_5
  p38_1 := b38_1
  p38_2 := b38_2
  p38_3 := b38_3
  p38_4 := b38_4
  p38_5 := b38_5
  p42_1 := b42_1
  p42_2 := b42_2
  p42_3 := b42_3
  p42_4 := b42_4
  p42_5 := b42_5
  p45_1 := b45_1
  p45_2 := b45_2
  p45_3 := b45_3
  p45_4 := b45_4
  p58_4 := b58_4
  p70_4 := b70_4
  p45_5 := b45_5
  p58_5 := b58_5
  p66_5 := b66_5
  p71_5 := b71_5
  p76_5 := b76_5
  p81_5 := b81_5
  p100_5 := b100_5
  p45_6 := b45_6
  p45_4_6 := b45_4_6
  p45_5_4 := b45_5_4
  p58_5_2 := b58_5_2
  p58_6_1 := b58_6_1
end Book_59
end
end Koala6978.Mid80.Books
