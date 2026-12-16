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

def book_1 : Book := ⟨159306946253184622, 9671, 5000000000000, 1490000000000⟩
abbrev mWidY_1 : ℕ := 6030
abbrev mDeg_1 : ℕ := 900

namespace Book_1
private abbrev T := Tail env 2407 2599 target book_1 mWidY_1 mDeg_1
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_1 mWidY_1 mDeg_1 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_1 mWidY_1 mDeg_1 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 61,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=113) (PL ⟨34,37,9,2,62,some 112,256903,[os_2_250, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,113,some 131,256903,[os_2_991121],.marked⟩)) (join (PL ⟨34,37,9,2,132,some 162,256903,[os_2_991141],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163))))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨34,37,9,3,56,some 106,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,107,some 113,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,114,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=142) (PL ⟨34,37,9,4,56,some 141,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,142,some 165,513807,[os_4_1870, os_4_5866],.marked⟩)) (join (PL ⟨34,37,9,4,166,some 216,513807,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 49) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=132) (PL ⟨34,37,9,5,50,some 131,642259,[os_5_6303, os_5_6304],.marked⟩) (PL ⟨34,37,9,5,132,some 150,642259,[os_5_208, os_5_4084],.marked⟩)) (join (PL ⟨34,37,9,5,151,some 270,642259,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 61,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=96) (PL ⟨38,41,13,2,62,some 95,256903,[os_2_250, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,96,some 98,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,99,some 144,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=79) (PL ⟨38,41,13,3,56,some 78,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,79,some 82,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨38,41,13,3,83,some 162,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨38,41,13,4,56,some 106,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,107,some 125,513807,[os_4_1475, os_4_2349],.marked⟩)) (join (PL ⟨38,41,13,4,126,some 180,513807,[os_4_1149, os_4_4526],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 49) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=98) (PL ⟨38,41,13,5,50,some 97,642259,[os_5_6303, os_5_6304],.marked⟩) (PL ⟨38,41,13,5,98,some 112,642259,[os_5_232, os_5_3173],.marked⟩)) (join (PL ⟨38,41,13,5,113,some 180,642259,[os_5_2317, os_5_1315],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181))))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 60,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=90) (PL ⟨42,44,16,2,61,some 89,256903,[os_2_250, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,90,some 92,256903,[os_2_496, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,93,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨42,44,16,3,56,some 64,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨42,44,16,3,65,some 65,385355,[os_3_895, os_3_2778],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=105) (PL ⟨42,44,16,3,66,some 104,385355,[os_3_895, os_3_2778],.marked⟩) (PL ⟨42,44,16,3,105,some 116,385355,[os_3_99971],.marked⟩)) (join (PL ⟨42,44,16,3,117,some 126,385355,[os_3_99971],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=78) (PL ⟨42,44,16,4,55,some 77,513807,[os_4_6108, os_4_6107],.marked⟩) (PL ⟨42,44,16,4,78,some 89,513807,[os_4_5374, os_4_2386],.marked⟩)) (join (PL ⟨42,44,16,4,90,some 126,513807,[os_4_1864, os_4_2386],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 48) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨42,44,16,5,49,some 70,642259,[os_5_6303, os_5_6302],.marked⟩) (PL ⟨42,44,16,5,71,some 84,642259,[os_5_5392, os_5_5933],.marked⟩)) (join (PL ⟨42,44,16,5,85,some 126,642259,[os_5_2088, os_5_725],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127))))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨45,900,15,2,56,some 63,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,64,some 66,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=76) (PL ⟨45,900,15,2,67,some 75,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨45,900,15,2,76,some 78,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=93) (PL ⟨45,900,15,2,79,some 92,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,93,some 95,256903,[os_2_41, os_2_87],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=111) (PL ⟨45,900,15,2,96,some 110,256903,[os_2_41, os_2_87],.marked⟩) (PL ⟨45,900,15,2,111,some 117,256903,[os_2_991101],.marked⟩)) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118))))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=51) (join (O2 45 50 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨45,50,12,3,56,some 66,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,50,12,3,67,some 67,385355,[os_3_4167, os_3_4112],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=99) (PL ⟨45,50,12,3,68,some 98,385355,[os_3_4167, os_3_4305],.marked⟩) (PL ⟨45,50,12,3,99,some 100,385355,[os_3_99971],.marked⟩)) (join (PL ⟨45,50,12,3,101,some 104,385355,[os_3_99971],.marked⟩) (L0 (e0:=45) (e1:=50) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (O2 51 67 12 3 0 55) (join (PL ⟨51,67,12,3,56,some 64,385355,[os_3_1719, os_3_4517],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨51,67,12,3,65,some 74,385355,[os_3_895, os_3_2778],.surface⟩) (PL ⟨51,67,12,3,75,some 76,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=79) (PL ⟨51,67,12,3,77,some 78,385355,[os_3_1659, os_3_4305],.surface⟩) (PL ⟨51,67,12,3,79,some 79,385355,[os_3_2158, os_3_345],.surface⟩)) (join (PL ⟨51,67,12,3,80,some 84,385355,[os_3_2158, os_3_345],.surface⟩) (L0 (e0:=51) (e1:=67) (c:=12) (a:=3) (s0:=85) Leaves.lbank_51_3_9_85 Leaves.lbank_51_3_9_85_ok 474810 16190 Leaves.lf_51_3_9_85)))))) (join (O2 68 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=57) (PL ⟨68,900,12,3,56,some 56,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨68,900,12,3,57,some 57,385355,[os_3_1526, os_3_2996],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨68,900,12,3,58,some 59,385355,[os_3_1526, os_3_2996],.surface⟩) (PL ⟨68,900,12,3,60,some 60,385355,[os_3_3185, os_3_9059],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨68,900,12,3,61,some 63,385355,[os_3_4400, os_3_692],.surface⟩) (PL ⟨68,900,12,3,64,some 64,385355,[os_3_4400, os_3_2355],.surface⟩)) (L0 (e0:=68) (e1:=900) (c:=12) (a:=3) (s0:=65) Leaves.lbank_68_3_9_65 Leaves.lbank_68_3_9_65_ok 479050 11950 Leaves.lf_68_3_9_65)))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨45,57,9,4,56,some 59,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,60,some 62,513807,[os_4_6108, os_4_99601],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨45,57,9,4,63,some 66,513807,[os_4_6117, os_4_6118],.surface⟩) (PL ⟨45,57,9,4,67,some 68,513807,[os_4_5692, os_4_911],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (PL ⟨45,57,9,4,69,some 73,513807,[os_4_615, os_4_911],.marked⟩) (PL ⟨45,57,9,4,74,some 77,513807,[os_4_4310, os_4_1117],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=101) (PL ⟨45,57,9,4,78,some 100,513807,[os_4_5374, os_4_2386],.marked⟩) (PL ⟨45,57,9,4,101,some 101,513807,[os_4_1475, os_4_2349],.marked⟩)) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))))
private theorem b58_4 : T 58 69 9 4 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=60) (join (O2 58 59 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=59) (PL ⟨58,59,9,4,56,some 58,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,59,9,4,59,some 76,513807,[os_4_6108, os_4_99591],.marked⟩)) (L0 (e0:=58) (e1:=59) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77))) (join (O2 60 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=58) (PL ⟨60,69,9,4,56,some 57,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨60,69,9,4,58,some 71,513807,[os_4_6108, os_4_6109],.surface⟩)) (L0 (e0:=60) (e1:=69) (c:=9) (a:=4) (s0:=72) Leaves.lbank_60_4_5_72 Leaves.lbank_60_4_5_72_ok 477094 13906 Leaves.lf_60_4_5_72))))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨70,900,8,4,56,some 65,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨70,900,8,4,66,some 66,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=51) (join (O2 45 50 8 5 0 49) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (PL ⟨45,50,8,5,50,some 50,642259,[os_5_6303, os_5_6304],.marked⟩) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=56) (PL ⟨45,50,8,5,51,some 55,642259,[os_5_6306, os_5_6305],.marked⟩) (PL ⟨45,50,8,5,56,some 59,642259,[os_5_6312, os_5_6313],.marked⟩))) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=88) (PL ⟨45,50,8,5,60,some 87,642259,[os_5_2171, os_5_4320],.marked⟩) (PL ⟨45,50,8,5,88,some 92,642259,[os_5_316, os_5_725],.marked⟩)) (join (PL ⟨45,50,8,5,93,some 104,642259,[os_5_1471, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=50) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))) (join (O2 51 57 8 5 0 49) (join (PL ⟨51,57,8,5,50,some 84,642259,[],.marked⟩) (L0 (e0:=51) (e1:=57) (c:=8) (a:=5) (s0:=85) Leaves.lbank_51_5_3_85 Leaves.lbank_51_5_3_85_ok 473486 17514 Leaves.lf_51_5_3_85))))
private theorem b58_5 : T 58 65 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=64) (join (O2 58 63 6 5 0 49) (join (PL ⟨58,63,6,5,50,some 59,642259,[],.surface⟩) (join (PL ⟨58,63,6,5,60,some 74,642259,[],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75)))) (join (O2 64 65 6 5 0 49) (join (PL ⟨64,65,6,5,50,some 58,642259,[],.surface⟩) (join (PL ⟨64,65,6,5,59,some 64,642259,[],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=6) (a:=5) (s0:=65) Leaves.lbank_64_5_1_65 Leaves.lbank_64_5_1_65_ok 475000 16000 Leaves.lf_64_5_1_65)))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 49) (join (PL ⟨66,70,6,5,50,some 58,642259,[],.surface⟩) (join (PL ⟨66,70,6,5,59,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65))))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 49) (join (PL ⟨71,75,6,5,50,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 49) (join (PL ⟨76,80,6,5,50,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 49) (join (PL ⟨81,99,6,5,50,some 54,642259,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 44) (join (PLA ⟨45,57,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_1 mWidY_1 mDeg_1 where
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

def book_7 : Book := ⟨153554868954105022, 9971, 5000000000000, 1490000000000⟩
abbrev mWidY_7 : ℕ := 6330
abbrev mDeg_7 : ℕ := 900

namespace Book_7
private abbrev T := Tail env 2407 2599 target book_7 mWidY_7 mDeg_7
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_7 mWidY_7 mDeg_7 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_7 mWidY_7 mDeg_7 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_7 mWidY_7 mDeg_7 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_7 mWidY_7 mDeg_7 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_7 mWidY_7 mDeg_7 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 62,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=120) (PL ⟨34,37,9,2,63,some 119,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,120,some 139,256903,[os_2_991141],.marked⟩)) (join (PL ⟨34,37,9,2,140,some 162,256903,[os_2_991141],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163))))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=114) (PL ⟨34,37,9,3,56,some 113,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,114,some 121,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,122,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=151) (PL ⟨34,37,9,4,56,some 150,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,151,some 175,513807,[os_4_1405, os_4_1336],.marked⟩)) (join (PL ⟨34,37,9,4,176,some 216,513807,[os_4_6031, os_4_3749],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 50) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=151) (PL ⟨34,37,9,5,51,some 150,642259,[os_5_6306, os_5_6305],.marked⟩) (PL ⟨34,37,9,5,151,some 170,642259,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨34,37,9,5,171,some 270,642259,[os_5_5067, os_5_6079],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 62,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=98) (PL ⟨38,41,13,2,63,some 97,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,98,some 102,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,103,some 144,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=84) (PL ⟨38,41,13,3,56,some 83,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,84,some 88,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨38,41,13,3,89,some 162,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=114) (PL ⟨38,41,13,4,56,some 113,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,114,some 133,513807,[os_4_2267, os_4_1605],.marked⟩)) (join (PL ⟨38,41,13,4,134,some 180,513807,[os_4_1149, os_4_5866],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 50) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=113) (PL ⟨38,41,13,5,51,some 112,642259,[os_5_6306, os_5_6305],.marked⟩) (PL ⟨38,41,13,5,113,some 129,642259,[os_5_2317, os_5_1315],.marked⟩)) (join (PL ⟨38,41,13,5,130,some 180,642259,[os_5_208, os_5_4084],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181))))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 61,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=93) (PL ⟨42,44,16,2,62,some 92,256903,[os_2_250, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,93,some 95,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,96,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨42,44,16,3,56,some 66,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨42,44,16,3,67,some 67,385355,[os_3_4167, os_3_4112],.marked⟩)) (join (PL ⟨42,44,16,3,68,some 126,385355,[os_3_4167, os_3_4305],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=90) (PL ⟨42,44,16,4,56,some 89,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,90,some 105,513807,[os_4_1864, os_4_2386],.marked⟩)) (join (PL ⟨42,44,16,4,106,some 126,513807,[os_4_1475, os_4_2349],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 49) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=83) (PL ⟨42,44,16,5,50,some 82,642259,[os_5_6303, os_5_6304],.marked⟩) (PL ⟨42,44,16,5,83,some 95,642259,[os_5_5212, os_5_725],.marked⟩)) (join (PL ⟨42,44,16,5,96,some 126,642259,[os_5_1413, os_5_3173],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127))))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨45,900,15,2,56,some 65,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,66,some 68,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=78) (PL ⟨45,900,15,2,69,some 77,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨45,900,15,2,78,some 80,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=96) (PL ⟨45,900,15,2,81,some 95,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,96,some 97,256903,[os_2_41, os_2_87],.surface⟩)) (join (PL ⟨45,900,15,2,98,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118))))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨45,57,12,3,56,some 67,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,68,some 68,385355,[os_3_4167, os_3_4305],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=84) (PL ⟨45,57,12,3,69,some 83,385355,[os_3_1659, os_3_4305],.surface⟩) (PL ⟨45,57,12,3,84,some 84,385355,[os_3_2158, os_3_345],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=101) (PL ⟨45,57,12,3,85,some 100,385355,[os_3_2158, os_3_345],.marked⟩) (PL ⟨45,57,12,3,101,some 104,385355,[os_3_99971],.marked⟩)) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=59) (PL ⟨58,900,12,3,56,some 58,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,59,some 59,385355,[os_3_3185, os_3_9059],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨58,900,12,3,60,some 63,385355,[os_3_3185, os_3_9059],.surface⟩) (PL ⟨58,900,12,3,64,some 66,385355,[os_3_4400, os_3_2355],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨58,900,12,3,67,some 72,385355,[os_3_4167, os_3_4112],.surface⟩) (PL ⟨58,900,12,3,73,some 74,385355,[os_3_1659, os_3_4305],.surface⟩)) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (PL ⟨45,57,9,4,56,some 60,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,61,some 63,513807,[os_4_6117, os_4_99601],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨45,57,9,4,64,some 68,513807,[os_4_6117, os_4_6118],.surface⟩) (PL ⟨45,57,9,4,69,some 70,513807,[os_4_615, os_4_911],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=85) (PL ⟨45,57,9,4,71,some 84,513807,[os_4_4310, os_4_1962],.marked⟩) (PL ⟨45,57,9,4,85,some 93,513807,[os_4_1864, os_4_2386],.marked⟩)) (join (PL ⟨45,57,9,4,94,some 101,513807,[os_4_1475, os_4_1627],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨58,69,9,4,56,some 59,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,60,some 76,513807,[os_4_6108, os_4_99601],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 50) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=52) (PL ⟨45,57,8,5,51,some 51,642259,[os_5_6306, os_5_6305],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=53) (PL ⟨45,57,8,5,52,some 52,642259,[os_5_6306, os_5_6307],.surface⟩) (PL ⟨45,57,8,5,53,some 53,642259,[os_5_6309, os_5_6308],.surface⟩))) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=55) (PL ⟨45,57,8,5,54,some 54,642259,[os_5_6309, os_5_6310],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=57) (PL ⟨45,57,8,5,55,some 56,642259,[os_5_6312, os_5_6311],.surface⟩) (PL ⟨45,57,8,5,57,some 57,642259,[os_5_6312, os_5_99571],.surface⟩))) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨45,57,8,5,58,some 61,642259,[os_5_6312, os_5_4320],.marked⟩) (PL ⟨45,57,8,5,62,some 65,642259,[os_5_2171, os_5_3916],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=87) (PL ⟨45,57,8,5,66,some 86,642259,[os_5_4707, os_5_5933],.marked⟩) (PL ⟨45,57,8,5,87,some 94,642259,[os_5_316, os_5_725],.marked⟩)) (join (PL ⟨45,57,8,5,95,some 104,642259,[os_5_1413, os_5_3173],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105)))))))
private theorem b58_5 : T 58 65 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=64) (join (O2 58 63 6 5 0 50) (join (PL ⟨58,63,6,5,51,some 61,642259,[],.surface⟩) (join (PL ⟨58,63,6,5,62,some 74,642259,[],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75)))) (join (O2 64 65 6 5 0 50) (join (PL ⟨64,65,6,5,51,some 61,642259,[],.surface⟩) (join (PL ⟨64,65,6,5,62,some 64,642259,[],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=6) (a:=5) (s0:=65) Leaves.lbank_64_5_1_65 Leaves.lbank_64_5_1_65_ok 475000 16000 Leaves.lf_64_5_1_65)))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 50) (join (PL ⟨66,70,6,5,51,some 60,642259,[],.surface⟩) (join (PL ⟨66,70,6,5,61,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65))))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 50) (join (PL ⟨71,75,6,5,51,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 50) (join (PL ⟨76,80,6,5,51,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 50) (join (PL ⟨81,99,6,5,51,some 54,642259,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 45) (join (PLA ⟨45,57,7,6,46,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_7 mWidY_7 mDeg_7 where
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

def book_13 : Book := ⟨146652376195209502, 10331, 5000000000000, 1490000000000⟩
abbrev mWidY_13 : ℕ := 6690
abbrev mDeg_13 : ℕ := 900

namespace Book_13
private abbrev T := Tail env 2407 2599 target book_13 mWidY_13 mDeg_13
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_13 mWidY_13 mDeg_13 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_13 mWidY_13 mDeg_13 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_13 mWidY_13 mDeg_13 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_13 mWidY_13 mDeg_13 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_13 mWidY_13 mDeg_13 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=129) (PL ⟨34,37,9,2,65,some 128,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,129,some 149,256903,[os_2_991141],.marked⟩)) (join (PL ⟨34,37,9,2,150,some 162,256903,[os_2_991141],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163))))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=123) (PL ⟨34,37,9,3,56,some 122,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,123,some 130,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,131,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=162) (PL ⟨34,37,9,4,56,some 161,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,162,some 187,513807,[os_4_2093, os_4_1480],.marked⟩)) (join (PL ⟨34,37,9,4,188,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 52) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=181) (PL ⟨34,37,9,5,53,some 180,642259,[os_5_6309, os_5_6308],.marked⟩) (PL ⟨34,37,9,5,181,some 201,642259,[os_5_5067, os_5_176],.marked⟩)) (join (PL ⟨34,37,9,5,202,some 270,642259,[os_5_2724, os_5_5539],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 63,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=101) (PL ⟨38,41,13,2,64,some 100,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,101,some 110,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,111,some 144,256903,[os_2_991101],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=91) (PL ⟨38,41,13,3,56,some 90,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,91,some 96,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨38,41,13,3,97,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=123) (PL ⟨38,41,13,4,56,some 122,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,123,some 143,513807,[os_4_1149, os_4_4526],.marked⟩)) (join (PL ⟨38,41,13,4,144,some 180,513807,[os_4_1405, os_4_4275],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 52) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=137) (PL ⟨38,41,13,5,53,some 136,642259,[os_5_6309, os_5_6308],.marked⟩) (PL ⟨38,41,13,5,137,some 153,642259,[os_5_208, os_5_4084],.marked⟩)) (join (PL ⟨38,41,13,5,154,some 180,642259,[os_5_3277, os_5_6079],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181))))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 62,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=96) (PL ⟨42,44,16,2,63,some 95,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,96,some 98,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,99,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨42,44,16,3,56,some 69,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,70,some 72,385355,[os_3_1659, os_3_4305],.marked⟩)) (join (PL ⟨42,44,16,3,73,some 126,385355,[os_3_1659, os_3_4305],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=97) (PL ⟨42,44,16,4,56,some 96,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,97,some 113,513807,[os_4_1475, os_4_1627],.marked⟩)) (join (PL ⟨42,44,16,4,114,some 126,513807,[os_4_2267, os_4_1605],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 51) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=103) (PL ⟨42,44,16,5,52,some 102,642259,[os_5_6306, os_5_6307],.marked⟩) (PL ⟨42,44,16,5,103,some 120,642259,[os_5_1495, os_5_1249],.marked⟩)) (join (PL ⟨42,44,16,5,121,some 126,642259,[os_5_1202, os_5_3053],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127))))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨45,900,15,2,56,some 66,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,67,some 70,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=81) (PL ⟨45,900,15,2,71,some 80,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨45,900,15,2,81,some 82,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=98) (PL ⟨45,900,15,2,83,some 97,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,98,some 100,256903,[os_2_41, os_2_87],.surface⟩)) (join (PL ⟨45,900,15,2,101,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118))))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨45,57,12,3,56,some 69,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,70,some 70,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨45,57,12,3,71,some 86,385355,[os_3_1659, os_3_4305],.surface⟩) (join (PL ⟨45,57,12,3,87,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (PL ⟨58,900,12,3,56,some 60,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,61,some 61,385355,[os_3_4400, os_3_692],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨58,900,12,3,62,some 67,385355,[os_3_4400, os_3_692],.surface⟩) (PL ⟨58,900,12,3,68,some 69,385355,[os_3_4167, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,70,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨45,57,9,4,56,some 62,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,63,some 65,513807,[os_4_6117, os_4_6118],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨45,57,9,4,66,some 70,513807,[os_4_6117, os_4_6118],.surface⟩) (PL ⟨45,57,9,4,71,some 76,513807,[os_4_4310, os_4_1962],.marked⟩)) (join (PL ⟨45,57,9,4,77,some 101,513807,[os_4_5374, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102)))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨58,69,9,4,56,some 61,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,62,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 52) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=56) (PL ⟨45,57,8,5,53,some 55,642259,[os_5_6309, os_5_6308],.surface⟩) (PL ⟨45,57,8,5,56,some 57,642259,[os_5_6312, os_5_6313],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨45,57,8,5,58,some 67,642259,[os_5_6312, os_5_4320],.marked⟩) (PL ⟨45,57,8,5,68,some 71,642259,[os_5_3663, os_5_5933],.marked⟩)) (join (PL ⟨45,57,8,5,72,some 104,642259,[os_5_5392, os_5_5919],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105)))))
private theorem b58_5 : T 58 65 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=60) (join (O2 58 59 6 5 0 52) (join (PL ⟨58,59,6,5,53,some 74,642259,[],.marked⟩) (L0 (e0:=58) (e1:=59) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))) (join (O2 60 65 6 5 0 52) (join (PL ⟨60,65,6,5,53,some 63,642259,[],.surface⟩) (join (PL ⟨60,65,6,5,64,some 69,642259,[],.surface⟩) (L0 (e0:=60) (e1:=65) (c:=6) (a:=5) (s0:=70) Leaves.lbank_60_5_1_70 Leaves.lbank_60_5_1_70_ok 474672 16328 Leaves.lf_60_5_1_70)))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 52) (join (PL ⟨66,70,6,5,53,some 63,642259,[],.surface⟩) (join (PL ⟨66,70,6,5,64,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65))))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 52) (join (PL ⟨71,75,6,5,53,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 52) (join (PL ⟨76,80,6,5,53,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 52) (join (PL ⟨81,99,6,5,53,some 54,642259,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 46) (join (PLA ⟨45,57,7,6,47,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_13 mWidY_13 mDeg_13 where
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

def book_19 : Book := ⟨140900298896129902, 10631, 5000000000000, 1490000000000⟩
abbrev mWidY_19 : ℕ := 6990
abbrev mDeg_19 : ℕ := 900

namespace Book_19
private abbrev T := Tail env 2407 2599 target book_19 mWidY_19 mDeg_19
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_19 mWidY_19 mDeg_19 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_19 mWidY_19 mDeg_19 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_19 mWidY_19 mDeg_19 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_19 mWidY_19 mDeg_19 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_19 mWidY_19 mDeg_19 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=136) (PL ⟨34,37,9,2,66,some 135,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,136,some 157,256903,[os_2_991141],.marked⟩)) (join (PL ⟨34,37,9,2,158,some 162,256903,[os_2_991141],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163))))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=130) (PL ⟨34,37,9,3,56,some 129,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,130,some 138,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,139,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=170) (PL ⟨34,37,9,4,56,some 169,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,170,some 197,513807,[os_4_6031, os_4_1755],.marked⟩)) (join (PL ⟨34,37,9,4,198,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 53) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=199) (PL ⟨34,37,9,5,54,some 198,642259,[os_5_6309, os_5_6310],.marked⟩) (PL ⟨34,37,9,5,199,some 225,642259,[os_5_2724, os_5_836],.marked⟩)) (join (PL ⟨34,37,9,5,226,some 270,642259,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=103) (PL ⟨38,41,13,2,65,some 102,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,103,some 117,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,118,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=97) (PL ⟨38,41,13,3,56,some 96,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,97,some 102,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,103,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=130) (PL ⟨38,41,13,4,56,some 129,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,130,some 151,513807,[os_4_1149, os_4_4526],.marked⟩)) (join (PL ⟨38,41,13,4,152,some 180,513807,[os_4_1405, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 53) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=152) (PL ⟨38,41,13,5,54,some 151,642259,[os_5_6309, os_5_6310],.marked⟩) (PL ⟨38,41,13,5,152,some 173,642259,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨38,41,13,5,174,some 180,642259,[os_5_5067, os_5_5806],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181))))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 63,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=98) (PL ⟨42,44,16,2,64,some 97,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,98,some 100,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,101,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨42,44,16,3,56,some 74,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,75,some 78,385355,[os_3_1659, os_3_4305],.marked⟩)) (join (PL ⟨42,44,16,3,79,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=103) (PL ⟨42,44,16,4,56,some 102,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,103,some 120,513807,[os_4_1475, os_4_2349],.marked⟩)) (join (PL ⟨42,44,16,4,121,some 126,513807,[os_4_1149, os_4_1605],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 52) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=117) (PL ⟨42,44,16,5,53,some 116,642259,[os_5_6309, os_5_6308],.marked⟩) (PL ⟨42,44,16,5,117,some 126,642259,[os_5_1202, os_5_3053],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨45,900,15,2,56,some 68,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,69,some 72,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=89) (PL ⟨45,900,15,2,73,some 88,256903,[os_2_4186, os_2_3221],.surface⟩) (PL ⟨45,900,15,2,89,some 90,256903,[os_2_496, os_2_4725],.surface⟩)) (join (PL ⟨45,900,15,2,91,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (PL ⟨45,57,12,3,56,some 71,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,72,some 72,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨45,57,12,3,73,some 88,385355,[os_3_1659, os_3_4305],.surface⟩) (join (PL ⟨45,57,12,3,89,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨58,900,12,3,56,some 61,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,62,some 62,385355,[os_3_4400, os_3_692],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨58,900,12,3,63,some 68,385355,[os_3_4400, os_3_692],.surface⟩) (PL ⟨58,900,12,3,69,some 71,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,72,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨45,57,9,4,56,some 64,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,65,some 67,513807,[os_4_6117, os_4_6118],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=92) (PL ⟨45,57,9,4,68,some 91,513807,[os_4_5692, os_4_911],.marked⟩) (PL ⟨45,57,9,4,92,some 96,513807,[os_4_1864, os_4_2061],.marked⟩)) (join (PL ⟨45,57,9,4,97,some 101,513807,[os_4_1475, os_4_1627],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102)))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨58,69,9,4,56,some 62,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,63,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 53) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=59) (PL ⟨45,57,8,5,54,some 58,642259,[os_5_6309, os_5_6310],.surface⟩) (PL ⟨45,57,8,5,59,some 66,642259,[os_5_2171, os_5_4320],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=100) (PL ⟨45,57,8,5,67,some 99,642259,[os_5_3663, os_5_5933],.marked⟩) (PL ⟨45,57,8,5,100,some 104,642259,[os_5_232, os_5_3173],.marked⟩)) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=64) (join (O2 58 63 6 5 0 53) (join (PL ⟨58,63,6,5,54,some 74,642259,[],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))) (join (O2 64 65 6 5 0 53) (join (PL ⟨64,65,6,5,54,some 64,642259,[],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=6) (a:=5) (s0:=65) Leaves.lbank_64_5_1_65 Leaves.lbank_64_5_1_65_ok 475000 16000 Leaves.lf_64_5_1_65))))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 53) (join (PL ⟨66,70,6,5,54,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 53) (join (PL ⟨71,75,6,5,54,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 53) (join (PL ⟨76,80,6,5,54,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 53) (join (PL ⟨81,99,6,5,54,some 54,642259,[],.surface⟩) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55)))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 48) (join (PLA ⟨45,57,7,6,49,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_19 mWidY_19 mDeg_19 where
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

def book_25 : Book := ⟨137449052516682142, 10811, 5000000000000, 1490000000000⟩
abbrev mWidY_25 : ℕ := 7170
abbrev mDeg_25 : ℕ := 900

namespace Book_25
private abbrev T := Tail env 2407 2599 target book_25 mWidY_25 mDeg_25
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_25 mWidY_25 mDeg_25 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_25 mWidY_25 mDeg_25 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_25 mWidY_25 mDeg_25 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_25 mWidY_25 mDeg_25 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_25 mWidY_25 mDeg_25 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_25) (mWidY := mWidY_25) (g := mDeg_25) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_25 mWidY_25 mDeg_25 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_25 mWidY_25 mDeg_25 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_25) (mWidY := mWidY_25) (g := mDeg_25) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=140) (PL ⟨34,37,9,2,66,some 139,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,140,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=134) (PL ⟨34,37,9,3,56,some 133,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,134,some 143,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,144,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=176) (PL ⟨34,37,9,4,56,some 175,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,176,some 203,513807,[os_4_6031, os_4_3749],.marked⟩)) (join (PL ⟨34,37,9,4,204,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=216) (PL ⟨34,37,9,5,55,some 215,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨34,37,9,5,216,some 244,642259,[os_5_2724, os_5_2049],.marked⟩)) (join (PL ⟨34,37,9,5,245,some 270,642259,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=105) (PL ⟨38,41,13,2,65,some 104,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨38,41,13,2,105,some 121,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,122,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=100) (PL ⟨38,41,13,3,56,some 99,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,100,some 105,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,106,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=134) (PL ⟨38,41,13,4,56,some 133,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,134,some 156,513807,[os_4_1149, os_4_5866],.marked⟩)) (join (PL ⟨38,41,13,4,157,some 180,513807,[os_4_3629, os_4_741],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=166) (PL ⟨38,41,13,5,55,some 165,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨38,41,13,5,166,some 180,642259,[os_5_3277, os_5_6079],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=99) (PL ⟨42,44,16,2,65,some 98,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,99,some 102,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,103,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=78) (PL ⟨42,44,16,3,56,some 77,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,78,some 81,385355,[os_3_1659, os_3_4305],.marked⟩)) (join (PL ⟨42,44,16,3,82,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨42,44,16,4,56,some 106,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,107,some 124,513807,[os_4_1475, os_4_2349],.marked⟩)) (join (PL ⟨42,44,16,4,125,some 126,513807,[os_4_1149, os_4_4526],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127))))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 53) (join (PL ⟨42,44,16,5,54,some 126,642259,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨45,900,15,2,56,some 69,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,70,some 73,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=101) (PL ⟨45,900,15,2,74,some 100,256903,[os_2_4186, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,101,some 101,256903,[os_2_41, os_2_87],.surface⟩)) (join (PL ⟨45,900,15,2,102,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨45,57,12,3,56,some 72,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,73,some 73,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=90) (PL ⟨45,57,12,3,74,some 89,385355,[os_3_1659, os_3_4305],.surface⟩) (PL ⟨45,57,12,3,90,some 90,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨45,57,12,3,91,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨58,900,12,3,56,some 62,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,63,some 63,385355,[os_3_4400, os_3_692],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨58,900,12,3,64,some 72,385355,[os_3_4400, os_3_2355],.surface⟩) (PL ⟨58,900,12,3,73,some 73,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,74,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75))))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨45,57,9,4,56,some 65,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,66,some 68,513807,[os_4_6117, os_4_6118],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=95) (PL ⟨45,57,9,4,69,some 94,513807,[os_4_615, os_4_911],.marked⟩) (PL ⟨45,57,9,4,95,some 100,513807,[os_4_1475, os_4_1627],.marked⟩)) (join (PL ⟨45,57,9,4,101,some 101,513807,[os_4_1475, os_4_2349],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102)))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨58,69,9,4,56,some 63,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,64,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨45,57,8,5,55,some 63,642259,[os_5_6312, os_5_6311],.marked⟩) (PL ⟨45,57,8,5,64,some 73,642259,[os_5_5910, os_5_3916],.marked⟩)) (join (PL ⟨45,57,8,5,74,some 104,642259,[os_5_6046, os_5_5919],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 54) (join (PL ⟨58,65,6,5,55,some 67,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,68,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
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
theorem catalogue : Catalogue book_25 mWidY_25 mDeg_25 where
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

def book_31 : Book := ⟨133997806137234382, 10991, 5000000000000, 1490000000000⟩
abbrev mWidY_31 : ℕ := 7350
abbrev mDeg_31 : ℕ := 900

namespace Book_31
private abbrev T := Tail env 2407 2599 target book_31 mWidY_31 mDeg_31
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_31 mWidY_31 mDeg_31 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_31 mWidY_31 mDeg_31 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_31 mWidY_31 mDeg_31 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_31 mWidY_31 mDeg_31 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_31 mWidY_31 mDeg_31 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_31) (mWidY := mWidY_31) (g := mDeg_31) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_31 mWidY_31 mDeg_31 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_31 mWidY_31 mDeg_31 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_31) (mWidY := mWidY_31) (g := mDeg_31) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=145) (PL ⟨34,37,9,2,67,some 144,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,145,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=138) (PL ⟨34,37,9,3,56,some 137,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,138,some 147,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,148,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=181) (PL ⟨34,37,9,4,56,some 180,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,181,some 209,513807,[os_4_4418, os_4_4607],.marked⟩)) (join (PL ⟨34,37,9,4,210,some 216,513807,[os_4_4418, os_4_4607],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217))))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=234) (PL ⟨34,37,9,5,56,some 233,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,234,some 259,642259,[os_5_2574, os_5_2049],.marked⟩)) (join (PL ⟨34,37,9,5,260,some 270,642259,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=108) (PL ⟨38,41,13,2,66,some 107,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,108,some 125,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨38,41,13,2,126,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=103) (PL ⟨38,41,13,3,56,some 102,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,103,some 109,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,110,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=139) (PL ⟨38,41,13,4,56,some 138,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,139,some 161,513807,[os_4_1870, os_4_5866],.marked⟩)) (join (PL ⟨38,41,13,4,162,some 180,513807,[os_4_2093, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=180) (PL ⟨38,41,13,5,56,some 179,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨38,41,13,5,180,some 180,642259,[os_5_5067, os_5_176],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 64,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=101) (PL ⟨42,44,16,2,65,some 100,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,101,some 103,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,104,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=80) (PL ⟨42,44,16,3,56,some 79,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,80,some 84,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,85,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=110) (PL ⟨42,44,16,4,56,some 109,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,110,some 126,513807,[os_4_2267, os_4_1605],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 53) (join (PL ⟨42,44,16,5,54,some 126,642259,[os_5_6309, os_5_6310],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨45,900,15,2,56,some 70,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,71,some 74,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=103) (PL ⟨45,900,15,2,75,some 102,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,103,some 105,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,106,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (PL ⟨45,57,12,3,56,some 73,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,74,some 74,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨45,57,12,3,75,some 91,385355,[os_3_1659, os_3_4305],.surface⟩) (join (PL ⟨45,57,12,3,92,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (PL ⟨58,900,12,3,56,some 63,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,64,some 64,385355,[os_3_4400, os_3_2355],.surface⟩)) (join (PL ⟨58,900,12,3,65,some 74,385355,[os_3_895, os_3_2778],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨45,57,9,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,67,some 69,513807,[os_4_5692, os_4_911],.surface⟩)) (join (PL ⟨45,57,9,4,70,some 101,513807,[os_4_615, os_4_1962],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨58,69,9,4,56,some 64,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,65,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨45,57,8,5,56,some 70,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,71,some 79,642259,[os_5_5392, os_5_5933],.marked⟩)) (join (PL ⟨45,57,8,5,80,some 104,642259,[os_5_2474, os_5_1302],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 68,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,69,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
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
theorem catalogue : Catalogue book_31 mWidY_31 mDeg_31 where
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

def book_37 : Book := ⟨129971352027878662, 11201, 5000000000000, 1490000000000⟩
abbrev mWidY_37 : ℕ := 7560
abbrev mDeg_37 : ℕ := 900

namespace Book_37
private abbrev T := Tail env 2407 2599 target book_37 mWidY_37 mDeg_37
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_37 mWidY_37 mDeg_37 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_37 mWidY_37 mDeg_37 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_37 mWidY_37 mDeg_37 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_37 mWidY_37 mDeg_37 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_37 mWidY_37 mDeg_37 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_37 mWidY_37 mDeg_37 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_37 mWidY_37 mDeg_37 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=150) (PL ⟨34,37,9,2,67,some 149,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,150,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=143) (PL ⟨34,37,9,3,56,some 142,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,143,some 153,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,154,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=187) (PL ⟨34,37,9,4,56,some 186,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,187,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=242) (PL ⟨34,37,9,5,56,some 241,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,242,some 268,642259,[os_5_2574, os_5_2049],.marked⟩)) (join (PL ⟨34,37,9,5,269,some 270,642259,[os_5_2574, os_5_2049],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271))))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=112) (PL ⟨38,41,13,2,67,some 111,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,112,some 129,256903,[os_2_991121],.marked⟩)) (join (PL ⟨38,41,13,2,130,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨38,41,13,3,56,some 106,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,107,some 114,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,115,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=144) (PL ⟨38,41,13,4,56,some 143,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,144,some 166,513807,[os_4_1405, os_4_4275],.marked⟩)) (join (PL ⟨38,41,13,4,167,some 180,513807,[os_4_6031, os_4_1480],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 65,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=102) (PL ⟨42,44,16,2,66,some 101,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,102,some 105,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,106,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=84) (PL ⟨42,44,16,3,56,some 83,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,84,some 87,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,88,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=114) (PL ⟨42,44,16,4,56,some 113,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,114,some 126,513807,[os_4_2267, os_4_1605],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 54) (join (PL ⟨42,44,16,5,55,some 126,642259,[os_5_6312, os_5_6311],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (PL ⟨45,900,15,2,56,some 71,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,72,some 75,256903,[os_2_358, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=105) (PL ⟨45,900,15,2,76,some 104,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,105,some 107,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,108,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,57,12,3,56,some 74,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,75,some 75,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=93) (PL ⟨45,57,12,3,76,some 92,385355,[os_3_1659, os_3_4305],.surface⟩) (PL ⟨45,57,12,3,93,some 93,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨45,57,12,3,94,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨58,900,12,3,56,some 64,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,65,some 65,385355,[os_3_895, os_3_2778],.surface⟩)) (join (PL ⟨58,900,12,3,66,some 74,385355,[os_3_895, os_3_2778],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨45,57,9,4,56,some 67,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,68,some 70,513807,[os_4_5692, os_4_911],.marked⟩)) (join (PL ⟨45,57,9,4,71,some 101,513807,[os_4_4310, os_4_1962],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨58,69,9,4,56,some 65,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,66,some 76,513807,[os_4_6117, os_4_6118],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (PL ⟨45,57,8,5,56,some 73,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,74,some 83,642259,[os_5_6046, os_5_5919],.marked⟩)) (join (PL ⟨45,57,8,5,84,some 104,642259,[os_5_5212, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 70,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,71,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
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
theorem catalogue : Catalogue book_37 mWidY_37 mDeg_37 where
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

def book_43 : Book := ⟨126021592282510670, 11407, 5000000000000, 1490000000000⟩
abbrev mWidY_43 : ℕ := 7766
abbrev mDeg_43 : ℕ := 900

namespace Book_43
private abbrev T := Tail env 2407 2599 target book_43 mWidY_43 mDeg_43
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_43 mWidY_43 mDeg_43 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_43 mWidY_43 mDeg_43 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_43 mWidY_43 mDeg_43 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_43 mWidY_43 mDeg_43 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_43 mWidY_43 mDeg_43 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_43) (mWidY := mWidY_43) (g := mDeg_43) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_43 mWidY_43 mDeg_43 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_43 mWidY_43 mDeg_43 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_43) (mWidY := mWidY_43) (g := mDeg_43) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=155) (PL ⟨34,37,9,2,68,some 154,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,155,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=148) (PL ⟨34,37,9,3,56,some 147,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,148,some 158,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,159,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=193) (PL ⟨34,37,9,4,56,some 192,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,193,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=250) (PL ⟨34,37,9,5,56,some 249,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,250,some 270,642259,[os_5_2574, os_5_2049],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=116) (PL ⟨38,41,13,2,67,some 115,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,116,some 134,256903,[os_2_991141],.marked⟩)) (join (PL ⟨38,41,13,2,135,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=111) (PL ⟨38,41,13,3,56,some 110,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,111,some 118,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,119,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=149) (PL ⟨38,41,13,4,56,some 148,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,149,some 172,513807,[os_4_1405, os_4_1336],.marked⟩)) (join (PL ⟨38,41,13,4,173,some 180,513807,[os_4_6031, os_4_3749],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=104) (PL ⟨42,44,16,2,67,some 103,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,104,some 106,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,107,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=87) (PL ⟨42,44,16,3,56,some 86,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,87,some 91,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,92,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=118) (PL ⟨42,44,16,4,56,some 117,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,118,some 126,513807,[os_4_2267, os_4_1605],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 55) (join (PL ⟨42,44,16,5,56,some 126,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨45,900,15,2,56,some 72,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,73,some 76,256903,[os_2_4186, os_2_3221],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=106) (PL ⟨45,900,15,2,77,some 105,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,106,some 108,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,109,some 117,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=76) (PL ⟨45,57,12,3,56,some 75,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,76,some 76,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=96) (PL ⟨45,57,12,3,77,some 95,385355,[os_3_1659, os_3_4305],.marked⟩) (PL ⟨45,57,12,3,96,some 97,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨45,57,12,3,98,some 104,385355,[os_3_99971],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105))))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=66) (PL ⟨58,900,12,3,56,some 65,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,66,some 66,385355,[os_3_895, os_3_2778],.surface⟩)) (join (PL ⟨58,900,12,3,67,some 74,385355,[os_3_4167, os_3_4112],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨45,57,9,4,56,some 68,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,69,some 71,513807,[os_4_615, os_4_911],.marked⟩)) (join (PL ⟨45,57,9,4,72,some 101,513807,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨58,69,9,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,67,some 76,513807,[os_4_5692, os_4_911],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=77) (PL ⟨45,57,8,5,56,some 76,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,77,some 86,642259,[os_5_2474, os_5_5919],.marked⟩)) (join (PL ⟨45,57,8,5,87,some 104,642259,[os_5_316, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 71,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,72,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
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
theorem catalogue : Catalogue book_43 mWidY_43 mDeg_43 where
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
end Book_43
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

def book_49 : Book := ⟨122493651539075182, 11591, 5000000000000, 1490000000000⟩
abbrev mWidY_49 : ℕ := 7950
abbrev mDeg_49 : ℕ := 900

namespace Book_49
private abbrev T := Tail env 2407 2599 target book_49 mWidY_49 mDeg_49
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_49 mWidY_49 mDeg_49 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_49 mWidY_49 mDeg_49 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_49 mWidY_49 mDeg_49 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_49 mWidY_49 mDeg_49 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_49 mWidY_49 mDeg_49 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_49) (mWidY := mWidY_49) (g := mDeg_49) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_49 mWidY_49 mDeg_49 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_49 mWidY_49 mDeg_49 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_49) (mWidY := mWidY_49) (g := mDeg_49) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 9 2 0 := (join (PL ⟨34,37,9,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=159) (PL ⟨34,37,9,2,68,some 158,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨34,37,9,2,159,some 162,256903,[os_2_991141],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=2) (s0:=163) Leaves.lbank_34_2_7_163 Leaves.lbank_34_2_7_163_ok 471241 19759 Leaves.lf_34_2_7_163)))
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=152) (PL ⟨34,37,9,3,56,some 151,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,152,some 163,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,164,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=199) (PL ⟨34,37,9,4,56,some 198,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,199,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=256) (PL ⟨34,37,9,5,56,some 255,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,256,some 270,642259,[os_5_2574, os_5_2049],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=119) (PL ⟨38,41,13,2,68,some 118,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,119,some 138,256903,[os_2_991141],.marked⟩)) (join (PL ⟨38,41,13,2,139,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=115) (PL ⟨38,41,13,3,56,some 114,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,115,some 122,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,123,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=153) (PL ⟨38,41,13,4,56,some 152,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,153,some 177,513807,[os_4_1405, os_4_741],.marked⟩)) (join (PL ⟨38,41,13,4,178,some 180,513807,[os_4_4418, os_4_3749],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181))))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 66,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=105) (PL ⟨42,44,16,2,67,some 104,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,105,some 108,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,109,some 126,256903,[os_2_41, os_2_87],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=90) (PL ⟨42,44,16,3,56,some 89,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,90,some 94,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,95,some 126,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=122) (PL ⟨42,44,16,4,56,some 121,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨42,44,16,4,122,some 126,513807,[os_4_1149, os_4_1605],.marked⟩)) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 55) (join (PL ⟨42,44,16,5,56,some 126,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (PL ⟨45,900,15,2,56,some 73,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,74,some 77,256903,[os_2_4186, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨45,900,15,2,78,some 106,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,107,some 110,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,111,some 117,256903,[os_2_991101],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=51) (join (O2 45 50 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=79) (PL ⟨45,50,12,3,56,some 78,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,50,12,3,79,some 79,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨45,50,12,3,80,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=50) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105)))) (join (O2 51 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (PL ⟨51,900,12,3,56,some 66,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨51,900,12,3,67,some 67,385355,[os_3_4167, os_3_4112],.surface⟩)) (join (PL ⟨51,900,12,3,68,some 84,385355,[os_3_4167, os_3_4305],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=12) (a:=3) (s0:=85) Leaves.lbank_51_3_9_85 Leaves.lbank_51_3_9_85_ok 474810 16190 Leaves.lf_51_3_9_85)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (PL ⟨45,57,9,4,56,some 69,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,70,some 72,513807,[os_4_615, os_4_1962],.marked⟩)) (join (PL ⟨45,57,9,4,73,some 101,513807,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨58,69,9,4,56,some 67,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,68,some 76,513807,[os_4_5692, os_4_911],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=80) (PL ⟨45,57,8,5,56,some 79,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,80,some 89,642259,[os_5_2474, os_5_1302],.marked⟩)) (join (PL ⟨45,57,8,5,90,some 104,642259,[os_5_316, os_5_725],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 73,642259,[],.surface⟩) (join (PL ⟨58,65,6,5,74,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75))))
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
theorem catalogue : Catalogue book_49 mWidY_49 mDeg_49 where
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
end Book_49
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

def book_55 : Book := ⟨118083725609780822, 11821, 5000000000000, 1490000000000⟩
abbrev mWidY_55 : ℕ := 8180
abbrev mDeg_55 : ℕ := 900

namespace Book_55
private abbrev T := Tail env 2407 2599 target book_55 mWidY_55 mDeg_55
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_55 mWidY_55 mDeg_55 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_55 mWidY_55 mDeg_55 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_55 mWidY_55 mDeg_55 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_55 mWidY_55 mDeg_55 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_55 mWidY_55 mDeg_55 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_55) (mWidY := mWidY_55) (g := mDeg_55) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_55 mWidY_55 mDeg_55 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_55 mWidY_55 mDeg_55 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_55) (mWidY := mWidY_55) (g := mDeg_55) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=158) (PL ⟨34,37,9,3,56,some 157,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,158,some 169,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,170,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=206) (PL ⟨34,37,9,4,56,some 205,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,206,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=265) (PL ⟨34,37,9,5,56,some 264,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨34,37,9,5,265,some 270,642259,[os_5_2574, os_5_2049],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=124) (PL ⟨38,41,13,2,68,some 123,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,124,some 143,256903,[os_2_991141],.marked⟩)) (join (PL ⟨38,41,13,2,144,some 144,256903,[os_2_991141],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145))))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=119) (PL ⟨38,41,13,3,56,some 118,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,119,some 126,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,127,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=158) (PL ⟨38,41,13,4,56,some 157,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,158,some 180,513807,[os_4_3629, os_4_741],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 67,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨42,44,16,2,68,some 106,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,107,some 112,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,113,some 126,256903,[os_2_991121],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=93) (PL ⟨42,44,16,3,56,some 92,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,93,some 98,385355,[os_3_2158, os_3_345],.marked⟩)) (join (PL ⟨42,44,16,3,99,some 126,385355,[os_3_99971],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (PL ⟨42,44,16,4,56,some 126,513807,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 55) (join (PL ⟨42,44,16,5,56,some 126,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,900,15,2,56,some 74,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,75,some 78,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=109) (PL ⟨45,900,15,2,79,some 108,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,109,some 111,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨45,900,15,2,112,some 117,256903,[os_2_991121],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=78) (PL ⟨45,57,12,3,56,some 77,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,78,some 79,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨45,57,12,3,80,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105)))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (PL ⟨58,900,12,3,56,some 67,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,68,some 68,385355,[os_3_4167, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,69,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨45,57,9,4,56,some 70,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,71,some 73,513807,[os_4_4310, os_4_1962],.marked⟩)) (join (PL ⟨45,57,9,4,74,some 101,513807,[os_4_4310, os_4_1117],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨58,69,9,4,56,some 68,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,69,some 76,513807,[os_4_615, os_4_911],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=83) (PL ⟨45,57,8,5,56,some 82,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,83,some 93,642259,[os_5_5212, os_5_725],.marked⟩)) (join (PL ⟨45,57,8,5,94,some 104,642259,[os_5_1471, os_5_3173],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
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
theorem catalogue : Catalogue book_55 mWidY_55 mDeg_55 where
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
end Book_55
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

def book_61 : Book := ⟨112139912400731902, 12131, 5000000000000, 1490000000000⟩
abbrev mWidY_61 : ℕ := 8490
abbrev mDeg_61 : ℕ := 900

namespace Book_61
private abbrev T := Tail env 2407 2599 target book_61 mWidY_61 mDeg_61
private theorem PL (b : Row env 2407 2599)
    (ok : b.check target book_61 mWidY_61 mDeg_61 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2407 2599 target book_61 mWidY_61 mDeg_61 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2407 2599)
    (ok : b.axisCheck2407 target book_61 mWidY_61 mDeg_61 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 b.graph := by decide) :
    Done env 2407 2599 target book_61 mWidY_61 mDeg_61 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2407 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2599 2407 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2599 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2407) ≤ bk.shape.m * 179526 := by decide) (h7 : bk.shape.J < 131071 - 2599 := by decide)
    (h8 : bk.shape.m * 179526 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179526 := by decide) :
    Done env 2407 2599 target book_61 mWidY_61 mDeg_61 r :=
  power_rect_bank (env := env) (first := 2407) (last := 2599) (target := target) (m := book_61) (mWidY := mWidY_61) (g := mDeg_61) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_61 mWidY_61 mDeg_61 e0 c a s1 = true := by decide +kernel) :
    Done env 2407 2599 target book_61 mWidY_61 mDeg_61 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_61) (mWidY := mWidY_61) (g := mDeg_61) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_3 : T 34 37 9 3 0 := (join (O2 34 37 9 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=165) (PL ⟨34,37,9,3,56,some 164,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨34,37,9,3,165,some 177,385355,[os_3_99971],.marked⟩)) (join (PL ⟨34,37,9,3,178,some 198,385355,[os_3_99971],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=3) (s0:=199) Leaves.lbank_34_3_6_199 Leaves.lbank_34_3_6_199_ok 467001 23999 Leaves.lf_34_3_6_199))))
private theorem b34_4 : T 34 37 9 4 0 := (join (O2 34 37 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=215) (PL ⟨34,37,9,4,56,some 214,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨34,37,9,4,215,some 216,513807,[os_4_4418, os_4_4607],.marked⟩)) (L0 (e0:=34) (e1:=37) (c:=9) (a:=4) (s0:=217) Leaves.lbank_34_4_5_217 Leaves.lbank_34_4_5_217_ok 462547 28453 Leaves.lf_34_4_5_217)))
private theorem b34_5 : T 34 37 9 5 0 := (join (O2 34 37 9 5 0 55) (join (PL ⟨34,37,9,5,56,some 270,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=34) (e1:=37) (c:=9) (a:=5) (s0:=271) Leaves.lbank_34_5_4_271 Leaves.lbank_34_5_4_271_ok 455505 35495 Leaves.lf_34_5_4_271)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (PL ⟨38,41,13,2,0,some 68,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=130) (PL ⟨38,41,13,2,69,some 129,256903,[os_2_358, os_2_3221],.marked⟩) (PL ⟨38,41,13,2,130,some 144,256903,[os_2_991141],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=145) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=125) (PL ⟨38,41,13,3,56,some 124,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,41,13,3,125,some 133,385355,[os_3_99971],.marked⟩)) (join (PL ⟨38,41,13,3,134,some 162,385355,[os_3_99971],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=163) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163))))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=166) (PL ⟨38,41,13,4,56,some 165,513807,[os_4_6108, os_4_6109],.marked⟩) (PL ⟨38,41,13,4,166,some 180,513807,[os_4_2093, os_4_1480],.marked⟩)) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=181) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 55) (join (PL ⟨38,41,13,5,56,some 180,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=181) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 108,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=109) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (PL ⟨42,44,16,2,0,some 68,256903,[],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=109) (PL ⟨42,44,16,2,69,some 108,256903,[os_2_358, os_2_3221],.surface⟩) (PL ⟨42,44,16,2,109,some 118,256903,[os_2_41, os_2_87],.marked⟩)) (join (PL ⟨42,44,16,2,119,some 126,256903,[os_2_991141],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=127) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127))))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=98) (PL ⟨42,44,16,3,56,some 97,385355,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨42,44,16,3,98,some 103,385355,[os_3_99971],.marked⟩)) (join (PL ⟨42,44,16,3,104,some 126,385355,[os_3_99971],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=127) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127))))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 55) (join (PL ⟨42,44,16,4,56,some 126,513807,[os_4_6108, os_4_6109],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=127) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 55) (join (PL ⟨42,44,16,5,56,some 126,642259,[os_5_6312, os_5_6313],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=127) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 18 1 0 := (join (PL ⟨45,900,18,1,0,some 134,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=18) (a:=1) (s0:=135) Leaves.lbank_45_1_17_135 Leaves.lbank_45_1_17_135_ok 472029 18971 Leaves.lf_45_1_17_135))
private theorem b45_2 : T 45 900 15 2 0 := (join (O2 45 900 15 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=76) (PL ⟨45,900,15,2,56,some 75,256903,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,900,15,2,76,some 79,256903,[os_2_496, os_2_4725],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=111) (PL ⟨45,900,15,2,80,some 110,256903,[os_2_496, os_2_4725],.surface⟩) (PL ⟨45,900,15,2,111,some 113,256903,[os_2_991101],.marked⟩)) (join (PL ⟨45,900,15,2,114,some 117,256903,[os_2_991141],.marked⟩) (L0 (e0:=45) (e1:=900) (c:=15) (a:=2) (s0:=118) Leaves.lbank_45_2_13_118 Leaves.lbank_45_2_13_118_ok 470043 20957 Leaves.lf_45_2_13_118)))))
private theorem b45_3 : T 45 900 12 3 0 := (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=58) (join (O2 45 57 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=80) (PL ⟨45,57,12,3,56,some 79,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨45,57,12,3,80,some 80,385355,[os_3_2158, os_3_345],.surface⟩)) (join (PL ⟨45,57,12,3,81,some 104,385355,[os_3_2158, os_3_345],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=12) (a:=3) (s0:=105) Leaves.lbank_45_3_9_105 Leaves.lbank_45_3_9_105_ok 469607 21393 Leaves.lf_45_3_9_105)))) (join (O2 58 900 12 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨58,900,12,3,56,some 68,385355,[os_3_1719, os_3_4517],.surface⟩) (PL ⟨58,900,12,3,69,some 69,385355,[os_3_1659, os_3_4305],.surface⟩)) (join (PL ⟨58,900,12,3,70,some 74,385355,[os_3_1659, os_3_4305],.surface⟩) (L0 (e0:=58) (e1:=900) (c:=12) (a:=3) (s0:=75) Leaves.lbank_58_3_9_75 Leaves.lbank_58_3_9_75_ok 477651 13349 Leaves.lf_58_3_9_75)))))
private theorem b45_4 : T 45 57 9 4 0 := (join (O2 45 57 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (PL ⟨45,57,9,4,56,some 71,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨45,57,9,4,72,some 77,513807,[os_4_4310, os_4_1117],.marked⟩)) (join (PL ⟨45,57,9,4,78,some 101,513807,[os_4_5374, os_4_2386],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=9) (a:=4) (s0:=102) Leaves.lbank_45_4_5_102 Leaves.lbank_45_4_5_102_ok 470759 20241 Leaves.lf_45_4_5_102))))
private theorem b58_4 : T 58 69 9 4 0 := (join (O2 58 69 9 4 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨58,69,9,4,56,some 70,513807,[os_4_6108, os_4_6109],.surface⟩) (PL ⟨58,69,9,4,71,some 76,513807,[os_4_4310, os_4_1962],.surface⟩)) (L0 (e0:=58) (e1:=69) (c:=9) (a:=4) (s0:=77) Leaves.lbank_58_4_5_77 Leaves.lbank_58_4_5_77_ok 476688 14312 Leaves.lf_58_4_5_77)))
private theorem b70_4 : T 70 900 8 4 0 := (join (O2 70 900 8 4 0 55) (join (PL ⟨70,900,8,4,56,some 66,513807,[os_4_6108, os_4_6109],.surface⟩) (L0 (e0:=70) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_70_4_4_67 Leaves.lbank_70_4_4_67_ok 477639 13361 Leaves.lf_70_4_4_67)))
private theorem b45_5 : T 45 57 8 5 0 := (join (O2 45 57 8 5 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=88) (PL ⟨45,57,8,5,56,some 87,642259,[os_5_6312, os_5_6313],.marked⟩) (PL ⟨45,57,8,5,88,some 98,642259,[os_5_316, os_5_725],.marked⟩)) (join (PL ⟨45,57,8,5,99,some 104,642259,[os_5_232, os_5_3173],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=8) (a:=5) (s0:=105) Leaves.lbank_45_5_3_105 Leaves.lbank_45_5_3_105_ok 470024 20976 Leaves.lf_45_5_3_105))))
private theorem b58_5 : T 58 65 6 5 0 := (join (O2 58 65 6 5 0 55) (join (PL ⟨58,65,6,5,56,some 74,642259,[],.surface⟩) (L0 (e0:=58) (e1:=65) (c:=6) (a:=5) (s0:=75) Leaves.lbank_58_5_1_75 Leaves.lbank_58_5_1_75_ok 474461 16539 Leaves.lf_58_5_1_75)))
private theorem b66_5 : T 66 70 6 5 0 := (join (O2 66 70 6 5 0 55) (join (PL ⟨66,70,6,5,56,some 64,642259,[],.surface⟩) (L0 (e0:=66) (e1:=70) (c:=6) (a:=5) (s0:=65) Leaves.lbank_66_5_1_65 Leaves.lbank_66_5_1_65_ok 475191 15809 Leaves.lf_66_5_1_65)))
private theorem b71_5 : T 71 75 6 5 0 := (join (O2 71 75 6 5 0 55) (join (PL ⟨71,75,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=71) (e1:=75) (c:=6) (a:=5) (s0:=60) Leaves.lbank_71_5_1_60 Leaves.lbank_71_5_1_60_ok 475340 15660 Leaves.lf_71_5_1_60)))
private theorem b76_5 : T 76 80 6 5 0 := (join (O2 76 80 6 5 0 55) (join (PL ⟨76,80,6,5,56,some 59,642259,[],.surface⟩) (L0 (e0:=76) (e1:=80) (c:=6) (a:=5) (s0:=60) Leaves.lbank_76_5_1_60 Leaves.lbank_76_5_1_60_ok 475671 15329 Leaves.lf_76_5_1_60)))
private theorem b81_5 : T 81 99 6 5 0 := (join (O2 81 99 6 5 0 54) (L0 (e0:=81) (e1:=99) (c:=6) (a:=5) (s0:=55) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b100_5 : T 100 900 6 5 0 := (join (O2 100 900 6 5 0 49) (L0 (e0:=100) (e1:=900) (c:=6) (a:=5) (s0:=50) Leaves.lbank_100_5_1_50 Leaves.lbank_100_5_1_50_ok 475751 15249 Leaves.lf_100_5_1_50))
private theorem b45_6 : T 45 57 7 6 0 := (join (O2 45 57 7 6 0 54) (join (PLA ⟨45,57,7,6,55,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=45) (e1:=57) (c:=7) (a:=6) (s0:=105) Leaves.lbank_45_6_1_105 Leaves.lbank_45_6_1_105_ok 466836 24164 Leaves.lf_45_6_1_105)))
private theorem b45_4_6 : T 45 47 10 4 0 := (join (O2 45 47 10 4 0 55) (join (PLA ⟨45,47,10,4,56,some 101,513807,[os_4_6109, os_4_5692],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=10) (a:=4) (s0:=102) Leaves.lbank_45_4_6_102 Leaves.lbank_45_4_6_102_ok 470759 20241 Leaves.lf_45_4_6_102)))
private theorem b45_5_4 : T 45 45 9 5 0 := (join (O2 45 45 9 5 0 49) (join (PLA ⟨45,45,9,5,50,some 104,642259,[os_5_6304, os_5_5910],.marked⟩) (L0 (e0:=45) (e1:=45) (c:=9) (a:=5) (s0:=105) Leaves.lbank_45_5_4_105 Leaves.lbank_45_5_4_105_ok 470024 20976 Leaves.lf_45_5_4_105)))
private theorem b58_5_2 : T 58 61 7 5 0 := (join (O2 58 61 7 5 0 49) (join (PLA ⟨58,61,7,5,50,some 74,642259,[os_5_6304, os_5_6309],.marked⟩) (L0 (e0:=58) (e1:=61) (c:=7) (a:=5) (s0:=75) Leaves.lbank_58_5_2_75 Leaves.lbank_58_5_2_75_ok 474461 16539 Leaves.lf_58_5_2_75)))
private theorem b58_6_1 : T 58 60 7 6 0 := (join (O2 58 60 7 6 0 44) (join (PLA ⟨58,60,7,6,45,some 104,770711,[os_6_6101, os_6_6102],.marked⟩) (L0 (e0:=58) (e1:=60) (c:=7) (a:=6) (s0:=105) Leaves.lbank_58_6_1_105 Leaves.lbank_58_6_1_105_ok 466836 24164 Leaves.lf_58_6_1_105)))
theorem catalogue : Catalogue book_61 mWidY_61 mDeg_61 where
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
end Book_61
end
end Koala6978.Mid80.Books
