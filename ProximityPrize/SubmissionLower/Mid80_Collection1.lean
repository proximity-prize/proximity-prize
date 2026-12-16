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

def book_1 : Book := ⟨161006946253184622, 9671, 5000000000000, 1490000000000⟩
abbrev mWidY_1 : ℕ := 6030
abbrev mDeg_1 : ℕ := 900

namespace Book_1
private abbrev T := Tail env 2394 2619 target book_1 mWidY_1 mDeg_1
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_1 mWidY_1 mDeg_1 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_1 mWidY_1 mDeg_1 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PLA ⟨33,37,9,3,79,some 238,385355,[os_3_121, os_3_90],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 77) (join (PLA ⟨33,37,9,4,78,some 310,513807,[os_4_109, os_4_84],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 68) (join (PLA ⟨33,37,9,5,69,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PLA ⟨38,41,13,3,79,some 182,385355,[os_3_131, os_3_90],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 77) (join (PLA ⟨38,41,13,4,78,some 218,513807,[os_4_121, os_4_84],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 68) (join (PLA ⟨38,41,13,5,69,some 256,642259,[os_5_125, os_5_17601],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PLA ⟨42,44,16,2,79,some 128,256903,[os_2_151, os_2_90],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PLA ⟨42,44,16,3,79,some 148,385355,[os_3_141, os_3_90],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 74) (join (PLA ⟨42,44,16,4,75,some 168,513807,[os_4_121, os_4_84],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 67) (join (PLA ⟨42,44,16,5,68,some 192,642259,[os_5_131, os_5_17551],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PLA ⟨45,47,16,2,79,some 106,256903,[os_2_157, os_2_90],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 85,256903,[os_2_80, os_2_159],.surface⟩) (join (PL ⟨51,900,18,2,86,some 89,256903,[os_2_84, os_2_169],.surface⟩) (join (PL ⟨51,900,18,2,90,some 90,256903,[os_2_90, os_2_181],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 76) (join (PL ⟨45,47,14,4,77,some 122,513807,[os_4_151],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 77) (join (PLA ⟨48,57,12,4,78,some 100,513807,[os_4_151, os_4_84],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 77) (join (PLA ⟨58,63,10,4,78,some 78,513807,[os_4_157, os_4_80],.marked⟩) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79)))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 68) (join (PLA ⟨45,49,11,5,69,some 124,642259,[os_5_131, os_5_17431],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 68) (join (PLA ⟨50,54,9,5,69,some 98,642259,[os_5_131, os_5_17381],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 68) (join (PLA ⟨55,63,8,5,69,some 86,642259,[os_5_131, os_5_17361],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 68) (join (PL ⟨64,69,7,5,69,some 71,642259,[],.surface⟩) (join (PL ⟨64,69,7,5,72,some 74,642259,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 62) (join (PLA ⟨55,60,7,6,63,some 90,770711,[os_6_125, os_6_17361],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 62) (join (PLA ⟨61,63,6,6,63,some 78,770711,[os_6_125, os_6_70],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 62) (join (PL ⟨64,77,6,6,63,some 70,770711,[],.surface⟩) (join (PL ⟨64,77,6,6,71,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75))))
private theorem b33_6 : Done env 2394 2619 target book_1 mWidY_1 mDeg_1 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (O2 33 54 17 6 0 60) (PLA ⟨33,54,17,6,61,some 159,770711,[os_6_121, os_6_17481],.marked⟩))
theorem catalogue : Catalogue book_1 mWidY_1 mDeg_1 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_7 mWidY_7 mDeg_7
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_7 mWidY_7 mDeg_7 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_7 mWidY_7 mDeg_7 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_7 mWidY_7 mDeg_7 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_7 mWidY_7 mDeg_7 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_7 mWidY_7 mDeg_7 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PLA ⟨33,37,9,4,79,some 310,513807,[os_4_109, os_4_84],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 71) (join (PLA ⟨33,37,9,5,72,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PLA ⟨38,41,13,4,79,some 218,513807,[os_4_121, os_4_84],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 71) (join (PLA ⟨38,41,13,5,72,some 256,642259,[os_5_125, os_5_17601],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 77) (join (PL ⟨42,44,16,4,78,some 168,513807,[os_4_157],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 69) (join (PLA ⟨42,44,16,5,70,some 192,642259,[os_5_141, os_5_17601],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 88,256903,[os_2_80, os_2_159],.surface⟩) (join (PL ⟨51,900,18,2,89,some 90,256903,[os_2_90, os_2_169],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91))))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PLA ⟨48,57,12,4,79,some 100,513807,[os_4_151, os_4_84],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 71) (join (PLA ⟨45,49,11,5,72,some 124,642259,[os_5_141, os_5_17481],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 71) (join (PLA ⟨50,54,9,5,72,some 98,642259,[os_5_141, os_5_17411],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 71) (join (PLA ⟨55,63,8,5,72,some 86,642259,[os_5_141, os_5_17391],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 71) (join (PL ⟨64,69,7,5,72,some 74,642259,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75)))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 64) (join (PLA ⟨55,60,7,6,65,some 90,770711,[os_6_131, os_6_17381],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 64) (join (PLA ⟨61,63,6,6,65,some 78,770711,[os_6_131, os_6_17361],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 64) (join (PL ⟨64,77,6,6,65,some 73,770711,[],.surface⟩) (join (PL ⟨64,77,6,6,74,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75))))
private theorem b33_6 : Done env 2394 2619 target book_7 mWidY_7 mDeg_7 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=64) (O2 33 54 17 6 0 63) (PLA ⟨33,54,17,6,64,some 159,770711,[os_6_125, os_6_17501],.marked⟩))
theorem catalogue : Catalogue book_7 mWidY_7 mDeg_7 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_13 mWidY_13 mDeg_13
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_13 mWidY_13 mDeg_13 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_13 mWidY_13 mDeg_13 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_13 mWidY_13 mDeg_13 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_13 mWidY_13 mDeg_13 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_13 mWidY_13 mDeg_13 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PLA ⟨33,37,9,4,79,some 310,513807,[os_4_109, os_4_84],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 73) (join (PLA ⟨33,37,9,5,74,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 73) (join (PLA ⟨38,41,13,5,74,some 256,642259,[os_5_125, os_5_17601],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 71) (join (PLA ⟨42,44,16,5,72,some 192,642259,[os_5_141, os_5_17601],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_80, os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PLA ⟨48,57,12,4,79,some 100,513807,[os_4_151, os_4_84],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 73) (join (PL ⟨45,49,11,5,74,some 124,642259,[os_5_141],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 73) (join (PLA ⟨50,54,9,5,74,some 98,642259,[os_5_141, os_5_17411],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 73) (join (PLA ⟨55,63,8,5,74,some 86,642259,[os_5_141, os_5_17391],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 73) (join (PL ⟨64,69,7,5,74,some 74,642259,[],.surface⟩) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75)))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 66) (join (PLA ⟨55,60,7,6,67,some 90,770711,[os_6_131, os_6_17381],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 66) (join (PLA ⟨61,63,6,6,67,some 78,770711,[os_6_131, os_6_17361],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 66) (join (PL ⟨64,77,6,6,67,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75)))
private theorem b33_6 : Done env 2394 2619 target book_13 mWidY_13 mDeg_13 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (O2 33 54 17 6 0 64) (PLA ⟨33,54,17,6,65,some 159,770711,[os_6_131, os_6_17521],.marked⟩))
theorem catalogue : Catalogue book_13 mWidY_13 mDeg_13 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_19 mWidY_19 mDeg_19
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_19 mWidY_19 mDeg_19 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_19 mWidY_19 mDeg_19 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_19 mWidY_19 mDeg_19 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_19 mWidY_19 mDeg_19 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_19 mWidY_19 mDeg_19 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PLA ⟨33,37,9,4,79,some 310,513807,[os_4_109, os_4_84],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 74) (join (PLA ⟨33,37,9,5,75,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 74) (join (PLA ⟨38,41,13,5,75,some 256,642259,[os_5_125, os_5_17601],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 73) (join (PLA ⟨42,44,16,5,74,some 192,642259,[os_5_141, os_5_17601],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_80, os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PL ⟨48,57,12,4,79,some 100,513807,[os_4_159],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 74) (join (PL ⟨45,49,11,5,75,some 124,642259,[os_5_151],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 74) (join (PL ⟨50,54,9,5,75,some 98,642259,[os_5_151],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 74) (join (PLA ⟨55,63,8,5,75,some 86,642259,[os_5_151, os_5_17411],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 74) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 68) (join (PLA ⟨55,60,7,6,69,some 90,770711,[os_6_131, os_6_17381],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 68) (join (PLA ⟨61,63,6,6,69,some 78,770711,[os_6_131, os_6_17361],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 68) (join (PL ⟨64,77,6,6,69,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75)))
private theorem b33_6 : Done env 2394 2619 target book_19 mWidY_19 mDeg_19 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=67) (O2 33 54 17 6 0 66) (PLA ⟨33,54,17,6,67,some 159,770711,[os_6_131, os_6_17521],.marked⟩))
theorem catalogue : Catalogue book_19 mWidY_19 mDeg_19 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_25 mWidY_25 mDeg_25
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_25 mWidY_25 mDeg_25 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_25 mWidY_25 mDeg_25 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_25 mWidY_25 mDeg_25 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_25 mWidY_25 mDeg_25 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_25 mWidY_25 mDeg_25 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_25) (mWidY := mWidY_25) (g := mDeg_25) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_25 mWidY_25 mDeg_25 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_25 mWidY_25 mDeg_25 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_25) (mWidY := mWidY_25) (g := mDeg_25) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PL ⟨33,37,9,4,79,some 310,513807,[os_4_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 75) (join (PLA ⟨33,37,9,5,76,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 75) (join (PLA ⟨38,41,13,5,76,some 256,642259,[os_5_125, os_5_17601],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 74) (join (PL ⟨42,44,16,5,75,some 192,642259,[os_5_151],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_80, os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PL ⟨48,57,12,4,79,some 100,513807,[os_4_159],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 75) (join (PL ⟨45,49,11,5,76,some 124,642259,[os_5_151],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 75) (join (PL ⟨50,54,9,5,76,some 98,642259,[os_5_151],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 75) (join (PLA ⟨55,63,8,5,76,some 86,642259,[os_5_151, os_5_17411],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 74) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 68) (join (PLA ⟨55,60,7,6,69,some 90,770711,[os_6_131, os_6_17381],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 68) (join (PLA ⟨61,63,6,6,69,some 78,770711,[os_6_131, os_6_17361],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 68) (join (PL ⟨64,77,6,6,69,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75)))
private theorem b33_6 : Done env 2394 2619 target book_25 mWidY_25 mDeg_25 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=68) (O2 33 54 17 6 0 67) (PLA ⟨33,54,17,6,68,some 159,770711,[os_6_131, os_6_17521],.marked⟩))
theorem catalogue : Catalogue book_25 mWidY_25 mDeg_25 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_31 mWidY_31 mDeg_31
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_31 mWidY_31 mDeg_31 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_31 mWidY_31 mDeg_31 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_31 mWidY_31 mDeg_31 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_31 mWidY_31 mDeg_31 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_31 mWidY_31 mDeg_31 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_31) (mWidY := mWidY_31) (g := mDeg_31) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_31 mWidY_31 mDeg_31 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_31 mWidY_31 mDeg_31 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_31) (mWidY := mWidY_31) (g := mDeg_31) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PL ⟨33,37,9,4,79,some 310,513807,[os_4_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 76) (join (PLA ⟨33,37,9,5,77,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 76) (join (PLA ⟨38,41,13,5,77,some 256,642259,[os_5_125, os_5_17601],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 75) (join (PL ⟨42,44,16,5,76,some 192,642259,[os_5_151],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_80, os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PL ⟨48,57,12,4,79,some 100,513807,[os_4_159],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 76) (join (PL ⟨45,49,11,5,77,some 124,642259,[os_5_151],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 77) (join (PL ⟨50,54,9,5,78,some 98,642259,[os_5_157],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 77) (join (PL ⟨55,63,8,5,78,some 86,642259,[os_5_157],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 74) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 69) (join (PL ⟨55,60,7,6,70,some 90,770711,[os_6_141],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 69) (join (PL ⟨61,63,6,6,70,some 78,770711,[os_6_141],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 69) (join (PL ⟨64,77,6,6,70,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75)))
private theorem b33_6 : Done env 2394 2619 target book_31 mWidY_31 mDeg_31 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (O2 33 54 17 6 0 68) (PLA ⟨33,54,17,6,69,some 159,770711,[os_6_131, os_6_17521],.marked⟩))
theorem catalogue : Catalogue book_31 mWidY_31 mDeg_31 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_37 mWidY_37 mDeg_37
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_37 mWidY_37 mDeg_37 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_37 mWidY_37 mDeg_37 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_37 mWidY_37 mDeg_37 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_37 mWidY_37 mDeg_37 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_37 mWidY_37 mDeg_37 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_37 mWidY_37 mDeg_37 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_37 mWidY_37 mDeg_37 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PL ⟨33,37,9,4,79,some 310,513807,[os_4_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 78) (join (PLA ⟨33,37,9,5,79,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 78) (join (PL ⟨38,41,13,5,79,some 256,642259,[os_5_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 76) (join (PL ⟨42,44,16,5,77,some 192,642259,[os_5_151],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_80, os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PL ⟨48,57,12,4,79,some 100,513807,[os_4_159],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 78) (join (PL ⟨45,49,11,5,79,some 124,642259,[os_5_159],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 78) (join (PL ⟨50,54,9,5,79,some 98,642259,[os_5_159],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 78) (join (PL ⟨55,63,8,5,79,some 86,642259,[os_5_159],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 74) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 70) (join (PL ⟨55,60,7,6,71,some 90,770711,[os_6_141],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 70) (join (PL ⟨61,63,6,6,71,some 78,770711,[os_6_141],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 70) (join (PL ⟨64,77,6,6,71,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75)))
private theorem b33_6 : Done env 2394 2619 target book_37 mWidY_37 mDeg_37 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=70) (O2 33 54 17 6 0 69) (PLA ⟨33,54,17,6,70,some 159,770711,[os_6_141, os_6_17601],.marked⟩))
theorem catalogue : Catalogue book_37 mWidY_37 mDeg_37 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_43 mWidY_43 mDeg_43
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_43 mWidY_43 mDeg_43 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_43 mWidY_43 mDeg_43 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_43 mWidY_43 mDeg_43 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_43 mWidY_43 mDeg_43 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_43 mWidY_43 mDeg_43 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_43) (mWidY := mWidY_43) (g := mDeg_43) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_43 mWidY_43 mDeg_43 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_43 mWidY_43 mDeg_43 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_43) (mWidY := mWidY_43) (g := mDeg_43) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PL ⟨33,37,9,4,79,some 310,513807,[os_4_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 78) (join (PLA ⟨33,37,9,5,79,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 78) (join (PL ⟨38,41,13,5,79,some 256,642259,[os_5_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 77) (join (PL ⟨42,44,16,5,78,some 192,642259,[os_5_157],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_80, os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PL ⟨48,57,12,4,79,some 100,513807,[os_4_159],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 78) (join (PL ⟨45,49,11,5,79,some 124,642259,[os_5_159],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 78) (join (PL ⟨50,54,9,5,79,some 98,642259,[os_5_159],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 78) (join (PL ⟨55,63,8,5,79,some 86,642259,[os_5_159],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 74) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 71) (join (PL ⟨55,60,7,6,72,some 90,770711,[os_6_141],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 71) (join (PL ⟨61,63,6,6,72,some 78,770711,[os_6_141],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 72) (join (PL ⟨64,77,6,6,73,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75)))
private theorem b33_6 : Done env 2394 2619 target book_43 mWidY_43 mDeg_43 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (O2 33 54 17 6 0 70) (PLA ⟨33,54,17,6,71,some 159,770711,[os_6_141, os_6_17601],.marked⟩))
theorem catalogue : Catalogue book_43 mWidY_43 mDeg_43 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_49 mWidY_49 mDeg_49
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_49 mWidY_49 mDeg_49 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_49 mWidY_49 mDeg_49 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_49 mWidY_49 mDeg_49 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_49 mWidY_49 mDeg_49 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_49 mWidY_49 mDeg_49 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_49) (mWidY := mWidY_49) (g := mDeg_49) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_49 mWidY_49 mDeg_49 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_49 mWidY_49 mDeg_49 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_49) (mWidY := mWidY_49) (g := mDeg_49) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PL ⟨33,37,9,4,79,some 310,513807,[os_4_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 78) (join (PLA ⟨33,37,9,5,79,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 78) (join (PL ⟨38,41,13,5,79,some 256,642259,[os_5_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 78) (join (PL ⟨42,44,16,5,79,some 192,642259,[os_5_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_80, os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PL ⟨48,57,12,4,79,some 100,513807,[os_4_159],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 78) (join (PL ⟨45,49,11,5,79,some 124,642259,[os_5_159],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 78) (join (PL ⟨50,54,9,5,79,some 98,642259,[os_5_159],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 78) (join (PL ⟨55,63,8,5,79,some 86,642259,[os_5_159],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 74) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 72) (join (PL ⟨55,60,7,6,73,some 90,770711,[os_6_141],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 72) (join (PL ⟨61,63,6,6,73,some 78,770711,[os_6_141],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 72) (join (PL ⟨64,77,6,6,73,some 74,770711,[],.surface⟩) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75)))
private theorem b33_6 : Done env 2394 2619 target book_49 mWidY_49 mDeg_49 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (O2 33 54 17 6 0 71) (PLA ⟨33,54,17,6,72,some 159,770711,[os_6_141, os_6_17601],.marked⟩))
theorem catalogue : Catalogue book_49 mWidY_49 mDeg_49 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_55 mWidY_55 mDeg_55
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_55 mWidY_55 mDeg_55 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_55 mWidY_55 mDeg_55 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_55 mWidY_55 mDeg_55 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_55 mWidY_55 mDeg_55 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_55 mWidY_55 mDeg_55 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_55) (mWidY := mWidY_55) (g := mDeg_55) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_55 mWidY_55 mDeg_55 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_55 mWidY_55 mDeg_55 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_55) (mWidY := mWidY_55) (g := mDeg_55) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PL ⟨33,37,9,4,79,some 310,513807,[os_4_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 78) (join (PLA ⟨33,37,9,5,79,some 412,642259,[os_5_109, os_5_17601],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 78) (join (PL ⟨38,41,13,5,79,some 256,642259,[os_5_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 78) (join (PL ⟨42,44,16,5,79,some 192,642259,[os_5_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_80, os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PL ⟨48,57,12,4,79,some 100,513807,[os_4_159],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 78) (join (PL ⟨45,49,11,5,79,some 124,642259,[os_5_159],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 78) (join (PL ⟨50,54,9,5,79,some 98,642259,[os_5_159],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 78) (join (PL ⟨55,63,8,5,79,some 86,642259,[os_5_159],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 74) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 74) (join (PL ⟨55,60,7,6,75,some 90,770711,[os_6_151],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 74) (join (PL ⟨61,63,6,6,75,some 78,770711,[os_6_151],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 74) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75))
private theorem b33_6 : Done env 2394 2619 target book_55 mWidY_55 mDeg_55 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (O2 33 54 17 6 0 72) (PLA ⟨33,54,17,6,73,some 159,770711,[os_6_141, os_6_17601],.marked⟩))
theorem catalogue : Catalogue book_55 mWidY_55 mDeg_55 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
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
private abbrev T := Tail env 2394 2619 target book_61 mWidY_61 mDeg_61
private theorem PL (b : Row env 2394 2619)
    (ok : b.check target book_61 mWidY_61 mDeg_61 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2394 2619 target book_61 mWidY_61 mDeg_61 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem PLA (b : Row env 2394 2619)
    (ok : b.axisCheck2394 target book_61 mWidY_61 mDeg_61 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 b.graph := by decide) :
    Done env 2394 2619 target book_61 mWidY_61 mDeg_61 (Koala6978.Band78.OrdinaryRouteS2.region b) := Koala6978.Band78.OrdinaryRouteS2.plain_axis2394 b ok wt
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) :
    Done env 2394 2619 target book_61 mWidY_61 mDeg_61 r :=
  power_rect_bank (env := env) (first := 2394) (last := 2619) (target := target) (m := book_61) (mWidY := mWidY_61) (g := mDeg_61) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 78 := by decide)
    (h5 : order2Check book_61 mWidY_61 mDeg_61 e0 c a s1 = true := by decide +kernel) :
    Done env 2394 2619 target book_61 mWidY_61 mDeg_61 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_61) (mWidY := mWidY_61) (g := mDeg_61) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128452 - 1) loS shS)) 2619 2394 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128452 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2619 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2394) ≤ bk.shape.m * 179516 := by decide) (h7 : bk.shape.J < 131071 - 2619 := by decide)
    (h8 : bk.shape.m * 179516 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179516 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128452 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b33_1 : T 33 37 9 1 0 := (join (PL ⟨33,37,9,1,0,some 146,128451,[],.affine⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=1) (s0:=147) Leaves.lbank_33_1_8_147 Leaves.lbank_33_1_8_147_ok 473337 17663 Leaves.lf_33_1_8_147))
private theorem b33_2 : T 33 37 9 2 0 := (join (O2 33 37 9 2 0 78) (join (PL ⟨33,37,9,2,79,some 184,256903,[os_2_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=2) (s0:=185) Leaves.lbank_33_2_7_185 Leaves.lbank_33_2_7_185_ok 469389 21611 Leaves.lf_33_2_7_185)))
private theorem b33_3 : T 33 37 9 3 0 := (join (O2 33 37 9 3 0 78) (join (PL ⟨33,37,9,3,79,some 238,385355,[os_3_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=3) (s0:=239) Leaves.lbank_33_3_6_239 Leaves.lbank_33_3_6_239_ok 463418 27582 Leaves.lf_33_3_6_239)))
private theorem b33_4 : T 33 37 9 4 0 := (join (O2 33 37 9 4 0 78) (join (PL ⟨33,37,9,4,79,some 310,513807,[os_4_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=4) (s0:=311) Leaves.lbank_33_4_5_311 Leaves.lbank_33_4_5_311_ok 453612 37388 Leaves.lf_33_4_5_311)))
private theorem b33_5 : T 33 37 9 5 0 := (join (O2 33 37 9 5 0 78) (join (PL ⟨33,37,9,5,79,some 412,642259,[os_5_159],.marked⟩) (L0 (e0:=33) (e1:=37) (c:=9) (a:=5) (s0:=413) Leaves.lbank_33_5_4_413 Leaves.lbank_33_5_4_413_ok 448569 42431 Leaves.lf_33_5_4_413)))
private theorem b38_1 : T 38 41 13 1 0 := (join (PL ⟨38,41,13,1,0,some 126,128451,[],.affine⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=1) (s0:=127) Leaves.lbank_38_1_12_127 Leaves.lbank_38_1_12_127_ok 473337 17663 Leaves.lf_38_1_12_127))
private theorem b38_2 : T 38 41 13 2 0 := (join (O2 38 41 13 2 0 78) (join (PL ⟨38,41,13,2,79,some 150,256903,[os_2_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=2) (s0:=151) Leaves.lbank_38_2_11_145 Leaves.lbank_38_2_11_145_ok 469389 21611 Leaves.lf_38_2_11_145)))
private theorem b38_3 : T 38 41 13 3 0 := (join (O2 38 41 13 3 0 78) (join (PL ⟨38,41,13,3,79,some 182,385355,[os_3_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=3) (s0:=183) Leaves.lbank_38_3_10_163 Leaves.lbank_38_3_10_163_ok 463418 27582 Leaves.lf_38_3_10_163)))
private theorem b38_4 : T 38 41 13 4 0 := (join (O2 38 41 13 4 0 78) (join (PL ⟨38,41,13,4,79,some 218,513807,[os_4_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=4) (s0:=219) Leaves.lbank_38_4_9_181 Leaves.lbank_38_4_9_181_ok 453612 37388 Leaves.lf_38_4_9_181)))
private theorem b38_5 : T 38 41 13 5 0 := (join (O2 38 41 13 5 0 78) (join (PL ⟨38,41,13,5,79,some 256,642259,[os_5_159],.marked⟩) (L0 (e0:=38) (e1:=41) (c:=13) (a:=5) (s0:=257) Leaves.lbank_38_5_8_181 Leaves.lbank_38_5_8_181_ok 448569 42431 Leaves.lf_38_5_8_181)))
private theorem b42_1 : T 42 44 16 1 0 := (join (PL ⟨42,44,16,1,0,some 110,128451,[],.affine⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=1) (s0:=111) Leaves.lbank_42_1_15_109 Leaves.lbank_42_1_15_109_ok 472192 18808 Leaves.lf_42_1_15_109))
private theorem b42_2 : T 42 44 16 2 0 := (join (O2 42 44 16 2 0 78) (join (PL ⟨42,44,16,2,79,some 128,256903,[os_2_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=2) (s0:=129) Leaves.lbank_42_2_14_127 Leaves.lbank_42_2_14_127_ok 466615 24385 Leaves.lf_42_2_14_127)))
private theorem b42_3 : T 42 44 16 3 0 := (join (O2 42 44 16 3 0 78) (join (PL ⟨42,44,16,3,79,some 148,385355,[os_3_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=3) (s0:=149) Leaves.lbank_42_3_13_127 Leaves.lbank_42_3_13_127_ok 462082 28918 Leaves.lf_42_3_13_127)))
private theorem b42_4 : T 42 44 16 4 0 := (join (O2 42 44 16 4 0 78) (join (PL ⟨42,44,16,4,79,some 168,513807,[os_4_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=4) (s0:=169) Leaves.lbank_42_4_12_127 Leaves.lbank_42_4_12_127_ok 461840 29160 Leaves.lf_42_4_12_127)))
private theorem b42_5 : T 42 44 16 5 0 := (join (O2 42 44 16 5 0 78) (join (PL ⟨42,44,16,5,79,some 192,642259,[os_5_159],.marked⟩) (L0 (e0:=42) (e1:=44) (c:=16) (a:=5) (s0:=193) Leaves.lbank_42_5_11_127 Leaves.lbank_42_5_11_127_ok 460386 30614 Leaves.lf_42_5_11_127)))
private theorem b45_1 : T 45 900 21 1 0 := (join (PL ⟨45,900,21,1,0,some 116,128451,[],.affine⟩) (L0 (e0:=45) (e1:=900) (c:=21) (a:=1) (s0:=117) Leaves.lbank_45_1_20_117 Leaves.lbank_45_1_20_117_ok 472192 18808 Leaves.lf_45_1_20_117))
private theorem b45_2 : T 45 47 16 2 0 := (join (O2 45 47 16 2 0 78) (join (PL ⟨45,47,16,2,79,some 106,256903,[os_2_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=16) (a:=2) (s0:=107) Leaves.lbank_45_2_14_107 Leaves.lbank_45_2_14_107_ok 469389 21611 Leaves.lf_45_2_14_107)))
private theorem b48_2 : T 48 49 18 2 0 := (join (O2 48 49 18 2 0 78) (join (PL ⟨48,49,18,2,79,some 96,256903,[os_2_159],.surface⟩) (L0 (e0:=48) (e1:=49) (c:=18) (a:=2) (s0:=97) Leaves.lbank_48_2_16_97 Leaves.lbank_48_2_16_97_ok 469389 21611 Leaves.lf_48_2_16_97)))
private theorem b50_2 : T 50 50 19 2 0 := (join (O2 50 50 19 2 0 78) (join (PL ⟨50,50,19,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=50) (e1:=50) (c:=19) (a:=2) (s0:=91) Leaves.lbank_50_2_17_91 Leaves.lbank_50_2_17_91_ok 471241 19759 Leaves.lf_50_2_17_91)))
private theorem b51_2 : T 51 900 18 2 0 := (join (O2 51 900 18 2 0 78) (join (PL ⟨51,900,18,2,79,some 90,256903,[os_2_159],.surface⟩) (L0 (e0:=51) (e1:=900) (c:=18) (a:=2) (s0:=91) Leaves.lbank_51_2_16_91 Leaves.lbank_51_2_16_91_ok 471241 19759 Leaves.lf_51_2_16_91)))
private theorem b45_3 : T 45 58 17 3 0 := (join (O2 45 58 17 3 0 78) (join (PLA ⟨45,58,17,3,79,some 118,385355,[os_3_151, os_3_90],.marked⟩) (L0 (e0:=45) (e1:=58) (c:=17) (a:=3) (s0:=119) Leaves.lbank_45_3_14_119 Leaves.lbank_45_3_14_119_ok 463418 27582 Leaves.lf_45_3_14_119)))
private theorem b59_3 : T 59 900 16 3 0 := (join (O2 59 900 16 3 0 76) (L0 (e0:=59) (e1:=900) (c:=16) (a:=3) (s0:=77) Leaves.lbank_59_3_13_77 Leaves.lbank_59_3_13_77_ok 477651 13349 Leaves.lf_59_3_13_77))
private theorem b45_4 : T 45 47 14 4 0 := (join (O2 45 47 14 4 0 78) (join (PL ⟨45,47,14,4,79,some 122,513807,[os_4_159],.marked⟩) (L0 (e0:=45) (e1:=47) (c:=14) (a:=4) (s0:=123) Leaves.lbank_45_4_10_123 Leaves.lbank_45_4_10_123_ok 462547 28453 Leaves.lf_45_4_10_123)))
private theorem b48_4 : T 48 57 12 4 0 := (join (O2 48 57 12 4 0 78) (join (PL ⟨48,57,12,4,79,some 100,513807,[os_4_159],.marked⟩) (L0 (e0:=48) (e1:=57) (c:=12) (a:=4) (s0:=101) Leaves.lbank_48_4_8_101 Leaves.lbank_48_4_8_101_ok 470759 20241 Leaves.lf_48_4_8_101)))
private theorem b58_4 : T 58 63 10 4 0 := (join (O2 58 63 10 4 0 78) (L0 (e0:=58) (e1:=63) (c:=10) (a:=4) (s0:=79) Leaves.lbank_58_4_6_79 Leaves.lbank_58_4_6_79_ok 476688 14312 Leaves.lf_58_4_6_79))
private theorem b64_4 : T 64 70 10 4 0 := (join (O2 64 70 10 4 0 72) (L0 (e0:=64) (e1:=70) (c:=10) (a:=4) (s0:=73) Leaves.lbank_64_4_6_73 Leaves.lbank_64_4_6_73_ok 477639 13361 Leaves.lf_64_4_6_73))
private theorem b71_4 : T 71 900 8 4 0 := (join (O2 71 900 8 4 0 66) (L0 (e0:=71) (e1:=900) (c:=8) (a:=4) (s0:=67) Leaves.lbank_71_4_4_67 Leaves.lbank_71_4_4_67_ok 477639 13361 Leaves.lf_71_4_4_67))
private theorem b45_5 : T 45 49 11 5 0 := (join (O2 45 49 11 5 0 78) (join (PL ⟨45,49,11,5,79,some 124,642259,[os_5_159],.marked⟩) (L0 (e0:=45) (e1:=49) (c:=11) (a:=5) (s0:=125) Leaves.lbank_45_5_6_125 Leaves.lbank_45_5_6_125_ok 470024 20976 Leaves.lf_45_5_6_125)))
private theorem b50_5 : T 50 54 9 5 0 := (join (O2 50 54 9 5 0 78) (join (PL ⟨50,54,9,5,79,some 98,642259,[os_5_159],.marked⟩) (L0 (e0:=50) (e1:=54) (c:=9) (a:=5) (s0:=99) Leaves.lbank_50_5_4_99 Leaves.lbank_50_5_4_99_ok 470024 20976 Leaves.lf_50_5_4_99)))
private theorem b55_5 : T 55 63 8 5 0 := (join (O2 55 63 8 5 0 78) (join (PL ⟨55,63,8,5,79,some 86,642259,[os_5_159],.marked⟩) (L0 (e0:=55) (e1:=63) (c:=8) (a:=5) (s0:=87) Leaves.lbank_55_5_3_87 Leaves.lbank_55_5_3_87_ok 474461 16539 Leaves.lf_55_5_3_87)))
private theorem b64_5 : T 64 69 7 5 0 := (join (O2 64 69 7 5 0 74) (L0 (e0:=64) (e1:=69) (c:=7) (a:=5) (s0:=75) Leaves.lbank_64_5_2_75 Leaves.lbank_64_5_2_75_ok 475671 15329 Leaves.lf_64_5_2_75))
private theorem b70_5 : T 70 80 7 5 0 := (join (O2 70 80 7 5 0 68) (L0 (e0:=70) (e1:=80) (c:=7) (a:=5) (s0:=69) Leaves.lbank_70_5_2_69 Leaves.lbank_70_5_2_69_ok 475751 15249 Leaves.lf_70_5_2_69))
private theorem b81_5 : T 81 900 6 5 0 := (join (O2 81 900 6 5 0 62) (L0 (e0:=81) (e1:=900) (c:=6) (a:=5) (s0:=63) Leaves.lbank_81_5_1_55 Leaves.lbank_81_5_1_55_ok 475702 15298 Leaves.lf_81_5_1_55))
private theorem b55_6 : T 55 60 7 6 0 := (join (O2 55 60 7 6 0 75) (join (PL ⟨55,60,7,6,76,some 90,770711,[os_6_151],.marked⟩) (L0 (e0:=55) (e1:=60) (c:=7) (a:=6) (s0:=91) Leaves.lbank_55_6_1_91 Leaves.lbank_55_6_1_91_ok 466836 24164 Leaves.lf_55_6_1_91)))
private theorem b61_6 : T 61 63 6 6 0 := (join (O2 61 63 6 6 0 75) (join (PL ⟨61,63,6,6,76,some 78,770711,[os_6_151],.marked⟩) (L0 (e0:=61) (e1:=63) (c:=6) (a:=6) (s0:=79) Leaves.lbank_61_6_0_79 Leaves.lbank_61_6_0_79_ok 466836 24164 Leaves.lf_61_6_0_79)))
private theorem b64_6 : T 64 77 6 6 0 := (join (O2 64 77 6 6 0 74) (L0 (e0:=64) (e1:=77) (c:=6) (a:=6) (s0:=75) Leaves.lbank_64_6_0_75 Leaves.lbank_64_6_0_75_ok 466836 24164 Leaves.lf_64_6_0_75))
private theorem b33_6 : Done env 2394 2619 target book_61 mWidY_61 mDeg_61 ⟨33,54,17,6,0,some 159⟩ := (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (O2 33 54 17 6 0 73) (PLA ⟨33,54,17,6,74,some 159,770711,[os_6_141, os_6_17601],.marked⟩))
theorem catalogue : Catalogue book_61 mWidY_61 mDeg_61 where
  p33_1 := b33_1
  p33_2 := b33_2
  p33_3 := b33_3
  p33_4 := b33_4
  p33_5 := b33_5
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
  p48_2 := b48_2
  p50_2 := b50_2
  p51_2 := b51_2
  p45_3 := b45_3
  p59_3 := b59_3
  p45_4 := b45_4
  p48_4 := b48_4
  p58_4 := b58_4
  p64_4 := b64_4
  p71_4 := b71_4
  p45_5 := b45_5
  p50_5 := b50_5
  p55_5 := b55_5
  p64_5 := b64_5
  p70_5 := b70_5
  p81_5 := b81_5
  p55_6 := b55_6
  p61_6 := b61_6
  p64_6 := b64_6
  p33_6 := b33_6
end Book_61
end
end Koala6978.Mid80.Books
