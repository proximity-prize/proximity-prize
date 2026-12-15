import ProximityPrize.SubmissionLower.Mid80_Catalogue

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
private abbrev T := Tail env 2419 2519 target book_11 mWidY_11 mDeg_11
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_11 mWidY_11 mDeg_11 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_11 mWidY_11 mDeg_11 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_11 mWidY_11 mDeg_11 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_11 mWidY_11 mDeg_11 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 49) (join (PL ⟨34,37,15,4,50,some 50,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨34,37,15,4,51,some 179,514207,[os_4_6102, os_4_6101],.marked⟩) (join (PL ⟨34,37,15,4,180,some 307,514207,[os_4_4418, os_4_4607],.marked⟩) (join (PL ⟨34,37,15,4,308,some 308,514207,[os_4_1194, os_4_4174],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 44,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨34,37,15,5,45,some 180,642759,[os_5_6297, os_5_6296],.marked⟩) (join (PL ⟨34,37,15,5,181,some 316,642759,[os_5_1310, os_5_1149],.marked⟩) (join (PL ⟨34,37,15,5,317,some 410,642759,[os_5_809, os_5_800],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 40,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,41,some 372,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,373,some 634,771311,[os_6_6148, os_6_586],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 472,899863,[os_7_1978, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,473,some 1052,899863,[os_7_5510, os_7_3917],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 49) (join (PL ⟨38,44,16,4,50,some 178,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨38,44,16,4,179,some 194,514207,[os_4_4418, os_4_3749],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 187,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨38,44,16,5,188,some 234,642759,[os_5_5973, os_5_836],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 236,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,237,some 278,771311,[os_6_1887, os_6_3494],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 108,514207,[os_4_6099, os_4_6098],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 42) (join (PL ⟨45,51,17,5,43,some 43,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,44,some 122,642759,[os_5_6294, os_5_6295],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 54) (join (PL ⟨52,57,19,3,55,some 55,385655,[os_3_1719, os_3_3712],.surface⟩) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 46) (join (PL ⟨52,57,19,4,47,some 57,514207,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨52,57,19,4,58,some 68,514207,[os_4_6111, os_4_6112],.marked⟩) (join (PL ⟨52,57,19,4,69,some 84,514207,[os_4_615, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 72,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨52,57,19,5,73,some 88,642759,[os_5_6046, os_5_5919],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 53) (join (PL ⟨58,63,20,3,54,some 64,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨58,63,20,3,65,some 66,385655,[os_3_895, os_3_2778],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 45) (join (PL ⟨58,63,20,4,46,some 52,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨58,63,20,4,53,some 59,514207,[os_4_6105, os_4_6104],.marked⟩) (join (PL ⟨58,63,20,4,60,some 66,514207,[os_4_6114, os_4_6115],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 44,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,45,some 48,642759,[os_5_6297, os_5_6296],.surface⟩) (join (PL ⟨58,63,20,5,49,some 68,642759,[os_5_6303, os_5_6302],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 56,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨64,900,21,3,57,some 60,385655,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_11

private theorem small_11 : pricesS2 target book_11 mWidY_11 33 = true := by decide +kernel

theorem count_11 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_11.fee book_11.ordinateCredit book_11.seedCredit mDeg_11 book_11.seedMass mWidY_11)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_11.catalogue small_11 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_12 mWidY_12 mDeg_12
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_12 mWidY_12 mDeg_12 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_12 mWidY_12 mDeg_12 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_12 mWidY_12 mDeg_12 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_12) (mWidY := mWidY_12) (g := mDeg_12) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_12 mWidY_12 mDeg_12 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_12 mWidY_12 mDeg_12 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_12) (mWidY := mWidY_12) (g := mDeg_12) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 179,514207,[os_4_6102, os_4_6101],.marked⟩) (join (PL ⟨34,37,15,4,180,some 308,514207,[os_4_4418, os_4_4607],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 184,642759,[os_5_6297, os_5_6296],.marked⟩) (join (PL ⟨34,37,15,5,185,some 324,642759,[os_5_5973, os_5_1480],.marked⟩) (join (PL ⟨34,37,15,5,325,some 410,642759,[os_5_2006, os_5_3242],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 381,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,382,some 634,771311,[os_6_6148, os_6_952],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 37,899863,[os_7_1978, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,38,some 484,899863,[os_7_1978, os_7_2355],.marked⟩) (join (PL ⟨34,37,15,7,485,some 1052,899863,[os_7_5510, os_7_3917],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 49) (join (PL ⟨38,44,16,4,50,some 50,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨38,44,16,4,51,some 122,514207,[os_4_6102, os_4_6101],.marked⟩) (join (PL ⟨38,44,16,4,123,some 194,514207,[os_4_1149, os_4_4526],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 44,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨38,44,16,5,45,some 125,642759,[os_5_6297, os_5_6296],.marked⟩) (join (PL ⟨38,44,16,5,126,some 206,642759,[os_5_2093, os_5_3515],.marked⟩) (join (PL ⟨38,44,16,5,207,some 234,642759,[os_5_2724, os_5_2049],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 40,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,41,some 243,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,244,some 278,771311,[os_6_320, os_6_3494],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 49,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨45,51,17,4,50,some 108,514207,[os_4_6099, os_4_6100],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 122,642759,[os_5_6294, os_5_6295],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 71,514207,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨52,57,19,4,72,some 84,514207,[os_4_4310, os_4_1117],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 42,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨52,57,19,5,43,some 63,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨52,57,19,5,64,some 84,642759,[os_5_5910, os_5_5454],.marked⟩) (join (PL ⟨52,57,19,5,85,some 88,642759,[os_5_2088, os_5_725],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 60,385655,[os_3_1719, os_3_3712],.surface⟩) (join (PL ⟨58,63,20,3,61,some 66,385655,[os_3_4400, os_3_692],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 51,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨58,63,20,4,52,some 55,514207,[os_4_6102, os_4_6103],.surface⟩) (join (PL ⟨58,63,20,4,56,some 66,514207,[os_4_6108, os_4_6109],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 41,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,42,some 49,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨58,63,20,5,50,some 68,642759,[os_5_6303, os_5_6304],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 53,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨64,900,21,3,54,some 60,385655,[os_3_1950, os_3_140],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_12

private theorem small_12 : pricesS2 target book_12 mWidY_12 33 = true := by decide +kernel

theorem count_12 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_12.fee book_12.ordinateCredit book_12.seedCredit mDeg_12 book_12.seedMass mWidY_12)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_12.catalogue small_12 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_13 mWidY_13 mDeg_13
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_13 mWidY_13 mDeg_13 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_13 mWidY_13 mDeg_13 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_13 mWidY_13 mDeg_13 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_13 mWidY_13 mDeg_13 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 308,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 333,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨34,37,15,5,334,some 410,642759,[os_5_5194, os_5_3242],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 41,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,42,some 393,771311,[os_6_4363, os_6_2499],.marked⟩) (join (PL ⟨34,37,15,6,394,some 634,771311,[os_6_6148, os_6_3693],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 498,899863,[os_7_1978, os_7_2355],.marked⟩) (join (PL ⟨34,37,15,7,499,some 1052,899863,[os_7_6345, os_7_2016],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 194,514207,[os_4_6102, os_4_6101],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 129,642759,[os_5_6297, os_5_6296],.marked⟩) (join (PL ⟨38,44,16,5,130,some 213,642759,[os_5_208, os_5_4084],.marked⟩) (join (PL ⟨38,44,16,5,214,some 234,642759,[os_5_2724, os_5_2049],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 251,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,252,some 278,771311,[os_6_2371, os_6_61],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 50,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨45,51,17,4,51,some 108,514207,[os_4_6102, os_4_6101],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 122,642759,[os_5_6297, os_5_6296],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨52,57,19,4,49,some 66,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨52,57,19,4,67,some 84,514207,[os_4_5692, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 65,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨52,57,19,5,66,some 87,642759,[os_5_4707, os_5_5933],.marked⟩) (join (PL ⟨52,57,19,5,88,some 88,642759,[os_5_316, os_5_5610],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨58,63,20,4,48,some 56,514207,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514207,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,642759,[os_5_6291, os_5_6292],.surface⟩) (join (PL ⟨58,63,20,5,43,some 51,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨58,63,20,5,52,some 59,642759,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨58,63,20,5,60,some 68,642759,[os_5_2171, os_5_4320],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 54,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨64,900,21,3,55,some 60,385655,[os_3_1719, os_3_3712],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_13

private theorem small_13 : pricesS2 target book_13 mWidY_13 33 = true := by decide +kernel

theorem count_13 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_13.fee book_13.ordinateCredit book_13.seedCredit mDeg_13 book_13.seedMass mWidY_13)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_13.catalogue small_13 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_14 mWidY_14 mDeg_14
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_14 mWidY_14 mDeg_14 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_14 mWidY_14 mDeg_14 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_14 mWidY_14 mDeg_14 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_14) (mWidY := mWidY_14) (g := mDeg_14) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_14 mWidY_14 mDeg_14 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_14 mWidY_14 mDeg_14 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_14) (mWidY := mWidY_14) (g := mDeg_14) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 52) (join (PL ⟨34,37,15,4,53,some 308,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 46) (join (PL ⟨34,37,15,5,47,some 204,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨34,37,15,5,205,some 362,642759,[os_5_2724, os_5_5539],.marked⟩) (join (PL ⟨34,37,15,5,363,some 410,642759,[os_5_5839, os_5_5982],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,43,some 407,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,408,some 634,771311,[os_6_6148, os_6_2531],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 529,899863,[os_7_6176, os_7_675],.marked⟩) (join (PL ⟨34,37,15,7,530,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 194,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 221,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨38,44,16,5,222,some 234,642759,[os_5_2574, os_5_3952],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 260,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,261,some 278,771311,[os_6_3741, os_6_61],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 108,514207,[os_4_6102, os_4_6101],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 45,642759,[os_5_6297, os_5_6296],.marked⟩) (join (PL ⟨45,51,17,5,46,some 122,642759,[os_5_6297, os_5_6298],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨52,57,19,4,50,some 84,514207,[os_4_6099, os_4_6100],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 43) (join (PL ⟨52,57,19,5,44,some 88,642759,[os_5_6294, os_5_6295],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,49,some 54,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨58,63,20,4,55,some 60,514207,[os_4_6108, os_4_6107],.marked⟩) (join (PL ⟨58,63,20,4,61,some 66,514207,[os_4_6117, os_4_6116],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 52,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨58,63,20,5,53,some 62,642759,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨58,63,20,5,63,some 68,642759,[os_5_5910, os_5_3916],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 55,385655,[os_3_1719, os_3_3712],.surface⟩) (join (PL ⟨64,900,21,3,56,some 60,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_14

private theorem small_14 : pricesS2 target book_14 mWidY_14 33 = true := by decide +kernel

theorem count_14 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_14.fee book_14.ordinateCredit book_14.seedCredit mDeg_14 book_14.seedMass mWidY_14)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_14.catalogue small_14 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_15 mWidY_15 mDeg_15
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_15 mWidY_15 mDeg_15 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_15 mWidY_15 mDeg_15 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_15 mWidY_15 mDeg_15 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_15) (mWidY := mWidY_15) (g := mDeg_15) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_15 mWidY_15 mDeg_15 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_15 mWidY_15 mDeg_15 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_15) (mWidY := mWidY_15) (g := mDeg_15) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨34,37,15,4,50,some 271,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨34,37,15,4,272,some 308,514207,[os_4_3833, os_4_1136],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 284,642759,[os_5_6294, os_5_454],.marked⟩) (join (PL ⟨34,37,15,5,285,some 410,642759,[os_5_4542, os_5_1554],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 356,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,357,some 634,771311,[os_6_5691, os_6_454],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 441,899863,[os_7_396, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,442,some 1052,899863,[os_7_698, os_7_3050],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 110,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,111,some 171,514207,[os_4_2267, os_4_1605],.marked⟩) (join (PL ⟨38,44,16,4,172,some 194,514207,[os_4_6031, os_4_1755],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 111,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,112,some 179,642759,[os_5_2317, os_5_1315],.marked⟩) (join (PL ⟨38,44,16,5,180,some 234,642759,[os_5_3548, os_5_176],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 226,771311,[os_6_1996, os_6_3799],.marked⟩) (join (PL ⟨38,44,16,6,227,some 278,771311,[os_6_2135, os_6_5477],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 99,514207,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨45,51,17,4,100,some 108,514207,[os_4_1773, os_4_2349],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨45,51,17,5,43,some 79,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,80,some 116,642759,[os_5_2474, os_5_1302],.marked⟩) (join (PL ⟨45,51,17,5,117,some 122,642759,[os_5_1202, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨52,57,19,3,55,some 67,385655,[os_3_1719, os_3_3712],.marked⟩) (join (PL ⟨52,57,19,3,68,some 79,385655,[os_3_4167, os_3_4305],.marked⟩) (join (PL ⟨52,57,19,3,80,some 80,385655,[os_3_2158, os_3_345],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 55,514207,[os_4_6093, os_4_6094],.marked⟩) (join (PL ⟨52,57,19,4,56,some 84,514207,[os_4_6108, os_4_6109],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 54,642759,[os_5_6291, os_5_6290],.marked⟩) (join (PL ⟨52,57,19,5,55,some 68,642759,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨52,57,19,5,69,some 88,642759,[os_5_1062, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385655,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385655,[os_3_2833, os_3_2355],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 48,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨58,63,20,4,49,some 51,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨58,63,20,4,52,some 57,514207,[os_4_6102, os_4_6103],.surface⟩) (join (PL ⟨58,63,20,4,58,some 66,514207,[os_4_6111, os_4_6112],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642759,[os_5_6288, os_5_6289],.surface⟩) (join (PL ⟨58,63,20,5,41,some 44,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,45,some 47,642759,[os_5_6297, os_5_6296],.surface⟩) (join (PL ⟨58,63,20,5,48,some 62,642759,[os_5_6300, os_5_6301],.marked⟩) (join (PL ⟨58,63,20,5,63,some 68,642759,[os_5_5910, os_5_3916],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 54,385655,[os_3_5044, os_3_4709],.surface⟩) (join (PL ⟨64,900,21,3,55,some 57,385655,[os_3_1719, os_3_3712],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385655,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_15

private theorem small_15 : pricesS2 target book_15 mWidY_15 33 = true := by decide +kernel

theorem count_15 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_15.fee book_15.ordinateCredit book_15.seedCredit mDeg_15 book_15.seedMass mWidY_15)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_15.catalogue small_15 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_16 mWidY_16 mDeg_16
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_16 mWidY_16 mDeg_16 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_16 mWidY_16 mDeg_16 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_16 mWidY_16 mDeg_16 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_16 mWidY_16 mDeg_16 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨34,37,15,4,50,some 272,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨34,37,15,4,273,some 308,514207,[os_4_3833, os_4_1136],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 285,642759,[os_5_6294, os_5_454],.marked⟩) (join (PL ⟨34,37,15,5,286,some 410,642759,[os_5_4542, os_5_1554],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 358,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,359,some 634,771311,[os_6_5691, os_6_454],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899863,[os_7_396, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,37,some 456,899863,[os_7_1978, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,457,some 1052,899863,[os_7_698, os_7_3050],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 110,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,111,some 172,514207,[os_4_2267, os_4_1605],.marked⟩) (join (PL ⟨38,44,16,4,173,some 194,514207,[os_4_6031, os_4_3749],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 111,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,112,some 180,642759,[os_5_2317, os_5_1315],.marked⟩) (join (PL ⟨38,44,16,5,181,some 234,642759,[os_5_1310, os_5_176],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 227,771311,[os_6_1996, os_6_3799],.marked⟩) (join (PL ⟨38,44,16,6,228,some 278,771311,[os_6_2135, os_6_5477],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 99,514207,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨45,51,17,4,100,some 108,514207,[os_4_1773, os_4_2349],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨45,51,17,5,43,some 79,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,80,some 116,642759,[os_5_2474, os_5_1302],.marked⟩) (join (PL ⟨45,51,17,5,117,some 122,642759,[os_5_1202, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 54) (join (PL ⟨52,57,19,3,55,some 67,385655,[os_3_1719, os_3_3712],.marked⟩) (join (PL ⟨52,57,19,3,68,some 79,385655,[os_3_4167, os_3_4305],.marked⟩) (join (PL ⟨52,57,19,3,80,some 80,385655,[os_3_2158, os_3_345],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨52,57,19,4,47,some 56,514207,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨52,57,19,4,57,some 65,514207,[os_4_6111, os_4_6110],.marked⟩) (join (PL ⟨52,57,19,4,66,some 84,514207,[os_4_6117, os_4_6118],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 55,642759,[os_5_6291, os_5_6290],.marked⟩) (join (PL ⟨52,57,19,5,56,some 69,642759,[os_5_6312, os_5_6313],.marked⟩) (join (PL ⟨52,57,19,5,70,some 88,642759,[os_5_1062, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,54,some 63,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385655,[os_3_2833, os_3_2355],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨58,63,20,4,52,some 57,514207,[os_4_6102, os_4_6103],.surface⟩) (join (PL ⟨58,63,20,4,58,some 66,514207,[os_4_6111, os_4_6112],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642759,[os_5_6288, os_5_6289],.surface⟩) (join (PL ⟨58,63,20,5,41,some 44,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,45,some 47,642759,[os_5_6297, os_5_6296],.surface⟩) (join (PL ⟨58,63,20,5,48,some 63,642759,[os_5_6300, os_5_6301],.marked⟩) (join (PL ⟨58,63,20,5,64,some 68,642759,[os_5_5910, os_5_5454],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 54,385655,[os_3_5044, os_3_4709],.surface⟩) (join (PL ⟨64,900,21,3,55,some 57,385655,[os_3_1719, os_3_3712],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385655,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_16

private theorem small_16 : pricesS2 target book_16 mWidY_16 33 = true := by decide +kernel

theorem count_16 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_16.fee book_16.ordinateCredit book_16.seedCredit mDeg_16 book_16.seedMass mWidY_16)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_16.catalogue small_16 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_17 mWidY_17 mDeg_17
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_17 mWidY_17 mDeg_17 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_17 mWidY_17 mDeg_17 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_17 mWidY_17 mDeg_17 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_17 mWidY_17 mDeg_17 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 49) (join (PL ⟨34,37,15,4,50,some 274,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨34,37,15,4,275,some 308,514207,[os_4_3833, os_4_1136],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 287,642759,[os_5_6294, os_5_454],.marked⟩) (join (PL ⟨34,37,15,5,288,some 410,642759,[os_5_4542, os_5_1554],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 361,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,362,some 634,771311,[os_6_5691, os_6_5882],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899863,[os_7_396, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,37,some 459,899863,[os_7_1978, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,460,some 1052,899863,[os_7_698, os_7_3050],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 111,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,112,some 173,514207,[os_4_2267, os_4_1605],.marked⟩) (join (PL ⟨38,44,16,4,174,some 194,514207,[os_4_6031, os_4_3749],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,44,some 181,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨38,44,16,5,182,some 234,642759,[os_5_1310, os_5_1575],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771311,[os_6_1996, os_6_607],.marked⟩) (join (PL ⟨38,44,16,6,40,some 229,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,230,some 278,771311,[os_6_2135, os_6_5473],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514207,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨45,51,17,4,49,some 108,514207,[os_4_6099, os_4_6098],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 42) (join (PL ⟨45,51,17,5,43,some 80,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,81,some 117,642759,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨45,51,17,5,118,some 122,642759,[os_5_1202, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 54) (join (PL ⟨52,57,19,3,55,some 67,385655,[os_3_1719, os_3_3712],.marked⟩) (join (PL ⟨52,57,19,3,68,some 80,385655,[os_3_4167, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨52,57,19,4,47,some 56,514207,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨52,57,19,4,57,some 66,514207,[os_4_6111, os_4_6110],.marked⟩) (join (PL ⟨52,57,19,4,67,some 84,514207,[os_4_5692, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨52,57,19,5,42,some 69,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨52,57,19,5,70,some 88,642759,[os_5_1062, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,54,some 59,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨58,63,20,3,60,some 64,385655,[os_3_3185, os_3_4949],.surface⟩) (join (PL ⟨58,63,20,3,65,some 66,385655,[os_3_895, os_3_2778],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3))))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨58,63,20,4,52,some 57,514207,[os_4_6102, os_4_6103],.surface⟩) (join (PL ⟨58,63,20,4,58,some 66,514207,[os_4_6111, os_4_6112],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642759,[os_5_6288, os_5_6289],.surface⟩) (join (PL ⟨58,63,20,5,41,some 44,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,45,some 47,642759,[os_5_6297, os_5_6296],.surface⟩) (join (PL ⟨58,63,20,5,48,some 64,642759,[os_5_6300, os_5_6301],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642759,[os_5_4707, os_5_5454],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 55,385655,[os_3_5044, os_3_4709],.surface⟩) (join (PL ⟨64,900,21,3,56,some 58,385655,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,21,3,59,some 60,385655,[os_3_3185, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_17

private theorem small_17 : pricesS2 target book_17 mWidY_17 33 = true := by decide +kernel

theorem count_17 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_17.fee book_17.ordinateCredit book_17.seedCredit mDeg_17 book_17.seedMass mWidY_17)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_17.catalogue small_17 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_18 mWidY_18 mDeg_18
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_18 mWidY_18 mDeg_18 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_18 mWidY_18 mDeg_18 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_18 mWidY_18 mDeg_18 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_18) (mWidY := mWidY_18) (g := mDeg_18) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_18 mWidY_18 mDeg_18 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_18 mWidY_18 mDeg_18 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_18) (mWidY := mWidY_18) (g := mDeg_18) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 49) (join (PL ⟨34,37,15,4,50,some 276,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨34,37,15,4,277,some 308,514207,[os_4_3833, os_4_1136],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 289,642759,[os_5_6294, os_5_454],.marked⟩) (join (PL ⟨34,37,15,5,290,some 410,642759,[os_5_4542, os_5_1685],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 363,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,364,some 634,771311,[os_6_5691, os_6_440],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 462,899863,[os_7_1978, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,463,some 1052,899863,[os_7_698, os_7_5656],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 111,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,112,some 174,514207,[os_4_2267, os_4_1605],.marked⟩) (join (PL ⟨38,44,16,4,175,some 194,514207,[os_4_6031, os_4_3749],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,44,some 183,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨38,44,16,5,184,some 234,642759,[os_5_5973, os_5_1575],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771311,[os_6_1996, os_6_607],.marked⟩) (join (PL ⟨38,44,16,6,40,some 231,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,232,some 278,771311,[os_6_2135, os_6_5473],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514207,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨45,51,17,4,49,some 108,514207,[os_4_6099, os_4_6098],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 42) (join (PL ⟨45,51,17,5,43,some 80,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,81,some 118,642759,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨45,51,17,5,119,some 122,642759,[os_5_1202, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 54) (join (PL ⟨52,57,19,3,55,some 67,385655,[os_3_1719, os_3_3712],.marked⟩) (join (PL ⟨52,57,19,3,68,some 80,385655,[os_3_4167, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 46) (join (PL ⟨52,57,19,4,47,some 56,514207,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨52,57,19,4,57,some 66,514207,[os_4_6111, os_4_6110],.marked⟩) (join (PL ⟨52,57,19,4,67,some 84,514207,[os_4_5692, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨52,57,19,5,42,some 70,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨52,57,19,5,71,some 88,642759,[os_5_5392, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 53) (join (PL ⟨58,63,20,3,54,some 59,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨58,63,20,3,60,some 64,385655,[os_3_3185, os_3_4949],.surface⟩) (join (PL ⟨58,63,20,3,65,some 66,385655,[os_3_895, os_3_2778],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨58,63,20,4,52,some 58,514207,[os_4_6102, os_4_6103],.marked⟩) (join (PL ⟨58,63,20,4,59,some 66,514207,[os_4_6114, os_4_6113],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 47,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,48,some 64,642759,[os_5_6300, os_5_6301],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642759,[os_5_4707, os_5_5454],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385655,[os_3_5044, os_3_4709],.surface⟩) (join (PL ⟨64,900,21,3,53,some 56,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨64,900,21,3,57,some 60,385655,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_18

private theorem small_18 : pricesS2 target book_18 mWidY_18 33 = true := by decide +kernel

theorem count_18 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_18.fee book_18.ordinateCredit book_18.seedCredit mDeg_18 book_18.seedMass mWidY_18)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_18.catalogue small_18 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_19 mWidY_19 mDeg_19
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_19 mWidY_19 mDeg_19 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_19 mWidY_19 mDeg_19 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_19 mWidY_19 mDeg_19 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_19 mWidY_19 mDeg_19 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 49) (join (PL ⟨34,37,15,4,50,some 277,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨34,37,15,4,278,some 308,514207,[os_4_3833, os_4_1136],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 291,642759,[os_5_6294, os_5_454],.marked⟩) (join (PL ⟨34,37,15,5,292,some 410,642759,[os_5_2971, os_5_1685],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 366,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,367,some 634,771311,[os_6_1671, os_6_440],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 465,899863,[os_7_1978, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,466,some 1052,899863,[os_7_698, os_7_5656],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 49,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,50,some 175,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨38,44,16,4,176,some 194,514207,[os_4_6031, os_4_3749],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,44,some 184,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨38,44,16,5,185,some 234,642759,[os_5_5973, os_5_1575],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 232,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,233,some 278,771311,[os_6_2135, os_6_5473],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514207,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨45,51,17,4,49,some 108,514207,[os_4_6099, os_4_6098],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 42) (join (PL ⟨45,51,17,5,43,some 81,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,82,some 119,642759,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨45,51,17,5,120,some 122,642759,[os_5_1202, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 54) (join (PL ⟨52,57,19,3,55,some 67,385655,[os_3_1719, os_3_3712],.marked⟩) (join (PL ⟨52,57,19,3,68,some 80,385655,[os_3_4167, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 46) (join (PL ⟨52,57,19,4,47,some 57,514207,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨52,57,19,4,58,some 67,514207,[os_4_6111, os_4_6112],.marked⟩) (join (PL ⟨52,57,19,4,68,some 84,514207,[os_4_5692, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨52,57,19,5,42,some 71,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨52,57,19,5,72,some 88,642759,[os_5_5392, os_5_5919],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 53) (join (PL ⟨58,63,20,3,54,some 59,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨58,63,20,3,60,some 64,385655,[os_3_3185, os_3_4949],.surface⟩) (join (PL ⟨58,63,20,3,65,some 66,385655,[os_3_895, os_3_2778],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 45) (join (PL ⟨58,63,20,4,46,some 51,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨58,63,20,4,52,some 58,514207,[os_4_6102, os_4_6103],.marked⟩) (join (PL ⟨58,63,20,4,59,some 66,514207,[os_4_6114, os_4_6113],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 44,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,45,some 48,642759,[os_5_6297, os_5_6296],.surface⟩) (join (PL ⟨58,63,20,5,49,some 68,642759,[os_5_6303, os_5_6302],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385655,[os_3_5044, os_3_4709],.surface⟩) (join (PL ⟨64,900,21,3,53,some 56,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨64,900,21,3,57,some 60,385655,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_19

private theorem small_19 : pricesS2 target book_19 mWidY_19 33 = true := by decide +kernel

theorem count_19 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_19.fee book_19.ordinateCredit book_19.seedCredit mDeg_19 book_19.seedMass mWidY_19)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_19.catalogue small_19 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_20 mWidY_20 mDeg_20
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_20 mWidY_20 mDeg_20 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_20 mWidY_20 mDeg_20 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_20 mWidY_20 mDeg_20 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_20) (mWidY := mWidY_20) (g := mDeg_20) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_20 mWidY_20 mDeg_20 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_20 mWidY_20 mDeg_20 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_20) (mWidY := mWidY_20) (g := mDeg_20) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 49) (join (PL ⟨34,37,15,4,50,some 279,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨34,37,15,4,280,some 308,514207,[os_4_3833, os_4_1136],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 44,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨34,37,15,5,45,some 178,642759,[os_5_6297, os_5_6296],.marked⟩) (join (PL ⟨34,37,15,5,179,some 312,642759,[os_5_3548, os_5_176],.marked⟩) (join (PL ⟨34,37,15,5,313,some 410,642759,[os_5_3754, os_5_800],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 368,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,369,some 634,771311,[os_6_1671, os_6_586],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 468,899863,[os_7_1978, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,469,some 1052,899863,[os_7_5510, os_7_5656],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 49,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,50,some 177,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨38,44,16,4,178,some 194,514207,[os_4_4418, os_4_3749],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 185,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨38,44,16,5,186,some 234,642759,[os_5_5973, os_5_1575],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 234,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,235,some 278,771311,[os_6_2843, os_6_3494],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 108,514207,[os_4_6099, os_4_6098],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 42) (join (PL ⟨45,51,17,5,43,some 81,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,82,some 120,642759,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨45,51,17,5,121,some 122,642759,[os_5_6152, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 54) (join (PL ⟨52,57,19,3,55,some 67,385655,[os_3_1719, os_3_3712],.marked⟩) (join (PL ⟨52,57,19,3,68,some 80,385655,[os_3_4167, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 46) (join (PL ⟨52,57,19,4,47,some 57,514207,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨52,57,19,4,58,some 67,514207,[os_4_6111, os_4_6112],.marked⟩) (join (PL ⟨52,57,19,4,68,some 84,514207,[os_4_5692, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 71,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨52,57,19,5,72,some 88,642759,[os_5_5392, os_5_5919],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 53) (join (PL ⟨58,63,20,3,54,some 64,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨58,63,20,3,65,some 66,385655,[os_3_895, os_3_2778],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 45) (join (PL ⟨58,63,20,4,46,some 52,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨58,63,20,4,53,some 59,514207,[os_4_6105, os_4_6104],.marked⟩) (join (PL ⟨58,63,20,4,60,some 66,514207,[os_4_6114, os_4_6115],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 44,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,45,some 48,642759,[os_5_6297, os_5_6296],.surface⟩) (join (PL ⟨58,63,20,5,49,some 68,642759,[os_5_6303, os_5_6302],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 56,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨64,900,21,3,57,some 60,385655,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_20

private theorem small_20 : pricesS2 target book_20 mWidY_20 33 = true := by decide +kernel

theorem count_20 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_20.fee book_20.ordinateCredit book_20.seedCredit mDeg_20 book_20.seedMass mWidY_20)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_20.catalogue small_20 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_21 mWidY_21 mDeg_21
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_21 mWidY_21 mDeg_21 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_21 mWidY_21 mDeg_21 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_21 mWidY_21 mDeg_21 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_21 mWidY_21 mDeg_21 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128552 - 1) loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128552 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128552 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128551,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 476966 13034 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 49) (join (PL ⟨34,37,15,4,50,some 50,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨34,37,15,4,51,some 178,514207,[os_4_6102, os_4_6101],.marked⟩) (join (PL ⟨34,37,15,4,179,some 306,514207,[os_4_4418, os_4_2842],.marked⟩) (join (PL ⟨34,37,15,4,307,some 308,514207,[os_4_1194, os_4_4174],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 44,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨34,37,15,5,45,some 179,642759,[os_5_6297, os_5_6296],.marked⟩) (join (PL ⟨34,37,15,5,180,some 314,642759,[os_5_3548, os_5_176],.marked⟩) (join (PL ⟨34,37,15,5,315,some 410,642759,[os_5_3754, os_5_800],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 40,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,41,some 370,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,371,some 634,771311,[os_6_1077, os_6_586],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 471,899863,[os_7_1978, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,472,some 1052,899863,[os_7_5510, os_7_3917],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 49) (join (PL ⟨38,44,16,4,50,some 178,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨38,44,16,4,179,some 194,514207,[os_4_4418, os_4_3749],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 186,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨38,44,16,5,187,some 234,642759,[os_5_5973, os_5_836],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 236,771311,[os_6_1996, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,237,some 278,771311,[os_6_1887, os_6_3494],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 108,514207,[os_4_6099, os_4_6098],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 42) (join (PL ⟨45,51,17,5,43,some 43,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,44,some 121,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨45,51,17,5,122,some 122,642759,[os_5_6152, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 54) (join (PL ⟨52,57,19,3,55,some 55,385655,[os_3_1719, os_3_3712],.surface⟩) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 46) (join (PL ⟨52,57,19,4,47,some 57,514207,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨52,57,19,4,58,some 68,514207,[os_4_6111, os_4_6112],.marked⟩) (join (PL ⟨52,57,19,4,69,some 84,514207,[os_4_615, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 72,642759,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨52,57,19,5,73,some 88,642759,[os_5_6046, os_5_5919],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 53) (join (PL ⟨58,63,20,3,54,some 64,385655,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨58,63,20,3,65,some 66,385655,[os_3_895, os_3_2778],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 45) (join (PL ⟨58,63,20,4,46,some 52,514207,[os_4_6093, os_4_6094],.surface⟩) (join (PL ⟨58,63,20,4,53,some 59,514207,[os_4_6105, os_4_6104],.marked⟩) (join (PL ⟨58,63,20,4,60,some 66,514207,[os_4_6114, os_4_6115],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 44,642759,[os_5_6291, os_5_6290],.surface⟩) (join (PL ⟨58,63,20,5,45,some 48,642759,[os_5_6297, os_5_6296],.surface⟩) (join (PL ⟨58,63,20,5,49,some 68,642759,[os_5_6303, os_5_6302],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 56,385655,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨64,900,21,3,57,some 60,385655,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_21

private theorem small_21 : pricesS2 target book_21 mWidY_21 33 = true := by decide +kernel

theorem count_21 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_21.fee book_21.ordinateCredit book_21.seedCredit mDeg_21 book_21.seedMass mWidY_21)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_21.catalogue small_21 (by decide) F Crt P loH hiH noPole res

end
end Koala6978.Mid80.Books
