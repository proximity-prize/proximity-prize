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
private abbrev T := Tail env 2414 2559 target book_0 mWidY_0 mDeg_0
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_0 mWidY_0 mDeg_0 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_0 mWidY_0 mDeg_0 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_0 mWidY_0 mDeg_0 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_0 mWidY_0 mDeg_0 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 180,257023,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 242,385535,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 308,514047,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642559,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,771071,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 1052,899583,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 130,257023,[],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := (join (PL ⟨38,44,16,3,0,some 156,385535,[],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := (join (PL ⟨38,44,16,4,0,some 194,514047,[],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := (join (PL ⟨38,44,16,5,0,some 234,642559,[],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))
private theorem b38_6 : T 38 44 16 6 0 := (join (PL ⟨38,44,16,6,0,some 278,771071,[],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (PL ⟨45,51,17,2,0,some 62,257023,[],.surface⟩) (join (PL ⟨45,51,17,2,63,some 92,257023,[os_2_358, os_2_3221],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 53) (join (PL ⟨45,51,17,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=77) (PL ⟨45,51,17,3,55,some 76,385535,[os_3_1719, os_3_3712],.marked⟩) (PL ⟨45,51,17,3,77,some 98,385535,[os_3_1659, os_3_4305],.marked⟩)) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 44) (join (PL ⟨45,51,17,4,45,some 45,514047,[os_4_6093, os_4_9045],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨45,51,17,4,46,some 61,514047,[os_4_6093, os_4_6094],.marked⟩) (PL ⟨45,51,17,4,62,some 76,514047,[os_4_6117, os_4_6118],.marked⟩)) (join (PL ⟨45,51,17,4,77,some 108,514047,[os_4_5374, os_4_2386],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))))
private theorem b45_5 : T 45 51 17 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=39) (O2 45 51 17 5 0 38) (PL ⟨45,51,17,5,39,some 39,642559,[os_5_6288, os_5_6287],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (PL ⟨45,51,17,5,40,some 60,642559,[os_5_6288, os_5_6289],.marked⟩) (PL ⟨45,51,17,5,61,some 81,642559,[os_5_5947, os_5_4320],.marked⟩)) (join (PL ⟨45,51,17,5,82,some 122,642559,[os_5_5443, os_5_725],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (PL ⟨52,57,19,2,0,some 60,257023,[],.surface⟩) (join (PL ⟨52,57,19,2,61,some 78,257023,[os_2_250, os_2_3221],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 52) (join (PL ⟨52,57,19,3,53,some 53,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨52,57,19,3,54,some 60,385535,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨52,57,19,3,61,some 67,385535,[os_3_4400, os_3_692],.marked⟩) (join (PL ⟨52,57,19,3,68,some 80,385535,[os_3_4167, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 43) (join (PL ⟨52,57,19,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨52,57,19,4,45,some 46,514047,[os_4_6093, os_4_9045],.surface⟩) (PL ⟨52,57,19,4,47,some 48,514047,[os_4_6096, os_4_6095],.surface⟩)) (join (PL ⟨52,57,19,4,49,some 51,514047,[os_4_6099, os_4_6098],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨52,57,19,4,52,some 64,514047,[os_4_6102, os_4_6103],.marked⟩) (PL ⟨52,57,19,4,65,some 77,514047,[os_4_6117, os_4_6118],.marked⟩)) (join (PL ⟨52,57,19,4,78,some 84,514047,[os_4_5374, os_4_2386],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 38) (join (PL ⟨52,57,19,5,39,some 39,642559,[os_5_6288, os_5_6287],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=44) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=42) (PL ⟨52,57,19,5,40,some 41,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨52,57,19,5,42,some 43,642559,[os_5_6291, os_5_6292],.marked⟩)) (PL ⟨52,57,19,5,44,some 46,642559,[os_5_6294, os_5_6295],.marked⟩)) (PL ⟨52,57,19,5,47,some 53,642559,[os_5_6300, os_5_6299],.marked⟩)) (join (PL ⟨52,57,19,5,54,some 88,642559,[os_5_6309, os_5_6310],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (PL ⟨58,63,20,2,0,some 59,257023,[],.surface⟩) (join (PL ⟨58,63,20,2,60,some 70,257023,[os_2_250, os_2_3221],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 43) (join (PL ⟨58,63,20,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (join (PL ⟨58,63,20,4,45,some 47,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨58,63,20,4,48,some 50,514047,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,51,some 53,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨58,63,20,4,54,some 56,514047,[os_4_6105, os_4_6106],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨58,63,20,4,57,some 61,514047,[os_4_6111, os_4_6110],.marked⟩) (PL ⟨58,63,20,4,62,some 66,514047,[os_4_6117, os_4_6118],.marked⟩)) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 38) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=41) (PL ⟨58,63,20,5,39,some 40,642559,[os_5_6288, os_5_6287],.surface⟩) (PL ⟨58,63,20,5,41,some 41,642559,[os_5_6291, os_5_6290],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=44) (PL ⟨58,63,20,5,42,some 43,642559,[os_5_6291, os_5_6292],.surface⟩) (PL ⟨58,63,20,5,44,some 44,642559,[os_5_6294, os_5_6295],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨58,63,20,5,45,some 46,642559,[os_5_6297, os_5_6296],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (PL ⟨58,63,20,5,47,some 47,642559,[os_5_6300, os_5_6299],.surface⟩) (PL ⟨58,63,20,5,48,some 48,642559,[os_5_6300, os_5_6301],.marked⟩))) (join (PL ⟨58,63,20,5,49,some 51,642559,[os_5_6303, os_5_6302],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (PL ⟨58,63,20,5,52,some 60,642559,[os_5_6306, os_5_6307],.marked⟩) (PL ⟨58,63,20,5,61,some 68,642559,[os_5_5947, os_5_4320],.marked⟩)) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385535,[os_3_5044, os_3_4709],.surface⟩) (join (PL ⟨64,900,21,3,53,some 56,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨64,900,21,3,57,some 60,385535,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_1 mWidY_1 mDeg_1
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_1 mWidY_1 mDeg_1 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_1 mWidY_1 mDeg_1 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 180,257023,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 242,385535,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 308,514047,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642559,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,771071,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 1052,899583,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (PL ⟨38,44,16,2,0,some 130,257023,[],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := (join (PL ⟨38,44,16,3,0,some 156,385535,[],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := (join (PL ⟨38,44,16,4,0,some 194,514047,[],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := (join (PL ⟨38,44,16,5,0,some 234,642559,[],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))
private theorem b38_6 : T 38 44 16 6 0 := (join (PL ⟨38,44,16,6,0,some 278,771071,[],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 73,257023,[os_2_594, os_2_811],.surface⟩) (join (PL ⟨45,51,17,2,74,some 90,257023,[os_2_4186, os_2_4725],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257023,[os_2_41, os_2_87],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))))
private theorem b45_3 : T 45 51 17 3 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (O2 45 51 17 3 0 53) (PL ⟨45,51,17,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=77) (PL ⟨45,51,17,3,55,some 76,385535,[os_3_1719, os_3_3712],.marked⟩) (PL ⟨45,51,17,3,77,some 98,385535,[os_3_1659, os_3_4305],.marked⟩)) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=45) (O2 45 51 17 4 0 44) (PL ⟨45,51,17,4,45,some 45,514047,[os_4_6093, os_4_9045],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨45,51,17,4,46,some 61,514047,[os_4_6093, os_4_6094],.marked⟩) (PL ⟨45,51,17,4,62,some 77,514047,[os_4_6117, os_4_6118],.marked⟩)) (join (PL ⟨45,51,17,4,78,some 108,514047,[os_4_5374, os_4_2386],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 39) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨45,51,17,5,40,some 61,642559,[os_5_6288, os_5_6289],.marked⟩) (PL ⟨45,51,17,5,62,some 83,642559,[os_5_5947, os_5_3916],.marked⟩)) (join (PL ⟨45,51,17,5,84,some 122,642559,[os_5_5212, os_5_725],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=53) (O2 52 57 19 3 0 52) (PL ⟨52,57,19,3,53,some 53,385535,[os_3_1950, os_3_5466],.surface⟩)) (join (PL ⟨52,57,19,3,54,some 60,385535,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨52,57,19,3,61,some 67,385535,[os_3_4400, os_3_692],.marked⟩) (join (PL ⟨52,57,19,3,68,some 80,385535,[os_3_4167, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 48,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨52,57,19,4,49,some 51,514047,[os_4_6099, os_4_6098],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=65) (PL ⟨52,57,19,4,52,some 64,514047,[os_4_6102, os_4_6103],.marked⟩) (PL ⟨52,57,19,4,65,some 77,514047,[os_4_6117, os_4_6118],.marked⟩)) (join (PL ⟨52,57,19,4,78,some 84,514047,[os_4_5374, os_4_2386],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 38) (join (PL ⟨52,57,19,5,39,some 39,642559,[os_5_6288, os_5_6287],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=44) (PL ⟨52,57,19,5,40,some 43,642559,[os_5_6288, os_5_6289],.marked⟩) (PL ⟨52,57,19,5,44,some 47,642559,[os_5_6294, os_5_6295],.marked⟩)) (PL ⟨52,57,19,5,48,some 54,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨52,57,19,5,55,some 88,642559,[os_5_6312, os_5_6311],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 43) (join (PL ⟨58,63,20,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (join (PL ⟨58,63,20,4,45,some 47,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨58,63,20,4,48,some 50,514047,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,51,some 53,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨58,63,20,4,54,some 56,514047,[os_4_6105, os_4_6106],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514047,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 38) (join (PL ⟨58,63,20,5,39,some 39,642559,[os_5_6288, os_5_6287],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=42) (PL ⟨58,63,20,5,40,some 41,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,42,some 42,642559,[os_5_6291, os_5_6292],.surface⟩)) (PL ⟨58,63,20,5,43,some 44,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨58,63,20,5,45,some 46,642559,[os_5_6297, os_5_6296],.surface⟩) (PL ⟨58,63,20,5,47,some 48,642559,[os_5_6300, os_5_6299],.surface⟩)) (join (PL ⟨58,63,20,5,49,some 52,642559,[os_5_6303, os_5_6302],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (PL ⟨58,63,20,5,53,some 60,642559,[os_5_6309, os_5_6308],.marked⟩) (PL ⟨58,63,20,5,61,some 68,642559,[os_5_5947, os_5_4320],.marked⟩)) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385535,[os_3_5044, os_3_4709],.surface⟩) (join (PL ⟨64,900,21,3,53,some 56,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨64,900,21,3,57,some 60,385535,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_2 mWidY_2 mDeg_2
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_2 mWidY_2 mDeg_2 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_2 mWidY_2 mDeg_2 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_2 mWidY_2 mDeg_2 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_2 mWidY_2 mDeg_2 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 180,257023,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 242,385535,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 308,514047,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642559,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,771071,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 1052,899583,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 54) (join (PL ⟨38,44,16,3,55,some 55,385535,[os_3_1719, os_3_3712],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨38,44,16,3,56,some 106,385535,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,44,16,3,107,some 156,385535,[os_3_2158, os_3_345],.marked⟩)) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3))))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 45) (join (PL ⟨38,44,16,4,46,some 46,514047,[os_4_6093, os_4_6094],.marked⟩) (join (PL ⟨38,44,16,4,47,some 93,514047,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨38,44,16,4,94,some 140,514047,[os_4_1475, os_4_1627],.marked⟩) (join (PL ⟨38,44,16,4,141,some 194,514047,[os_4_1870, os_4_5866],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))))
private theorem b38_5 : T 38 44 16 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=40) (O2 38 44 16 5 0 39) (PL ⟨38,44,16,5,40,some 40,642559,[os_5_6288, os_5_6289],.marked⟩)) (join (PL ⟨38,44,16,5,41,some 93,642559,[os_5_6291, os_5_6290],.marked⟩) (join (PL ⟨38,44,16,5,94,some 146,642559,[os_5_1471, os_5_3173],.marked⟩) (join (PL ⟨38,44,16,5,147,some 234,642559,[os_5_3277, os_5_1810],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 36) (join (PL ⟨38,44,16,6,37,some 118,771071,[os_6_4669, os_6_5308],.marked⟩) (join (PL ⟨38,44,16,6,119,some 200,771071,[os_6_3581, os_6_492],.marked⟩) (join (PL ⟨38,44,16,6,201,some 278,771071,[os_6_2616, os_6_3989],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 73,257023,[os_2_594, os_2_811],.surface⟩) (join (PL ⟨45,51,17,2,74,some 91,257023,[os_2_4186, os_2_4725],.marked⟩) (join (PL ⟨45,51,17,2,92,some 92,257023,[os_2_41, os_2_87],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=77) (PL ⟨45,51,17,3,55,some 76,385535,[os_3_1719, os_3_3712],.marked⟩) (PL ⟨45,51,17,3,77,some 98,385535,[os_3_1659, os_3_4305],.marked⟩)) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 45) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=63) (PL ⟨45,51,17,4,46,some 62,514047,[os_4_6093, os_4_6094],.marked⟩) (PL ⟨45,51,17,4,63,some 78,514047,[os_4_6117, os_4_6118],.marked⟩)) (join (PL ⟨45,51,17,4,79,some 108,514047,[os_4_1864, os_4_2386],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 39) (join (PL ⟨45,51,17,5,40,some 40,642559,[os_5_6288, os_5_6289],.marked⟩) (join (PL ⟨45,51,17,5,41,some 67,642559,[os_5_6291, os_5_6290],.marked⟩) (join (PL ⟨45,51,17,5,68,some 94,642559,[os_5_3663, os_5_5933],.marked⟩) (join (PL ⟨45,51,17,5,95,some 122,642559,[os_5_1413, os_5_3173],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 52) (join (PL ⟨52,57,19,3,53,some 53,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨52,57,19,3,54,some 61,385535,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨52,57,19,3,62,some 68,385535,[os_3_4400, os_3_692],.marked⟩) (join (PL ⟨52,57,19,3,69,some 80,385535,[os_3_1659, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 48,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨52,57,19,4,49,some 52,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨52,57,19,4,53,some 68,514047,[os_4_6105, os_4_6104],.marked⟩) (join (PL ⟨52,57,19,4,69,some 84,514047,[os_4_615, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))))
private theorem b52_5 : T 52 57 19 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=39) (O2 52 57 19 5 0 38) (PL ⟨52,57,19,5,39,some 39,642559,[os_5_6288, os_5_6287],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=44) (PL ⟨52,57,19,5,40,some 43,642559,[os_5_6288, os_5_6289],.marked⟩) (PL ⟨52,57,19,5,44,some 47,642559,[os_5_6294, os_5_6295],.marked⟩)) (PL ⟨52,57,19,5,48,some 55,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨52,57,19,5,56,some 88,642559,[os_5_6312, os_5_6313],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 43) (join (PL ⟨58,63,20,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (join (PL ⟨58,63,20,4,45,some 47,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨58,63,20,4,48,some 50,514047,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,51,some 53,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨58,63,20,4,54,some 56,514047,[os_4_6105, os_4_6106],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514047,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 38) (join (PL ⟨58,63,20,5,39,some 39,642559,[os_5_6288, os_5_6287],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=42) (PL ⟨58,63,20,5,40,some 41,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,42,some 42,642559,[os_5_6291, os_5_6292],.surface⟩)) (PL ⟨58,63,20,5,43,some 44,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨58,63,20,5,45,some 46,642559,[os_5_6297, os_5_6296],.surface⟩) (PL ⟨58,63,20,5,47,some 47,642559,[os_5_6300, os_5_6299],.surface⟩)) (PL ⟨58,63,20,5,48,some 49,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨58,63,20,5,50,some 53,642559,[os_5_6303, os_5_6304],.marked⟩) (join (PL ⟨58,63,20,5,54,some 68,642559,[os_5_6309, os_5_6310],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385535,[os_3_5044, os_3_4709],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=55) (PL ⟨64,900,21,3,53,some 54,385535,[os_3_1950, os_3_5466],.surface⟩) (PL ⟨64,900,21,3,55,some 56,385535,[os_3_1719, os_3_3712],.surface⟩)) (join (PL ⟨64,900,21,3,57,some 60,385535,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_3 mWidY_3 mDeg_3
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_3 mWidY_3 mDeg_3 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_3 mWidY_3 mDeg_3 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_3 mWidY_3 mDeg_3 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_3) (mWidY := mWidY_3) (g := mDeg_3) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_3 mWidY_3 mDeg_3 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_3 mWidY_3 mDeg_3 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_3) (mWidY := mWidY_3) (g := mDeg_3) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 180,257023,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 242,385535,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 308,514047,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642559,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,771071,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 1052,899583,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=107) (PL ⟨38,44,16,3,56,some 106,385535,[os_3_1719, os_3_4517],.marked⟩) (PL ⟨38,44,16,3,107,some 156,385535,[os_3_2158, os_3_345],.marked⟩)) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 46) (join (PL ⟨38,44,16,4,47,some 94,514047,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨38,44,16,4,95,some 142,514047,[os_4_1475, os_4_1627],.marked⟩) (join (PL ⟨38,44,16,4,143,some 194,514047,[os_4_1405, os_4_5866],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 40) (join (PL ⟨38,44,16,5,41,some 41,642559,[os_5_6291, os_5_6290],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=96) (PL ⟨38,44,16,5,42,some 95,642559,[os_5_6291, os_5_6292],.marked⟩) (PL ⟨38,44,16,5,96,some 149,642559,[os_5_1413, os_5_3173],.marked⟩)) (join (PL ⟨38,44,16,5,150,some 234,642559,[os_5_3277, os_5_1810],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 36) (join (PL ⟨38,44,16,6,37,some 37,771071,[os_6_4669, os_6_5308],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=122) (PL ⟨38,44,16,6,38,some 121,771071,[os_6_4669, os_6_607],.marked⟩) (PL ⟨38,44,16,6,122,some 205,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨38,44,16,6,206,some 278,771071,[os_6_2616, os_6_5867],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 73,257023,[os_2_594, os_2_811],.surface⟩) (join (PL ⟨45,51,17,2,74,some 91,257023,[os_2_4186, os_2_4725],.marked⟩) (join (PL ⟨45,51,17,2,92,some 92,257023,[os_2_41, os_2_87],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 54) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=77) (PL ⟨45,51,17,3,55,some 76,385535,[os_3_1719, os_3_3712],.marked⟩) (PL ⟨45,51,17,3,77,some 98,385535,[os_3_1659, os_3_4305],.marked⟩)) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 45) (join (PL ⟨45,51,17,4,46,some 46,514047,[os_4_6093, os_4_6094],.marked⟩) (join (PL ⟨45,51,17,4,47,some 69,514047,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨45,51,17,4,70,some 92,514047,[os_4_615, os_4_1962],.marked⟩) (join (PL ⟨45,51,17,4,93,some 108,514047,[os_4_1475, os_4_2061],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 40) (join (PL ⟨45,51,17,5,41,some 68,642559,[os_5_6291, os_5_6290],.marked⟩) (join (PL ⟨45,51,17,5,69,some 96,642559,[os_5_1062, os_5_5933],.marked⟩) (join (PL ⟨45,51,17,5,97,some 122,642559,[os_5_232, os_5_3173],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 61,385535,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨52,57,19,3,62,some 68,385535,[os_3_4400, os_3_692],.marked⟩) (join (PL ⟨52,57,19,3,69,some 80,385535,[os_3_1659, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=50) (PL ⟨52,57,19,4,46,some 49,514047,[os_4_6093, os_4_6094],.surface⟩) (PL ⟨52,57,19,4,50,some 52,514047,[os_4_6099, os_4_6100],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=69) (PL ⟨52,57,19,4,53,some 68,514047,[os_4_6105, os_4_6104],.marked⟩) (PL ⟨52,57,19,4,69,some 84,514047,[os_4_615, os_4_911],.marked⟩)) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 39) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=45) (PL ⟨52,57,19,5,40,some 44,642559,[os_5_6288, os_5_6289],.marked⟩) (PL ⟨52,57,19,5,45,some 48,642559,[os_5_6297, os_5_6296],.marked⟩)) (PL ⟨52,57,19,5,49,some 56,642559,[os_5_6303, os_5_6302],.marked⟩)) (join (PL ⟨52,57,19,5,57,some 88,642559,[os_5_6312, os_5_6313],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=44) (O2 58 63 20 4 0 43) (PL ⟨58,63,20,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩)) (join (PL ⟨58,63,20,4,45,some 47,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨58,63,20,4,48,some 50,514047,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,51,some 53,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨58,63,20,4,54,some 56,514047,[os_4_6105, os_4_6106],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514047,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 38) (join (PL ⟨58,63,20,5,39,some 39,642559,[os_5_6288, os_5_6287],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (PL ⟨58,63,20,5,40,some 42,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,43,some 44,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨58,63,20,5,45,some 46,642559,[os_5_6297, os_5_6296],.surface⟩) (PL ⟨58,63,20,5,47,some 47,642559,[os_5_6300, os_5_6299],.surface⟩)) (PL ⟨58,63,20,5,48,some 49,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨58,63,20,5,50,some 53,642559,[os_5_6303, os_5_6304],.marked⟩) (join (PL ⟨58,63,20,5,54,some 68,642559,[os_5_6309, os_5_6310],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385535,[os_3_5044, os_3_4709],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=55) (PL ⟨64,900,21,3,53,some 54,385535,[os_3_1950, os_3_5466],.surface⟩) (PL ⟨64,900,21,3,55,some 56,385535,[os_3_1719, os_3_3712],.surface⟩)) (join (PL ⟨64,900,21,3,57,some 60,385535,[os_3_1526, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_4 mWidY_4 mDeg_4
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_4 mWidY_4 mDeg_4 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_4 mWidY_4 mDeg_4 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_4 mWidY_4 mDeg_4 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_4) (mWidY := mWidY_4) (g := mDeg_4) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_4 mWidY_4 mDeg_4 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_4 mWidY_4 mDeg_4 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_4) (mWidY := mWidY_4) (g := mDeg_4) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (PL ⟨34,37,15,2,0,some 180,257023,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := (join (PL ⟨34,37,15,3,0,some 242,385535,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := (join (PL ⟨34,37,15,4,0,some 308,514047,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := (join (PL ⟨34,37,15,5,0,some 410,642559,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))
private theorem b34_6 : T 34 37 15 6 0 := (join (PL ⟨34,37,15,6,0,some 634,771071,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))
private theorem b34_7 : T 34 37 15 7 0 := (join (PL ⟨34,37,15,7,0,some 1052,899583,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 46) (join (PL ⟨38,44,16,4,47,some 47,514047,[os_4_6096, os_4_6095],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=97) (PL ⟨38,44,16,4,48,some 96,514047,[os_4_6096, os_4_6097],.marked⟩) (PL ⟨38,44,16,4,97,some 145,514047,[os_4_1773, os_4_1627],.marked⟩)) (join (PL ⟨38,44,16,4,146,some 194,514047,[os_4_1405, os_4_4275],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=41) (O2 38 44 16 5 0 40) (PL ⟨38,44,16,5,41,some 41,642559,[os_5_6291, os_5_6290],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=98) (PL ⟨38,44,16,5,42,some 97,642559,[os_5_6291, os_5_6292],.marked⟩) (PL ⟨38,44,16,5,98,some 152,642559,[os_5_232, os_5_3173],.marked⟩)) (join (PL ⟨38,44,16,5,153,some 234,642559,[os_5_3277, os_5_6079],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 37) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=124) (PL ⟨38,44,16,6,38,some 123,771071,[os_6_4669, os_6_607],.marked⟩) (PL ⟨38,44,16,6,124,some 209,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨38,44,16,6,210,some 278,771071,[os_6_2616, os_6_5867],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 74,257023,[os_2_594, os_2_811],.surface⟩) (join (PL ⟨45,51,17,2,75,some 92,257023,[os_2_496, os_2_4725],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 54) (join (PL ⟨45,51,17,3,55,some 55,385535,[os_3_1719, os_3_3712],.surface⟩) (join (PL ⟨45,51,17,3,56,some 98,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))))
private theorem b45_4 : T 45 51 17 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=46) (O2 45 51 17 4 0 45) (PL ⟨45,51,17,4,46,some 46,514047,[os_4_6093, os_4_6094],.marked⟩)) (join (PL ⟨45,51,17,4,47,some 70,514047,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨45,51,17,4,71,some 93,514047,[os_4_4310, os_4_1962],.marked⟩) (join (PL ⟨45,51,17,4,94,some 108,514047,[os_4_1475, os_4_1627],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 40) (join (PL ⟨45,51,17,5,41,some 41,642559,[os_5_6291, os_5_6290],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=71) (PL ⟨45,51,17,5,42,some 70,642559,[os_5_6291, os_5_6292],.marked⟩) (PL ⟨45,51,17,5,71,some 98,642559,[os_5_5392, os_5_5933],.marked⟩)) (join (PL ⟨45,51,17,5,99,some 122,642559,[os_5_232, os_5_3173],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 61,385535,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨52,57,19,3,62,some 69,385535,[os_3_4400, os_3_692],.marked⟩) (join (PL ⟨52,57,19,3,70,some 80,385535,[os_3_1659, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=50) (PL ⟨52,57,19,4,46,some 49,514047,[os_4_6093, os_4_6094],.surface⟩) (PL ⟨52,57,19,4,50,some 53,514047,[os_4_6099, os_4_6100],.marked⟩)) (join (PL ⟨52,57,19,4,54,some 84,514047,[os_4_6105, os_4_6106],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 40,642559,[os_5_6288, os_5_6289],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (PL ⟨52,57,19,5,41,some 47,642559,[os_5_6291, os_5_6290],.marked⟩) (PL ⟨52,57,19,5,48,some 53,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨52,57,19,5,54,some 65,642559,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨52,57,19,5,66,some 88,642559,[os_5_4707, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=44) (O2 58 63 20 4 0 43) (PL ⟨58,63,20,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩)) (join (PL ⟨58,63,20,4,45,some 47,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨58,63,20,4,48,some 50,514047,[os_4_6096, os_4_6097],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨58,63,20,4,51,some 53,514047,[os_4_6102, os_4_6101],.surface⟩) (PL ⟨58,63,20,4,54,some 56,514047,[os_4_6105, os_4_6106],.surface⟩)) (join (PL ⟨58,63,20,4,57,some 66,514047,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=39) (O2 58 63 20 5 0 38) (PL ⟨58,63,20,5,39,some 39,642559,[os_5_6288, os_5_6287],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (PL ⟨58,63,20,5,40,some 42,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,43,some 45,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (PL ⟨58,63,20,5,46,some 48,642559,[os_5_6297, os_5_6298],.surface⟩) (PL ⟨58,63,20,5,49,some 50,642559,[os_5_6303, os_5_6302],.marked⟩)) (PL ⟨58,63,20,5,51,some 54,642559,[os_5_6306, os_5_6305],.marked⟩)) (join (PL ⟨58,63,20,5,55,some 68,642559,[os_5_6312, os_5_6311],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨64,900,21,3,52,some 53,385535,[os_3_5044, os_3_4709],.surface⟩) (PL ⟨64,900,21,3,54,some 55,385535,[os_3_1950, os_3_140],.surface⟩)) (join (PL ⟨64,900,21,3,56,some 58,385535,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,21,3,59,some 60,385535,[os_3_3185, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_5 mWidY_5 mDeg_5
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_5 mWidY_5 mDeg_5 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_5 mWidY_5 mDeg_5 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_5 mWidY_5 mDeg_5 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_5 mWidY_5 mDeg_5 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 47) (join (PL ⟨34,37,15,4,48,some 48,514047,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨34,37,15,4,49,some 154,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨34,37,15,4,155,some 259,514047,[os_4_3629, os_4_741],.marked⟩) (join (PL ⟨34,37,15,4,260,some 308,514047,[os_4_4346, os_4_3418],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 41) (join (PL ⟨34,37,15,5,42,some 42,642559,[os_5_6291, os_5_6292],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=157) (PL ⟨34,37,15,5,43,some 156,642559,[os_5_6294, os_5_6293],.marked⟩) (PL ⟨34,37,15,5,157,some 270,642559,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨34,37,15,5,271,some 410,642559,[os_5_3944, os_5_3608],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 37) (join (PL ⟨34,37,15,6,38,some 38,771071,[os_6_4669, os_6_607],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=189) (PL ⟨34,37,15,6,39,some 188,771071,[os_6_1996, os_6_3799],.marked⟩) (PL ⟨34,37,15,6,189,some 338,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨34,37,15,6,339,some 634,771071,[os_6_2064],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 34) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=228) (PL ⟨34,37,15,7,35,some 227,899583,[os_7_396, os_7_1158],.marked⟩) (PL ⟨34,37,15,7,228,some 419,899583,[os_7_1978, os_7_1191],.marked⟩)) (join (PL ⟨34,37,15,7,420,some 1052,899583,[os_7_1495, os_7_3894],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 46) (join (PL ⟨38,44,16,4,47,some 47,514047,[os_4_6096, os_4_6095],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=98) (PL ⟨38,44,16,4,48,some 97,514047,[os_4_6096, os_4_6097],.marked⟩) (PL ⟨38,44,16,4,98,some 147,514047,[os_4_1773, os_4_1627],.marked⟩)) (join (PL ⟨38,44,16,4,148,some 194,514047,[os_4_1405, os_4_4275],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 41) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=99) (PL ⟨38,44,16,5,42,some 98,642559,[os_5_6291, os_5_6292],.marked⟩) (PL ⟨38,44,16,5,99,some 155,642559,[os_5_232, os_5_3173],.marked⟩)) (join (PL ⟨38,44,16,5,156,some 234,642559,[os_5_3277, os_5_6079],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 37) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=127) (PL ⟨38,44,16,6,38,some 126,771071,[os_6_4669, os_6_607],.marked⟩) (PL ⟨38,44,16,6,127,some 214,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨38,44,16,6,215,some 278,771071,[os_6_1660, os_6_268],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,51,17,2,56,some 74,257023,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,51,17,2,75,some 92,257023,[os_2_496, os_2_4725],.marked⟩)) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 46) (join (PL ⟨45,51,17,4,47,some 71,514047,[os_4_6096, os_4_6095],.marked⟩) (join (PL ⟨45,51,17,4,72,some 95,514047,[os_4_4310, os_4_1117],.marked⟩) (join (PL ⟨45,51,17,4,96,some 108,514047,[os_4_1475, os_4_1627],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 40) (join (PL ⟨45,51,17,5,41,some 41,642559,[os_5_6291, os_5_6290],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (PL ⟨45,51,17,5,42,some 71,642559,[os_5_6291, os_5_6292],.marked⟩) (PL ⟨45,51,17,5,72,some 100,642559,[os_5_5392, os_5_5919],.marked⟩)) (join (PL ⟨45,51,17,5,101,some 122,642559,[os_5_232, os_5_3173],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 61,385535,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨52,57,19,3,62,some 69,385535,[os_3_4400, os_3_692],.marked⟩) (join (PL ⟨52,57,19,3,70,some 80,385535,[os_3_1659, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (PL ⟨52,57,19,4,46,some 50,514047,[os_4_6093, os_4_6094],.surface⟩) (PL ⟨52,57,19,4,51,some 54,514047,[os_4_6102, os_4_6101],.marked⟩)) (join (PL ⟨52,57,19,4,55,some 84,514047,[os_4_6108, os_4_6107],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 40,642559,[os_5_6288, os_5_6289],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (PL ⟨52,57,19,5,41,some 47,642559,[os_5_6291, os_5_6290],.marked⟩) (PL ⟨52,57,19,5,48,some 53,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨52,57,19,5,54,some 66,642559,[os_5_6309, os_5_6310],.marked⟩) (join (PL ⟨52,57,19,5,67,some 88,642559,[os_5_3663, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (PL ⟨58,63,20,4,45,some 47,514047,[os_4_6093, os_4_9045],.surface⟩) (PL ⟨58,63,20,4,48,some 50,514047,[os_4_6096, os_4_6097],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨58,63,20,4,51,some 53,514047,[os_4_6102, os_4_6101],.surface⟩) (PL ⟨58,63,20,4,54,some 56,514047,[os_4_6105, os_4_6106],.surface⟩)) (join (PL ⟨58,63,20,4,57,some 66,514047,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (PL ⟨58,63,20,5,40,some 42,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,43,some 45,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (PL ⟨58,63,20,5,46,some 48,642559,[os_5_6297, os_5_6298],.surface⟩) (PL ⟨58,63,20,5,49,some 50,642559,[os_5_6303, os_5_6302],.marked⟩)) (PL ⟨58,63,20,5,51,some 55,642559,[os_5_6306, os_5_6305],.marked⟩)) (join (PL ⟨58,63,20,5,56,some 68,642559,[os_5_6312, os_5_6313],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨64,900,21,3,52,some 53,385535,[os_3_5044, os_3_4709],.surface⟩) (PL ⟨64,900,21,3,54,some 55,385535,[os_3_1950, os_3_140],.surface⟩)) (join (PL ⟨64,900,21,3,56,some 58,385535,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,21,3,59,some 60,385535,[os_3_3185, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_6 mWidY_6 mDeg_6
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_6 mWidY_6 mDeg_6 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_6 mWidY_6 mDeg_6 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_6 mWidY_6 mDeg_6 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_6 mWidY_6 mDeg_6 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 47) (join (PL ⟨34,37,15,4,48,some 48,514047,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨34,37,15,4,49,some 156,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨34,37,15,4,157,some 263,514047,[os_4_3629, os_4_741],.marked⟩) (join (PL ⟨34,37,15,4,264,some 308,514047,[os_4_4346, os_4_3418],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))))
private theorem b34_5 : T 34 37 15 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=42) (O2 34 37 15 5 0 41) (PL ⟨34,37,15,5,42,some 42,642559,[os_5_6291, os_5_6292],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=160) (PL ⟨34,37,15,5,43,some 159,642559,[os_5_6294, os_5_6293],.marked⟩) (PL ⟨34,37,15,5,160,some 275,642559,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨34,37,15,5,276,some 410,642559,[os_5_3944, os_5_3608],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 38) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=192) (PL ⟨34,37,15,6,39,some 191,771071,[os_6_1996, os_6_3799],.marked⟩) (PL ⟨34,37,15,6,192,some 344,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨34,37,15,6,345,some 634,771071,[os_6_396, os_6_2064],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 34) (join (PL ⟨34,37,15,7,35,some 35,899583,[os_7_396, os_7_1158],.marked⟩) (join (PL ⟨34,37,15,7,36,some 426,899583,[os_7_396, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,427,some 1052,899583,[os_7_1495, os_7_3894],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 47) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=100) (PL ⟨38,44,16,4,48,some 99,514047,[os_4_6096, os_4_6097],.marked⟩) (PL ⟨38,44,16,4,100,some 150,514047,[os_4_1773, os_4_2349],.marked⟩)) (join (PL ⟨38,44,16,4,151,some 194,514047,[os_4_1405, os_4_1336],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 41) (join (PL ⟨38,44,16,5,42,some 42,642559,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨38,44,16,5,43,some 108,642559,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,109,some 173,642559,[os_5_1495, os_5_1315],.marked⟩) (join (PL ⟨38,44,16,5,174,some 234,642559,[os_5_5067, os_5_5806],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 37) (join (PL ⟨38,44,16,6,38,some 38,771071,[os_6_4669, os_6_607],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=129) (PL ⟨38,44,16,6,39,some 128,771071,[os_6_1996, os_6_607],.marked⟩) (PL ⟨38,44,16,6,129,some 218,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨38,44,16,6,219,some 278,771071,[os_6_1660, os_6_4611],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,51,17,2,56,some 74,257023,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,51,17,2,75,some 92,257023,[os_2_496, os_2_4725],.marked⟩)) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 46) (join (PL ⟨45,51,17,4,47,some 47,514047,[os_4_6096, os_4_6095],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨45,51,17,4,48,some 72,514047,[os_4_6096, os_4_6097],.marked⟩) (PL ⟨45,51,17,4,73,some 96,514047,[os_4_4310, os_4_1117],.marked⟩)) (join (PL ⟨45,51,17,4,97,some 108,514047,[os_4_1773, os_4_1627],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))))
private theorem b45_5 : T 45 51 17 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=41) (O2 45 51 17 5 0 40) (PL ⟨45,51,17,5,41,some 41,642559,[os_5_6291, os_5_6290],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=72) (PL ⟨45,51,17,5,42,some 71,642559,[os_5_6291, os_5_6292],.marked⟩) (PL ⟨45,51,17,5,72,some 101,642559,[os_5_5392, os_5_5919],.marked⟩)) (join (PL ⟨45,51,17,5,102,some 122,642559,[os_5_232, os_5_2705],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 61,385535,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨52,57,19,3,62,some 69,385535,[os_3_4400, os_3_692],.marked⟩) (join (PL ⟨52,57,19,3,70,some 80,385535,[os_3_1659, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=45) (O2 52 57 19 4 0 44) (PL ⟨52,57,19,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (PL ⟨52,57,19,4,46,some 50,514047,[os_4_6093, os_4_6094],.surface⟩) (PL ⟨52,57,19,4,51,some 54,514047,[os_4_6102, os_4_6101],.marked⟩)) (join (PL ⟨52,57,19,4,55,some 84,514047,[os_4_6108, os_4_6107],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 40,642559,[os_5_6288, os_5_6289],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (PL ⟨52,57,19,5,41,some 47,642559,[os_5_6291, os_5_6290],.marked⟩) (PL ⟨52,57,19,5,48,some 54,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨52,57,19,5,55,some 67,642559,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨52,57,19,5,68,some 88,642559,[os_5_3663, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=44) (O2 58 63 20 4 0 43) (PL ⟨58,63,20,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨58,63,20,4,45,some 46,514047,[os_4_6093, os_4_9045],.surface⟩) (PL ⟨58,63,20,4,47,some 48,514047,[os_4_6096, os_4_6095],.surface⟩)) (join (PL ⟨58,63,20,4,49,some 51,514047,[os_4_6099, os_4_6098],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=55) (PL ⟨58,63,20,4,52,some 54,514047,[os_4_6102, os_4_6103],.surface⟩) (PL ⟨58,63,20,4,55,some 56,514047,[os_4_6108, os_4_6107],.surface⟩)) (join (PL ⟨58,63,20,4,57,some 66,514047,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (PL ⟨58,63,20,5,40,some 42,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,43,some 45,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (PL ⟨58,63,20,5,46,some 48,642559,[os_5_6297, os_5_6298],.surface⟩) (PL ⟨58,63,20,5,49,some 50,642559,[os_5_6303, os_5_6302],.marked⟩)) (PL ⟨58,63,20,5,51,some 55,642559,[os_5_6306, os_5_6305],.marked⟩)) (join (PL ⟨58,63,20,5,56,some 68,642559,[os_5_6312, os_5_6313],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (O2 64 900 21 3 0 50) (PL ⟨64,900,21,3,51,some 51,385535,[os_3_5044, os_3_9811],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨64,900,21,3,52,some 53,385535,[os_3_5044, os_3_4709],.surface⟩) (PL ⟨64,900,21,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩)) (join (PL ⟨64,900,21,3,55,some 57,385535,[os_3_1719, os_3_3712],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨64,900,21,3,58,some 59,385535,[os_3_1526, os_3_2996],.surface⟩) (PL ⟨64,900,21,3,60,some 60,385535,[os_3_3185, os_3_4949],.surface⟩)) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_7 mWidY_7 mDeg_7
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_7 mWidY_7 mDeg_7 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_7 mWidY_7 mDeg_7 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_7 mWidY_7 mDeg_7 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_7 mWidY_7 mDeg_7 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 157,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨34,37,15,4,158,some 266,514047,[os_4_3629, os_4_741],.marked⟩) (join (PL ⟨34,37,15,4,267,some 308,514047,[os_4_3833, os_4_3418],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 42) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=161) (PL ⟨34,37,15,5,43,some 160,642559,[os_5_6294, os_5_6293],.marked⟩) (PL ⟨34,37,15,5,161,some 278,642559,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨34,37,15,5,279,some 410,642559,[os_5_3944, os_5_3608],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 38) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=195) (PL ⟨34,37,15,6,39,some 194,771071,[os_6_1996, os_6_3799],.marked⟩) (PL ⟨34,37,15,6,195,some 349,771071,[os_6_2616, os_6_492],.marked⟩)) (join (PL ⟨34,37,15,6,350,some 634,771071,[os_6_396, os_6_454],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 432,899583,[os_7_396, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,433,some 1052,899583,[os_7_698, os_7_3894],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514047,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨38,44,16,4,49,some 108,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,109,some 168,514047,[os_4_2267, os_4_626],.marked⟩) (join (PL ⟨38,44,16,4,169,some 194,514047,[os_4_6031, os_4_1755],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 41) (join (PL ⟨38,44,16,5,42,some 42,642559,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨38,44,16,5,43,some 109,642559,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,110,some 175,642559,[os_5_1495, os_5_1315],.marked⟩) (join (PL ⟨38,44,16,5,176,some 234,642559,[os_5_5067, os_5_176],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))))
private theorem b38_6 : T 38 44 16 6 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=38) (O2 38 44 16 6 0 37) (PL ⟨38,44,16,6,38,some 38,771071,[os_6_4669, os_6_607],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=131) (PL ⟨38,44,16,6,39,some 130,771071,[os_6_1996, os_6_607],.marked⟩) (PL ⟨38,44,16,6,131,some 221,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨38,44,16,6,222,some 278,771071,[os_6_1660, os_6_4611],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,51,17,2,56,some 74,257023,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,51,17,2,75,some 92,257023,[os_2_496, os_2_4725],.marked⟩)) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 46) (join (PL ⟨45,51,17,4,47,some 47,514047,[os_4_6096, os_4_6095],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨45,51,17,4,48,some 72,514047,[os_4_6096, os_4_6097],.marked⟩) (PL ⟨45,51,17,4,73,some 97,514047,[os_4_4310, os_4_1117],.marked⟩)) (join (PL ⟨45,51,17,4,98,some 108,514047,[os_4_1773, os_4_1627],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 41) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=73) (PL ⟨45,51,17,5,42,some 72,642559,[os_5_6291, os_5_6292],.marked⟩) (PL ⟨45,51,17,5,73,some 103,642559,[os_5_6046, os_5_5919],.marked⟩)) (join (PL ⟨45,51,17,5,104,some 122,642559,[os_5_1495, os_5_1249],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=61) (PL ⟨52,57,19,3,55,some 60,385535,[os_3_1719, os_3_3712],.surface⟩) (PL ⟨52,57,19,3,61,some 66,385535,[os_3_4400, os_3_692],.marked⟩)) (join (PL ⟨52,57,19,3,67,some 78,385535,[os_3_4167, os_3_4112],.marked⟩) (join (PL ⟨52,57,19,3,79,some 80,385535,[os_3_2158, os_3_345],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 45) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (PL ⟨52,57,19,4,46,some 50,514047,[os_4_6093, os_4_6094],.surface⟩) (PL ⟨52,57,19,4,51,some 55,514047,[os_4_6102, os_4_6101],.marked⟩)) (join (PL ⟨52,57,19,4,56,some 84,514047,[os_4_6108, os_4_6109],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=40) (O2 52 57 19 5 0 39) (PL ⟨52,57,19,5,40,some 40,642559,[os_5_6288, os_5_6289],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (PL ⟨52,57,19,5,41,some 47,642559,[os_5_6291, os_5_6290],.marked⟩) (PL ⟨52,57,19,5,48,some 54,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨52,57,19,5,55,some 67,642559,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨52,57,19,5,68,some 88,642559,[os_5_3663, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨58,63,20,4,45,some 46,514047,[os_4_6093, os_4_9045],.surface⟩) (PL ⟨58,63,20,4,47,some 48,514047,[os_4_6096, os_4_6095],.surface⟩)) (join (PL ⟨58,63,20,4,49,some 51,514047,[os_4_6099, os_4_6098],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=55) (PL ⟨58,63,20,4,52,some 54,514047,[os_4_6102, os_4_6103],.surface⟩) (PL ⟨58,63,20,4,55,some 57,514047,[os_4_6108, os_4_6107],.marked⟩)) (join (PL ⟨58,63,20,4,58,some 66,514047,[os_4_6111, os_4_6112],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (PL ⟨58,63,20,5,40,some 42,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,43,some 45,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=52) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (PL ⟨58,63,20,5,46,some 48,642559,[os_5_6297, os_5_6298],.surface⟩) (PL ⟨58,63,20,5,49,some 51,642559,[os_5_6303, os_5_6302],.marked⟩)) (PL ⟨58,63,20,5,52,some 56,642559,[os_5_6306, os_5_6307],.marked⟩)) (join (PL ⟨58,63,20,5,57,some 68,642559,[os_5_6312, os_5_6313],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (O2 64 900 21 3 0 50) (PL ⟨64,900,21,3,51,some 51,385535,[os_3_5044, os_3_9811],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨64,900,21,3,52,some 53,385535,[os_3_5044, os_3_4709],.surface⟩) (PL ⟨64,900,21,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩)) (join (PL ⟨64,900,21,3,55,some 57,385535,[os_3_1719, os_3_3712],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨64,900,21,3,58,some 59,385535,[os_3_1526, os_3_2996],.surface⟩) (PL ⟨64,900,21,3,60,some 60,385535,[os_3_3185, os_3_4949],.surface⟩)) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_8 mWidY_8 mDeg_8
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_8 mWidY_8 mDeg_8 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_8 mWidY_8 mDeg_8 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_8 mWidY_8 mDeg_8 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_8) (mWidY := mWidY_8) (g := mDeg_8) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_8 mWidY_8 mDeg_8 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_8 mWidY_8 mDeg_8 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_8) (mWidY := mWidY_8) (g := mDeg_8) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 158,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨34,37,15,4,159,some 268,514047,[os_4_2093, os_4_1480],.marked⟩) (join (PL ⟨34,37,15,4,269,some 308,514047,[os_4_3833, os_4_3418],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642559,[os_5_6294, os_5_6293],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=163) (PL ⟨34,37,15,5,44,some 162,642559,[os_5_6294, os_5_6295],.marked⟩) (PL ⟨34,37,15,5,163,some 281,642559,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨34,37,15,5,282,some 410,642559,[os_5_3944, os_5_3608],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771071,[os_6_1996, os_6_607],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=197) (PL ⟨34,37,15,6,40,some 196,771071,[os_6_1996, os_6_2195],.marked⟩) (PL ⟨34,37,15,6,197,some 353,771071,[os_6_2616, os_6_3989],.marked⟩)) (join (PL ⟨34,37,15,6,354,some 634,771071,[os_6_396, os_6_454],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 437,899583,[os_7_396, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,438,some 1052,899583,[os_7_698, os_7_3050],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514047,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨38,44,16,4,49,some 109,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,110,some 169,514047,[os_4_2267, os_4_1605],.marked⟩) (join (PL ⟨38,44,16,4,170,some 194,514047,[os_4_6031, os_4_1755],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 110,642559,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,111,some 177,642559,[os_5_2317, os_5_1315],.marked⟩) (join (PL ⟨38,44,16,5,178,some 234,642559,[os_5_5067, os_5_176],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 38) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=132) (PL ⟨38,44,16,6,39,some 131,771071,[os_6_1996, os_6_607],.marked⟩) (PL ⟨38,44,16,6,132,some 224,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨38,44,16,6,225,some 278,771071,[os_6_1660, os_6_4611],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,51,17,2,56,some 74,257023,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,51,17,2,75,some 92,257023,[os_2_496, os_2_4725],.marked⟩)) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (O2 45 51 17 4 0 46) (PL ⟨45,51,17,4,47,some 47,514047,[os_4_6096, os_4_6095],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (PL ⟨45,51,17,4,48,some 73,514047,[os_4_6096, os_4_6097],.marked⟩) (PL ⟨45,51,17,4,74,some 98,514047,[os_4_4310, os_4_1117],.marked⟩)) (join (PL ⟨45,51,17,4,99,some 108,514047,[os_4_1773, os_4_2349],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642559,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨45,51,17,5,43,some 78,642559,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,79,some 114,642559,[os_5_2474, os_5_5915],.marked⟩) (join (PL ⟨45,51,17,5,115,some 122,642559,[os_5_1202, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨52,57,19,3,55,some 61,385535,[os_3_1719, os_3_3712],.surface⟩) (PL ⟨52,57,19,3,62,some 67,385535,[os_3_4400, os_3_692],.marked⟩)) (join (PL ⟨52,57,19,3,68,some 79,385535,[os_3_4167, os_3_4305],.marked⟩) (join (PL ⟨52,57,19,3,80,some 80,385535,[os_3_2158, os_3_345],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 45) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (PL ⟨52,57,19,4,46,some 50,514047,[os_4_6093, os_4_6094],.surface⟩) (PL ⟨52,57,19,4,51,some 55,514047,[os_4_6102, os_4_6101],.marked⟩)) (join (PL ⟨52,57,19,4,56,some 84,514047,[os_4_6108, os_4_6109],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 40) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (PL ⟨52,57,19,5,41,some 47,642559,[os_5_6291, os_5_6290],.marked⟩) (PL ⟨52,57,19,5,48,some 54,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨52,57,19,5,55,some 68,642559,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨52,57,19,5,69,some 88,642559,[os_5_1062, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨58,63,20,4,45,some 46,514047,[os_4_6093, os_4_9045],.surface⟩) (PL ⟨58,63,20,4,47,some 48,514047,[os_4_6096, os_4_6095],.surface⟩)) (join (PL ⟨58,63,20,4,49,some 51,514047,[os_4_6099, os_4_6098],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=55) (PL ⟨58,63,20,4,52,some 54,514047,[os_4_6102, os_4_6103],.surface⟩) (PL ⟨58,63,20,4,55,some 57,514047,[os_4_6108, os_4_6107],.marked⟩)) (join (PL ⟨58,63,20,4,58,some 66,514047,[os_4_6111, os_4_6112],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (PL ⟨58,63,20,5,40,some 42,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,43,some 45,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=52) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (PL ⟨58,63,20,5,46,some 48,642559,[os_5_6297, os_5_6298],.surface⟩) (PL ⟨58,63,20,5,49,some 51,642559,[os_5_6303, os_5_6302],.marked⟩)) (PL ⟨58,63,20,5,52,some 56,642559,[os_5_6306, os_5_6307],.marked⟩)) (join (PL ⟨58,63,20,5,57,some 68,642559,[os_5_6312, os_5_6313],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (O2 64 900 21 3 0 50) (PL ⟨64,900,21,3,51,some 51,385535,[os_3_5044, os_3_9811],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨64,900,21,3,52,some 53,385535,[os_3_5044, os_3_4709],.surface⟩) (PL ⟨64,900,21,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩)) (join (PL ⟨64,900,21,3,55,some 57,385535,[os_3_1719, os_3_3712],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨64,900,21,3,58,some 59,385535,[os_3_1526, os_3_2996],.surface⟩) (PL ⟨64,900,21,3,60,some 60,385535,[os_3_3185, os_3_4949],.surface⟩)) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_9 mWidY_9 mDeg_9
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_9 mWidY_9 mDeg_9 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_9 mWidY_9 mDeg_9 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_9 mWidY_9 mDeg_9 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_9) (mWidY := mWidY_9) (g := mDeg_9) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_9 mWidY_9 mDeg_9 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_9 mWidY_9 mDeg_9 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_9) (mWidY := mWidY_9) (g := mDeg_9) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514047,[os_4_6099, os_4_6098],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=161) (PL ⟨34,37,15,4,50,some 160,514047,[os_4_6099, os_4_6100],.marked⟩) (PL ⟨34,37,15,4,161,some 270,514047,[os_4_2093, os_4_1480],.marked⟩)) (join (PL ⟨34,37,15,4,271,some 308,514047,[os_4_3833, os_4_3418],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642559,[os_5_6294, os_5_6293],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=164) (PL ⟨34,37,15,5,44,some 163,642559,[os_5_6294, os_5_6295],.marked⟩) (PL ⟨34,37,15,5,164,some 283,642559,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨34,37,15,5,284,some 410,642559,[os_5_3944, os_5_3608],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771071,[os_6_1996, os_6_607],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=198) (PL ⟨34,37,15,6,40,some 197,771071,[os_6_1996, os_6_2195],.marked⟩) (PL ⟨34,37,15,6,198,some 355,771071,[os_6_2616, os_6_3989],.marked⟩)) (join (PL ⟨34,37,15,6,356,some 634,771071,[os_6_396, os_6_454],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 440,899583,[os_7_396, os_7_750],.marked⟩) (join (PL ⟨34,37,15,7,441,some 1052,899583,[os_7_698, os_7_3050],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514047,[os_4_6096, os_4_6097],.marked⟩) (join (PL ⟨38,44,16,4,49,some 109,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,110,some 170,514047,[os_4_2267, os_4_1605],.marked⟩) (join (PL ⟨38,44,16,4,171,some 194,514047,[os_4_6031, os_4_1755],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 110,642559,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨38,44,16,5,111,some 178,642559,[os_5_2317, os_5_1315],.marked⟩) (join (PL ⟨38,44,16,5,179,some 234,642559,[os_5_3548, os_5_176],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 38) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=133) (PL ⟨38,44,16,6,39,some 132,771071,[os_6_1996, os_6_607],.marked⟩) (PL ⟨38,44,16,6,133,some 225,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨38,44,16,6,226,some 278,771071,[os_6_1660, os_6_4611],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,51,17,2,56,some 74,257023,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,51,17,2,75,some 92,257023,[os_2_496, os_2_4725],.marked⟩)) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (O2 45 51 17 4 0 46) (PL ⟨45,51,17,4,47,some 47,514047,[os_4_6096, os_4_6095],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=74) (PL ⟨45,51,17,4,48,some 73,514047,[os_4_6096, os_4_6097],.marked⟩) (PL ⟨45,51,17,4,74,some 98,514047,[os_4_4310, os_4_1117],.marked⟩)) (join (PL ⟨45,51,17,4,99,some 108,514047,[os_4_1773, os_4_2349],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642559,[os_5_6291, os_5_6292],.marked⟩) (join (PL ⟨45,51,17,5,43,some 79,642559,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,80,some 115,642559,[os_5_2474, os_5_1302],.marked⟩) (join (PL ⟨45,51,17,5,116,some 122,642559,[os_5_1202, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨52,57,19,3,55,some 61,385535,[os_3_1719, os_3_3712],.surface⟩) (PL ⟨52,57,19,3,62,some 67,385535,[os_3_4400, os_3_692],.marked⟩)) (join (PL ⟨52,57,19,3,68,some 79,385535,[os_3_4167, os_3_4305],.marked⟩) (join (PL ⟨52,57,19,3,80,some 80,385535,[os_3_2158, os_3_345],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 45) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (PL ⟨52,57,19,4,46,some 50,514047,[os_4_6093, os_4_6094],.surface⟩) (PL ⟨52,57,19,4,51,some 55,514047,[os_4_6102, os_4_6101],.marked⟩)) (join (PL ⟨52,57,19,4,56,some 84,514047,[os_4_6108, os_4_6109],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 40) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=48) (PL ⟨52,57,19,5,41,some 47,642559,[os_5_6291, os_5_6290],.marked⟩) (PL ⟨52,57,19,5,48,some 54,642559,[os_5_6300, os_5_6301],.marked⟩)) (join (PL ⟨52,57,19,5,55,some 68,642559,[os_5_6312, os_5_6311],.marked⟩) (join (PL ⟨52,57,19,5,69,some 88,642559,[os_5_1062, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 58,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,59,some 63,385535,[os_3_3185, os_3_2996],.surface⟩) (join (PL ⟨58,63,20,3,64,some 66,385535,[os_3_4400, os_3_2355],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=47) (PL ⟨58,63,20,4,45,some 46,514047,[os_4_6093, os_4_9045],.surface⟩) (PL ⟨58,63,20,4,47,some 48,514047,[os_4_6096, os_4_6095],.surface⟩)) (join (PL ⟨58,63,20,4,49,some 51,514047,[os_4_6099, os_4_6098],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=55) (PL ⟨58,63,20,4,52,some 54,514047,[os_4_6102, os_4_6103],.surface⟩) (PL ⟨58,63,20,4,55,some 57,514047,[os_4_6108, os_4_6107],.marked⟩)) (join (PL ⟨58,63,20,4,58,some 66,514047,[os_4_6111, os_4_6112],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=43) (PL ⟨58,63,20,5,40,some 42,642559,[os_5_6288, os_5_6289],.surface⟩) (PL ⟨58,63,20,5,43,some 45,642559,[os_5_6294, os_5_6293],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=52) (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (PL ⟨58,63,20,5,46,some 48,642559,[os_5_6297, os_5_6298],.surface⟩) (PL ⟨58,63,20,5,49,some 51,642559,[os_5_6303, os_5_6302],.marked⟩)) (PL ⟨58,63,20,5,52,some 56,642559,[os_5_6306, os_5_6307],.marked⟩)) (join (PL ⟨58,63,20,5,57,some 68,642559,[os_5_6312, os_5_6313],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=51) (O2 64 900 21 3 0 50) (PL ⟨64,900,21,3,51,some 51,385535,[os_3_5044, os_3_9811],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨64,900,21,3,52,some 53,385535,[os_3_5044, os_3_4709],.surface⟩) (PL ⟨64,900,21,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩)) (join (PL ⟨64,900,21,3,55,some 57,385535,[os_3_1719, os_3_3712],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=60) (PL ⟨64,900,21,3,58,some 59,385535,[os_3_1526, os_3_2996],.surface⟩) (PL ⟨64,900,21,3,60,some 60,385535,[os_3_3185, os_3_4949],.surface⟩)) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
private abbrev T := Tail env 2414 2559 target book_10 mWidY_10 mDeg_10
private theorem PL (b : Row env 2414 2559)
    (ok : b.check target book_10 mWidY_10 mDeg_10 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2414 2559 target book_10 mWidY_10 mDeg_10 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) :
    Done env 2414 2559 target book_10 mWidY_10 mDeg_10 r :=
  power_rect_bank (env := env) (first := 2414) (last := 2559) (target := target) (m := book_10) (mWidY := mWidY_10) (g := mDeg_10) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_10 mWidY_10 mDeg_10 e0 c a s1 = true := by decide +kernel) :
    Done env 2414 2559 target book_10 mWidY_10 mDeg_10 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_10) (mWidY := mWidY_10) (g := mDeg_10) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (_root_.Research6966.Leaf86.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128512 - 1) loS shS)) 2559 2414 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128512 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2559 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2414) ≤ bk.shape.m * 179565 := by decide) (h7 : bk.shape.J < 131071 - 2559 := by decide)
    (h8 : bk.shape.m * 179565 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179565 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128512 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := (join (PL ⟨34,37,15,1,0,some 142,128511,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 468249 22751 Leaves.lf_34_1))
private theorem b34_2 : T 34 37 15 2 0 := (join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 469085 20915 Leaves.lf_34_2)))
private theorem b34_3 : T 34 37 15 3 0 := (join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 468857 21143 Leaves.lf_34_3)))
private theorem b34_4 : T 34 37 15 4 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (O2 34 37 15 4 0 48) (PL ⟨34,37,15,4,49,some 49,514047,[os_4_6099, os_4_6098],.marked⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=163) (PL ⟨34,37,15,4,50,some 162,514047,[os_4_6099, os_4_6100],.marked⟩) (PL ⟨34,37,15,4,163,some 275,514047,[os_4_2093, os_4_1480],.marked⟩)) (join (PL ⟨34,37,15,4,276,some 308,514047,[os_4_3833, os_4_3418],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 43) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=167) (PL ⟨34,37,15,5,44,some 166,642559,[os_5_6294, os_5_6295],.marked⟩) (PL ⟨34,37,15,5,167,some 288,642559,[os_5_3277, os_5_6079],.marked⟩)) (join (PL ⟨34,37,15,5,289,some 410,642559,[os_5_3944, os_5_3608],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 39) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=202) (PL ⟨34,37,15,6,40,some 201,771071,[os_6_1996, os_6_2195],.marked⟩) (PL ⟨34,37,15,6,202,some 362,771071,[os_6_2616, os_6_3989],.marked⟩)) (join (PL ⟨34,37,15,6,363,some 634,771071,[os_6_396, os_6_5882],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899583,[os_7_396, os_7_750],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=249) (PL ⟨34,37,15,7,37,some 248,899583,[os_7_1978, os_7_750],.marked⟩) (PL ⟨34,37,15,7,249,some 460,899583,[os_7_1978, os_7_1191],.marked⟩)) (join (PL ⟨34,37,15,7,461,some 1052,899583,[os_7_698, os_7_3050],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128511,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257023,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 111,514047,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨38,44,16,4,112,some 174,514047,[os_4_2267, os_4_1605],.marked⟩) (join (PL ⟨38,44,16,4,175,some 194,514047,[os_4_6031, os_4_1755],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642559,[os_5_6294, os_5_6293],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=114) (PL ⟨38,44,16,5,44,some 113,642559,[os_5_6294, os_5_6295],.marked⟩) (PL ⟨38,44,16,5,114,some 182,642559,[os_5_2317, os_5_1315],.marked⟩)) (join (PL ⟨38,44,16,5,183,some 234,642559,[os_5_5973, os_5_1575],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771071,[os_6_1996, os_6_607],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=136) (PL ⟨38,44,16,6,40,some 135,771071,[os_6_1996, os_6_2195],.marked⟩) (PL ⟨38,44,16,6,136,some 230,771071,[os_6_3581, os_6_492],.marked⟩)) (join (PL ⟨38,44,16,6,231,some 278,771071,[os_6_1660, os_6_5473],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128511,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=75) (PL ⟨45,51,17,2,56,some 74,257023,[os_2_594, os_2_811],.surface⟩) (PL ⟨45,51,17,2,75,some 92,257023,[os_2_496, os_2_4725],.marked⟩)) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385535,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514047,[os_4_6096, os_4_6097],.marked⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=79) (PL ⟨45,51,17,4,49,some 78,514047,[os_4_6099, os_4_6098],.marked⟩) (PL ⟨45,51,17,4,79,some 108,514047,[os_4_1864, os_4_2386],.marked⟩)) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=42) (O2 45 51 17 5 0 41) (PL ⟨45,51,17,5,42,some 42,642559,[os_5_6291, os_5_6292],.marked⟩)) (join (PL ⟨45,51,17,5,43,some 80,642559,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨45,51,17,5,81,some 118,642559,[os_5_5443, os_5_1302],.marked⟩) (join (PL ⟨45,51,17,5,119,some 122,642559,[os_5_1202, os_5_3053],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128511,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (O2 52 57 19 3 0 53) (PL ⟨52,57,19,3,54,some 54,385535,[os_3_1950, os_3_140],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=62) (PL ⟨52,57,19,3,55,some 61,385535,[os_3_1719, os_3_3712],.surface⟩) (PL ⟨52,57,19,3,62,some 67,385535,[os_3_4400, os_3_692],.marked⟩)) (join (PL ⟨52,57,19,3,68,some 80,385535,[os_3_4167, os_3_4305],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=52) (PL ⟨52,57,19,4,47,some 51,514047,[os_4_6096, os_4_6095],.surface⟩) (PL ⟨52,57,19,4,52,some 56,514047,[os_4_6102, os_4_6103],.marked⟩)) (join (PL ⟨52,57,19,4,57,some 66,514047,[os_4_6111, os_4_6110],.marked⟩) (join (PL ⟨52,57,19,4,67,some 84,514047,[os_4_5692, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642559,[os_5_6291, os_5_6290],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=57) (PL ⟨52,57,19,5,42,some 56,642559,[os_5_6291, os_5_6292],.marked⟩) (PL ⟨52,57,19,5,57,some 70,642559,[os_5_6312, os_5_6313],.marked⟩)) (join (PL ⟨52,57,19,5,71,some 88,642559,[os_5_5392, os_5_5933],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128511,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385535,[os_3_1950, os_3_5466],.surface⟩) (join (PL ⟨58,63,20,3,54,some 59,385535,[os_3_1950, os_3_140],.surface⟩) (join (PL ⟨58,63,20,3,60,some 64,385535,[os_3_3185, os_3_4949],.surface⟩) (join (PL ⟨58,63,20,3,65,some 66,385535,[os_3_895, os_3_2778],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3))))))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=49) (PL ⟨58,63,20,4,46,some 48,514047,[os_4_6093, os_4_6094],.surface⟩) (PL ⟨58,63,20,4,49,some 51,514047,[os_4_6099, os_4_6098],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=55) (PL ⟨58,63,20,4,52,some 54,514047,[os_4_6102, os_4_6103],.surface⟩) (PL ⟨58,63,20,4,55,some 57,514047,[os_4_6108, os_4_6107],.marked⟩)) (join (PL ⟨58,63,20,4,58,some 66,514047,[os_4_6111, os_4_6112],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642559,[os_5_6288, os_5_6289],.surface⟩) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=45) (PL ⟨58,63,20,5,41,some 44,642559,[os_5_6291, os_5_6290],.surface⟩) (PL ⟨58,63,20,5,45,some 47,642559,[os_5_6297, os_5_6296],.surface⟩)) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=57) (PL ⟨58,63,20,5,48,some 56,642559,[os_5_6300, os_5_6301],.marked⟩) (PL ⟨58,63,20,5,57,some 64,642559,[os_5_6312, os_5_6313],.marked⟩)) (join (PL ⟨58,63,20,5,65,some 68,642559,[os_5_4707, os_5_3916],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128511,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257023,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 51) (join (Koala6978.Band78.OrdinaryRouteS2.seed_split (middle:=54) (PL ⟨64,900,21,3,52,some 53,385535,[os_3_5044, os_3_4709],.surface⟩) (PL ⟨64,900,21,3,54,some 55,385535,[os_3_1950, os_3_140],.surface⟩)) (join (PL ⟨64,900,21,3,56,some 58,385535,[os_3_1719, os_3_4517],.surface⟩) (join (PL ⟨64,900,21,3,59,some 60,385535,[os_3_3185, os_3_2996],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514047,[os_4_6090, os_4_9044],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514047,[os_4_6093, os_4_9045],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514047,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514047,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514047,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514047,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514047,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514047,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514047,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514047,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514047,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514047,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514047,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514047,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514047,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514047,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514047,[os_4_6114, os_4_9060],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 478769 12231 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_10


end
end Koala6978.Mid80.Books
