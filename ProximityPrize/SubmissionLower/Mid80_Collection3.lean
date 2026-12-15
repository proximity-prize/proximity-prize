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

def book_33 : Book := ⟨126682697504610577, 11321, 5000000000000, 1490000000000⟩
abbrev mWidY_33 : ℕ := 7680
abbrev mDeg_33 : ℕ := 900

namespace Book_33
private abbrev T := Tail env 2419 2519 target book_33 mWidY_33 mDeg_33
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_33 mWidY_33 mDeg_33 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_33 mWidY_33 mDeg_33 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_33 mWidY_33 mDeg_33 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_33) (mWidY := mWidY_33) (g := mDeg_33) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_33 mWidY_33 mDeg_33 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_33 mWidY_33 mDeg_33 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_33) (mWidY := mWidY_33) (g := mDeg_33) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 52,514207,[os_4_6102, os_4_6103],.marked⟩) (join (PL ⟨34,37,15,4,53,some 308,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 339,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨34,37,15,5,340,some 410,642759,[os_5_5194, os_5_3242],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 399,771311,[os_6_4363, os_6_2499],.marked⟩) (join (PL ⟨34,37,15,6,400,some 634,771311,[os_6_6148, os_6_3693],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899863,[os_7_1978, os_7_2355],.marked⟩) (join (PL ⟨34,37,15,7,39,some 519,899863,[os_7_6176, os_7_675],.marked⟩) (join (PL ⟨34,37,15,7,520,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 194,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 217,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨38,44,16,5,218,some 234,642759,[os_5_2574, os_5_3952],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 41,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,42,some 255,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,256,some 278,771311,[os_6_2371, os_6_61],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 108,514207,[os_4_6102, os_4_6101],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 122,642759,[os_5_6297, os_5_6296],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 66,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨52,57,19,4,67,some 84,514207,[os_4_5692, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 43,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨52,57,19,5,44,some 88,642759,[os_5_6294, os_5_6295],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 56,514207,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514207,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 51,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨58,63,20,5,52,some 60,642759,[os_5_6306, os_5_6307],.marked⟩) (join (PL ⟨58,63,20,5,61,some 68,642759,[os_5_5947, os_5_4320],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 60,385655,[os_3_1719, os_3_3712],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_33

private theorem small_33 : pricesS2 target book_33 mWidY_33 33 = true := by decide +kernel

theorem count_33 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_33.fee book_33.ordinateCredit book_33.seedCredit mDeg_33 book_33.seedMass mWidY_33)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_33.catalogue small_33 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_34 mWidY_34 mDeg_34
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_34 mWidY_34 mDeg_34 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_34 mWidY_34 mDeg_34 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_34 mWidY_34 mDeg_34 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_34) (mWidY := mWidY_34) (g := mDeg_34) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_34 mWidY_34 mDeg_34 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_34 mWidY_34 mDeg_34 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_34) (mWidY := mWidY_34) (g := mDeg_34) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 52,514207,[os_4_6102, os_4_6103],.marked⟩) (join (PL ⟨34,37,15,4,53,some 308,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 46,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨34,37,15,5,47,some 202,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨34,37,15,5,203,some 358,642759,[os_5_2724, os_5_5539],.marked⟩) (join (PL ⟨34,37,15,5,359,some 410,642759,[os_5_6120, os_5_3333],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 402,771311,[os_6_4363, os_6_2499],.marked⟩) (join (PL ⟨34,37,15,6,403,some 634,771311,[os_6_6148, os_6_2531],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899863,[os_7_1978, os_7_2355],.marked⟩) (join (PL ⟨34,37,15,7,39,some 522,899863,[os_7_6176, os_7_675],.marked⟩) (join (PL ⟨34,37,15,7,523,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 194,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 218,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨38,44,16,5,219,some 234,642759,[os_5_2574, os_5_3952],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 257,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,258,some 278,771311,[os_6_3741, os_6_61],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 108,514207,[os_4_6102, os_4_6101],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 122,642759,[os_5_6297, os_5_6296],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 66,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨52,57,19,4,67,some 84,514207,[os_4_5692, os_4_911],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 43) (join (PL ⟨52,57,19,5,44,some 88,642759,[os_5_6294, os_5_6295],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 56,514207,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514207,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 52,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨58,63,20,5,53,some 61,642759,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨58,63,20,5,62,some 68,642759,[os_5_5947, os_5_3916],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 60,385655,[os_3_1719, os_3_3712],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_34

private theorem small_34 : pricesS2 target book_34 mWidY_34 33 = true := by decide +kernel

theorem count_34 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_34.fee book_34.ordinateCredit book_34.seedCredit mDeg_34 book_34.seedMass mWidY_34)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_34.catalogue small_34 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_35 mWidY_35 mDeg_35
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_35 mWidY_35 mDeg_35 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_35 mWidY_35 mDeg_35 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_35 mWidY_35 mDeg_35 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_35) (mWidY := mWidY_35) (g := mDeg_35) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_35 mWidY_35 mDeg_35 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_35 mWidY_35 mDeg_35 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_35) (mWidY := mWidY_35) (g := mDeg_35) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 46,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨34,37,15,5,47,some 203,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨34,37,15,5,204,some 360,642759,[os_5_2724, os_5_5539],.marked⟩) (join (PL ⟨34,37,15,5,361,some 410,642759,[os_5_5839, os_5_5982],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 404,771311,[os_6_4363, os_6_2499],.marked⟩) (join (PL ⟨34,37,15,6,405,some 634,771311,[os_6_6148, os_6_2531],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 525,899863,[os_7_6176, os_7_675],.marked⟩) (join (PL ⟨34,37,15,7,526,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 194,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 219,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨38,44,16,5,220,some 234,642759,[os_5_2574, os_5_3952],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 259,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,260,some 278,771311,[os_6_3741, os_6_61],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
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
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 56,514207,[os_4_6096, os_4_6097],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514207,[os_4_6111, os_4_6110],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 52,642759,[os_5_6294, os_5_6293],.marked⟩) (join (PL ⟨58,63,20,5,53,some 61,642759,[os_5_6309, os_5_6308],.marked⟩) (join (PL ⟨58,63,20,5,62,some 68,642759,[os_5_5947, os_5_3916],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 60,385655,[os_3_1719, os_3_3712],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_35

private theorem small_35 : pricesS2 target book_35 mWidY_35 33 = true := by decide +kernel

theorem count_35 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_35.fee book_35.ordinateCredit book_35.seedCredit mDeg_35 book_35.seedMass mWidY_35)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_35.catalogue small_35 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_37 mWidY_37 mDeg_37
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_37 mWidY_37 mDeg_37 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_37 mWidY_37 mDeg_37 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_37 mWidY_37 mDeg_37 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_37 mWidY_37 mDeg_37 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_37 mWidY_37 mDeg_37 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 46) (join (PL ⟨34,37,15,5,47,some 205,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨34,37,15,5,206,some 364,642759,[os_5_2724, os_5_5539],.marked⟩) (join (PL ⟨34,37,15,5,365,some 410,642759,[os_5_5839, os_5_5988],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,43,some 410,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,411,some 634,771311,[os_6_742, os_6_2531],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 532,899863,[os_7_6176, os_7_675],.marked⟩) (join (PL ⟨34,37,15,7,533,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 194,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 222,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨38,44,16,5,223,some 234,642759,[os_5_2574, os_5_3952],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 262,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,263,some 278,771311,[os_6_6348, os_6_61],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 51,514207,[os_4_6102, os_4_6101],.marked⟩) (join (PL ⟨45,51,17,4,52,some 108,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_37

private theorem small_37 : pricesS2 target book_37 mWidY_37 33 = true := by decide +kernel

theorem count_37 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_37.fee book_37.ordinateCredit book_37.seedCredit mDeg_37 book_37.seedMass mWidY_37)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_37.catalogue small_37 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_38 mWidY_38 mDeg_38
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_38 mWidY_38 mDeg_38 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_38 mWidY_38 mDeg_38 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_38 mWidY_38 mDeg_38 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_38) (mWidY := mWidY_38) (g := mDeg_38) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_38 mWidY_38 mDeg_38 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_38 mWidY_38 mDeg_38 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_38) (mWidY := mWidY_38) (g := mDeg_38) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 46) (join (PL ⟨34,37,15,5,47,some 206,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨34,37,15,5,207,some 366,642759,[os_5_2724, os_5_5539],.marked⟩) (join (PL ⟨34,37,15,5,367,some 410,642759,[os_5_4579, os_5_5988],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨34,37,15,6,43,some 412,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,413,some 634,771311,[os_6_742, os_6_637],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 535,899863,[os_7_6176, os_7_675],.marked⟩) (join (PL ⟨34,37,15,7,536,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 52,514207,[os_4_6102, os_4_6103],.marked⟩) (join (PL ⟨38,44,16,4,53,some 194,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 46,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨38,44,16,5,47,some 140,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨38,44,16,5,141,some 234,642759,[os_5_5967, os_5_3488],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 264,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,265,some 278,771311,[os_6_3372, os_6_210],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 51,514207,[os_4_6102, os_4_6101],.marked⟩) (join (PL ⟨45,51,17,4,52,some 108,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 45) (join (PL ⟨45,51,17,5,46,some 122,642759,[os_5_6297, os_5_6298],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 49) (join (PL ⟨52,57,19,4,50,some 84,514207,[os_4_6099, os_4_6100],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 43) (join (PL ⟨52,57,19,5,44,some 88,642759,[os_5_6294, os_5_6295],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 48) (join (PL ⟨58,63,20,4,49,some 55,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨58,63,20,4,56,some 61,514207,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨58,63,20,4,62,some 66,514207,[os_4_6117, os_4_6118],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 43,642759,[os_5_6294, os_5_6293],.surface⟩) (join (PL ⟨58,63,20,5,44,some 63,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨58,63,20,5,64,some 68,642759,[os_5_5910, os_5_5454],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 55) (join (PL ⟨64,900,21,3,56,some 60,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_38

private theorem small_38 : pricesS2 target book_38 mWidY_38 33 = true := by decide +kernel

theorem count_38 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_38.fee book_38.ordinateCredit book_38.seedCredit mDeg_38 book_38.seedMass mWidY_38)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_38.catalogue small_38 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_39 mWidY_39 mDeg_39
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_39 mWidY_39 mDeg_39 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_39 mWidY_39 mDeg_39 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_39 mWidY_39 mDeg_39 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_39) (mWidY := mWidY_39) (g := mDeg_39) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_39 mWidY_39 mDeg_39 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_39 mWidY_39 mDeg_39 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_39) (mWidY := mWidY_39) (g := mDeg_39) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 46) (join (PL ⟨34,37,15,5,47,some 207,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨34,37,15,5,208,some 368,642759,[os_5_2724, os_5_5539],.marked⟩) (join (PL ⟨34,37,15,5,369,some 410,642759,[os_5_4579, os_5_5988],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 42) (join (PL ⟨34,37,15,6,43,some 414,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,415,some 634,771311,[os_6_742, os_6_637],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 538,899863,[os_7_6176, os_7_675],.marked⟩) (join (PL ⟨34,37,15,7,539,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 52,514207,[os_4_6102, os_4_6103],.marked⟩) (join (PL ⟨38,44,16,4,53,some 194,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 46,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨38,44,16,5,47,some 140,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨38,44,16,5,141,some 234,642759,[os_5_5967, os_5_3488],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 265,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,266,some 278,771311,[os_6_3372, os_6_210],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 51) (join (PL ⟨45,51,17,4,52,some 108,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 45) (join (PL ⟨45,51,17,5,46,some 122,642759,[os_5_6297, os_5_6298],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 49) (join (PL ⟨52,57,19,4,50,some 84,514207,[os_4_6099, os_4_6100],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 43) (join (PL ⟨52,57,19,5,44,some 44,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨52,57,19,5,45,some 88,642759,[os_5_6297, os_5_6296],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 48) (join (PL ⟨58,63,20,4,49,some 55,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨58,63,20,4,56,some 61,514207,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨58,63,20,4,62,some 66,514207,[os_4_6117, os_4_6118],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 43,642759,[os_5_6294, os_5_6293],.surface⟩) (join (PL ⟨58,63,20,5,44,some 64,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642759,[os_5_4707, os_5_5454],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 55) (join (PL ⟨64,900,21,3,56,some 60,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_39

private theorem small_39 : pricesS2 target book_39 mWidY_39 33 = true := by decide +kernel

theorem count_39 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_39.fee book_39.ordinateCredit book_39.seedCredit mDeg_39 book_39.seedMass mWidY_39)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_39.catalogue small_39 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_40 mWidY_40 mDeg_40
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_40 mWidY_40 mDeg_40 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_40 mWidY_40 mDeg_40 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_40 mWidY_40 mDeg_40 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_40 mWidY_40 mDeg_40 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_40 mWidY_40 mDeg_40 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 52) (join (PL ⟨34,37,15,4,53,some 53,514207,[os_4_6105, os_4_6104],.marked⟩) (join (PL ⟨34,37,15,4,54,some 308,514207,[os_4_6105, os_4_6106],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 46) (join (PL ⟨34,37,15,5,47,some 208,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨34,37,15,5,209,some 370,642759,[os_5_2724, os_5_5539],.marked⟩) (join (PL ⟨34,37,15,5,371,some 410,642759,[os_5_4579, os_5_5988],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 42) (join (PL ⟨34,37,15,6,43,some 417,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,418,some 634,771311,[os_6_742, os_6_637],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 541,899863,[os_7_6176, os_7_675],.marked⟩) (join (PL ⟨34,37,15,7,542,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 52) (join (PL ⟨38,44,16,4,53,some 194,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 46,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨38,44,16,5,47,some 140,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨38,44,16,5,141,some 234,642759,[os_5_5967, os_5_3488],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 42,771311,[os_6_4363, os_6_2195],.marked⟩) (join (PL ⟨38,44,16,6,43,some 272,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,273,some 278,771311,[os_6_3372, os_6_210],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 51) (join (PL ⟨45,51,17,4,52,some 108,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 45) (join (PL ⟨45,51,17,5,46,some 122,642759,[os_5_6297, os_5_6298],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 49) (join (PL ⟨52,57,19,4,50,some 84,514207,[os_4_6099, os_4_6100],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 43) (join (PL ⟨52,57,19,5,44,some 44,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨52,57,19,5,45,some 88,642759,[os_5_6297, os_5_6296],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 48) (join (PL ⟨58,63,20,4,49,some 55,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨58,63,20,4,56,some 62,514207,[os_4_6108, os_4_6109],.marked⟩) (join (PL ⟨58,63,20,4,63,some 66,514207,[os_4_6117, os_4_6118],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 43) (join (PL ⟨58,63,20,5,44,some 64,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642759,[os_5_4707, os_5_5454],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 55) (join (PL ⟨64,900,21,3,56,some 60,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_40

private theorem small_40 : pricesS2 target book_40 mWidY_40 33 = true := by decide +kernel

theorem count_40 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_40.fee book_40.ordinateCredit book_40.seedCredit mDeg_40 book_40.seedMass mWidY_40)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_40.catalogue small_40 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_42 mWidY_42 mDeg_42
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_42 mWidY_42 mDeg_42 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_42 mWidY_42 mDeg_42 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_42 mWidY_42 mDeg_42 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_42) (mWidY := mWidY_42) (g := mDeg_42) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_42 mWidY_42 mDeg_42 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_42 mWidY_42 mDeg_42 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_42) (mWidY := mWidY_42) (g := mDeg_42) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 53) (join (PL ⟨34,37,15,4,54,some 308,514207,[os_4_6105, os_4_6106],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 46) (join (PL ⟨34,37,15,5,47,some 47,642759,[os_5_6300, os_5_6299],.marked⟩) (join (PL ⟨34,37,15,5,48,some 375,642759,[os_5_6300, os_5_5405],.marked⟩) (join (PL ⟨34,37,15,5,376,some 410,642759,[os_5_4579, os_5_788],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 42) (join (PL ⟨34,37,15,6,43,some 421,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,422,some 634,771311,[os_6_961, os_6_637],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 39,899863,[os_7_6176, os_7_2355],.marked⟩) (join (PL ⟨34,37,15,7,40,some 547,899863,[os_7_6176, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,548,some 1052,899863,[os_7_2338, os_7_6187],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 52) (join (PL ⟨38,44,16,4,53,some 194,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 46) (join (PL ⟨38,44,16,5,47,some 234,642759,[os_5_6300, os_5_6299],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 42) (join (PL ⟨38,44,16,6,43,some 275,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨38,44,16,6,276,some 278,771311,[os_6_3372, os_6_210],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 51) (join (PL ⟨45,51,17,4,52,some 108,514207,[os_4_6102, os_4_6103],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 45) (join (PL ⟨45,51,17,5,46,some 122,642759,[os_5_6297, os_5_6298],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 49) (join (PL ⟨52,57,19,4,50,some 50,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨52,57,19,4,51,some 84,514207,[os_4_6102, os_4_6101],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 44) (join (PL ⟨52,57,19,5,45,some 88,642759,[os_5_6297, os_5_6296],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 48) (join (PL ⟨58,63,20,4,49,some 56,514207,[os_4_6099, os_4_6098],.marked⟩) (join (PL ⟨58,63,20,4,57,some 63,514207,[os_4_6111, os_4_6110],.marked⟩) (join (PL ⟨58,63,20,4,64,some 66,514207,[os_4_6117, os_4_6118],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 43) (join (PL ⟨58,63,20,5,44,some 65,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨58,63,20,5,66,some 68,642759,[os_5_4707, os_5_5933],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 55) (join (PL ⟨64,900,21,3,56,some 60,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_42

private theorem small_42 : pricesS2 target book_42 mWidY_42 33 = true := by decide +kernel

theorem count_42 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_42.fee book_42.ordinateCredit book_42.seedCredit mDeg_42 book_42.seedMass mWidY_42)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_42.catalogue small_42 (by decide) F Crt P loH hiH noPole res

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
private abbrev T := Tail env 2419 2519 target book_44 mWidY_44 mDeg_44
private theorem PL (b : Row env 2419 2519)
    (ok : b.check target book_44 mWidY_44 mDeg_44 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2419 2519 target book_44 mWidY_44 mDeg_44 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2519 2419 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2519 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2419) ≤ bk.shape.m * 179584 := by decide) (h7 : bk.shape.J < 131071 - 2519 := by decide)
    (h8 : bk.shape.m * 179584 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179584 := by decide) :
    Done env 2419 2519 target book_44 mWidY_44 mDeg_44 r :=
  power_rect_bank (env := env) (first := 2419) (last := 2519) (target := target) (m := book_44) (mWidY := mWidY_44) (g := mDeg_44) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_44 mWidY_44 mDeg_44 e0 c a s1 = true := by decide +kernel) :
    Done env 2419 2519 target book_44 mWidY_44 mDeg_44 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_44) (mWidY := mWidY_44) (g := mDeg_44) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := (join (O2 34 37 15 4 0 53) (join (PL ⟨34,37,15,4,54,some 308,514207,[os_4_6105, os_4_6106],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 463926 26074 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := (join (O2 34 37 15 5 0 47) (join (PL ⟨34,37,15,5,48,some 379,642759,[os_5_6300, os_5_5405],.marked⟩) (join (PL ⟨34,37,15,5,380,some 410,642759,[os_5_4579, os_5_3846],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 450247 39753 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := (join (O2 34 37 15 6 0 42) (join (PL ⟨34,37,15,6,43,some 43,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,44,some 426,771311,[os_6_4363, os_6_3759],.marked⟩) (join (PL ⟨34,37,15,6,427,some 634,771311,[os_6_4065, os_6_637],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 443043 46957 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := (join (O2 34 37 15 7 0 39) (join (PL ⟨34,37,15,7,40,some 553,899863,[os_7_6176, os_7_1191],.marked⟩) (join (PL ⟨34,37,15,7,554,some 1052,899863,[os_7_4526],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 428301 61699 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := (join (PL ⟨38,44,16,1,0,some 112,128551,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1))
private theorem b38_2 : T 38 44 16 2 0 := (join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)))
private theorem b38_3 : T 38 44 16 3 0 := (join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 468615 21385 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := (join (O2 38 44 16 4 0 52) (join (PL ⟨38,44,16,4,53,some 194,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 471524 18476 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := (join (O2 38 44 16 5 0 46) (join (PL ⟨38,44,16,5,47,some 234,642759,[os_5_6300, os_5_6299],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 462725 27275 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := (join (O2 38 44 16 6 0 42) (join (PL ⟨38,44,16,6,43,some 278,771311,[os_6_4363, os_6_3759],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 457803 32197 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := (join (PL ⟨45,51,17,1,0,some 86,128551,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1))
private theorem b45_2 : T 45 51 17 2 0 := (join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257103,[os_2_594, os_2_811],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := (join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := (join (O2 45 51 17 4 0 51) (join (PL ⟨45,51,17,4,52,some 52,514207,[os_4_6102, os_4_6103],.marked⟩) (join (PL ⟨45,51,17,4,53,some 108,514207,[os_4_6105, os_4_6104],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := (join (O2 45 51 17 5 0 45) (join (PL ⟨45,51,17,5,46,some 46,642759,[os_5_6297, os_5_6298],.marked⟩) (join (PL ⟨45,51,17,5,47,some 122,642759,[os_5_6300, os_5_6299],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 468050 21950 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := (join (PL ⟨52,57,19,1,0,some 76,128551,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1))
private theorem b52_2 : T 52 57 19 2 0 := (join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2)))
private theorem b52_3 : T 52 57 19 3 0 := (join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385655,[os_3_1719, os_3_4517],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))
private theorem b52_4 : T 52 57 19 4 0 := (join (O2 52 57 19 4 0 50) (join (PL ⟨52,57,19,4,51,some 84,514207,[os_4_6102, os_4_6101],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := (join (O2 52 57 19 5 0 44) (join (PL ⟨52,57,19,5,45,some 88,642759,[os_5_6297, os_5_6296],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := (join (PL ⟨58,63,20,1,0,some 70,128551,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1))
private theorem b58_2 : T 58 63 20 2 0 := (join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := (join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 475390 14610 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := (join (O2 58 63 20 4 0 48) (join (PL ⟨58,63,20,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨58,63,20,4,50,some 64,514207,[os_4_6099, os_4_6100],.marked⟩) (join (PL ⟨58,63,20,4,65,some 66,514207,[os_4_6117, os_4_6118],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 475807 14193 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := (join (O2 58 63 20 5 0 43) (join (PL ⟨58,63,20,5,44,some 66,642759,[os_5_6294, os_5_6295],.marked⟩) (join (PL ⟨58,63,20,5,67,some 68,642759,[os_5_3663, os_5_5933],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 475298 14702 Leaves.lf_58_5))))
private theorem b64_1 : T 64 900 21 1 0 := (join (PL ⟨64,900,21,1,0,some 66,128551,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1))
private theorem b64_2 : T 64 900 21 2 0 := (join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257103,[os_2_594, os_2_811],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2)))
private theorem b64_3 : T 64 900 21 3 0 := (join (O2 64 900 21 3 0 55) (join (PL ⟨64,900,21,3,56,some 60,385655,[os_3_1719, os_3_4517],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 479303 10697 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := (join (O2 64 900 21 4 0 43) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=90) (join (PL ⟨64,89,21,4,44,some 44,514207,[os_4_6090, os_4_6091],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=84) (join (PL ⟨64,83,21,4,45,some 45,514207,[os_4_6093, os_4_6092],.surface⟩) (join (PL ⟨64,83,21,4,46,some 46,514207,[os_4_6093, os_4_6094],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=80) (join (PL ⟨64,79,21,4,47,some 47,514207,[os_4_6096, os_4_6095],.surface⟩) (join (PL ⟨64,79,21,4,48,some 48,514207,[os_4_6096, os_4_6097],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=78) (join (PL ⟨64,77,21,4,49,some 49,514207,[os_4_6099, os_4_6098],.surface⟩) (join (PL ⟨64,77,21,4,50,some 50,514207,[os_4_6099, os_4_6100],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=74) (join (PL ⟨64,73,21,4,51,some 51,514207,[os_4_6102, os_4_6101],.surface⟩) (join (PL ⟨64,73,21,4,52,some 52,514207,[os_4_6102, os_4_6103],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=72) (join (PL ⟨64,71,21,4,53,some 53,514207,[os_4_6105, os_4_6104],.surface⟩) (join (PL ⟨64,71,21,4,54,some 54,514207,[os_4_6105, os_4_6106],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=70) (join (PL ⟨64,69,21,4,55,some 55,514207,[os_4_6108, os_4_6107],.surface⟩) (join (PL ⟨64,69,21,4,56,some 56,514207,[os_4_6108, os_4_6109],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=68) (join (PL ⟨64,67,21,4,57,some 57,514207,[os_4_6111, os_4_6110],.surface⟩) (join (PL ⟨64,67,21,4,58,some 58,514207,[os_4_6111, os_4_6112],.surface⟩) (Koala6978.Band78.OrdinaryRouteS2.grade_split (middle:=66) (join (PL ⟨64,65,21,4,59,some 59,514207,[os_4_6114, os_4_6113],.surface⟩) (join (PL ⟨64,65,21,4,60,some 60,514207,[os_4_6114, os_4_6115],.surface⟩) (L0 (e0:=64) (e1:=65) (c:=21) (a:=4) (s0:=61) Leaves.extra64 Leaves.extra64_ok 474355 16645 Leaves.ext64))) (L0 (e0:=66) (e1:=67) (c:=21) (a:=4) (s0:=59) Leaves.extra66 Leaves.extra66_ok 479616 11384 Leaves.ext66)))) (L0 (e0:=68) (e1:=69) (c:=21) (a:=4) (s0:=57) Leaves.extra68 Leaves.extra68_ok 479091 11909 Leaves.ext68)))) (L0 (e0:=70) (e1:=71) (c:=21) (a:=4) (s0:=55) Leaves.extra70 Leaves.extra70_ok 477487 13513 Leaves.ext70)))) (L0 (e0:=72) (e1:=73) (c:=21) (a:=4) (s0:=53) Leaves.extra72 Leaves.extra72_ok 476182 14818 Leaves.ext72)))) (L0 (e0:=74) (e1:=77) (c:=21) (a:=4) (s0:=51) Leaves.extra74 Leaves.extra74_ok 478193 12807 Leaves.ext74)))) (L0 (e0:=78) (e1:=79) (c:=21) (a:=4) (s0:=49) Leaves.extra78 Leaves.extra78_ok 476314 14686 Leaves.ext78)))) (L0 (e0:=80) (e1:=83) (c:=21) (a:=4) (s0:=47) Leaves.extra80 Leaves.extra80_ok 476861 14139 Leaves.ext80)))) (L0 (e0:=84) (e1:=89) (c:=21) (a:=4) (s0:=45) Leaves.extra84 Leaves.extra84_ok 477382 13618 Leaves.ext84))) (L0 (e0:=90) (e1:=900) (c:=21) (a:=4) (s0:=44) Leaves.extra90 Leaves.extra90_ok 477347 13653 Leaves.ext90)))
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
  grp64 a lo hi := by
    interval_cases a
    · exact b64_1
    · exact b64_2
    · exact b64_3
    · exact b64_4
end Book_44

private theorem small_44 : pricesS2 target book_44 mWidY_44 33 = true := by decide +kernel

theorem count_44 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_44.fee book_44.ordinateCredit book_44.seedCredit mDeg_44 book_44.seedMass mWidY_44)
    (loH : 2419 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2519)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274785257000000000 :=
  count_catalogue Book_44.catalogue small_44 (by decide) F Crt P loH hiH noPole res

end
end Koala6978.Mid80.Books
