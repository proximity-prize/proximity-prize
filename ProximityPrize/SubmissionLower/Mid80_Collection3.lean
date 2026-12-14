import ProximityPrize.Benchmark.TargetLower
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

def book_33 : Book := ⟨127705321108250766, 11321, 5000000000000, 1490000000000⟩
abbrev mWidY_33 : ℕ := 7680
abbrev mDeg_33 : ℕ := 900

namespace Book_33
private abbrev T := Tail env 2368 2511 target book_33 mWidY_33 mDeg_33
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_33 mWidY_33 mDeg_33 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_33 mWidY_33 mDeg_33 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_33 mWidY_33 mDeg_33 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_33) (mWidY := mWidY_33) (g := mDeg_33) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_33 mWidY_33 mDeg_33 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_33 mWidY_33 mDeg_33 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_33) (mWidY := mWidY_33) (g := mDeg_33) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,53,some 308,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,46,some 319,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,320,some 339,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,340,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,42,some 377,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,378,some 399,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,400,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,39,some 493,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,494,some 519,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,520,some 1012,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,52,some 194,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,46,some 203,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,204,some 217,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,218,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,42,some 240,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,241,some 255,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,256,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,51,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,45,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨52,57,19,4,49,some 78,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,79,some 84,514239,[src_4_79_2734_3804_856_116_300000_11111, src_4_79_2848_3963_890_96_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,44,some 81,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,82,some 88,642799,[src_5_81_2810_3910_879_101_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,48,some 55,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,43,some 54,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,55,some 60,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,61,some 68,642799,[src_5_61_2848_3963_896_78_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 54,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,55,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 50,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 54,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 58,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_34 : Book := ⟨126938377468373486, 11361, 5000000000000, 1490000000000⟩
abbrev mWidY_34 : ℕ := 7720
abbrev mDeg_34 : ℕ := 900

namespace Book_34
private abbrev T := Tail env 2368 2511 target book_34 mWidY_34 mDeg_34
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_34 mWidY_34 mDeg_34 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_34 mWidY_34 mDeg_34 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_34 mWidY_34 mDeg_34 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_34) (mWidY := mWidY_34) (g := mDeg_34) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_34 mWidY_34 mDeg_34 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_34 mWidY_34 mDeg_34 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_34) (mWidY := mWidY_34) (g := mDeg_34) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,53,some 308,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,47,some 338,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,339,some 358,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,359,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5))))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,42,some 379,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,380,some 402,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,403,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,39,some 496,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,497,some 522,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,523,some 1012,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,52,some 194,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,46,some 204,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,205,some 218,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,219,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,42,some 242,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,243,some 257,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,258,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,51,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,45,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨52,57,19,4,49,some 79,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,80,some 84,514239,[src_4_79_2734_3804_856_116_300000_11111, src_4_79_2848_3963_890_96_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,44,some 82,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,83,some 88,642799,[src_5_83_2810_3910_879_103_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,48,some 55,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,43,some 55,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,56,some 61,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,62,some 68,642799,[src_5_61_2848_3963_896_78_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 54,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,55,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 50,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 54,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 58,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_35 : Book := ⟨126171433828496206, 11401, 5000000000000, 1490000000000⟩
abbrev mWidY_35 : ℕ := 7760
abbrev mDeg_35 : ℕ := 900

namespace Book_35
private abbrev T := Tail env 2368 2511 target book_35 mWidY_35 mDeg_35
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_35 mWidY_35 mDeg_35 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_35 mWidY_35 mDeg_35 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_35 mWidY_35 mDeg_35 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_35) (mWidY := mWidY_35) (g := mDeg_35) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_35 mWidY_35 mDeg_35 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_35 mWidY_35 mDeg_35 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_35) (mWidY := mWidY_35) (g := mDeg_35) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,53,some 308,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,47,some 340,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,341,some 360,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,361,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,42,some 382,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,383,some 404,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,405,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,39,some 499,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,500,some 525,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,526,some 1012,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,52,some 194,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,46,some 206,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,207,some 219,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,220,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,42,some 243,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,244,some 259,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,260,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,51,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,46,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨52,57,19,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,50,some 79,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,80,some 84,514239,[src_4_79_2734_3804_856_116_300000_11111, src_4_79_2848_3963_890_96_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,44,some 83,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,84,some 88,642799,[src_5_83_2810_3910_879_103_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,48,some 56,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,43,some 55,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,56,some 61,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,62,some 68,642799,[src_5_61_2848_3963_896_78_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 54,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,55,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 50,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 56,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 58,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_37 : Book := ⟨124637546548741646, 11481, 5000000000000, 1490000000000⟩
abbrev mWidY_37 : ℕ := 7840
abbrev mDeg_37 : ℕ := 900

namespace Book_37
private abbrev T := Tail env 2368 2511 target book_37 mWidY_37 mDeg_37
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_37 mWidY_37 mDeg_37 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_37 mWidY_37 mDeg_37 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_37 mWidY_37 mDeg_37 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_37 mWidY_37 mDeg_37 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_37 mWidY_37 mDeg_37 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_37) (mWidY := mWidY_37) (g := mDeg_37) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,53,some 308,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,47,some 344,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,345,some 364,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,365,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,43,some 388,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,389,some 410,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,411,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,39,some 505,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,506,some 532,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,533,some 1012,899919,[src_7_529_2935_4082_890_237_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,52,some 194,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,46,some 208,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,209,some 222,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,223,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,42,some 247,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,248,some 262,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,263,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,52,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,46,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 49,514239,[src_ex48],.surface⟩) (join (PL ⟨52,57,19,4,50,some 80,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,81,some 84,514239,[src_4_79_2734_3804_856_116_300000_11111, src_4_79_2848_3963_890_96_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,44,some 84,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,85,some 88,642799,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 48,514239,[src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,49,some 57,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,58,some 60,514239,[src_ex58],.marked⟩) (join (PL ⟨58,63,20,4,61,some 66,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,43,some 56,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,57,some 62,642799,[src_5_57_2848_3963_890_72_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,63,some 68,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 55,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,56,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 51,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 56,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 58,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_38 : Book := ⟨123870602908864366, 11521, 5000000000000, 1490000000000⟩
abbrev mWidY_38 : ℕ := 7880
abbrev mDeg_38 : ℕ := 900

namespace Book_38
private abbrev T := Tail env 2368 2511 target book_38 mWidY_38 mDeg_38
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_38 mWidY_38 mDeg_38 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_38 mWidY_38 mDeg_38 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_38 mWidY_38 mDeg_38 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_38) (mWidY := mWidY_38) (g := mDeg_38) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_38 mWidY_38 mDeg_38 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_38 mWidY_38 mDeg_38 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_38) (mWidY := mWidY_38) (g := mDeg_38) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,53,some 308,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,47,some 346,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,347,some 366,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,367,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,43,some 390,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,391,some 412,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,413,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,39,some 508,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,509,some 535,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,536,some 1012,899919,[src_7_529_2935_4082_890_237_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,53,some 194,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,47,some 222,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨38,44,16,5,223,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,42,some 248,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,249,some 264,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,265,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 51,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,52,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,46,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,50,some 81,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,82,some 84,514239,[src_4_79_2734_3804_856_116_300000_11111, src_4_79_2848_3963_890_96_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,44,some 85,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,86,some 88,642799,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,49,some 57,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,58,some 61,514239,[src_ex58],.marked⟩) (join (PL ⟨58,63,20,4,62,some 66,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 57,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,58,some 63,642799,[src_5_57_2848_3963_890_72_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,64,some 68,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 55,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,56,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 47,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,48,some 51,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 57,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_39 : Book := ⟨123103659268987086, 11561, 5000000000000, 1490000000000⟩
abbrev mWidY_39 : ℕ := 7920
abbrev mDeg_39 : ℕ := 900

namespace Book_39
private abbrev T := Tail env 2368 2511 target book_39 mWidY_39 mDeg_39
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_39 mWidY_39 mDeg_39 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_39 mWidY_39 mDeg_39 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_39 mWidY_39 mDeg_39 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_39) (mWidY := mWidY_39) (g := mDeg_39) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_39 mWidY_39 mDeg_39 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_39 mWidY_39 mDeg_39 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_39) (mWidY := mWidY_39) (g := mDeg_39) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,53,some 308,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,47,some 348,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,349,some 368,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,369,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,43,some 392,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,393,some 414,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,415,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,39,some 511,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,512,some 538,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,539,some 1012,899919,[src_7_529_2935_4082_890_237_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,53,some 194,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,47,some 223,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨38,44,16,5,224,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,42,some 250,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,251,some 265,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,266,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,52,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,46,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,50,some 82,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,83,some 84,514239,[src_4_83_2810_3910_873_99_36000_0, src_4_83_2867_3990_896_126_375000_13888],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,45,some 88,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,49,some 57,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,58,some 61,514239,[src_ex58],.marked⟩) (join (PL ⟨58,63,20,4,62,some 66,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 57,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,58,some 64,642799,[src_5_57_2848_3963_890_72_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 55,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,56,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 46) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 51,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 57,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_40 : Book := ⟨122336715629109806, 11601, 5000000000000, 1490000000000⟩
abbrev mWidY_40 : ℕ := 7960
abbrev mDeg_40 : ℕ := 900

namespace Book_40
private abbrev T := Tail env 2368 2511 target book_40 mWidY_40 mDeg_40
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_40 mWidY_40 mDeg_40 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_40 mWidY_40 mDeg_40 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_40 mWidY_40 mDeg_40 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_40 mWidY_40 mDeg_40 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_40 mWidY_40 mDeg_40 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_40) (mWidY := mWidY_40) (g := mDeg_40) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,53,some 53,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,54,some 308,514239,[src_ex54],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,47,some 350,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,351,some 370,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,371,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,43,some 395,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,396,some 417,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,418,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,39,some 514,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,515,some 541,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,542,some 1012,899919,[src_7_529_2935_4082_890_237_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,53,some 194,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,47,some 225,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨38,44,16,5,226,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,43,some 257,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,258,some 272,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,273,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,52,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,46,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,50,some 82,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,83,some 84,514239,[src_4_83_2810_3910_873_99_36000_0, src_4_83_2867_3990_896_126_375000_13888],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 43) (join (PL ⟨52,57,19,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,45,some 88,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,49,some 57,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,58,some 62,514239,[src_ex58],.marked⟩) (join (PL ⟨58,63,20,4,63,some 66,514239,[src_4_63_2848_3963_890_75_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 58,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,59,some 64,642799,[src_5_59_2848_3963_890_75_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 55,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,56,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 46) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 52,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,53,some 57,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_42 : Book := ⟨120802828349355246, 11681, 5000000000000, 1490000000000⟩
abbrev mWidY_42 : ℕ := 8040
abbrev mDeg_42 : ℕ := 900

namespace Book_42
private abbrev T := Tail env 2368 2511 target book_42 mWidY_42 mDeg_42
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_42 mWidY_42 mDeg_42 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_42 mWidY_42 mDeg_42 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_42 mWidY_42 mDeg_42 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_42) (mWidY := mWidY_42) (g := mDeg_42) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_42 mWidY_42 mDeg_42 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_42 mWidY_42 mDeg_42 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_42) (mWidY := mWidY_42) (g := mDeg_42) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 52) (join (PL ⟨34,37,15,4,53,some 53,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,54,some 308,514239,[src_ex54],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 46) (join (PL ⟨34,37,15,5,47,some 47,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,48,some 354,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,355,some 375,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,376,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,43,some 399,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,400,some 421,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,422,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 39,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,40,some 520,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,521,some 547,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,548,some 1012,899919,[src_7_529_2935_4082_890_237_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,53,some 194,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,47,some 228,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨38,44,16,5,229,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,43,some 260,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,261,some 275,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,276,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,52,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,46,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,51,some 84,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 43) (join (PL ⟨52,57,19,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,45,some 88,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,49,some 58,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,59,some 63,514239,[src_4_59_2848_3963_884_68_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,64,some 66,514239,[src_4_63_2848_3963_890_75_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 59,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,60,some 65,642799,[src_5_59_2848_3963_890_75_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,66,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 55,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,56,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 46) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 52,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 58,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_44 : Book := ⟨119268941069600686, 11761, 5000000000000, 1490000000000⟩
abbrev mWidY_44 : ℕ := 8120
abbrev mDeg_44 : ℕ := 900

namespace Book_44
private abbrev T := Tail env 2368 2511 target book_44 mWidY_44 mDeg_44
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_44 mWidY_44 mDeg_44 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_44 mWidY_44 mDeg_44 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_44 mWidY_44 mDeg_44 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_44) (mWidY := mWidY_44) (g := mDeg_44) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_44 mWidY_44 mDeg_44 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_44 mWidY_44 mDeg_44 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_44) (mWidY := mWidY_44) (g := mDeg_44) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128560 - 1) loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128560 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128560 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128559,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 52) (join (PL ⟨34,37,15,4,53,some 53,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,54,some 308,514239,[src_ex54],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 46) (join (PL ⟨34,37,15,5,47,some 47,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,48,some 358,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,359,some 379,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,380,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 42) (join (PL ⟨34,37,15,6,43,some 43,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,44,some 404,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,405,some 426,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,427,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 38) (join (PL ⟨34,37,15,7,39,some 39,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,40,some 526,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,527,some 553,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,554,some 1012,899919,[src_7_549_2872_3997_873_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 51) (join (PL ⟨38,44,16,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,53,some 194,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,47,some 230,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨38,44,16,5,231,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 41) (join (PL ⟨38,44,16,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,43,some 263,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,264,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,53,some 108,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 45) (join (PL ⟨45,51,17,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,47,some 122,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 49) (join (PL ⟨52,57,19,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,51,some 84,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 43) (join (PL ⟨52,57,19,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,45,some 88,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 49,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,50,some 58,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,59,some 64,514239,[src_4_59_2848_3963_884_68_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,65,some 66,514239,[src_4_65_2848_3963_896_78_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 60,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,61,some 66,642799,[src_5_61_2848_3963_896_78_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,67,some 68,642799,[src_5_67_2848_3963_890_86_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 55,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,56,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 46) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,49,some 54,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 58,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_44.catalogue small_44 (by decide) F Crt P loH hiH noPole res

end
end Koala6978.Mid80.Books
