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

def book_11 : Book := ⟨136525172966839486, 10861, 5000000000000, 1490000000000⟩
abbrev mWidY_11 : ℕ := 7220
abbrev mDeg_11 : ℕ := 900

namespace Book_11
private abbrev T := Tail env 2368 2511 target book_11 mWidY_11 mDeg_11
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_11 mWidY_11 mDeg_11 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_11 mWidY_11 mDeg_11 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_11 mWidY_11 mDeg_11 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_11 mWidY_11 mDeg_11 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_11 mWidY_11 mDeg_11 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_11) (mWidY := mWidY_11) (g := mDeg_11) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,51,some 288,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,289,some 307,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,308,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,45,some 296,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,297,some 316,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,317,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 40,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,41,some 350,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,351,some 372,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,373,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,37,some 447,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,448,some 472,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,473,some 1012,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,50,some 166,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,167,some 178,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,179,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,44,some 174,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,175,some 187,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,188,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,40,some 221,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,222,some 236,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,237,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 91,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,92,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,49,some 107,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,108,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,44,some 112,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,113,some 122,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 55,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,56,some 76,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,77,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514239,[src_ex46],.surface⟩) (join (PL ⟨52,57,19,4,47,some 61,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,62,some 68,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,69,some 84,514239,[src_4_69_2867_3990_896_84_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨52,57,19,5,42,some 65,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,66,some 72,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,73,some 88,642799,[src_5_73_2791_3884_873_92_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,54,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 64,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,65,some 66,385679,[src_3_65_2848_3963_884_72_36000_0, src_3_65_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,53,some 60,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,61,some 66,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 48,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,49,some 66,642799,[src_5_49_2848_3963_884_62_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,67,some 68,642799,[src_5_67_2848_3963_890_86_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 59,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,60,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 49,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,50,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_12 : Book := ⟨133457398407330366, 11021, 5000000000000, 1490000000000⟩
abbrev mWidY_12 : ℕ := 7380
abbrev mDeg_12 : ℕ := 900

namespace Book_12
private abbrev T := Tail env 2368 2511 target book_12 mWidY_12 mDeg_12
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_12 mWidY_12 mDeg_12 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_12 mWidY_12 mDeg_12 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_12 mWidY_12 mDeg_12 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_12) (mWidY := mWidY_12) (g := mDeg_12) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_12 mWidY_12 mDeg_12 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_12 mWidY_12 mDeg_12 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_12) (mWidY := mWidY_12) (g := mDeg_12) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 49) (join (PL ⟨34,37,15,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,51,some 296,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,297,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,45,some 304,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,305,some 324,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,325,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 40,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,41,some 359,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,360,some 381,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,382,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 37,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,38,some 458,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,459,some 484,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,485,some 1012,899919,[src_7_479_2959_4118_899_235_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,51,some 187,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,188,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,45,some 193,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,194,some 206,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,207,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 40,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,41,some 228,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,229,some 243,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,244,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,50,some 108,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 42) (join (PL ⟨45,51,17,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,44,some 116,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,117,some 122,642799,[src_5_115_2715_3775_839_148_375000_12500, src_5_115_2880_4005_887_135_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 54) (join (PL ⟨52,57,19,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,56,some 78,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,79,some 80,385679,[src_3_79_2810_3910_879_116_300000_11111, src_3_79_2848_3963_890_92_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 46) (join (PL ⟨52,57,19,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,48,some 69,514239,[src_ex48],.marked⟩) (join (PL ⟨52,57,19,4,70,some 71,514239,[src_4_69_2867_3990_896_84_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,72,some 84,514239,[src_4_71_2810_3910_873_85_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,43,some 76,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,77,some 84,642799,[src_5_73_2791_3884_873_92_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,85,some 88,642799,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 53) (join (PL ⟨58,63,20,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,55,some 65,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,66,some 66,385679,[src_3_65_2848_3963_884_72_36000_0, src_3_65_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 45) (join (PL ⟨58,63,20,4,46,some 46,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,47,some 53,514239,[src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,54,some 55,514239,[src_ex54],.surface⟩) (join (PL ⟨58,63,20,4,56,some 66,514239,[src_ex56],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,42,some 47,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,48,some 49,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,50,some 68,642799,[src_5_49_2848_3963_884_62_40000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 53,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,54,some 60,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 47,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,48,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,49,some 51,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 58,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_13 : Book := ⟨129814416117913286, 11211, 5000000000000, 1490000000000⟩
abbrev mWidY_13 : ℕ := 7570
abbrev mDeg_13 : ℕ := 900

namespace Book_13
private abbrev T := Tail env 2368 2511 target book_13 mWidY_13 mDeg_13
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_13 mWidY_13 mDeg_13 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_13 mWidY_13 mDeg_13 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_13 mWidY_13 mDeg_13 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_13 mWidY_13 mDeg_13 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_13 mWidY_13 mDeg_13 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_13) (mWidY := mWidY_13) (g := mDeg_13) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,52,some 305,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,306,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,46,some 313,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,314,some 333,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,334,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,42,some 371,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,372,some 393,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,394,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 37,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,38,some 472,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,473,some 498,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,499,some 1012,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 49) (join (PL ⟨38,44,16,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,51,some 194,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,45,some 199,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,200,some 213,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,214,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 40,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,41,some 235,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,236,some 251,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,252,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,51,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,45,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 46) (join (PL ⟨52,57,19,4,47,some 48,514239,[src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,49,some 76,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,77,some 84,514239,[src_4_77_2772_3857_862_115_300000_11111, src_4_77_2867_3990_896_94_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,43,some 80,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,81,some 87,642799,[src_5_81_2810_3910_879_101_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,88,some 88,642799,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 53) (join (PL ⟨58,63,20,3,54,some 55,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 45) (join (PL ⟨58,63,20,4,46,some 47,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,48,some 55,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,43,some 52,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,53,some 59,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,60,some 68,642799,[src_5_59_2848_3963_890_75_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 53,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,54,some 54,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,55,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 44) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 49,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,50,some 51,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 53,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 55,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,56,some 58,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_14 : Book := ⟨125542490188618926, 11441, 5000000000000, 1490000000000⟩
abbrev mWidY_14 : ℕ := 7792
abbrev mDeg_14 : ℕ := 900

namespace Book_14
private abbrev T := Tail env 2368 2511 target book_14 mWidY_14 mDeg_14
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_14 mWidY_14 mDeg_14 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_14 mWidY_14 mDeg_14 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_14 mWidY_14 mDeg_14 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_14) (mWidY := mWidY_14) (g := mDeg_14) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_14 mWidY_14 mDeg_14 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_14 mWidY_14 mDeg_14 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_14) (mWidY := mWidY_14) (g := mDeg_14) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 46,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,47,some 342,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨34,37,15,5,343,some 362,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,363,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 42,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,43,some 386,771359,[src_6_43_2880_4005_900_66_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,387,some 407,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,408,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 38,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,39,some 502,899919,[src_7_39_2880_4005_900_86_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,503,some 529,899919,[src_7_489_2935_4082_890_234_70000_0],.marked⟩) (join (PL ⟨34,37,15,7,530,some 1012,899919,[src_7_529_2935_4082_890_237_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,52,some 194,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,46,some 207,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,208,some 221,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,222,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 41,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,42,some 245,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,246,some 260,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,261,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,51,some 108,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,46,some 122,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨52,57,19,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,50,some 80,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,81,some 84,514239,[src_4_79_2734_3804_856_116_300000_11111, src_4_79_2848_3963_890_96_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,44,some 84,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,85,some 88,642799,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,56,some 66,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,48,some 48,514239,[src_ex48],.surface⟩) (join (PL ⟨58,63,20,4,49,some 57,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,58,some 60,514239,[src_ex58],.marked⟩) (join (PL ⟨58,63,20,4,61,some 66,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,43,some 56,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,57,some 62,642799,[src_5_57_2848_3963_890_72_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,63,some 68,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 54,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,55,some 55,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,56,some 60,385679,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 50,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 56,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 58,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_15 : Book := ⟨141702042536011126, 10591, 5000000000000, 1490000000000⟩
abbrev mWidY_15 : ℕ := 6950
abbrev mDeg_15 : ℕ := 900

namespace Book_15
private abbrev T := Tail env 2368 2511 target book_15 mWidY_15 mDeg_15
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_15 mWidY_15 mDeg_15 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_15 mWidY_15 mDeg_15 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_15 mWidY_15 mDeg_15 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_15) (mWidY := mWidY_15) (g := mDeg_15) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_15 mWidY_15 mDeg_15 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_15 mWidY_15 mDeg_15 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_15) (mWidY := mWidY_15) (g := mDeg_15) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 260,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,261,some 271,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,272,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 273,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,274,some 284,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,285,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 345,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,346,some 356,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,357,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 428,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,429,some 441,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,442,some 1012,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 164,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,165,some 171,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,172,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 172,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,173,some 179,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,180,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 218,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,219,some 226,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,227,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 90,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 99,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,100,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 110,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,111,some 116,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,117,some 122,642799,[src_5_115_2715_3775_839_148_375000_12500, src_5_115_2880_4005_887_135_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 79,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,80,some 80,385679,[src_3_79_2810_3910_879_116_300000_11111, src_3_79_2848_3963_890_92_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 55,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,56,some 84,514239,[src_ex56],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 64,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,65,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,69,some 88,642799,[src_5_69_2848_3963_884_88_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 50,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,52,some 56,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,58,some 66,514239,[src_ex58],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 47,642799,[src_5_47_2867_3990_896_59_40000_0],.surface⟩) (join (PL ⟨58,63,20,5,48,some 59,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,60,some 62,642799,[src_5_59_2848_3963_890_75_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,63,some 68,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 57,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_16 : Book := ⟨140743362986164526, 10641, 5000000000000, 1490000000000⟩
abbrev mWidY_16 : ℕ := 7000
abbrev mDeg_16 : ℕ := 900

namespace Book_16
private abbrev T := Tail env 2368 2511 target book_16 mWidY_16 mDeg_16
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_16 mWidY_16 mDeg_16 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_16 mWidY_16 mDeg_16 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_16 mWidY_16 mDeg_16 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_16 mWidY_16 mDeg_16 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_16 mWidY_16 mDeg_16 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_16) (mWidY := mWidY_16) (g := mDeg_16) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 261,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,262,some 272,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,273,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 274,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,275,some 285,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,286,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 345,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,346,some 358,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,359,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,37,some 441,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,442,some 456,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,457,some 1012,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 164,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,165,some 172,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,173,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 172,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,173,some 180,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,181,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 218,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,219,some 227,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,228,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 90,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 99,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,100,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 110,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,111,some 116,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,117,some 122,642799,[src_5_115_2715_3775_839_148_375000_12500, src_5_115_2880_4005_887_135_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 79,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,80,some 80,385679,[src_3_79_2810_3910_879_116_300000_11111, src_3_79_2848_3963_890_92_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514239,[src_ex46],.surface⟩) (join (PL ⟨52,57,19,4,47,some 61,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,62,some 65,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,66,some 84,514239,[src_4_65_2848_3963_896_78_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 64,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,65,some 69,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,70,some 88,642799,[src_5_69_2848_3963_884_88_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,54,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,52,some 56,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,58,some 66,514239,[src_ex58],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 47,642799,[src_5_47_2867_3990_896_59_40000_0],.surface⟩) (join (PL ⟨58,63,20,5,48,some 59,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,60,some 63,642799,[src_5_59_2848_3963_890_75_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,64,some 68,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 57,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 49,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,50,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_17 : Book := ⟨139976419346287246, 10681, 5000000000000, 1490000000000⟩
abbrev mWidY_17 : ℕ := 7040
abbrev mDeg_17 : ℕ := 900

namespace Book_17
private abbrev T := Tail env 2368 2511 target book_17 mWidY_17 mDeg_17
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_17 mWidY_17 mDeg_17 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_17 mWidY_17 mDeg_17 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_17 mWidY_17 mDeg_17 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_17 mWidY_17 mDeg_17 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_17 mWidY_17 mDeg_17 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_17) (mWidY := mWidY_17) (g := mDeg_17) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 261,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,262,some 274,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,275,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 274,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,275,some 287,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,288,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 346,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,347,some 361,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,362,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,37,some 442,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,443,some 459,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,460,some 1012,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 164,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,165,some 173,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,174,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,44,some 172,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,173,some 181,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,182,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,40,some 219,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,220,some 229,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,230,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 90,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,49,some 106,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,107,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 111,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,112,some 117,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,118,some 122,642799,[src_5_115_2715_3775_839_148_375000_12500, src_5_115_2880_4005_887_135_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514239,[src_ex46],.surface⟩) (join (PL ⟨52,57,19,4,47,some 61,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,62,some 66,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,67,some 84,514239,[src_4_67_2848_3963_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨52,57,19,5,42,some 64,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,65,some 69,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,70,some 88,642799,[src_5_69_2848_3963_884_88_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,54,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 64,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,65,some 66,385679,[src_3_65_2848_3963_884_72_36000_0, src_3_65_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,52,some 56,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,58,some 66,514239,[src_ex58],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 47,642799,[src_5_47_2867_3990_896_59_40000_0],.surface⟩) (join (PL ⟨58,63,20,5,48,some 59,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,60,some 64,642799,[src_5_59_2848_3963_890_75_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 58,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,59,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 49,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,50,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_18 : Book := ⟨139209475706409966, 10721, 5000000000000, 1490000000000⟩
abbrev mWidY_18 : ℕ := 7080
abbrev mDeg_18 : ℕ := 900

namespace Book_18
private abbrev T := Tail env 2368 2511 target book_18 mWidY_18 mDeg_18
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_18 mWidY_18 mDeg_18 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_18 mWidY_18 mDeg_18 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_18 mWidY_18 mDeg_18 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_18) (mWidY := mWidY_18) (g := mDeg_18) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_18 mWidY_18 mDeg_18 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_18 mWidY_18 mDeg_18 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_18) (mWidY := mWidY_18) (g := mDeg_18) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 261,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,262,some 276,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,277,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 274,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,275,some 289,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,290,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 346,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,347,some 363,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,364,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,37,some 442,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,443,some 462,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,463,some 1012,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 164,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,165,some 174,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,175,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,44,some 172,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,173,some 183,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,184,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,40,some 219,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,220,some 231,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,232,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 90,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,49,some 106,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,107,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 111,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,112,some 118,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,119,some 122,642799,[src_5_115_2715_3775_839_148_375000_12500, src_5_115_2880_4005_887_135_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514239,[src_ex46],.surface⟩) (join (PL ⟨52,57,19,4,47,some 61,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,62,some 66,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,67,some 84,514239,[src_4_67_2848_3963_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨52,57,19,5,42,some 64,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,65,some 70,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,71,some 88,642799,[src_5_71_2848_3963_890_91_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,54,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 64,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,65,some 66,385679,[src_3_65_2848_3963_884_72_36000_0, src_3_65_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,52,some 56,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 58,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,59,some 66,514239,[src_4_59_2848_3963_884_68_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 47,642799,[src_5_47_2867_3990_896_59_40000_0],.surface⟩) (join (PL ⟨58,63,20,5,48,some 59,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,60,some 64,642799,[src_5_59_2848_3963_890_75_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 59,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,60,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 49,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,50,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_19 : Book := ⟨138442532066532686, 10761, 5000000000000, 1490000000000⟩
abbrev mWidY_19 : ℕ := 7120
abbrev mDeg_19 : ℕ := 900

namespace Book_19
private abbrev T := Tail env 2368 2511 target book_19 mWidY_19 mDeg_19
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_19 mWidY_19 mDeg_19 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_19 mWidY_19 mDeg_19 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_19 mWidY_19 mDeg_19 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_19 mWidY_19 mDeg_19 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_19 mWidY_19 mDeg_19 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_19) (mWidY := mWidY_19) (g := mDeg_19) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 261,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,262,some 277,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,278,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 275,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,276,some 291,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,292,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 347,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,348,some 366,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,367,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,37,some 443,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,444,some 465,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,466,some 1012,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,50,some 164,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,165,some 175,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,176,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,44,some 172,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,173,some 184,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,185,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,40,some 219,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,220,some 232,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,233,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 90,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,49,some 106,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,107,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 111,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,112,some 119,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,120,some 122,642799,[src_5_115_2715_3775_839_148_375000_12500, src_5_115_2880_4005_887_135_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514239,[src_ex46],.surface⟩) (join (PL ⟨52,57,19,4,47,some 61,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,62,some 67,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,68,some 84,514239,[src_4_67_2848_3963_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨52,57,19,5,42,some 65,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,66,some 71,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,72,some 88,642799,[src_5_71_2848_3963_890_91_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,54,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 64,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,65,some 66,385679,[src_3_65_2848_3963_884_72_36000_0, src_3_65_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,52,some 56,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 58,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,59,some 66,514239,[src_4_59_2848_3963_884_68_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 48,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,49,some 65,642799,[src_5_49_2848_3963_884_62_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,66,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 59,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,60,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,49,some 49,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,50,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_20 : Book := ⟨137675588426655406, 10801, 5000000000000, 1490000000000⟩
abbrev mWidY_20 : ℕ := 7160
abbrev mDeg_20 : ℕ := 900

namespace Book_20
private abbrev T := Tail env 2368 2511 target book_20 mWidY_20 mDeg_20
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_20 mWidY_20 mDeg_20 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_20 mWidY_20 mDeg_20 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_20 mWidY_20 mDeg_20 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_20) (mWidY := mWidY_20) (g := mDeg_20) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_20 mWidY_20 mDeg_20 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_20 mWidY_20 mDeg_20 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_20) (mWidY := mWidY_20) (g := mDeg_20) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 262,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,263,some 279,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,280,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,45,some 294,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,295,some 312,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,313,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5))))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 347,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,348,some 368,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,369,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,37,some 444,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,445,some 468,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,469,some 1012,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 49,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,50,some 164,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,165,some 177,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,178,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,44,some 173,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,174,some 185,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,186,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,40,some 219,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,220,some 234,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,235,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 90,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,49,some 106,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,107,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 111,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,112,some 120,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,121,some 122,642799,[src_5_121_2385_3314_743_133_375000_12500, src_5_121_2880_4005_900_140_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514239,[src_ex46],.surface⟩) (join (PL ⟨52,57,19,4,47,some 61,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,62,some 67,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,68,some 84,514239,[src_4_67_2848_3963_896_81_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨52,57,19,5,42,some 65,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,66,some 71,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,72,some 88,642799,[src_5_71_2848_3963_890_91_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,54,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 64,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,65,some 66,385679,[src_3_65_2848_3963_884_72_36000_0, src_3_65_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,53,some 59,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,60,some 66,514239,[src_4_59_2848_3963_884_68_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 48,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,49,some 65,642799,[src_5_49_2848_3963_884_62_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,66,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 59,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,60,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,49,some 49,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,50,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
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

def book_21 : Book := ⟨136908644786778126, 10841, 5000000000000, 1490000000000⟩
abbrev mWidY_21 : ℕ := 7200
abbrev mDeg_21 : ℕ := 900

namespace Book_21
private abbrev T := Tail env 2368 2511 target book_21 mWidY_21 mDeg_21
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_21 mWidY_21 mDeg_21 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_21 mWidY_21 mDeg_21 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_21 mWidY_21 mDeg_21 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_21 mWidY_21 mDeg_21 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_21 mWidY_21 mDeg_21 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_21) (mWidY := mWidY_21) (g := mDeg_21) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,51,some 287,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,288,some 306,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,307,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 43) (join (PL ⟨34,37,15,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,45,some 295,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,296,some 314,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,315,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 39) (join (PL ⟨34,37,15,6,40,some 40,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,41,some 349,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,350,some 370,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,371,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,37,some 445,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,446,some 471,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,472,some 1012,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 48) (join (PL ⟨38,44,16,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,50,some 165,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,166,some 178,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,179,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,44,some 173,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,174,some 186,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,187,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,40,some 220,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,221,some 236,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,237,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 91,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,92,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,49,some 107,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,108,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,44,some 112,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,113,some 121,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,122,some 122,642799,[src_5_121_2385_3314_743_133_375000_12500, src_5_121_2880_4005_900_140_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,56,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 46,514239,[src_ex46],.surface⟩) (join (PL ⟨52,57,19,4,47,some 61,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,62,some 68,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,69,some 84,514239,[src_4_69_2867_3990_896_84_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨52,57,19,5,42,some 65,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,66,some 72,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,73,some 88,642799,[src_5_73_2791_3884_873_92_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,54,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 64,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,65,some 66,385679,[src_3_65_2848_3963_884_72_36000_0, src_3_65_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3)))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,53,some 60,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,61,some 66,514239,[src_4_61_2848_3963_896_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 48,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,49,some 66,642799,[src_5_49_2848_3963_884_62_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,67,some 68,642799,[src_5_67_2848_3963_890_86_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 59,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,60,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 47,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_ex48],.surface⟩) (join (PL ⟨64,900,21,4,49,some 49,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,50,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_21.catalogue small_21 (by decide) F Crt P loH hiH noPole res

end
end Koala6978.Mid80.Books
