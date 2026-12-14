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

def book_0 : Book := ⟨160690144939153700, 4964, 5000000000000, 1490000000000⟩
abbrev mWidY_0 : ℕ := 2482
abbrev mDeg_0 : ℕ := 900

namespace Book_0
private abbrev T := Tail env 2368 2511 target book_0 mWidY_0 mDeg_0
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_0 mWidY_0 mDeg_0 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_0 mWidY_0 mDeg_0 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_0 mWidY_0 mDeg_0 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_0 mWidY_0 mDeg_0 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_0 mWidY_0 mDeg_0 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_0) (mWidY := mWidY_0) (g := mDeg_0) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := join (PL ⟨34,37,15,2,0,some 180,257119,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2)
private theorem b34_3 : T 34 37 15 3 0 := join (PL ⟨34,37,15,3,0,some 242,385679,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3)
private theorem b34_4 : T 34 37 15 4 0 := join (PL ⟨34,37,15,4,0,some 308,514239,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)
private theorem b34_5 : T 34 37 15 5 0 := join (PL ⟨34,37,15,5,0,some 406,642799,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)
private theorem b34_6 : T 34 37 15 6 0 := join (PL ⟨34,37,15,6,0,some 634,771359,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)
private theorem b34_7 : T 34 37 15 7 0 := join (PL ⟨34,37,15,7,0,some 1012,899919,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (PL ⟨38,44,16,2,0,some 130,257119,[],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)
private theorem b38_3 : T 38 44 16 3 0 := join (PL ⟨38,44,16,3,0,some 156,385679,[],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3)
private theorem b38_4 : T 38 44 16 4 0 := join (PL ⟨38,44,16,4,0,some 194,514239,[],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)
private theorem b38_5 : T 38 44 16 5 0 := join (PL ⟨38,44,16,5,0,some 234,642799,[],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)
private theorem b38_6 : T 38 44 16 6 0 := join (PL ⟨38,44,16,6,0,some 278,771359,[],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (PL ⟨45,51,17,2,0,some 61,257119,[],.surface⟩) (join (PL ⟨45,51,17,2,62,some 62,257119,[src_2_61_2770_3852_868_55_30000_0],.surface⟩) (join (PL ⟨45,51,17,2,63,some 92,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 53) (join (PL ⟨45,51,17,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨45,51,17,3,55,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 44) (join (PL ⟨45,51,17,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,46,some 76,514239,[src_ex46],.marked⟩) (join (PL ⟨45,51,17,4,77,some 108,514239,[src_4_77_2867_3990_896_94_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 39) (join (PL ⟨45,51,17,5,40,some 77,642799,[src_5_39_2867_3990_896_48_45000_0],.marked⟩) (join (PL ⟨45,51,17,5,78,some 81,642799,[src_5_73_2791_3884_873_92_36000_0],.marked⟩) (join (PL ⟨45,51,17,5,82,some 122,642799,[src_5_81_2810_3910_879_101_36000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (PL ⟨52,57,19,2,0,some 60,257119,[],.surface⟩) (join (PL ⟨52,57,19,2,61,some 78,257119,[src_2_61_2770_3852_868_55_30000_0, src_2_61_2825_3928_884_87_300000_10000],.marked⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 52) (join (PL ⟨52,57,19,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,54,some 64,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,65,some 67,385679,[src_3_65_2848_3963_884_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,68,some 80,385679,[src_3_67_2867_3990_896_102_300000_11111, src_3_67_2867_3990_896_76_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 43) (join (PL ⟨52,57,19,4,44,some 44,514239,[src_ex44],.surface⟩) (join (PL ⟨52,57,19,4,45,some 50,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,52,some 73,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,74,some 77,514239,[src_4_73_2810_3910_879_88_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,78,some 84,514239,[src_4_77_2772_3857_862_115_300000_11111, src_4_77_2867_3990_896_94_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 38) (join (PL ⟨52,57,19,5,39,some 39,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨52,57,19,5,40,some 50,642799,[src_5_39_2867_3990_896_48_45000_0],.marked⟩) (join (PL ⟨52,57,19,5,51,some 53,642799,[src_5_51_2867_3990_896_66_40000_0],.marked⟩) (join (PL ⟨52,57,19,5,54,some 88,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (PL ⟨58,63,20,2,0,some 58,257119,[],.surface⟩) (join (PL ⟨58,63,20,2,59,some 59,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (join (PL ⟨58,63,20,2,60,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2)))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 43) (join (PL ⟨58,63,20,4,44,some 44,514239,[src_ex44],.surface⟩) (join (PL ⟨58,63,20,4,45,some 49,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 55,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 38) (join (PL ⟨58,63,20,5,39,some 43,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 48,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,49,some 51,642799,[src_5_49_2848_3963_884_62_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,52,some 66,642799,[src_5_51_2867_3990_896_66_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,67,some 68,642799,[src_5_67_2848_3963_890_86_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 60,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_0 : pricesS2 target book_0 mWidY_0 33 = true := by decide +kernel

theorem count_0 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_0.fee book_0.ordinateCredit book_0.seedCredit mDeg_0 book_0.seedMass mWidY_0)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_0.catalogue small_0 (by decide) F Crt P loH hiH noPole res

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

def book_1 : Book := ⟨158455190705166148, 6100, 5000000000000, 1490000000000⟩
abbrev mWidY_1 : ℕ := 3050
abbrev mDeg_1 : ℕ := 900

namespace Book_1
private abbrev T := Tail env 2368 2511 target book_1 mWidY_1 mDeg_1
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_1 mWidY_1 mDeg_1 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_1 mWidY_1 mDeg_1 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_1 mWidY_1 mDeg_1 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_1 mWidY_1 mDeg_1 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_1 mWidY_1 mDeg_1 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_1) (mWidY := mWidY_1) (g := mDeg_1) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := join (PL ⟨34,37,15,2,0,some 180,257119,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2)
private theorem b34_3 : T 34 37 15 3 0 := join (PL ⟨34,37,15,3,0,some 242,385679,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3)
private theorem b34_4 : T 34 37 15 4 0 := join (PL ⟨34,37,15,4,0,some 308,514239,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)
private theorem b34_5 : T 34 37 15 5 0 := join (PL ⟨34,37,15,5,0,some 406,642799,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)
private theorem b34_6 : T 34 37 15 6 0 := join (PL ⟨34,37,15,6,0,some 634,771359,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)
private theorem b34_7 : T 34 37 15 7 0 := join (PL ⟨34,37,15,7,0,some 1012,899919,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (PL ⟨38,44,16,2,0,some 130,257119,[],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2)
private theorem b38_3 : T 38 44 16 3 0 := join (PL ⟨38,44,16,3,0,some 156,385679,[],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3)
private theorem b38_4 : T 38 44 16 4 0 := join (PL ⟨38,44,16,4,0,some 194,514239,[],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)
private theorem b38_5 : T 38 44 16 5 0 := join (PL ⟨38,44,16,5,0,some 234,642799,[],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)
private theorem b38_6 : T 38 44 16 6 0 := join (PL ⟨38,44,16,6,0,some 278,771359,[],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 85,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,86,some 90,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 53) (join (PL ⟨45,51,17,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨45,51,17,3,55,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 44) (join (PL ⟨45,51,17,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,46,some 77,514239,[src_ex46],.marked⟩) (join (PL ⟨45,51,17,4,78,some 108,514239,[src_4_77_2867_3990_896_94_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 39) (join (PL ⟨45,51,17,5,40,some 78,642799,[src_5_39_2867_3990_896_48_45000_0],.marked⟩) (join (PL ⟨45,51,17,5,79,some 83,642799,[src_5_73_2791_3884_873_92_36000_0],.marked⟩) (join (PL ⟨45,51,17,5,84,some 122,642799,[src_5_83_2810_3910_879_103_36000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 52) (join (PL ⟨52,57,19,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,54,some 64,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,65,some 67,385679,[src_3_65_2848_3963_884_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,68,some 80,385679,[src_3_67_2867_3990_896_102_300000_11111, src_3_67_2867_3990_896_76_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 50,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,52,some 73,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,74,some 77,514239,[src_4_73_2810_3910_879_88_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,78,some 84,514239,[src_4_77_2772_3857_862_115_300000_11111, src_4_77_2867_3990_896_94_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 38) (join (PL ⟨52,57,19,5,39,some 39,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨52,57,19,5,40,some 50,642799,[src_5_39_2867_3990_896_48_45000_0],.marked⟩) (join (PL ⟨52,57,19,5,51,some 54,642799,[src_5_51_2867_3990_896_66_40000_0],.marked⟩) (join (PL ⟨52,57,19,5,55,some 88,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 43) (join (PL ⟨58,63,20,4,44,some 44,514239,[src_ex44],.surface⟩) (join (PL ⟨58,63,20,4,45,some 49,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 55,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 38) (join (PL ⟨58,63,20,5,39,some 39,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,40,some 43,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 49,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,50,some 52,642799,[src_5_49_2848_3963_884_62_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,53,some 68,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 60,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_1 : pricesS2 target book_1 mWidY_1 33 = true := by decide +kernel

theorem count_1 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_1.fee book_1.ordinateCredit book_1.seedCredit mDeg_1 book_1.seedMass mWidY_1)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_1.catalogue small_1 (by decide) F Crt P loH hiH noPole res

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

def book_2 : Book := ⟨156094323556587748, 7291, 5000000000000, 1490000000000⟩
abbrev mWidY_2 : ℕ := 3650
abbrev mDeg_2 : ℕ := 900

namespace Book_2
private abbrev T := Tail env 2368 2511 target book_2 mWidY_2 mDeg_2
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_2 mWidY_2 mDeg_2 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_2 mWidY_2 mDeg_2 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_2 mWidY_2 mDeg_2 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_2 mWidY_2 mDeg_2 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_2 mWidY_2 mDeg_2 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_2) (mWidY := mWidY_2) (g := mDeg_2) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := join (PL ⟨34,37,15,2,0,some 180,257119,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2)
private theorem b34_3 : T 34 37 15 3 0 := join (PL ⟨34,37,15,3,0,some 242,385679,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3)
private theorem b34_4 : T 34 37 15 4 0 := join (PL ⟨34,37,15,4,0,some 308,514239,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)
private theorem b34_5 : T 34 37 15 5 0 := join (PL ⟨34,37,15,5,0,some 406,642799,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)
private theorem b34_6 : T 34 37 15 6 0 := join (PL ⟨34,37,15,6,0,some 634,771359,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)
private theorem b34_7 : T 34 37 15 7 0 := join (PL ⟨34,37,15,7,0,some 1012,899919,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 54) (join (PL ⟨38,44,16,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 45) (join (PL ⟨38,44,16,4,46,some 46,514239,[src_ex46],.marked⟩) (join (PL ⟨38,44,16,4,47,some 133,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,134,some 140,514239,[src_4_97_2880_4005_887_118_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,141,some 194,514239,[src_4_137_2495_3468_775_146_375000_12500, src_4_137_2825_3928_884_145_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 40) (join (PL ⟨38,44,16,5,41,some 139,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,140,some 146,642799,[src_5_137_2880_4005_900_149_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,147,some 234,642799,[src_5_137_2880_4005_900_149_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 36) (join (PL ⟨38,44,16,6,37,some 192,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,193,some 200,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,201,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 86,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,87,some 91,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,92,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 53) (join (PL ⟨45,51,17,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨45,51,17,3,55,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 45) (join (PL ⟨45,51,17,4,46,some 78,514239,[src_ex46],.marked⟩) (join (PL ⟨45,51,17,4,79,some 108,514239,[src_4_79_2848_3963_890_96_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 39) (join (PL ⟨45,51,17,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.marked⟩) (join (PL ⟨45,51,17,5,41,some 89,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,90,some 94,642799,[src_5_85_2880_4005_900_112_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,95,some 122,642799,[src_5_91_2880_4005_887_116_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 52) (join (PL ⟨52,57,19,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,54,some 64,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,65,some 68,385679,[src_3_65_2848_3963_884_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,69,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 50,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,51,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,53,some 82,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,83,some 84,514239,[src_4_83_2810_3910_873_99_36000_0, src_4_83_2867_3990_896_126_375000_13888],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 38) (join (PL ⟨52,57,19,5,39,some 39,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨52,57,19,5,40,some 51,642799,[src_5_39_2867_3990_896_48_45000_0],.marked⟩) (join (PL ⟨52,57,19,5,52,some 55,642799,[src_5_51_2867_3990_896_66_40000_0],.marked⟩) (join (PL ⟨52,57,19,5,56,some 88,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 43) (join (PL ⟨58,63,20,4,44,some 44,514239,[src_ex44],.surface⟩) (join (PL ⟨58,63,20,4,45,some 49,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 55,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 38) (join (PL ⟨58,63,20,5,39,some 39,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,40,some 43,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 49,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,50,some 53,642799,[src_5_49_2848_3963_884_62_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,54,some 68,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 59,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,60,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_2 : pricesS2 target book_2 mWidY_2 33 = true := by decide +kernel

theorem count_2 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_2.fee book_2.ordinateCredit book_2.seedCredit mDeg_2 book_2.seedMass mWidY_2)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_2.catalogue small_2 (by decide) F Crt P loH hiH noPole res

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

def book_3 : Book := ⟨153733456408009348, 7891, 5000000000000, 1490000000000⟩
abbrev mWidY_3 : ℕ := 4250
abbrev mDeg_3 : ℕ := 900

namespace Book_3
private abbrev T := Tail env 2368 2511 target book_3 mWidY_3 mDeg_3
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_3 mWidY_3 mDeg_3 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_3 mWidY_3 mDeg_3 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_3 mWidY_3 mDeg_3 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_3) (mWidY := mWidY_3) (g := mDeg_3) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_3 mWidY_3 mDeg_3 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_3 mWidY_3 mDeg_3 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_3) (mWidY := mWidY_3) (g := mDeg_3) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := join (PL ⟨34,37,15,2,0,some 180,257119,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2)
private theorem b34_3 : T 34 37 15 3 0 := join (PL ⟨34,37,15,3,0,some 242,385679,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3)
private theorem b34_4 : T 34 37 15 4 0 := join (PL ⟨34,37,15,4,0,some 308,514239,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)
private theorem b34_5 : T 34 37 15 5 0 := join (PL ⟨34,37,15,5,0,some 406,642799,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)
private theorem b34_6 : T 34 37 15 6 0 := join (PL ⟨34,37,15,6,0,some 634,771359,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)
private theorem b34_7 : T 34 37 15 7 0 := join (PL ⟨34,37,15,7,0,some 1012,899919,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 54) (join (PL ⟨38,44,16,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3)))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 46) (join (PL ⟨38,44,16,4,47,some 136,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,137,some 142,514239,[src_4_137_2495_3468_775_146_375000_12500, src_4_137_2825_3928_884_145_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,143,some 194,514239,[src_4_137_2495_3468_775_146_375000_12500, src_4_137_2825_3928_884_145_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 40) (join (PL ⟨38,44,16,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,42,some 142,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,143,some 149,642799,[src_5_137_2880_4005_900_149_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,150,some 234,642799,[src_5_137_2880_4005_900_149_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 36) (join (PL ⟨38,44,16,6,37,some 37,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,38,some 197,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,198,some 205,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,206,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 86,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,87,some 91,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,92,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 54) (join (PL ⟨45,51,17,3,55,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 45) (join (PL ⟨45,51,17,4,46,some 46,514239,[src_ex46],.marked⟩) (join (PL ⟨45,51,17,4,47,some 87,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,88,some 92,514239,[src_4_83_2810_3910_873_99_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,93,some 108,514239,[src_4_91_2880_4005_887_112_42000_0, src_4_91_2880_4005_900_136_375000_12500],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 40) (join (PL ⟨45,51,17,5,41,some 91,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,92,some 96,642799,[src_5_91_2880_4005_887_116_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,97,some 122,642799,[src_5_97_2880_4005_900_123_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 52) (join (PL ⟨52,57,19,3,53,some 53,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,54,some 64,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,65,some 68,385679,[src_3_65_2848_3963_884_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,69,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,46,some 52,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,53,some 83,514239,[src_4_53_2848_3963_890_58_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,84,some 84,514239,[src_4_83_2810_3910_873_99_36000_0, src_4_83_2867_3990_896_126_375000_13888],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 52,642799,[src_5_39_2867_3990_896_48_45000_0],.marked⟩) (join (PL ⟨52,57,19,5,53,some 56,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (join (PL ⟨52,57,19,5,57,some 88,642799,[src_5_57_2848_3963_890_72_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 43) (join (PL ⟨58,63,20,4,44,some 44,514239,[src_ex44],.surface⟩) (join (PL ⟨58,63,20,4,45,some 49,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 55,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 38) (join (PL ⟨58,63,20,5,39,some 39,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,40,some 43,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,44,some 44,642799,[src_5_43_2825_3928_884_53_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 50,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,51,some 53,642799,[src_5_51_2867_3990_896_66_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,54,some 68,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 52,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,53,some 59,385679,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,60,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_3 : pricesS2 target book_3 mWidY_3 33 = true := by decide +kernel

theorem count_3 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_3.fee book_3.ordinateCredit book_3.seedCredit mDeg_3 book_3.seedMass mWidY_3)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_3.catalogue small_3 (by decide) F Crt P loH hiH noPole res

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

def book_4 : Book := ⟨151372589259430948, 8491, 5000000000000, 1490000000000⟩
abbrev mWidY_4 : ℕ := 4850
abbrev mDeg_4 : ℕ := 900

namespace Book_4
private abbrev T := Tail env 2368 2511 target book_4 mWidY_4 mDeg_4
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_4 mWidY_4 mDeg_4 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_4 mWidY_4 mDeg_4 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_4 mWidY_4 mDeg_4 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_4) (mWidY := mWidY_4) (g := mDeg_4) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_4 mWidY_4 mDeg_4 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_4 mWidY_4 mDeg_4 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_4) (mWidY := mWidY_4) (g := mDeg_4) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_2 : T 34 37 15 2 0 := join (PL ⟨34,37,15,2,0,some 180,257119,[],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2)
private theorem b34_3 : T 34 37 15 3 0 := join (PL ⟨34,37,15,3,0,some 242,385679,[],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3)
private theorem b34_4 : T 34 37 15 4 0 := join (PL ⟨34,37,15,4,0,some 308,514239,[],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)
private theorem b34_5 : T 34 37 15 5 0 := join (PL ⟨34,37,15,5,0,some 406,642799,[],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)
private theorem b34_6 : T 34 37 15 6 0 := join (PL ⟨34,37,15,6,0,some 634,771359,[],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)
private theorem b34_7 : T 34 37 15 7 0 := join (PL ⟨34,37,15,7,0,some 1012,899919,[],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 46) (join (PL ⟨38,44,16,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,48,some 145,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,146,some 194,514239,[src_4_137_2495_3468_775_146_375000_12500, src_4_137_2825_3928_884_145_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 40) (join (PL ⟨38,44,16,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,42,some 145,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,146,some 152,642799,[src_5_137_2880_4005_900_149_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,153,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 37) (join (PL ⟨38,44,16,6,38,some 202,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,203,some 209,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,210,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 87,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,88,some 92,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 54) (join (PL ⟨45,51,17,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 45) (join (PL ⟨45,51,17,4,46,some 46,514239,[src_ex46],.marked⟩) (join (PL ⟨45,51,17,4,47,some 88,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,89,some 93,514239,[src_4_83_2810_3910_873_99_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,94,some 108,514239,[src_4_91_2880_4005_887_112_42000_0, src_4_91_2880_4005_900_136_375000_12500],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 40) (join (PL ⟨45,51,17,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,42,some 93,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,94,some 98,642799,[src_5_91_2880_4005_887_116_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,99,some 122,642799,[src_5_97_2880_4005_900_123_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 65,385679,[src_3_53_2848_3963_896_48_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,66,some 69,385679,[src_3_65_2848_3963_884_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,70,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,46,some 53,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,54,some 84,514239,[src_ex54],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨52,57,19,5,41,some 61,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,62,some 65,642799,[src_5_61_2848_3963_896_78_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,66,some 88,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 43) (join (PL ⟨58,63,20,4,44,some 44,514239,[src_ex44],.surface⟩) (join (PL ⟨58,63,20,4,45,some 49,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 55,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 38) (join (PL ⟨58,63,20,5,39,some 39,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,40,some 44,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,46,some 51,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,52,some 54,642799,[src_5_51_2867_3990_896_66_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,55,some 68,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 57,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 58,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,59,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_4 : pricesS2 target book_4 mWidY_4 33 = true := by decide +kernel

theorem count_4 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_4.fee book_4.ordinateCredit book_4.seedCredit mDeg_4 book_4.seedMass mWidY_4)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_4.catalogue small_4 (by decide) F Crt P loH hiH noPole res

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

def book_5 : Book := ⟨149011722110852548, 9091, 5000000000000, 1490000000000⟩
abbrev mWidY_5 : ℕ := 5450
abbrev mDeg_5 : ℕ := 900

namespace Book_5
private abbrev T := Tail env 2368 2511 target book_5 mWidY_5 mDeg_5
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_5 mWidY_5 mDeg_5 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_5 mWidY_5 mDeg_5 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_5 mWidY_5 mDeg_5 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_5 mWidY_5 mDeg_5 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_5 mWidY_5 mDeg_5 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_5) (mWidY := mWidY_5) (g := mDeg_5) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 47) (join (PL ⟨34,37,15,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨34,37,15,4,49,some 249,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,250,some 259,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,260,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 41) (join (PL ⟨34,37,15,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,43,some 260,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,261,some 270,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,271,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 37) (join (PL ⟨34,37,15,6,38,some 38,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,39,some 327,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,328,some 338,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,339,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 34) (join (PL ⟨34,37,15,7,35,some 407,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,408,some 419,899919,[src_7_369_2880_4005_887_233_375000_23437],.marked⟩) (join (PL ⟨34,37,15,7,420,some 1012,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 46) (join (PL ⟨38,44,16,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,48,some 147,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,148,some 194,514239,[src_4_137_2495_3468_775_146_375000_12500, src_4_137_2825_3928_884_145_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 41) (join (PL ⟨38,44,16,5,42,some 149,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,150,some 155,642799,[src_5_137_2880_4005_900_149_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,156,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 37) (join (PL ⟨38,44,16,6,38,some 206,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,207,some 214,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,215,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 88,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,89,some 92,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 54) (join (PL ⟨45,51,17,3,55,some 55,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3)))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 46) (join (PL ⟨45,51,17,4,47,some 90,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,91,some 95,514239,[src_4_91_2880_4005_887_112_42000_0, src_4_91_2880_4005_900_136_375000_12500],.marked⟩) (join (PL ⟨45,51,17,4,96,some 108,514239,[src_4_91_2880_4005_887_112_42000_0, src_4_91_2880_4005_900_136_375000_12500],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 40) (join (PL ⟨45,51,17,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,42,some 95,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,96,some 100,642799,[src_5_91_2880_4005_887_116_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,101,some 122,642799,[src_5_97_2880_4005_900_123_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 65,385679,[src_3_53_2848_3963_896_48_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,66,some 69,385679,[src_3_65_2848_3963_884_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,70,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,46,some 54,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,55,some 84,514239,[src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨52,57,19,5,41,some 62,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,63,some 66,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,67,some 88,642799,[src_5_67_2848_3963_890_86_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 49,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,50,some 50,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 55,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 44,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,46,some 51,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,52,some 55,642799,[src_5_51_2867_3990_896_66_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,56,some 68,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 57,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 58,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,59,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_5 : pricesS2 target book_5 mWidY_5 33 = true := by decide +kernel

theorem count_5 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_5.fee book_5.ordinateCredit book_5.seedCredit mDeg_5 book_5.seedMass mWidY_5)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_5.catalogue small_5 (by decide) F Crt P loH hiH noPole res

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

def book_6 : Book := ⟨147044332820370548, 9591, 5000000000000, 1490000000000⟩
abbrev mWidY_6 : ℕ := 5950
abbrev mDeg_6 : ℕ := 900

namespace Book_6
private abbrev T := Tail env 2368 2511 target book_6 mWidY_6 mDeg_6
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_6 mWidY_6 mDeg_6 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_6 mWidY_6 mDeg_6 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_6 mWidY_6 mDeg_6 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_6 mWidY_6 mDeg_6 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_6 mWidY_6 mDeg_6 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_6) (mWidY := mWidY_6) (g := mDeg_6) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 47) (join (PL ⟨34,37,15,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨34,37,15,4,49,some 253,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,254,some 263,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,264,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 264,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,265,some 275,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,276,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 333,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,334,some 344,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,345,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 34) (join (PL ⟨34,37,15,7,35,some 35,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,36,some 414,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,415,some 426,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,427,some 1012,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 150,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,151,some 194,514239,[src_4_137_2495_3468_775_146_375000_12500, src_4_137_2825_3928_884_145_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 41) (join (PL ⟨38,44,16,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,43,some 166,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,167,some 173,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,174,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 37) (join (PL ⟨38,44,16,6,38,some 38,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,39,some 210,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,211,some 218,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,219,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 89,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,90,some 92,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 46) (join (PL ⟨45,51,17,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,48,some 96,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,97,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 96,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,97,some 101,642799,[src_5_97_2880_4005_900_123_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,102,some 122,642799,[src_5_97_2880_4005_900_123_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 65,385679,[src_3_53_2848_3963_896_48_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,66,some 69,385679,[src_3_65_2848_3963_884_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,70,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,46,some 54,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,55,some 84,514239,[src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨52,57,19,5,41,some 63,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,64,some 67,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,68,some 88,642799,[src_5_67_2848_3963_890_86_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 49,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,50,some 51,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,52,some 55,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 44,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,46,some 52,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,53,some 55,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,56,some 68,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 57,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_6 : pricesS2 target book_6 mWidY_6 33 = true := by decide +kernel

theorem count_6 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_6.fee book_6.ordinateCredit book_6.seedCredit mDeg_6 book_6.seedMass mWidY_6)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_6.catalogue small_6 (by decide) F Crt P loH hiH noPole res

def book_43 : Book := ⟨147830000000000000, 8700, 5000000000000, 1490000000000⟩
abbrev mWidY_43 : ℕ := 5720
abbrev mDeg_43 : ℕ := 900

namespace Book_43
private abbrev T := Tail env 2368 2511 target book_43 mWidY_43 mDeg_43
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_43 mWidY_43 mDeg_43 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_43 mWidY_43 mDeg_43 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_43 mWidY_43 mDeg_43 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_43) (mWidY := mWidY_43) (g := mDeg_43) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_43 mWidY_43 mDeg_43 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_43 mWidY_43 mDeg_43 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_43) (mWidY := mWidY_43) (g := mDeg_43) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 47) (join (PL ⟨34,37,15,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨34,37,15,4,49,some 251,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,252,some 263,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,264,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 41) (join (PL ⟨34,37,15,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,43,some 262,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,263,some 275,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,276,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 37) (join (PL ⟨34,37,15,6,38,some 38,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,39,some 330,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,331,some 344,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,345,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 34) (join (PL ⟨34,37,15,7,35,some 35,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,36,some 411,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,412,some 426,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,427,some 1012,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 150,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,151,some 194,514239,[src_4_137_2495_3468_775_146_375000_12500, src_4_137_2825_3928_884_145_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 41) (join (PL ⟨38,44,16,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,43,some 165,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,166,some 173,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,174,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 37) (join (PL ⟨38,44,16,6,38,some 38,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,39,some 209,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,210,some 218,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,219,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 89,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,90,some 92,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 46) (join (PL ⟨45,51,17,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,48,some 96,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,97,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 40) (join (PL ⟨45,51,17,5,41,some 41,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,42,some 96,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,97,some 101,642799,[src_5_97_2880_4005_900_123_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,102,some 122,642799,[src_5_97_2880_4005_900_123_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 65,385679,[src_3_53_2848_3963_896_48_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,66,some 69,385679,[src_3_65_2848_3963_884_72_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,70,some 80,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 44) (join (PL ⟨52,57,19,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨52,57,19,4,46,some 54,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,55,some 84,514239,[src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨52,57,19,5,41,some 62,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,63,some 67,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,68,some 88,642799,[src_5_67_2848_3963_890_86_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 49,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,50,some 51,514239,[src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,52,some 55,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 66,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 44,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,46,some 52,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,53,some 55,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,56,some 68,642799,[src_5_55_2791_3884_873_68_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 51) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 57,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
theorem catalogue : Catalogue book_43 mWidY_43 mDeg_43 where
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
end Book_43

private theorem small_43 : pricesS2 target book_43 mWidY_43 33 = true := by decide +kernel

theorem count_43 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_43.fee book_43.ordinateCredit book_43.seedCredit mDeg_43 book_43.seedMass mWidY_43)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_43.catalogue small_43 (by decide) F Crt P loH hiH noPole res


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

def book_7 : Book := ⟨145470421387984948, 9991, 5000000000000, 1490000000000⟩
abbrev mWidY_7 : ℕ := 6350
abbrev mDeg_7 : ℕ := 900

namespace Book_7
private abbrev T := Tail env 2368 2511 target book_7 mWidY_7 mDeg_7
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_7 mWidY_7 mDeg_7 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_7 mWidY_7 mDeg_7 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_7 mWidY_7 mDeg_7 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_7 mWidY_7 mDeg_7 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_7 mWidY_7 mDeg_7 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_7) (mWidY := mWidY_7) (g := mDeg_7) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 256,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,257,some 266,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,267,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 268,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,269,some 278,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,279,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 337,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,338,some 349,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,350,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 420,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,421,some 432,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,433,some 1012,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 161,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,162,some 168,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,169,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 41) (join (PL ⟨38,44,16,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,43,some 168,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,169,some 175,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,176,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 37) (join (PL ⟨38,44,16,6,38,some 38,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,39,some 213,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,214,some 221,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,222,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 89,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,90,some 92,257119,[src_2_61_2770_3852_868_55_30000_0],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 46) (join (PL ⟨45,51,17,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,48,some 97,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,98,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 97,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,98,some 103,642799,[src_5_97_2880_4005_900_123_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,104,some 122,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 74,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,75,some 78,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,79,some 80,385679,[src_3_79_2810_3910_879_116_300000_11111, src_3_79_2848_3963_890_92_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 55,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,56,some 84,514239,[src_ex56],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 39) (join (PL ⟨52,57,19,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨52,57,19,5,41,some 63,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,64,some 67,642799,[src_5_63_2867_3990_896_81_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,68,some 88,642799,[src_5_67_2848_3963_890_86_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 50,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,52,some 52,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,53,some 53,514239,[src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,54,some 54,514239,[src_ex54],.surface⟩) (join (PL ⟨58,63,20,4,55,some 55,514239,[src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 56,514239,[src_ex56],.marked⟩) (join (PL ⟨58,63,20,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,58,some 66,514239,[src_ex58],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 44,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,46,some 52,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,53,some 56,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,57,some 68,642799,[src_5_57_2848_3963_890_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 57,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_7 : pricesS2 target book_7 mWidY_7 33 = true := by decide +kernel

theorem count_7 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_7.fee book_7.ordinateCredit book_7.seedCredit mDeg_7 book_7.seedMass mWidY_7)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_7.catalogue small_7 (by decide) F Crt P loH hiH noPole res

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

def book_8 : Book := ⟨144289987813695748, 10291, 5000000000000, 1490000000000⟩
abbrev mWidY_8 : ℕ := 6650
abbrev mDeg_8 : ℕ := 900

namespace Book_8
private abbrev T := Tail env 2368 2511 target book_8 mWidY_8 mDeg_8
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_8 mWidY_8 mDeg_8 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_8 mWidY_8 mDeg_8 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_8 mWidY_8 mDeg_8 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_8) (mWidY := mWidY_8) (g := mDeg_8) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_8 mWidY_8 mDeg_8 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_8 mWidY_8 mDeg_8 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_8) (mWidY := mWidY_8) (g := mDeg_8) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 258,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,259,some 268,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,269,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 270,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,271,some 281,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,282,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 341,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,342,some 353,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,354,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 424,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,425,some 437,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,438,some 1012,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 162,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,163,some 169,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,170,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 170,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,171,some 177,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,178,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 216,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,217,some 224,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,225,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 90,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 46) (join (PL ⟨45,51,17,4,47,some 47,514239,[src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,48,some 98,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,99,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 109,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,110,some 114,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,115,some 122,642799,[src_5_115_2715_3775_839_148_375000_12500, src_5_115_2880_4005_887_135_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 79,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,80,some 80,385679,[src_3_79_2810_3910_879_116_300000_11111, src_3_79_2848_3963_890_92_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 55,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,56,some 84,514239,[src_ex56],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 64,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,65,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,69,some 88,642799,[src_5_69_2848_3963_884_88_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 50,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,52,some 56,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,58,some 66,514239,[src_ex58],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 44,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,46,some 53,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,54,some 56,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,57,some 68,642799,[src_5_57_2848_3963_890_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 57,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_8 : pricesS2 target book_8 mWidY_8 33 = true := by decide +kernel

theorem count_8 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_8.fee book_8.ordinateCredit book_8.seedCredit mDeg_8 book_8.seedMass mWidY_8)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_8.catalogue small_8 (by decide) F Crt P loH hiH noPole res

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

def book_9 : Book := ⟨143182193905796366, 10521, 5000000000000, 1490000000000⟩
abbrev mWidY_9 : ℕ := 6872
abbrev mDeg_9 : ℕ := 900

namespace Book_9
private abbrev T := Tail env 2368 2511 target book_9 mWidY_9 mDeg_9
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_9 mWidY_9 mDeg_9 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_9 mWidY_9 mDeg_9 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_9 mWidY_9 mDeg_9 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_9) (mWidY := mWidY_9) (g := mDeg_9) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_9 mWidY_9 mDeg_9 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_9 mWidY_9 mDeg_9 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_9) (mWidY := mWidY_9) (g := mDeg_9) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 260,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,261,some 270,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,271,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 272,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,273,some 283,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,284,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 344,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,345,some 355,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,356,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 427,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,428,some 440,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,441,some 1012,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 163,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,164,some 170,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,171,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 171,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,172,some 178,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,179,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 217,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,218,some 225,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,226,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6))))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128559,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 90,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (join (PL ⟨45,51,17,2,91,some 92,257119,[src_2_91_2440_3391_759_85_30000_0, src_2_91_2880_4005_900_130_375000_12500],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2)))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 47) (join (PL ⟨45,51,17,4,48,some 98,514239,[src_ex48],.marked⟩) (join (PL ⟨45,51,17,4,99,some 108,514239,[src_4_97_2825_3928_884_139_375000_12500, src_4_97_2880_4005_887_118_42000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 41) (join (PL ⟨45,51,17,5,42,some 42,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,43,some 110,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,111,some 115,642799,[src_5_103_2660_3698_823_137_375000_12500, src_5_103_2880_4005_887_126_42000_0],.marked⟩) (join (PL ⟨45,51,17,5,116,some 122,642799,[src_5_115_2715_3775_839_148_375000_12500, src_5_115_2880_4005_887_135_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128559,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257119,[src_2_55_2715_3775_852_43_30000_0],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 53) (join (PL ⟨52,57,19,3,54,some 54,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨52,57,19,3,55,some 75,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (join (PL ⟨52,57,19,3,76,some 79,385679,[src_3_69_2867_3990_896_105_300000_11111, src_3_69_2867_3990_896_79_36000_0],.marked⟩) (join (PL ⟨52,57,19,3,80,some 80,385679,[src_3_79_2810_3910_879_116_300000_11111, src_3_79_2848_3963_890_92_36000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3)))))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 45) (join (PL ⟨52,57,19,4,46,some 55,514239,[src_ex46],.marked⟩) (join (PL ⟨52,57,19,4,56,some 84,514239,[src_ex56],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 40) (join (PL ⟨52,57,19,5,41,some 64,642799,[src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,65,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (join (PL ⟨52,57,19,5,69,some 88,642799,[src_5_69_2848_3963_884_88_36000_0],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128559,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 52) (join (PL ⟨58,63,20,3,53,some 62,385679,[src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,63,some 63,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (join (PL ⟨58,63,20,3,64,some 66,385679,[src_3_63_2582_3592_811_86_375000_8928, src_3_63_2848_3963_890_69_36000_0],.marked⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 388000 12000 Leaves.lf_58_3))))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 50,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,51,some 51,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,52,some 56,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,58,some 66,514239,[src_ex58],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 44,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,45,some 45,642799,[src_5_45_2880_4005_900_57_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,46,some 53,642799,[src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,54,some 56,642799,[src_5_53_2848_3963_890_69_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,57,some 68,642799,[src_5_57_2848_3963_890_72_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 57,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,58,some 60,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))))))))))))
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

private theorem small_9 : pricesS2 target book_9 mWidY_9 33 = true := by decide +kernel

theorem count_9 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_9.fee book_9.ordinateCredit book_9.seedCredit mDeg_9 book_9.seedMass mWidY_9)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_9.catalogue small_9 (by decide) F Crt P loH hiH noPole res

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

def book_10 : Book := ⟨139592947526348606, 10701, 5000000000000, 1490000000000⟩
abbrev mWidY_10 : ℕ := 7060
abbrev mDeg_10 : ℕ := 900

namespace Book_10
private abbrev T := Tail env 2368 2511 target book_10 mWidY_10 mDeg_10
private theorem PL (b : Row env 2368 2511)
    (ok : b.check target book_10 mWidY_10 mDeg_10 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2368 2511 target book_10 mWidY_10 mDeg_10 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2511 2368 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2511 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2368) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2511 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2368 2511 target book_10 mWidY_10 mDeg_10 r :=
  power_rect_bank (env := env) (first := 2368) (last := 2511) (target := target) (m := book_10) (mWidY := mWidY_10) (g := mDeg_10) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_10 mWidY_10 mDeg_10 e0 c a s1 = true := by decide +kernel) :
    Done env 2368 2511 target book_10 mWidY_10 mDeg_10 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_10) (mWidY := mWidY_10) (g := mDeg_10) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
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
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 48) (join (PL ⟨34,37,15,4,49,some 49,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,50,some 261,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨34,37,15,4,262,some 275,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,4,276,some 308,514239,[src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4)))))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 42) (join (PL ⟨34,37,15,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,44,some 274,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,275,some 288,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,289,some 406,642799,[src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 38) (join (PL ⟨34,37,15,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,40,some 346,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨34,37,15,6,347,some 362,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨34,37,15,6,363,some 634,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 35) (join (PL ⟨34,37,15,7,36,some 36,899919,[src_7_35_2880_4005_900_82_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,37,some 442,899919,[src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,443,some 460,899919,[src_7_409_2930_4078_891_222_60000_0],.marked⟩) (join (PL ⟨34,37,15,7,461,some 1012,899919,[src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128559,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257119,[src_2_55_2715_3775_852_43_30000_0],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385679,[src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 47) (join (PL ⟨38,44,16,4,48,some 48,514239,[src_ex48],.marked⟩) (join (PL ⟨38,44,16,4,49,some 164,514239,[src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,165,some 174,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,4,175,some 194,514239,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 42) (join (PL ⟨38,44,16,5,43,some 43,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,44,some 172,642799,[src_5_43_2825_3928_884_53_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,173,some 182,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,183,some 234,642799,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 38) (join (PL ⟨38,44,16,6,39,some 39,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,40,some 219,771359,[src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,220,some 230,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (join (PL ⟨38,44,16,6,231,some 278,771359,[src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))))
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
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 44) (join (PL ⟨58,63,20,4,45,some 45,514239,[src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,46,some 51,514239,[src_ex46],.surface⟩) (join (PL ⟨58,63,20,4,52,some 56,514239,[src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0],.marked⟩) (join (PL ⟨58,63,20,4,58,some 66,514239,[src_ex58],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 39) (join (PL ⟨58,63,20,5,40,some 40,642799,[src_5_39_2867_3990_896_48_45000_0],.surface⟩) (join (PL ⟨58,63,20,5,41,some 46,642799,[src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,47,some 47,642799,[src_5_47_2867_3990_896_59_40000_0],.surface⟩) (join (PL ⟨58,63,20,5,48,some 59,642799,[src_5_47_2867_3990_896_59_40000_0],.marked⟩) (join (PL ⟨58,63,20,5,60,some 64,642799,[src_5_59_2848_3963_890_75_36000_0],.marked⟩) (join (PL ⟨58,63,20,5,65,some 68,642799,[src_5_65_2848_3963_884_83_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128559,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257119,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 50) (join (PL ⟨64,900,21,3,51,some 51,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,52,some 56,385679,[src_3_51_2715_3778_845_69_375000_8928, src_3_51_2848_3963_890_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,3,57,some 58,385679,[src_3_57_2696_3751_845_80_375000_8928, src_3_57_2791_3884_873_55_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,59,some 60,385679,[src_3_59_2582_3592_811_80_375000_8928, src_3_59_2829_3937_885_59_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 388000 12000 Leaves.lf_64_3)))))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 43) (join (PL ⟨64,900,21,4,44,some 44,514239,[src_4_43_2696_3751_845_57_375000_8928, src_ex44],.surface⟩) (join (PL ⟨64,900,21,4,45,some 45,514239,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,46,some 46,514239,[src_4_45_2582_3592_811_59_375000_8928, src_ex46],.surface⟩) (join (PL ⟨64,900,21,4,47,some 48,514239,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 49,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,50,some 50,514239,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 51,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 52,514239,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 53,514239,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 54,514239,[src_4_53_2582_3592_805_74_375000_8928, src_ex54],.surface⟩) (join (PL ⟨64,900,21,4,55,some 55,514239,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 56,514239,[src_4_55_2468_3433_771_74_375000_8928, src_ex56],.surface⟩) (join (PL ⟨64,900,21,4,57,some 57,514239,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514239,[src_4_57_2867_3990_896_90_300000_11111, src_ex58],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))))))))))))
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

private theorem small_10 : pricesS2 target book_10 mWidY_10 33 = true := by decide +kernel

theorem count_10 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_10.fee book_10.ordinateCredit book_10.seedCredit mDeg_10 book_10.seedMass mWidY_10)
    (loH : 2368 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2511)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274793500000000000 :=
  count_catalogue Book_10.catalogue small_10 (by decide) F Crt P loH hiH noPole res

end
end Koala6978.Mid80.Books
