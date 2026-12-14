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

def book_22 : Book := ⟨136041701146900813, 10881, 5000000000000, 1490000000000⟩
abbrev mWidY_22 : ℕ := 7240
abbrev mDeg_22 : ℕ := 900

namespace Book_22
private abbrev T := Tail env 2370 2426 target book_22 mWidY_22 mDeg_22
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_22 mWidY_22 mDeg_22 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_22 mWidY_22 mDeg_22 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_22 mWidY_22 mDeg_22 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_22) (mWidY := mWidY_22) (g := mDeg_22) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_22 mWidY_22 mDeg_22 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_22 mWidY_22 mDeg_22 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_22) (mWidY := mWidY_22) (g := mDeg_22) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 317,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,318,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 373,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,374,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 474,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,475,some 1012,900514,[src_7_449_2880_4005_887_242_375000_23437, src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 49) (join (PL ⟨38,44,16,4,50,some 179,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,180,some 194,514579,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 188,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨38,44,16,5,189,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 237,771869,[src_6_37_2825_3928_884_91_375000_0, src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,238,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 108,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 122,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 46) (join (PL ⟨52,57,19,4,47,some 69,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,70,some 84,514579,[src_4_69_2791_3884_873_106_300000_11111, src_4_69_2867_3990_896_84_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 73,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,74,some 88,643224,[src_5_73_2791_3884_873_92_36000_0, src_5_73_2880_4005_900_120_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 53) (join (PL ⟨58,63,20,3,54,some 54,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨58,63,20,3,55,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3)))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 45) (join (PL ⟨58,63,20,4,46,some 46,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,47,some 54,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,55,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 48,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,49,some 68,643224,[src_5_49_2770_3852_868_79_375000_12500, src_5_49_2848_3963_884_62_40000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 60,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 44) (join (PL ⟨64,900,21,4,45,some 47,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 50,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 54,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 58,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_22 mWidY_22 mDeg_22 where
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
end Book_22

private theorem small_22 : pricesS2 target book_22 mWidY_22 33 = true := by decide +kernel

theorem count_22 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_22.fee book_22.ordinateCredit book_22.seedCredit mDeg_22 book_22.seedMass mWidY_22)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_22.catalogue small_22 (by decide) F Crt P loH hiH noPole res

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

def book_23 : Book := ⟨135274757507023533, 10921, 5000000000000, 1490000000000⟩
abbrev mWidY_23 : ℕ := 7280
abbrev mDeg_23 : ℕ := 900

namespace Book_23
private abbrev T := Tail env 2370 2426 target book_23 mWidY_23 mDeg_23
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_23 mWidY_23 mDeg_23 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_23 mWidY_23 mDeg_23 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_23 mWidY_23 mDeg_23 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_23) (mWidY := mWidY_23) (g := mDeg_23) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_23 mWidY_23 mDeg_23 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_23 mWidY_23 mDeg_23 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_23) (mWidY := mWidY_23) (g := mDeg_23) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 319,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,320,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 375,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,376,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 477,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,478,some 1012,900514,[src_7_449_2880_4005_887_242_375000_23437, src_7_449_2935_4082_890_230_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 49) (join (PL ⟨38,44,16,4,50,some 180,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,181,some 194,514579,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 189,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨38,44,16,5,190,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 239,771869,[src_6_37_2825_3928_884_91_375000_0, src_6_37_2880_4005_900_68_55000_0],.marked⟩) (join (PL ⟨38,44,16,6,240,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 108,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 122,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 69,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,70,some 84,514579,[src_4_69_2791_3884_873_106_300000_11111, src_4_69_2867_3990_896_84_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 73,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,74,some 88,643224,[src_5_73_2791_3884_873_92_36000_0, src_5_73_2880_4005_900_120_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 45) (join (PL ⟨58,63,20,4,46,some 46,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,47,some 54,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,55,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4))))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 40) (join (PL ⟨58,63,20,5,41,some 48,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,49,some 68,643224,[src_5_49_2770_3852_868_79_375000_12500, src_5_49_2848_3963_884_62_40000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 60,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 44) (join (PL ⟨64,900,21,4,45,some 47,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 50,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 54,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 58,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_23 mWidY_23 mDeg_23 where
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
end Book_23

private theorem small_23 : pricesS2 target book_23 mWidY_23 33 = true := by decide +kernel

theorem count_23 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_23.fee book_23.ordinateCredit book_23.seedCredit mDeg_23 book_23.seedMass mWidY_23)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_23.catalogue small_23 (by decide) F Crt P loH hiH noPole res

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

def book_24 : Book := ⟨134507813867146253, 10961, 5000000000000, 1490000000000⟩
abbrev mWidY_24 : ℕ := 7320
abbrev mDeg_24 : ℕ := 900

namespace Book_24
private abbrev T := Tail env 2370 2426 target book_24 mWidY_24 mDeg_24
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_24 mWidY_24 mDeg_24 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_24 mWidY_24 mDeg_24 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_24 mWidY_24 mDeg_24 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_24) (mWidY := mWidY_24) (g := mDeg_24) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_24 mWidY_24 mDeg_24 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_24 mWidY_24 mDeg_24 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_24) (mWidY := mWidY_24) (g := mDeg_24) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 321,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,322,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 378,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,379,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 479,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,480,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_479_2959_4118_899_235_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 49) (join (PL ⟨38,44,16,4,50,some 181,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,182,some 194,514579,[src_4_153_2495_3468_775_153_375000_12500, src_4_153_2880_4005_900_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 43) (join (PL ⟨38,44,16,5,44,some 44,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨38,44,16,5,45,some 204,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,205,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5))))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 39) (join (PL ⟨38,44,16,6,40,some 241,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,242,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 48) (join (PL ⟨45,51,17,4,49,some 108,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 122,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 70,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,71,some 84,514579,[src_4_71_2810_3910_873_85_36000_0, src_4_71_2886_4016_896_112_300000_11111],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 41) (join (PL ⟨52,57,19,5,42,some 42,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨52,57,19,5,43,some 83,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨52,57,19,5,84,some 88,643224,[src_5_83_2810_3910_879_103_36000_0, src_5_83_2867_3990_896_130_375000_13888],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 54,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,55,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 48,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.surface⟩) (join (PL ⟨58,63,20,5,49,some 68,643224,[src_5_49_2770_3852_868_79_375000_12500, src_5_49_2848_3963_884_62_40000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 52) (join (PL ⟨64,900,21,3,53,some 60,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 47,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,48,some 50,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,51,some 54,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,55,some 58,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_24 mWidY_24 mDeg_24 where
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
end Book_24

private theorem small_24 : pricesS2 target book_24 mWidY_24 33 = true := by decide +kernel

theorem count_24 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_24.fee book_24.ordinateCredit book_24.seedCredit mDeg_24 book_24.seedMass mWidY_24)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_24.catalogue small_24 (by decide) F Crt P loH hiH noPole res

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

def book_25 : Book := ⟨133740870227268973, 11001, 5000000000000, 1490000000000⟩
abbrev mWidY_25 : ℕ := 7360
abbrev mDeg_25 : ℕ := 900

namespace Book_25
private abbrev T := Tail env 2370 2426 target book_25 mWidY_25 mDeg_25
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_25 mWidY_25 mDeg_25 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_25 mWidY_25 mDeg_25 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_25 mWidY_25 mDeg_25 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_25) (mWidY := mWidY_25) (g := mDeg_25) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_25 mWidY_25 mDeg_25 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_25 mWidY_25 mDeg_25 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_25) (mWidY := mWidY_25) (g := mDeg_25) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 323,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,324,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 380,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,381,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 36) (join (PL ⟨34,37,15,7,37,some 482,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,483,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_479_2959_4118_899_235_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 49) (join (PL ⟨38,44,16,4,50,some 50,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨38,44,16,4,51,some 194,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4)))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 206,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,207,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 242,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,243,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 108,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 122,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 70,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,71,some 84,514579,[src_4_71_2810_3910_873_85_36000_0, src_4_71_2886_4016_896_112_300000_11111],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 83,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨52,57,19,5,84,some 88,643224,[src_5_83_2810_3910_879_103_36000_0, src_5_83_2867_3990_896_130_375000_13888],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 55,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 49,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,50,some 68,643224,[src_5_49_2770_3852_868_79_375000_12500, src_5_49_2848_3963_884_62_40000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 60,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 48,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 52,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 56,514579,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 58,514579,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_25 mWidY_25 mDeg_25 where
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
end Book_25

private theorem small_25 : pricesS2 target book_25 mWidY_25 33 = true := by decide +kernel

theorem count_25 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_25.fee book_25.ordinateCredit book_25.seedCredit mDeg_25 book_25.seedMass mWidY_25)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_25.catalogue small_25 (by decide) F Crt P loH hiH noPole res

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

def book_26 : Book := ⟨132973926587391693, 11041, 5000000000000, 1490000000000⟩
abbrev mWidY_26 : ℕ := 7400
abbrev mDeg_26 : ℕ := 900

namespace Book_26
private abbrev T := Tail env 2370 2426 target book_26 mWidY_26 mDeg_26
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_26 mWidY_26 mDeg_26 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_26 mWidY_26 mDeg_26 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_26 mWidY_26 mDeg_26 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_26) (mWidY := mWidY_26) (g := mDeg_26) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_26 mWidY_26 mDeg_26 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_26 mWidY_26 mDeg_26 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_26) (mWidY := mWidY_26) (g := mDeg_26) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 325,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,326,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 382,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,383,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 485,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,486,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_479_2959_4118_899_235_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 194,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 207,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,208,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 244,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,245,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 108,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 122,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 71,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,72,some 84,514579,[src_4_71_2810_3910_873_85_36000_0, src_4_71_2886_4016_896_112_300000_11111],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 84,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨52,57,19,5,85,some 88,643224,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 55,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 50,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,51,some 68,643224,[src_5_51_2867_3990_896_66_40000_0, src_5_51_2880_4005_900_86_375000_12500],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 60,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 48,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 52,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,53,some 56,514579,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,57,some 58,514579,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_26 mWidY_26 mDeg_26 where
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
end Book_26

private theorem small_26 : pricesS2 target book_26 mWidY_26 33 = true := by decide +kernel

theorem count_26 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_26.fee book_26.ordinateCredit book_26.seedCredit mDeg_26 book_26.seedMass mWidY_26)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_26.catalogue small_26 (by decide) F Crt P loH hiH noPole res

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

def book_27 : Book := ⟨132206982947514413, 11081, 5000000000000, 1490000000000⟩
abbrev mWidY_27 : ℕ := 7440
abbrev mDeg_27 : ℕ := 900

namespace Book_27
private abbrev T := Tail env 2370 2426 target book_27 mWidY_27 mDeg_27
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_27 mWidY_27 mDeg_27 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_27 mWidY_27 mDeg_27 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_27 mWidY_27 mDeg_27 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_27) (mWidY := mWidY_27) (g := mDeg_27) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_27 mWidY_27 mDeg_27 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_27 mWidY_27 mDeg_27 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_27) (mWidY := mWidY_27) (g := mDeg_27) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 50) (join (PL ⟨34,37,15,4,51,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 44) (join (PL ⟨34,37,15,5,45,some 327,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,328,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 385,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,386,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 488,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,489,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 194,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 208,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,209,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 245,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,246,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 108,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 122,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 72,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,73,some 84,514579,[src_4_73_2810_3910_879_88_36000_0, src_4_73_2810_3910_879_112_300000_11111],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 85,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨52,57,19,5,86,some 88,643224,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 55,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 50,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,51,some 68,643224,[src_5_51_2867_3990_896_66_40000_0, src_5_51_2880_4005_900_86_375000_12500],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 60,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 48,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 53,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 57,514579,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514579,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_27 mWidY_27 mDeg_27 where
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
end Book_27

private theorem small_27 : pricesS2 target book_27 mWidY_27 33 = true := by decide +kernel

theorem count_27 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_27.fee book_27.ordinateCredit book_27.seedCredit mDeg_27 book_27.seedMass mWidY_27)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_27.catalogue small_27 (by decide) F Crt P loH hiH noPole res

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

def book_28 : Book := ⟨131440039307637133, 11121, 5000000000000, 1490000000000⟩
abbrev mWidY_28 : ℕ := 7480
abbrev mDeg_28 : ℕ := 900

namespace Book_28
private abbrev T := Tail env 2370 2426 target book_28 mWidY_28 mDeg_28
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_28 mWidY_28 mDeg_28 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_28 mWidY_28 mDeg_28 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_28 mWidY_28 mDeg_28 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_28) (mWidY := mWidY_28) (g := mDeg_28) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_28 mWidY_28 mDeg_28 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_28 mWidY_28 mDeg_28 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_28) (mWidY := mWidY_28) (g := mDeg_28) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 329,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,330,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 387,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,388,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 491,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,492,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 194,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 210,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,211,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 247,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,248,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 108,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 43) (join (PL ⟨45,51,17,5,44,some 44,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨45,51,17,5,45,some 122,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5)))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 72,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,73,some 84,514579,[src_4_73_2810_3910_879_88_36000_0, src_4_73_2810_3910_879_112_300000_11111],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 86,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨52,57,19,5,87,some 88,643224,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 54) (join (PL ⟨58,63,20,3,55,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 55,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 51,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,52,some 68,643224,[src_5_51_2867_3990_896_66_40000_0, src_5_51_2880_4005_900_86_375000_12500],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 60,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 48,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 53,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 57,514579,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514579,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_28 mWidY_28 mDeg_28 where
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
end Book_28

private theorem small_28 : pricesS2 target book_28 mWidY_28 33 = true := by decide +kernel

theorem count_28 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_28.fee book_28.ordinateCredit book_28.seedCredit mDeg_28 book_28.seedMass mWidY_28)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_28.catalogue small_28 (by decide) F Crt P loH hiH noPole res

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

def book_29 : Book := ⟨130673095667759853, 11161, 5000000000000, 1490000000000⟩
abbrev mWidY_29 : ℕ := 7520
abbrev mDeg_29 : ℕ := 900

namespace Book_29
private abbrev T := Tail env 2370 2426 target book_29 mWidY_29 mDeg_29
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_29 mWidY_29 mDeg_29 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_29 mWidY_29 mDeg_29 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_29 mWidY_29 mDeg_29 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_29) (mWidY := mWidY_29) (g := mDeg_29) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_29 mWidY_29 mDeg_29 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_29 mWidY_29 mDeg_29 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_29) (mWidY := mWidY_29) (g := mDeg_29) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 331,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,332,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 40) (join (PL ⟨34,37,15,6,41,some 390,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,391,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 494,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,495,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 194,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 211,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,212,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 249,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,250,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 108,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 122,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 47) (join (PL ⟨52,57,19,4,48,some 48,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,49,some 83,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,84,some 84,514579,[src_4_83_2810_3910_873_99_36000_0, src_4_83_2867_3990_896_126_375000_13888],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 86,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨52,57,19,5,87,some 88,643224,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 46) (join (PL ⟨58,63,20,4,47,some 55,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 51,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,52,some 68,643224,[src_5_51_2867_3990_896_66_40000_0, src_5_51_2880_4005_900_86_375000_12500],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 60,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 48,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,49,some 53,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,54,some 57,514579,[src_4_53_2582_3592_805_74_375000_8928, src_4_53_2848_3963_890_58_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,58,some 58,514579,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_29 mWidY_29 mDeg_29 where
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
end Book_29

private theorem small_29 : pricesS2 target book_29 mWidY_29 33 = true := by decide +kernel

theorem count_29 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_29.fee book_29.ordinateCredit book_29.seedCredit mDeg_29 book_29.seedMass mWidY_29)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_29.catalogue small_29 (by decide) F Crt P loH hiH noPole res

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

def book_30 : Book := ⟨129906152027882573, 11201, 5000000000000, 1490000000000⟩
abbrev mWidY_30 : ℕ := 7560
abbrev mDeg_30 : ℕ := 900

namespace Book_30
private abbrev T := Tail env 2370 2426 target book_30 mWidY_30 mDeg_30
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_30 mWidY_30 mDeg_30 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_30 mWidY_30 mDeg_30 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_30 mWidY_30 mDeg_30 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_30) (mWidY := mWidY_30) (g := mDeg_30) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_30 mWidY_30 mDeg_30 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_30 mWidY_30 mDeg_30 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_30) (mWidY := mWidY_30) (g := mDeg_30) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 333,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,334,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 392,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,393,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 497,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,498,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 194,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 213,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,214,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 250,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,251,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 49) (join (PL ⟨45,51,17,4,50,some 50,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨45,51,17,4,51,some 108,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4)))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 122,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 83,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (join (PL ⟨52,57,19,4,84,some 84,514579,[src_4_83_2810_3910_873_99_36000_0, src_4_83_2867_3990_896_126_375000_13888],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4)))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 87,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨52,57,19,5,88,some 88,643224,[src_5_85_2880_4005_900_112_42000_0, src_5_85_2880_4005_900_133_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5)))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 55,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,56,some 66,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,43,some 59,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨58,63,20,5,60,some 68,643224,[src_5_59_2848_3963_890_75_36000_0, src_5_59_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 53) (join (PL ⟨64,900,21,3,54,some 54,385934,[src_3_53_2563_3566_805_69_375000_8928, src_3_53_2848_3963_896_48_32000_0],.surface⟩) (join (PL ⟨64,900,21,3,55,some 60,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3)))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 45) (join (PL ⟨64,900,21,4,46,some 46,514579,[src_4_45_2582_3592_811_59_375000_8928, src_4_45_2848_3963_890_42_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,47,some 51,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 55,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 58,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4)))))
theorem catalogue : Catalogue book_30 mWidY_30 mDeg_30 where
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
end Book_30

private theorem small_30 : pricesS2 target book_30 mWidY_30 33 = true := by decide +kernel

theorem count_30 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_30.fee book_30.ordinateCredit book_30.seedCredit mDeg_30 book_30.seedMass mWidY_30)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_30.catalogue small_30 (by decide) F Crt P loH hiH noPole res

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

def book_31 : Book := ⟨129139208388005293, 11241, 5000000000000, 1490000000000⟩
abbrev mWidY_31 : ℕ := 7600
abbrev mDeg_31 : ℕ := 900

namespace Book_31
private abbrev T := Tail env 2370 2426 target book_31 mWidY_31 mDeg_31
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_31 mWidY_31 mDeg_31 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_31 mWidY_31 mDeg_31 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_31 mWidY_31 mDeg_31 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_31) (mWidY := mWidY_31) (g := mDeg_31) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_31 mWidY_31 mDeg_31 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_31 mWidY_31 mDeg_31 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_31) (mWidY := mWidY_31) (g := mDeg_31) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 335,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,336,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 394,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,395,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 500,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,501,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 194,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 44) (join (PL ⟨38,44,16,5,45,some 214,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,215,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 252,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,253,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 108,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 122,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 84,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 88,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 56,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514579,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 41) (join (PL ⟨58,63,20,5,42,some 42,643224,[src_5_41_2848_3963_890_65_375000_13888, src_5_41_2880_4005_900_50_42000_0],.marked⟩) (join (PL ⟨58,63,20,5,43,some 59,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨58,63,20,5,60,some 68,643224,[src_5_59_2848_3963_890_75_36000_0, src_5_59_2848_3963_890_98_300000_11111],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5))))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 60,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 46) (join (PL ⟨64,900,21,4,47,some 51,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 55,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 58,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))
theorem catalogue : Catalogue book_31 mWidY_31 mDeg_31 where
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
end Book_31

private theorem small_31 : pricesS2 target book_31 mWidY_31 33 = true := by decide +kernel

theorem count_31 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_31.fee book_31.ordinateCredit book_31.seedCredit mDeg_31 book_31.seedMass mWidY_31)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_31.catalogue small_31 (by decide) F Crt P loH hiH noPole res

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

def book_32 : Book := ⟨128372264748128013, 11281, 5000000000000, 1490000000000⟩
abbrev mWidY_32 : ℕ := 7640
abbrev mDeg_32 : ℕ := 900

namespace Book_32
private abbrev T := Tail env 2370 2426 target book_32 mWidY_32 mDeg_32
private theorem PL (b : Row env 2370 2426)
    (ok : b.check target book_32 mWidY_32 mDeg_32 := by decide +kernel)
    (wt : b.weight ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 b.graph := by decide)
    (fr : Koala6978.Band78.OrdinaryRouteS2.Free b.method := by decide) :
    Done env 2370 2426 target book_32 mWidY_32 mDeg_32 (Koala6978.Band78.OrdinaryRouteS2.region b) := plain b ok wt fr
private theorem LF (r : Koala6978.Band78.OrdinaryRouteS2.Region) (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (wt loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk r.gradeLo r.graph (r.content - r.graph) r.lowSeed wt loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : wt ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 r.graph := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < r.gradeLo := by decide)
    (h4 : 2 * r.graph - 1 < r.gradeLo - (r.content - r.graph) := by decide) (h5 : r.graph ≤ r.content := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) :
    Done env 2370 2426 target book_32 mWidY_32 mDeg_32 r :=
  power_rect_bank (env := env) (first := 2370) (last := 2426) (target := target) (m := book_32) (mWidY := mWidY_32) (g := mDeg_32) r bk rk fB wt loS shS h1 h2 cert h3 h4 h5 h6 h7 h8 h9
private theorem O2 (e0 e1 c a s0 s1 : ℕ)
    (h1 : 2 ≤ a := by decide) (h2 : a ≤ 7 := by decide) (h3 : 1 ≤ s1 := by decide) (h4 : s1 ≤ 55 := by decide)
    (h5 : order2Check book_32 mWidY_32 mDeg_32 e0 c a s1 = true := by decide +kernel) :
    Done env 2370 2426 target book_32 mWidY_32 mDeg_32 ⟨e0, e1, c, a, s0, some s1⟩ :=
  o2_seg (m := book_32) (mWidY := mWidY_32) (g := mDeg_32) (eLo := e0) (eHi := e1) (ct := c) (a := a) (sLo := s0) (sHi := s1) h1 h2 h3 h4 h5
private theorem L0 {e0 e1 c a s0 : ℕ} (bk : P1_7.Bank) (rk : P3_7_1.BankOK bk) (loS shS : ℕ) {ends : List ℕ}
    (cert : PhysicalWindow.Cover (Koala6978.Band2429.RectPower.Positive (Koala6978.Band78.RectPowerS2.entryOfBank bk e0 a (c - a) s0 (a * 128645 - 1) loS shS)) 2426 2370 ends)
    (fB : Research6966.TerminalBanks.inside bk.shape env := by unfold Research6966.TerminalBanks.inside; decide)
    (h1 : a * 128645 - 1 ≤ Koala6978.Band78.OrdinaryRouteS2.baseline 2426 a := by decide)
    (h2 : loS + shS ≤ bk.shape.U := by decide) (h3 : 0 < e0 := by decide)
    (h4 : 2 * a - 1 < e0 - (c - a) := by decide) (h5 : a ≤ c := by decide)
    (h6 : bk.shape.B * (131071 - 2370) ≤ bk.shape.m * 179613 := by decide) (h7 : bk.shape.J < 131071 - 2426 := by decide)
    (h8 : bk.shape.m * 179613 < K1.p := by decide) (h9 : 0 < bk.shape.m * 179613 := by decide) : T e0 e1 c a s0 :=
  LF ⟨e0,e1,c,a,s0,none⟩ bk rk (a * 128645 - 1) loS shS cert fB h1 h2 h3 h4 h5 h6 h7 h8 h9
private theorem b34_1 : T 34 37 15 1 0 := join (PL ⟨34,37,15,1,0,some 142,128644,[],.affine⟩) (L0 Leaves.lbank_34_1 Leaves.lbank_34_1_ok 384000 16000 Leaves.lf_34_1)
private theorem b34_2 : T 34 37 15 2 0 := join (O2 34 37 15 2 0 55) (join (PL ⟨34,37,15,2,56,some 180,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_34_2 Leaves.lbank_34_2_ok 384000 16000 Leaves.lf_34_2))
private theorem b34_3 : T 34 37 15 3 0 := join (O2 34 37 15 3 0 55) (join (PL ⟨34,37,15,3,56,some 242,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_34_3 Leaves.lbank_34_3_ok 384000 16000 Leaves.lf_34_3))
private theorem b34_4 : T 34 37 15 4 0 := join (O2 34 37 15 4 0 51) (join (PL ⟨34,37,15,4,52,some 308,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_34_4 Leaves.lbank_34_4_ok 360000 40000 Leaves.lf_34_4))
private theorem b34_5 : T 34 37 15 5 0 := join (O2 34 37 15 5 0 45) (join (PL ⟨34,37,15,5,46,some 337,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨34,37,15,5,338,some 406,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_34_5 Leaves.lbank_34_5_ok 360000 40000 Leaves.lf_34_5)))
private theorem b34_6 : T 34 37 15 6 0 := join (O2 34 37 15 6 0 41) (join (PL ⟨34,37,15,6,42,some 397,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨34,37,15,6,398,some 634,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_34_6 Leaves.lbank_34_6_ok 360000 40000 Leaves.lf_34_6)))
private theorem b34_7 : T 34 37 15 7 0 := join (O2 34 37 15 7 0 37) (join (PL ⟨34,37,15,7,38,some 503,900514,[src_7_35_2770_3852_855_113_375000_0, src_7_37_2880_4005_900_84_55000_0],.marked⟩) (join (PL ⟨34,37,15,7,504,some 1012,900514,[src_7_479_2872_3997_885_244_375000_28846, src_7_489_2935_4082_890_234_70000_0],.marked⟩) (L0 Leaves.lbank_34_7 Leaves.lbank_34_7_ok 320000 80000 Leaves.lf_34_7)))
private theorem b38_1 : T 38 44 16 1 0 := join (PL ⟨38,44,16,1,0,some 112,128644,[],.affine⟩) (L0 Leaves.lbank_38_1 Leaves.lbank_38_1_ok 384000 16000 Leaves.lf_38_1)
private theorem b38_2 : T 38 44 16 2 0 := join (O2 38 44 16 2 0 55) (join (PL ⟨38,44,16,2,56,some 130,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_38_2 Leaves.lbank_38_2_ok 384000 16000 Leaves.lf_38_2))
private theorem b38_3 : T 38 44 16 3 0 := join (O2 38 44 16 3 0 55) (join (PL ⟨38,44,16,3,56,some 156,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_38_3 Leaves.lbank_38_3_ok 384000 16000 Leaves.lf_38_3))
private theorem b38_4 : T 38 44 16 4 0 := join (O2 38 44 16 4 0 50) (join (PL ⟨38,44,16,4,51,some 194,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_38_4 Leaves.lbank_38_4_ok 384000 16000 Leaves.lf_38_4))
private theorem b38_5 : T 38 44 16 5 0 := join (O2 38 44 16 5 0 45) (join (PL ⟨38,44,16,5,46,some 215,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (join (PL ⟨38,44,16,5,216,some 234,643224,[src_5_153_2440_3391_759_151_375000_12500, src_5_153_2880_4005_887_155_42000_0],.marked⟩) (L0 Leaves.lbank_38_5 Leaves.lbank_38_5_ok 360000 40000 Leaves.lf_38_5)))
private theorem b38_6 : T 38 44 16 6 0 := join (O2 38 44 16 6 0 40) (join (PL ⟨38,44,16,6,41,some 254,771869,[src_6_37_2880_4005_900_68_55000_0, src_6_41_2880_4005_887_93_375000_0],.marked⟩) (join (PL ⟨38,44,16,6,255,some 278,771869,[src_6_153_2385_3314_743_149_375000_12500, src_6_153_2770_3852_855_152_42000_0],.marked⟩) (L0 Leaves.lbank_38_6 Leaves.lbank_38_6_ok 360000 40000 Leaves.lf_38_6)))
private theorem b45_1 : T 45 51 17 1 0 := join (PL ⟨45,51,17,1,0,some 86,128644,[],.affine⟩) (L0 Leaves.lbank_45_1 Leaves.lbank_45_1_ok 384000 16000 Leaves.lf_45_1)
private theorem b45_2 : T 45 51 17 2 0 := join (O2 45 51 17 2 0 55) (join (PL ⟨45,51,17,2,56,some 92,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.marked⟩) (L0 Leaves.lbank_45_2 Leaves.lbank_45_2_ok 384000 16000 Leaves.lf_45_2))
private theorem b45_3 : T 45 51 17 3 0 := join (O2 45 51 17 3 0 55) (join (PL ⟨45,51,17,3,56,some 98,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_45_3 Leaves.lbank_45_3_ok 384000 16000 Leaves.lf_45_3))
private theorem b45_4 : T 45 51 17 4 0 := join (O2 45 51 17 4 0 50) (join (PL ⟨45,51,17,4,51,some 108,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.marked⟩) (L0 Leaves.lbank_45_4 Leaves.lbank_45_4_ok 384000 16000 Leaves.lf_45_4))
private theorem b45_5 : T 45 51 17 5 0 := join (O2 45 51 17 5 0 44) (join (PL ⟨45,51,17,5,45,some 122,643224,[src_5_45_2825_3928_884_73_375000_12500, src_5_45_2880_4005_900_57_42000_0],.marked⟩) (L0 Leaves.lbank_45_5 Leaves.lbank_45_5_ok 384000 16000 Leaves.lf_45_5))
private theorem b52_1 : T 52 57 19 1 0 := join (PL ⟨52,57,19,1,0,some 76,128644,[],.affine⟩) (L0 Leaves.lbank_52_1 Leaves.lbank_52_1_ok 384000 16000 Leaves.lf_52_1)
private theorem b52_2 : T 52 57 19 2 0 := join (O2 52 57 19 2 0 55) (join (PL ⟨52,57,19,2,56,some 78,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_52_2 Leaves.lbank_52_2_ok 384000 16000 Leaves.lf_52_2))
private theorem b52_3 : T 52 57 19 3 0 := join (O2 52 57 19 3 0 55) (join (PL ⟨52,57,19,3,56,some 80,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.marked⟩) (L0 Leaves.lbank_52_3 Leaves.lbank_52_3_ok 384000 16000 Leaves.lf_52_3))
private theorem b52_4 : T 52 57 19 4 0 := join (O2 52 57 19 4 0 48) (join (PL ⟨52,57,19,4,49,some 84,514579,[src_4_49_2582_3592_811_67_375000_8928, src_4_49_2848_3963_884_50_36000_0],.marked⟩) (L0 Leaves.lbank_52_4 Leaves.lbank_52_4_ok 384000 16000 Leaves.lf_52_4))
private theorem b52_5 : T 52 57 19 5 0 := join (O2 52 57 19 5 0 42) (join (PL ⟨52,57,19,5,43,some 88,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (L0 Leaves.lbank_52_5 Leaves.lbank_52_5_ok 384000 16000 Leaves.lf_52_5))
private theorem b58_1 : T 58 63 20 1 0 := join (PL ⟨58,63,20,1,0,some 70,128644,[],.affine⟩) (L0 Leaves.lbank_58_1 Leaves.lbank_58_1_ok 384000 16000 Leaves.lf_58_1)
private theorem b58_2 : T 58 63 20 2 0 := join (O2 58 63 20 2 0 55) (join (PL ⟨58,63,20,2,56,some 70,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_58_2 Leaves.lbank_58_2_ok 384000 16000 Leaves.lf_58_2))
private theorem b58_3 : T 58 63 20 3 0 := join (O2 58 63 20 3 0 55) (join (PL ⟨58,63,20,3,56,some 66,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_58_3 Leaves.lbank_58_3_ok 384000 16000 Leaves.lf_58_3))
private theorem b58_4 : T 58 63 20 4 0 := join (O2 58 63 20 4 0 47) (join (PL ⟨58,63,20,4,48,some 56,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨58,63,20,4,57,some 66,514579,[src_4_57_2848_3963_890_65_36000_0, src_4_57_2867_3990_896_90_300000_11111],.marked⟩) (L0 Leaves.lbank_58_4 Leaves.lbank_58_4_ok 384000 16000 Leaves.lf_58_4)))
private theorem b58_5 : T 58 63 20 5 0 := join (O2 58 63 20 5 0 42) (join (PL ⟨58,63,20,5,43,some 60,643224,[src_5_43_2825_3928_884_53_42000_0, src_5_43_2825_3928_884_69_375000_12500],.marked⟩) (join (PL ⟨58,63,20,5,61,some 68,643224,[src_5_61_2848_3963_890_101_300000_11111, src_5_61_2848_3963_896_78_36000_0],.marked⟩) (L0 Leaves.lbank_58_5 Leaves.lbank_58_5_ok 384000 16000 Leaves.lf_58_5)))
private theorem b64_1 : T 64 900 21 1 0 := join (PL ⟨64,900,21,1,0,some 66,128644,[],.affine⟩) (L0 Leaves.lbank_64_1 Leaves.lbank_64_1_ok 384000 16000 Leaves.lf_64_1)
private theorem b64_2 : T 64 900 21 2 0 := join (O2 64 900 21 2 0 55) (join (PL ⟨64,900,21,2,56,some 66,257289,[src_2_55_2715_3775_852_43_30000_0, src_2_55_2880_4005_900_77_300000_10000],.surface⟩) (L0 Leaves.lbank_64_2 Leaves.lbank_64_2_ok 384000 16000 Leaves.lf_64_2))
private theorem b64_3 : T 64 900 21 3 0 := join (O2 64 900 21 3 0 54) (join (PL ⟨64,900,21,3,55,some 60,385934,[src_3_55_2582_3592_805_73_375000_8928, src_3_55_2772_3857_868_51_32000_0],.surface⟩) (L0 Leaves.lbank_64_3 Leaves.lbank_64_3_ok 384000 16000 Leaves.lf_64_3))
private theorem b64_4 : T 64 900 21 4 0 := join (O2 64 900 21 4 0 46) (join (PL ⟨64,900,21,4,47,some 51,514579,[src_4_47_2544_3539_794_62_375000_8928, src_4_47_2829_3937_885_46_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,52,some 55,514579,[src_4_51_2487_3460_783_68_375000_8928, src_4_51_2848_3963_884_54_36000_0],.surface⟩) (join (PL ⟨64,900,21,4,56,some 58,514579,[src_4_55_2468_3433_771_74_375000_8928, src_4_55_2867_3990_896_62_36000_0],.surface⟩) (L0 Leaves.lbank_64_4 Leaves.lbank_64_4_ok 384000 16000 Leaves.lf_64_4))))
theorem catalogue : Catalogue book_32 mWidY_32 mDeg_32 where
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
end Book_32

private theorem small_32 : pricesS2 target book_32 mWidY_32 33 = true := by decide +kernel

theorem count_32 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (P : Packet F Crt env book_32.fee book_32.ordinateCredit book_32.seedCredit mDeg_32 book_32.seedMass mWidY_32)
    (loH : 2370 ≤ M.overhead.toNat) (hiH : M.overhead.toNat ≤ 2426)
    (noPole : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (res : ∀ z ∈ Γ, MarkResidues D (M.label z) (F.scalar z)) :
    Γ.card ≤ 274794713974911639 :=
  count_catalogue Book_32.catalogue small_32 (by decide) F Crt P loH hiH noPole res

end
end Koala6978.Mid80.Books
