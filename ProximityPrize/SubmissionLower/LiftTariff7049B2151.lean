import ProximityPrize.SubmissionLower.Slab7049
import ProximityPrize.SubmissionLower.LiftFact7049G1
import ProximityPrize.SubmissionLower.LiftFact7049G2
import ProximityPrize.SubmissionLower.LiftFact7049G3
import ProximityPrize.SubmissionLower.LiftFact7049G4
import ProximityPrize.SubmissionLower.LiftFact7049G5
import ProximityPrize.SubmissionLower.LiftFact7049G6
import ProximityPrize.SubmissionLower.LiftFact7049G7
import ProximityPrize.SubmissionLower.Main7049G11
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G17
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G7

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049.Lift
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7039.Projection (Device proved)
open Koala7049.Facts
private def e2151x0 : Device := ⟨⟨121,166,48,48,21,27,512⟩,250000,21⟩
private theorem he2151x0 : proved 2151 2340 e2151x0 := paired (lo:=2151) (hi:=2340) dat121_166_48_21 sav166_48_21_21_250000 sav166_48_21_27_512 (by decide +kernel)
private def e2151x1 : Device := ⟨⟨53,72,22,22,10,1,128⟩,122,2⟩
private theorem he2151x1 : proved 2151 2340 e2151x1 := paired (lo:=2151) (hi:=2340) dat53_72_22_10 sav72_22_10_2_122 sav72_22_10_1_128 (by decide +kernel)
private def e2151x2 : Device := ⟨⟨56,76,23,23,10,2,157⟩,122,2⟩
private theorem he2151x2 : proved 2151 2340 e2151x2 := paired (lo:=2151) (hi:=2340) dat56_76_23_10 sav76_23_10_2_122 sav76_23_10_2_157 (by decide +kernel)
private def e2151x3 : Device := ⟨⟨59,80,25,25,11,2,115⟩,122,2⟩
private theorem he2151x3 : proved 2151 2340 e2151x3 := paired (lo:=2151) (hi:=2340) dat59_80_25_11 sav80_25_11_2_122 sav80_25_11_2_115 (by decide +kernel)
private def e2151x4 : Device := ⟨⟨63,86,27,27,12,3,117⟩,122,2⟩
private theorem he2151x4 : proved 2151 2340 e2151x4 := paired (lo:=2151) (hi:=2340) dat63_86_27_12 sav86_27_12_2_122 sav86_27_12_3_117 (by decide +kernel)
private def e2151x5 : Device := ⟨⟨69,94,29,29,13,5,138⟩,122,2⟩
private theorem he2151x5 : proved 2151 2340 e2151x5 := paired (lo:=2151) (hi:=2340) dat69_94_29_13 sav94_29_13_2_122 sav94_29_13_5_138 (by decide +kernel)
private def e2151x6 : Device := ⟨⟨74,101,31,31,14,6,136⟩,122,2⟩
private theorem he2151x6 : proved 2151 2340 e2151x6 := paired (lo:=2151) (hi:=2340) dat74_101_31_14 sav101_31_14_2_122 sav101_31_14_6_136 (by decide +kernel)
private def e2151x7 : Device := ⟨⟨81,110,35,35,16,8,138⟩,122,2⟩
private theorem he2151x7 : proved 2151 2340 e2151x7 := paired (lo:=2151) (hi:=2340) dat81_110_35_16 sav110_35_16_2_122 sav110_35_16_8_138 (by decide +kernel)
private def e2151x8 : Device := ⟨⟨127,174,51,51,22,29,438⟩,225727,22⟩
private theorem he2151x8 : proved 2151 2340 e2151x8 := paired (lo:=2151) (hi:=2340) dat127_174_51_22 sav174_51_22_22_225727 sav174_51_22_29_438 (by decide +kernel)
private def e2151x9 : Device := ⟨⟨44,60,18,18,8,0,101⟩,179,1⟩
private theorem he2151x9 : proved 2151 2340 e2151x9 := paired (lo:=2151) (hi:=2340) dat44_60_18_8 sav60_18_8_1_179 sav60_18_8_0_101 (by decide +kernel)
private def e2151x10 : Device := ⟨⟨47,64,19,19,8,1,129⟩,179,1⟩
private theorem he2151x10 : proved 2151 2340 e2151x10 := paired (lo:=2151) (hi:=2340) dat47_64_19_8 sav64_19_8_1_179 sav64_19_8_1_129 (by decide +kernel)
private def e2151x11 : Device := ⟨⟨50,68,21,21,9,2,125⟩,179,1⟩
private theorem he2151x11 : proved 2151 2340 e2151x11 := paired (lo:=2151) (hi:=2340) dat50_68_21_9 sav68_21_9_1_179 sav68_21_9_2_125 (by decide +kernel)
private def e2151x12 : Device := ⟨⟨55,75,23,23,10,3,108⟩,179,1⟩
private theorem he2151x12 : proved 2151 2340 e2151x12 := paired (lo:=2151) (hi:=2340) dat55_75_23_10 sav75_23_10_1_179 sav75_23_10_3_108 (by decide +kernel)
private def e2151x13 : Device := ⟨⟨60,82,25,25,11,4,100⟩,179,1⟩
private theorem he2151x13 : proved 2151 2340 e2151x13 := paired (lo:=2151) (hi:=2340) dat60_82_25_11 sav82_25_11_1_179 sav82_25_11_4_100 (by decide +kernel)
private def e2151x14 : Device := ⟨⟨69,94,29,29,13,8,119⟩,179,1⟩
private theorem he2151x14 : proved 2151 2340 e2151x14 := paired (lo:=2151) (hi:=2340) dat69_94_29_13 sav94_29_13_1_179 sav94_29_13_8_119 (by decide +kernel)
private def e2151x15 : Device := ⟨⟨81,110,35,35,16,11,105⟩,269,2⟩
private theorem he2151x15 : proved 2151 2340 e2151x15 := paired (lo:=2151) (hi:=2340) dat81_110_35_16 sav110_35_16_2_269 sav110_35_16_11_105 (by decide +kernel)
private def e2151x16 : Device := ⟨⟨129,177,52,52,23,29,420⟩,70465,23⟩
private theorem he2151x16 : proved 2151 2340 e2151x16 := paired (lo:=2151) (hi:=2340) dat129_177_52_23 sav177_52_23_23_70465 sav177_52_23_29_420 (by decide +kernel)
private def e2151x17 : Device := ⟨⟨38,52,15,15,7,0,184⟩,165,0⟩
private theorem he2151x17 : proved 2151 2340 e2151x17 := paired (lo:=2151) (hi:=2340) dat38_52_15_7 sav52_15_7_0_165 sav52_15_7_0_184 (by decide +kernel)
private def e2151x18 : Device := ⟨⟨41,56,16,16,7,0,108⟩,165,0⟩
private theorem he2151x18 : proved 2151 2340 e2151x18 := paired (lo:=2151) (hi:=2340) dat41_56_16_7 sav56_16_7_0_165 sav56_16_7_0_108 (by decide +kernel)
private def e2151x19 : Device := ⟨⟨44,60,18,18,8,1,106⟩,165,0⟩
private theorem he2151x19 : proved 2151 2340 e2151x19 := paired (lo:=2151) (hi:=2340) dat44_60_18_8 sav60_18_8_0_165 sav60_18_8_1_106 (by decide +kernel)
private def e2151x20 : Device := ⟨⟨49,67,20,20,9,2,95⟩,165,0⟩
private theorem he2151x20 : proved 2151 2340 e2151x20 := paired (lo:=2151) (hi:=2340) dat49_67_20_9 sav67_20_9_0_165 sav67_20_9_2_95 (by decide +kernel)
private def e2151x21 : Device := ⟨⟨55,75,23,23,10,4,100⟩,165,0⟩
private theorem he2151x21 : proved 2151 2340 e2151x21 := paired (lo:=2151) (hi:=2340) dat55_75_23_10 sav75_23_10_0_165 sav75_23_10_4_100 (by decide +kernel)
private def e2151x22 : Device := ⟨⟨66,90,27,27,12,7,95⟩,331,1⟩
private theorem he2151x22 : proved 2151 2340 e2151x22 := paired (lo:=2151) (hi:=2340) dat66_90_27_12 sav90_27_12_1_331 sav90_27_12_7_95 (by decide +kernel)
private def e2151x23 : Device := ⟨⟨81,110,35,35,16,15,108⟩,331,1⟩
private theorem he2151x23 : proved 2151 2340 e2151x23 := paired (lo:=2151) (hi:=2340) dat81_110_35_16 sav110_35_16_1_331 sav110_35_16_15_108 (by decide +kernel)
private def e2151x24 : Device := ⟨⟨129,177,52,52,23,29,426⟩,19695,23⟩
private theorem he2151x24 : proved 2151 2340 e2151x24 := paired (lo:=2151) (hi:=2340) dat129_177_52_23 sav177_52_23_23_19695 sav177_52_23_29_426 (by decide +kernel)

private theorem band2151_8_3_40 : Slab 2151 2340 8 3 1 1 40 43090000000000000 :=
  slab_of (h:=((8161792,2374656,1007616,2379776),50000)) (D:=39) (s:=e2151x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2151x0, (by simp)⟩) (by decide +kernel)

private theorem band2151_8_3_89 : Slab 2151 2340 8 3 1 41 89 43090000000000000 :=
  slab_of (h:=((7294014,2148390,900966,2152770),50000)) (D:=39) (s:=e2151x1) (ss:=[e2151x2, e2151x3, e2151x4, e2151x5, e2151x6, e2151x7, e2151x8])
    (a':=41) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2151x1, (List.forall_mem_cons.mpr ⟨he2151x2, (List.forall_mem_cons.mpr ⟨he2151x3, (List.forall_mem_cons.mpr ⟨he2151x4, (List.forall_mem_cons.mpr ⟨he2151x5, (List.forall_mem_cons.mpr ⟨he2151x6, (List.forall_mem_cons.mpr ⟨he2151x7, (List.forall_mem_cons.mpr ⟨he2151x8, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2151_8_3_165 : Slab 2151 2340 8 3 1 90 165 43090000000000000 :=
  slab_of (h:=((7106400,2097480,901320,2101680),50000)) (D:=39) (s:=e2151x9) (ss:=[e2151x10, e2151x11, e2151x12, e2151x13, e2151x14, e2151x15, e2151x16])
    (a':=90) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2151x9, (List.forall_mem_cons.mpr ⟨he2151x10, (List.forall_mem_cons.mpr ⟨he2151x11, (List.forall_mem_cons.mpr ⟨he2151x12, (List.forall_mem_cons.mpr ⟨he2151x13, (List.forall_mem_cons.mpr ⟨he2151x14, (List.forall_mem_cons.mpr ⟨he2151x15, (List.forall_mem_cons.mpr ⟨he2151x16, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2151_8_3_315 : Slab 2151 2340 8 3 1 166 315 43090000000000000 :=
  slab_of (h:=((7207920,2127444,914196,2131704),50000)) (D:=39) (s:=e2151x17) (ss:=[e2151x18, e2151x19, e2151x20, e2151x21, e2151x22, e2151x23, e2151x24])
    (a':=166) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2151x17, (List.forall_mem_cons.mpr ⟨he2151x18, (List.forall_mem_cons.mpr ⟨he2151x19, (List.forall_mem_cons.mpr ⟨he2151x20, (List.forall_mem_cons.mpr ⟨he2151x21, (List.forall_mem_cons.mpr ⟨he2151x22, (List.forall_mem_cons.mpr ⟨he2151x23, (List.forall_mem_cons.mpr ⟨he2151x24, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2151_8_3 : Slab 2151 2340 8 3 1 1 315 43090000000000000 :=
  (Slab.join band2151_8_3_40 (Slab.join band2151_8_3_89 (Slab.join band2151_8_3_165 band2151_8_3_315)))

end Koala7049.Lift
