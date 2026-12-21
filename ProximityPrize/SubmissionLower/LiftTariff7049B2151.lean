import ProximityPrize.SubmissionLower.LiftFact7049G1
import ProximityPrize.SubmissionLower.LiftFact7049G10
import ProximityPrize.SubmissionLower.LiftFact7049G11
import ProximityPrize.SubmissionLower.LiftFact7049G12
import ProximityPrize.SubmissionLower.LiftFact7049G13
import ProximityPrize.SubmissionLower.LiftFact7049G14
import ProximityPrize.SubmissionLower.LiftFact7049G15
import ProximityPrize.SubmissionLower.LiftFact7049G2
import ProximityPrize.SubmissionLower.LiftFact7049G3
import ProximityPrize.SubmissionLower.LiftFact7049G4
import ProximityPrize.SubmissionLower.LiftFact7049G5
import ProximityPrize.SubmissionLower.LiftFact7049G6
import ProximityPrize.SubmissionLower.LiftFact7049G7
import ProximityPrize.SubmissionLower.Main7049G10
import ProximityPrize.SubmissionLower.Main7049G11
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G14
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G7
import ProximityPrize.SubmissionLower.Slab7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049.Lift
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7039.Projection (Device proved)
open Koala7049.Facts
private def e2151x0 : Device := ⟨⟨122,167,48,48,21,27,667⟩,250000,21⟩
private theorem he2151x0 : proved 2031 2340 e2151x0 := paired (lo:=2031) (hi:=2340) dat122_167_48_21 sav167_48_21_21_250000 sav167_48_21_27_667 (by decide +kernel)
private def e2151x1 : Device := ⟨⟨127,174,51,51,22,29,531⟩,225727,22⟩
private theorem he2151x1 : proved 2031 2340 e2151x1 := paired (lo:=2031) (hi:=2340) dat127_174_51_22 sav174_51_22_22_225727 sav174_51_22_29_531 (by decide +kernel)
private def e2151x2 : Device := ⟨⟨81,110,35,35,16,8,159⟩,122,2⟩
private theorem he2151x2 : proved 2031 2340 e2151x2 := paired (lo:=2031) (hi:=2340) dat81_110_35_16 sav110_35_16_2_122 sav110_35_16_8_159 (by decide +kernel)
private def e2151x3 : Device := ⟨⟨74,101,31,31,14,6,161⟩,122,2⟩
private theorem he2151x3 : proved 2031 2340 e2151x3 := paired (lo:=2031) (hi:=2340) dat74_101_31_14 sav101_31_14_2_122 sav101_31_14_6_161 (by decide +kernel)
private def e2151x4 : Device := ⟨⟨72,98,31,31,14,5,139⟩,122,2⟩
private theorem he2151x4 : proved 2031 2340 e2151x4 := paired (lo:=2031) (hi:=2340) dat72_98_31_14 sav98_31_14_2_122 sav98_31_14_5_139 (by decide +kernel)
private def e2151x5 : Device := ⟨⟨66,90,28,28,13,3,123⟩,122,2⟩
private theorem he2151x5 : proved 2031 2340 e2151x5 := paired (lo:=2031) (hi:=2340) dat66_90_28_13 sav90_28_13_2_122 sav90_28_13_3_123 (by decide +kernel)
private def e2151x6 : Device := ⟨⟨61,83,26,26,12,2,123⟩,122,2⟩
private theorem he2151x6 : proved 2031 2340 e2151x6 := paired (lo:=2031) (hi:=2340) dat61_83_26_12 sav83_26_12_2_122 sav83_26_12_2_123 (by decide +kernel)
private def e2151x7 : Device := ⟨⟨58,79,24,24,11,2,166⟩,122,2⟩
private theorem he2151x7 : proved 2031 2340 e2151x7 := paired (lo:=2031) (hi:=2340) dat58_79_24_11 sav79_24_11_2_122 sav79_24_11_2_166 (by decide +kernel)
private def e2151x8 : Device := ⟨⟨56,76,23,23,11,1,138⟩,122,2⟩
private theorem he2151x8 : proved 2031 2340 e2151x8 := paired (lo:=2031) (hi:=2340) dat56_76_23_11 sav76_23_11_2_122 sav76_23_11_1_138 (by decide +kernel)
private def e2151x9 : Device := ⟨⟨129,177,52,52,23,29,499⟩,70465,23⟩
private theorem he2151x9 : proved 2031 2340 e2151x9 := paired (lo:=2031) (hi:=2340) dat129_177_52_23 sav177_52_23_23_70465 sav177_52_23_29_499 (by decide +kernel)
private def e2151x10 : Device := ⟨⟨81,110,35,35,16,11,117⟩,269,2⟩
private theorem he2151x10 : proved 2031 2340 e2151x10 := paired (lo:=2031) (hi:=2340) dat81_110_35_16 sav110_35_16_2_269 sav110_35_16_11_117 (by decide +kernel)
private def e2151x11 : Device := ⟨⟨69,94,29,29,13,8,143⟩,179,1⟩
private theorem he2151x11 : proved 2031 2340 e2151x11 := paired (lo:=2031) (hi:=2340) dat69_94_29_13 sav94_29_13_1_179 sav94_29_13_8_143 (by decide +kernel)
private def e2151x12 : Device := ⟨⟨60,82,25,25,11,4,122⟩,179,1⟩
private theorem he2151x12 : proved 2031 2340 e2151x12 := paired (lo:=2031) (hi:=2340) dat60_82_25_11 sav82_25_11_1_179 sav82_25_11_4_122 (by decide +kernel)
private def e2151x13 : Device := ⟨⟨57,78,24,24,11,3,115⟩,179,1⟩
private theorem he2151x13 : proved 2031 2340 e2151x13 := paired (lo:=2031) (hi:=2340) dat57_78_24_11 sav78_24_11_1_179 sav78_24_11_3_115 (by decide +kernel)
private def e2151x14 : Device := ⟨⟨52,71,22,22,10,2,130⟩,179,1⟩
private theorem he2151x14 : proved 2031 2340 e2151x14 := paired (lo:=2031) (hi:=2340) dat52_71_22_10 sav71_22_10_1_179 sav71_22_10_2_130 (by decide +kernel)
private def e2151x15 : Device := ⟨⟨49,67,20,20,9,1,132⟩,179,1⟩
private theorem he2151x15 : proved 2031 2340 e2151x15 := paired (lo:=2031) (hi:=2340) dat49_67_20_9 sav67_20_9_1_179 sav67_20_9_1_132 (by decide +kernel)
private def e2151x16 : Device := ⟨⟨46,63,19,19,9,0,108⟩,179,1⟩
private theorem he2151x16 : proved 2031 2340 e2151x16 := paired (lo:=2031) (hi:=2340) dat46_63_19_9 sav63_19_9_1_179 sav63_19_9_0_108 (by decide +kernel)
private def e2151x17 : Device := ⟨⟨129,177,52,52,23,29,509⟩,19695,23⟩
private theorem he2151x17 : proved 2031 2340 e2151x17 := paired (lo:=2031) (hi:=2340) dat129_177_52_23 sav177_52_23_23_19695 sav177_52_23_29_509 (by decide +kernel)
private def e2151x18 : Device := ⟨⟨81,110,35,35,16,15,121⟩,331,1⟩
private theorem he2151x18 : proved 2031 2340 e2151x18 := paired (lo:=2031) (hi:=2340) dat81_110_35_16 sav110_35_16_1_331 sav110_35_16_15_121 (by decide +kernel)
private def e2151x19 : Device := ⟨⟨66,90,27,27,12,7,111⟩,331,1⟩
private theorem he2151x19 : proved 2031 2340 e2151x19 := paired (lo:=2031) (hi:=2340) dat66_90_27_12 sav90_27_12_1_331 sav90_27_12_7_111 (by decide +kernel)
private def e2151x20 : Device := ⟨⟨57,78,24,24,11,4,107⟩,165,0⟩
private theorem he2151x20 : proved 2031 2340 e2151x20 := paired (lo:=2031) (hi:=2340) dat57_78_24_11 sav78_24_11_0_165 sav78_24_11_4_107 (by decide +kernel)
private def e2151x21 : Device := ⟨⟨51,70,21,21,10,2,104⟩,165,0⟩
private theorem he2151x21 : proved 2031 2340 e2151x21 := paired (lo:=2031) (hi:=2340) dat51_70_21_10 sav70_21_10_0_165 sav70_21_10_2_104 (by decide +kernel)
private def e2151x22 : Device := ⟨⟨46,63,19,19,9,1,114⟩,165,0⟩
private theorem he2151x22 : proved 2031 2340 e2151x22 := paired (lo:=2031) (hi:=2340) dat46_63_19_9 sav63_19_9_0_165 sav63_19_9_1_114 (by decide +kernel)
private def e2151x23 : Device := ⟨⟨44,60,18,18,9,0,90⟩,165,0⟩
private theorem he2151x23 : proved 2031 2340 e2151x23 := paired (lo:=2031) (hi:=2340) dat44_60_18_9 sav60_18_9_0_165 sav60_18_9_0_90 (by decide +kernel)
private def e2151x24 : Device := ⟨⟨129,177,52,52,23,29,510⟩,17704,23⟩
private theorem he2151x24 : proved 2031 2340 e2151x24 := paired (lo:=2031) (hi:=2340) dat129_177_52_23 sav177_52_23_23_17704 sav177_52_23_29_510 (by decide +kernel)

private theorem band2151_8_3_40 : Slab 2031 2340 8 3 1 1 40 53060000000000000 :=
  slab_of (h:=((10692010,3093546,1312656,3100216),6670)) (D:=39) (s:=e2151x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2151x0, (by simp)⟩) (by decide +kernel)

private theorem band2151_8_3_89 : Slab 2031 2340 8 3 1 41 89 53060000000000000 :=
  slab_of (h:=((8842743,2604555,1092267,2609865),5310)) (D:=39) (s:=e2151x8) (ss:=[e2151x7, e2151x6, e2151x5, e2151x4, e2151x3, e2151x2, e2151x1])
    (a':=41) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2151x8, (List.forall_mem_cons.mpr ⟨he2151x7, (List.forall_mem_cons.mpr ⟨he2151x6, (List.forall_mem_cons.mpr ⟨he2151x5, (List.forall_mem_cons.mpr ⟨he2151x4, (List.forall_mem_cons.mpr ⟨he2151x3, (List.forall_mem_cons.mpr ⟨he2151x2, (List.forall_mem_cons.mpr ⟨he2151x1, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2151_8_3_165 : Slab 2031 2340 8 3 1 90 165 53060000000000000 :=
  slab_of (h:=((8443080,2492006,1070854,2496996),4990)) (D:=39) (s:=e2151x16) (ss:=[e2151x15, e2151x14, e2151x13, e2151x12, e2151x11, e2151x10, e2151x9])
    (a':=90) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2151x16, (List.forall_mem_cons.mpr ⟨he2151x15, (List.forall_mem_cons.mpr ⟨he2151x14, (List.forall_mem_cons.mpr ⟨he2151x13, (List.forall_mem_cons.mpr ⟨he2151x12, (List.forall_mem_cons.mpr ⟨he2151x11, (List.forall_mem_cons.mpr ⟨he2151x10, (List.forall_mem_cons.mpr ⟨he2151x9, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band2151_8_3_331 : Slab 2031 2340 8 3 1 166 331 53060000000000000 :=
  slab_of (h:=((8629200,2546940,1094460,2552040),5100)) (D:=39) (s:=e2151x23) (ss:=[e2151x23, e2151x22, e2151x21, e2151x20, e2151x19, e2151x18, e2151x24])
    (a':=166) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he2151x23, (List.forall_mem_cons.mpr ⟨he2151x23, (List.forall_mem_cons.mpr ⟨he2151x22, (List.forall_mem_cons.mpr ⟨he2151x21, (List.forall_mem_cons.mpr ⟨he2151x20, (List.forall_mem_cons.mpr ⟨he2151x19, (List.forall_mem_cons.mpr ⟨he2151x18, (List.forall_mem_cons.mpr ⟨he2151x24, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band2151_8_3 : Slab 2031 2340 8 3 1 1 331 53060000000000000 :=
  (Slab.join band2151_8_3_40 (Slab.join band2151_8_3_89 (Slab.join band2151_8_3_165 band2151_8_3_331)))

end Koala7049.Lift
