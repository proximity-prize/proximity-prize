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
import ProximityPrize.SubmissionLower.Main7049G16
import ProximityPrize.SubmissionLower.Main7049G17
import ProximityPrize.SubmissionLower.Main7049G24
import ProximityPrize.SubmissionLower.Main7049G25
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
private def e1761x0 : Device := ⟨⟨120,164,48,48,22,26,1427⟩,250000,22⟩
private theorem he1761x0 : proved 1761 2030 e1761x0 := paired (lo:=1761) (hi:=2030) dat120_164_48_22 sav164_48_22_22_250000 sav164_48_22_26_1427 (by decide +kernel)
private def e1761x1 : Device := ⟨⟨129,177,52,52,23,29,717⟩,204069,23⟩
private theorem he1761x1 : proved 1761 2030 e1761x1 := paired (lo:=1761) (hi:=2030) dat129_177_52_23 sav177_52_23_23_204069 sav177_52_23_29_717 (by decide +kernel)
private def e1761x2 : Device := ⟨⟨91,124,39,39,18,8,140⟩,137,2⟩
private theorem he1761x2 : proved 1761 2030 e1761x2 := paired (lo:=1761) (hi:=2030) dat91_124_39_18 sav124_39_18_2_137 sav124_39_18_8_140 (by decide +kernel)
private def e1761x3 : Device := ⟨⟨86,118,36,36,17,6,134⟩,137,2⟩
private theorem he1761x3 : proved 1761 2030 e1761x3 := paired (lo:=1761) (hi:=2030) dat86_118_36_17 sav118_36_17_2_137 sav118_36_17_6_134 (by decide +kernel)
private def e1761x4 : Device := ⟨⟨78,106,34,34,16,5,134⟩,137,2⟩
private theorem he1761x4 : proved 1761 2030 e1761x4 := paired (lo:=1761) (hi:=2030) dat78_106_34_16 sav106_34_16_2_137 sav106_34_16_5_134 (by decide +kernel)
private def e1761x5 : Device := ⟨⟨75,102,32,32,15,4,130⟩,137,2⟩
private theorem he1761x5 : proved 1761 2030 e1761x5 := paired (lo:=1761) (hi:=2030) dat75_102_32_15 sav102_32_15_2_137 sav102_32_15_4_130 (by decide +kernel)
private def e1761x6 : Device := ⟨⟨69,94,29,29,14,3,145⟩,137,2⟩
private theorem he1761x6 : proved 1761 2030 e1761x6 := paired (lo:=1761) (hi:=2030) dat69_94_29_14 sav94_29_14_2_137 sav94_29_14_3_145 (by decide +kernel)
private def e1761x7 : Device := ⟨⟨66,90,27,27,13,2,146⟩,137,2⟩
private theorem he1761x7 : proved 1761 2030 e1761x7 := paired (lo:=1761) (hi:=2030) dat66_90_27_13 sav90_27_13_2_137 sav90_27_13_2_146 (by decide +kernel)
private def e1761x8 : Device := ⟨⟨60,82,25,25,12,1,151⟩,137,2⟩
private theorem he1761x8 : proved 1761 2030 e1761x8 := paired (lo:=1761) (hi:=2030) dat60_82_25_12 sav82_25_12_2_137 sav82_25_12_1_151 (by decide +kernel)
private def e1761x9 : Device := ⟨⟨129,177,52,52,23,29,717⟩,203752,23⟩
private theorem he1761x9 : proved 1761 2030 e1761x9 := paired (lo:=1761) (hi:=2030) dat129_177_52_23 sav177_52_23_23_203752 sav177_52_23_29_717 (by decide +kernel)
private def e1761x10 : Device := ⟨⟨129,177,52,52,24,28,716⟩,65772,24⟩
private theorem he1761x10 : proved 1761 2030 e1761x10 := paired (lo:=1761) (hi:=2030) dat129_177_52_24 sav177_52_24_24_65772 sav177_52_24_28_716 (by decide +kernel)
private def e1761x11 : Device := ⟨⟨88,120,37,37,17,12,130⟩,287,2⟩
private theorem he1761x11 : proved 1761 2030 e1761x11 := paired (lo:=1761) (hi:=2030) dat88_120_37_17 sav120_37_17_2_287 sav120_37_17_12_130 (by decide +kernel)
private def e1761x12 : Device := ⟨⟨75,102,32,32,15,7,124⟩,191,1⟩
private theorem he1761x12 : proved 1761 2030 e1761x12 := paired (lo:=1761) (hi:=2030) dat75_102_32_15 sav102_32_15_1_191 sav102_32_15_7_124 (by decide +kernel)
private def e1761x13 : Device := ⟨⟨66,90,28,28,13,4,120⟩,191,1⟩
private theorem he1761x13 : proved 1761 2030 e1761x13 := paired (lo:=1761) (hi:=2030) dat66_90_28_13 sav90_28_13_1_191 sav90_28_13_4_120 (by decide +kernel)
private def e1761x14 : Device := ⟨⟨59,80,25,25,12,2,122⟩,191,1⟩
private theorem he1761x14 : proved 1761 2030 e1761x14 := paired (lo:=1761) (hi:=2030) dat59_80_25_12 sav80_25_12_1_191 sav80_25_12_2_122 (by decide +kernel)
private def e1761x15 : Device := ⟨⟨55,75,23,23,11,1,124⟩,191,1⟩
private theorem he1761x15 : proved 1761 2030 e1761x15 := paired (lo:=1761) (hi:=2030) dat55_75_23_11 sav75_23_11_1_191 sav75_23_11_1_124 (by decide +kernel)
private def e1761x16 : Device := ⟨⟨50,68,21,21,10,0,136⟩,191,1⟩
private theorem he1761x16 : proved 1761 2030 e1761x16 := paired (lo:=1761) (hi:=2030) dat50_68_21_10 sav68_21_10_1_191 sav68_21_10_0_136 (by decide +kernel)
private def e1761x17 : Device := ⟨⟨129,177,52,52,24,28,716⟩,65456,24⟩
private theorem he1761x17 : proved 1761 2030 e1761x17 := paired (lo:=1761) (hi:=2030) dat129_177_52_24 sav177_52_24_24_65456 sav177_52_24_28_716 (by decide +kernel)
private def e1761x18 : Device := ⟨⟨129,177,52,52,23,29,742⟩,19823,23⟩
private theorem he1761x18 : proved 1761 2030 e1761x18 := paired (lo:=1761) (hi:=2030) dat129_177_52_23 sav177_52_23_23_19823 sav177_52_23_29_742 (by decide +kernel)
private def e1761x19 : Device := ⟨⟨88,120,37,37,17,14,117⟩,345,1⟩
private theorem he1761x19 : proved 1761 2030 e1761x19 := paired (lo:=1761) (hi:=2030) dat88_120_37_17 sav120_37_17_1_345 sav120_37_17_14_117 (by decide +kernel)
private def e1761x20 : Device := ⟨⟨72,98,31,31,14,7,106⟩,345,1⟩
private theorem he1761x20 : proved 1761 2030 e1761x20 := paired (lo:=1761) (hi:=2030) dat72_98_31_14 sav98_31_14_1_345 sav98_31_14_7_106 (by decide +kernel)
private def e1761x21 : Device := ⟨⟨61,83,26,26,12,3,103⟩,172,0⟩
private theorem he1761x21 : proved 1761 2030 e1761x21 := paired (lo:=1761) (hi:=2030) dat61_83_26_12 sav83_26_12_0_172 sav83_26_12_3_103 (by decide +kernel)
private def e1761x22 : Device := ⟨⟨55,75,23,23,11,2,125⟩,172,0⟩
private theorem he1761x22 : proved 1761 2030 e1761x22 := paired (lo:=1761) (hi:=2030) dat55_75_23_11 sav75_23_11_0_172 sav75_23_11_2_125 (by decide +kernel)
private def e1761x23 : Device := ⟨⟨50,68,21,21,10,1,148⟩,172,0⟩
private theorem he1761x23 : proved 1761 2030 e1761x23 := paired (lo:=1761) (hi:=2030) dat50_68_21_10 sav68_21_10_0_172 sav68_21_10_1_148 (by decide +kernel)
private def e1761x24 : Device := ⟨⟨50,68,21,21,10,0,93⟩,172,0⟩
private theorem he1761x24 : proved 1761 2030 e1761x24 := paired (lo:=1761) (hi:=2030) dat50_68_21_10 sav68_21_10_0_172 sav68_21_10_0_93 (by decide +kernel)
private def e1761x25 : Device := ⟨⟨46,63,19,19,9,0,159⟩,172,0⟩
private theorem he1761x25 : proved 1761 2030 e1761x25 := paired (lo:=1761) (hi:=2030) dat46_63_19_9 sav63_19_9_0_172 sav63_19_9_0_159 (by decide +kernel)

private theorem band1761_7_2_45 : Slab 1761 2030 7 2 1 1 45 42710000000000000 :=
  slab_of (h:=((22239795,6364420,2935339,6378690),14270)) (D:=24) (s:=e1761x0) (ss:=[])
    (a':=1) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he1761x0, (by simp)⟩) (by decide +kernel)

private theorem band1761_7_2_95 : Slab 1761 2030 7 2 1 46 95 42710000000000000 :=
  slab_of (h:=((12004014,3453072,1538682,3460242),7170)) (D:=24) (s:=e1761x8) (ss:=[e1761x7, e1761x6, e1761x5, e1761x4, e1761x3, e1761x2, e1761x9])
    (a':=46) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he1761x8, (List.forall_mem_cons.mpr ⟨he1761x7, (List.forall_mem_cons.mpr ⟨he1761x6, (List.forall_mem_cons.mpr ⟨he1761x5, (List.forall_mem_cons.mpr ⟨he1761x4, (List.forall_mem_cons.mpr ⟨he1761x3, (List.forall_mem_cons.mpr ⟨he1761x2, (List.forall_mem_cons.mpr ⟨he1761x9, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band1761_7_2_172 : Slab 1761 2030 7 2 1 96 172 42710000000000000 :=
  slab_of (h:=((11987272,3448256,1600260,3455416),7160)) (D:=24) (s:=e1761x16) (ss:=[e1761x15, e1761x15, e1761x14, e1761x13, e1761x12, e1761x11, e1761x17])
    (a':=96) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he1761x16, (List.forall_mem_cons.mpr ⟨he1761x15, (List.forall_mem_cons.mpr ⟨he1761x15, (List.forall_mem_cons.mpr ⟨he1761x14, (List.forall_mem_cons.mpr ⟨he1761x13, (List.forall_mem_cons.mpr ⟨he1761x12, (List.forall_mem_cons.mpr ⟨he1761x11, (List.forall_mem_cons.mpr ⟨he1761x17, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

private theorem band1761_7_2_255 : Slab 1761 2030 7 2 1 173 255 42710000000000000 :=
  slab_of (h:=((12422564,3573472,1592332,3580892),7420)) (D:=24) (s:=e1761x25) (ss:=[e1761x24, e1761x23, e1761x22, e1761x21, e1761x20, e1761x19, e1761x18])
    (a':=173) le_rfl (by unfold roof Koala7014.Bezout4Cap.Chamber4; decide)
    (List.forall_mem_cons.mpr ⟨he1761x25, (List.forall_mem_cons.mpr ⟨he1761x24, (List.forall_mem_cons.mpr ⟨he1761x23, (List.forall_mem_cons.mpr ⟨he1761x22, (List.forall_mem_cons.mpr ⟨he1761x21, (List.forall_mem_cons.mpr ⟨he1761x20, (List.forall_mem_cons.mpr ⟨he1761x19, (List.forall_mem_cons.mpr ⟨he1761x18, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide +kernel)

theorem band1761_7_2 : Slab 1761 2030 7 2 1 1 255 42710000000000000 :=
  (Slab.join band1761_7_2_45 (Slab.join band1761_7_2_95 (Slab.join band1761_7_2_172 band1761_7_2_255)))

end Koala7049.Lift
