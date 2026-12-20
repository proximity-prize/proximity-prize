import ProximityPrize.SubmissionLower.Menu7049
import ProximityPrize.SubmissionLower.Main7049G1
import ProximityPrize.SubmissionLower.Main7049G10
import ProximityPrize.SubmissionLower.Main7049G11
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G13
import ProximityPrize.SubmissionLower.Main7049G14
import ProximityPrize.SubmissionLower.Main7049G15
import ProximityPrize.SubmissionLower.Main7049G16
import ProximityPrize.SubmissionLower.Main7049G17
import ProximityPrize.SubmissionLower.Main7049G18
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G20
import ProximityPrize.SubmissionLower.Main7049G21
import ProximityPrize.SubmissionLower.Main7049G22
import ProximityPrize.SubmissionLower.Main7049G23
import ProximityPrize.SubmissionLower.Main7049G24
import ProximityPrize.SubmissionLower.Main7049G25
import ProximityPrize.SubmissionLower.Main7049G3
import ProximityPrize.SubmissionLower.Main7049G4
import ProximityPrize.SubmissionLower.Main7049G5
import ProximityPrize.SubmissionLower.Main7049G6
import ProximityPrize.SubmissionLower.Main7049G7
import ProximityPrize.SubmissionLower.Main7049G8
import ProximityPrize.SubmissionLower.Main7049G9

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank3350
def W0 : WindowCert := ⟨3350,3429,![⟨244,332,107,107,51,2,138460⟩, ⟨244,332,107,107,51,2,138460⟩, ⟨244,332,107,107,51,2,138460⟩, ⟨405,550,182,182,87,4,3230⟩, ⟨244,332,107,107,51,2,138460⟩, ⟨217,295,96,96,45,1,104546⟩, ⟨269,366,119,119,56,3,104023⟩, ⟨319,434,141,141,66,5,169308⟩, ⟨392,533,174,174,82,8,186202⟩, ⟨362,492,162,162,77,2,2402⟩],⟨46,63,19,19,8,2,93⟩,⟨46,63,19,19,8,2,93⟩,0,0,0,⟨46,266,86,86,40,2,93⟩,⟨46,266,86,86,40,2,93⟩,⟨46,266,86,86,40,2,93⟩,false⟩
private theorem valid3 : rowCheck 3350 3429 1 ⟨405,550,182,182,87,4,3230⟩ := ordinary (l:=1) (lo:=3350) (hi:=3429) dat405_550_182_87 sav550_182_87_4_3230 (by decide +kernel)
private theorem valid4 : rowCheck 3350 3429 1 ⟨244,332,107,107,51,2,138460⟩ := ordinary (l:=1) (lo:=3350) (hi:=3429) dat244_332_107_51 sav332_107_51_2_138460 (by decide +kernel)
private theorem valid5 : rowCheck 3350 3429 1 ⟨217,295,96,96,45,1,104546⟩ := ordinary (l:=1) (lo:=3350) (hi:=3429) dat217_295_96_45 sav295_96_45_1_104546 (by decide +kernel)
private theorem valid6 : rowCheck 3350 3429 1 ⟨269,366,119,119,56,3,104023⟩ := ordinary (l:=1) (lo:=3350) (hi:=3429) dat269_366_119_56 sav366_119_56_3_104023 (by decide +kernel)
private theorem valid7 : rowCheck 3350 3429 1 ⟨319,434,141,141,66,5,169308⟩ := ordinary (l:=1) (lo:=3350) (hi:=3429) dat319_434_141_66 sav434_141_66_5_169308 (by decide +kernel)
private theorem valid8 : rowCheck 3350 3429 1 ⟨392,533,174,174,82,8,186202⟩ := ordinary (l:=1) (lo:=3350) (hi:=3429) dat392_533_174_82 sav533_174_82_8_186202 (by decide +kernel)
private theorem valid9 : rowCheck 3350 3429 1 ⟨362,492,162,162,77,2,2402⟩ := ordinary (l:=1) (lo:=3350) (hi:=3429) dat362_492_162_77 sav492_162_77_2_2402 (by decide +kernel)
private theorem valid10 : rowCheck 3350 3429 2 ⟨46,63,19,19,8,2,93⟩ := ordinary (l:=2) (lo:=3350) (hi:=3429) dat46_63_19_8 sav63_19_8_2_93 (by decide +kernel)
theorem checked : windowCheck W0 := by
  refine ⟨by decide,by decide,by decide,?_,valid10⟩
  intro i
  fin_cases i
  · exact valid4
  · exact valid4
  · exact valid4
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
theorem probe0 : Probe.ready W0 ⟨⟨194,264,85,85,40,88,177⟩,6⟩ := ⟨paired (lo:=3350) (hi:=3429) dat194_264_85_40 sav264_85_40_6_25000 sav264_85_40_88_177 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨168,229,73,73,34,76,153⟩,4⟩ := ⟨paired (lo:=3350) (hi:=3429) dat168_229_73_34 sav229_73_34_4_25000 sav229_73_34_76_153 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨140,191,61,61,28,63,127⟩,2⟩ := ⟨paired (lo:=3350) (hi:=3429) dat140_191_61_28 sav191_61_28_2_25000 sav191_61_28_63_127 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨193,263,84,84,38,64,194⟩,14⟩ := ⟨paired (lo:=3350) (hi:=3429) dat193_263_84_38 sav263_84_38_14_25000 sav263_84_38_64_194 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨140,191,60,60,27,46,140⟩,7⟩ := ⟨paired (lo:=3350) (hi:=3429) dat140_191_60_27 sav191_60_27_7_25000 sav191_60_27_46_140 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨115,157,49,49,22,38,116⟩,4⟩ := ⟨paired (lo:=3350) (hi:=3429) dat115_157_49_22 sav157_49_22_4_25000 sav157_49_22_38_116 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨185,252,80,80,35,52,211⟩,20⟩ := ⟨paired (lo:=3350) (hi:=3429) dat185_252_80_35 sav252_80_35_20_25000 sav252_80_35_52_211 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨153,208,65,65,30,41,167⟩,14⟩ := ⟨paired (lo:=3350) (hi:=3429) dat153_208_65_30 sav208_65_30_14_25000 sav208_65_30_41_167 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨112,152,48,48,22,29,119⟩,7⟩ := ⟨paired (lo:=3350) (hi:=3429) dat112_152_48_22 sav152_48_22_7_25000 sav152_48_22_29_119 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨195,266,84,84,38,53,215⟩,22⟩ := ⟨paired (lo:=3350) (hi:=3429) dat195_266_84_38 sav266_84_38_22_25000 sav266_84_38_53_215 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨117,160,49,49,23,28,144⟩,11⟩ := ⟨paired (lo:=3350) (hi:=3429) dat117_160_49_23 sav160_49_23_11_25000 sav160_49_23_28_144 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨97,132,41,41,19,21,109⟩,7⟩ := ⟨paired (lo:=3350) (hi:=3429) dat97_132_41_19 sav132_41_19_7_25000 sav132_41_19_21_109 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨87,119,36,36,17,20,104⟩,5⟩ := ⟨paired (lo:=3350) (hi:=3429) dat87_119_36_17 sav119_36_17_5_25000 sav119_36_17_20_104 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨195,266,84,84,38,46,234⟩,29⟩ := ⟨paired (lo:=3350) (hi:=3429) dat195_266_84_38 sav266_84_38_29_25000 sav266_84_38_46_234 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨181,248,75,75,28,38,233⟩,28⟩ := ⟨paired (lo:=3350) (hi:=3429) dat181_248_75_28 sav248_75_28_28_25000 sav248_75_28_38_233 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨129,176,54,54,24,27,167⟩,17⟩ := ⟨paired (lo:=3350) (hi:=3429) dat129_176_54_24 sav176_54_24_17_25000 sav176_54_24_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨98,134,40,40,18,20,125⟩,9⟩ := ⟨paired (lo:=3350) (hi:=3429) dat98_134_40_18 sav134_40_18_9_25000 sav134_40_18_20_125 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨108,147,45,45,20,19,139⟩,14⟩ := ⟨paired (lo:=3350) (hi:=3429) dat108_147_45_20 sav147_45_20_14_25000 sav147_45_20_19_139 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨97,133,40,40,19,18,132⟩,11⟩ := ⟨paired (lo:=3350) (hi:=3429) dat97_133_40_19 sav133_40_19_11_25000 sav133_40_19_18_132 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨89,122,37,37,17,16,118⟩,9⟩ := ⟨paired (lo:=3350) (hi:=3429) dat89_122_37_17 sav122_37_17_9_25000 sav122_37_17_16_118 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨193,264,82,82,37,35,251⟩,40⟩ := ⟨paired (lo:=3350) (hi:=3429) dat193_264_82_37 sav264_82_37_40_25000 sav264_82_37_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨120,164,50,50,22,20,167⟩,20⟩ := ⟨paired (lo:=3350) (hi:=3429) dat120_164_50_22 sav164_50_22_20_25000 sav164_50_22_20_167 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨101,138,42,42,18,17,143⟩,14⟩ := ⟨paired (lo:=3350) (hi:=3429) dat101_138_42_18 sav138_42_18_14_25000 sav138_42_18_17_143 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨90,123,38,38,17,15,127⟩,11⟩ := ⟨paired (lo:=3350) (hi:=3429) dat90_123_38_17 sav123_38_17_11_25000 sav123_38_17_15_127 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨195,266,82,82,37,31,255⟩,45⟩ := ⟨paired (lo:=3350) (hi:=3429) dat195_266_82_37 sav266_82_37_45_25000 sav266_82_37_31_255 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨109,149,44,44,17,17,161⟩,17⟩ := ⟨paired (lo:=3350) (hi:=3429) dat109_149_44_17 sav149_44_17_17_25000 sav149_44_17_17_161 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨95,130,40,40,17,14,134⟩,14⟩ := ⟨paired (lo:=3350) (hi:=3429) dat95_130_40_17 sav130_40_17_14_25000 sav130_40_17_14_134 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨86,117,36,36,16,13,125⟩,11⟩ := ⟨paired (lo:=3350) (hi:=3429) dat86_117_36_16 sav117_36_16_11_25000 sav117_36_16_13_125 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨91,124,37,37,14,12,142⟩,14⟩ := ⟨paired (lo:=3350) (hi:=3429) dat91_124_37_14 sav124_37_14_14_25000 sav124_37_14_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨78,107,32,32,13,8,125⟩,13⟩ := ⟨paired (lo:=3350) (hi:=3429) dat78_107_32_13 sav107_32_13_13_25000 sav107_32_13_8_125 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨69,94,28,28,11,6,118⟩,11⟩ := ⟨paired (lo:=3350) (hi:=3429) dat69_94_28_11 sav94_28_11_11_25000 sav94_28_11_6_118 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨65,89,26,26,11,5,118⟩,11⟩ := ⟨paired (lo:=3350) (hi:=3429) dat65_89_26_11 sav89_26_11_11_25000 sav89_26_11_5_118 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨62,85,25,25,11,5,137⟩,11⟩ := ⟨paired (lo:=3350) (hi:=3429) dat62_85_25_11 sav85_25_11_11_25000 sav85_25_11_5_137 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨63,86,25,25,11,5,155⟩,12⟩ := ⟨paired (lo:=3350) (hi:=3429) dat63_86_25_11 sav86_25_11_12_25000 sav86_25_11_5_155 (by decide +kernel),by decide +kernel⟩
end Bank3350

end Koala7049
