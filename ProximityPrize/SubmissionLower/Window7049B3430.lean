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
namespace Bank3430
def W0 : WindowCert := ⟨3430,3509,![⟨245,333,108,108,51,2,106760⟩, ⟨245,333,108,108,51,2,106760⟩, ⟨245,333,108,108,51,2,106760⟩, ⟨405,550,182,182,87,4,3380⟩, ⟨245,333,108,108,51,2,106760⟩, ⟨218,297,96,96,45,1,106760⟩, ⟨270,367,120,120,57,3,154297⟩, ⟨322,438,142,142,67,5,251307⟩, ⟨397,540,176,176,83,8,203023⟩, ⟨376,511,168,168,79,2,2402⟩],⟨44,60,18,18,8,2,96⟩,⟨44,60,18,18,8,2,96⟩,0,0,0,⟨44,266,86,86,40,2,96⟩,⟨44,266,86,86,40,2,96⟩,⟨44,266,86,86,40,2,96⟩,false⟩
private theorem valid3 : rowCheck 3430 3509 1 ⟨405,550,182,182,87,4,3380⟩ := ordinary (l:=1) (lo:=3430) (hi:=3509) dat405_550_182_87 sav550_182_87_4_3380 (by decide +kernel)
private theorem valid4 : rowCheck 3430 3509 1 ⟨245,333,108,108,51,2,106760⟩ := ordinary (l:=1) (lo:=3430) (hi:=3509) dat245_333_108_51 sav333_108_51_2_106760 (by decide +kernel)
private theorem valid5 : rowCheck 3430 3509 1 ⟨218,297,96,96,45,1,106760⟩ := ordinary (l:=1) (lo:=3430) (hi:=3509) dat218_297_96_45 sav297_96_45_1_106760 (by decide +kernel)
private theorem valid6 : rowCheck 3430 3509 1 ⟨270,367,120,120,57,3,154297⟩ := ordinary (l:=1) (lo:=3430) (hi:=3509) dat270_367_120_57 sav367_120_57_3_154297 (by decide +kernel)
private theorem valid7 : rowCheck 3430 3509 1 ⟨322,438,142,142,67,5,251307⟩ := ordinary (l:=1) (lo:=3430) (hi:=3509) dat322_438_142_67 sav438_142_67_5_251307 (by decide +kernel)
private theorem valid8 : rowCheck 3430 3509 1 ⟨397,540,176,176,83,8,203023⟩ := ordinary (l:=1) (lo:=3430) (hi:=3509) dat397_540_176_83 sav540_176_83_8_203023 (by decide +kernel)
private theorem valid9 : rowCheck 3430 3509 1 ⟨376,511,168,168,79,2,2402⟩ := ordinary (l:=1) (lo:=3430) (hi:=3509) dat376_511_168_79 sav511_168_79_2_2402 (by decide +kernel)
private theorem valid10 : rowCheck 3430 3509 2 ⟨44,60,18,18,8,2,96⟩ := ordinary (l:=2) (lo:=3430) (hi:=3509) dat44_60_18_8 sav60_18_8_2_96 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨194,264,85,85,40,88,177⟩,6⟩ := ⟨paired (lo:=3430) (hi:=3509) dat194_264_85_40 sav264_85_40_6_25000 sav264_85_40_88_177 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨168,228,73,73,34,77,155⟩,4⟩ := ⟨paired (lo:=3430) (hi:=3509) dat168_228_73_34 sav228_73_34_4_25000 sav228_73_34_77_155 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨139,189,61,61,28,62,125⟩,2⟩ := ⟨paired (lo:=3430) (hi:=3509) dat139_189_61_28 sav189_61_28_2_25000 sav189_61_28_62_125 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨193,263,84,84,39,63,191⟩,14⟩ := ⟨paired (lo:=3430) (hi:=3509) dat193_263_84_39 sav263_84_39_14_25000 sav263_84_39_63_191 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨139,189,60,60,27,46,140⟩,7⟩ := ⟨paired (lo:=3430) (hi:=3509) dat139_189_60_27 sav189_60_27_7_25000 sav189_60_27_46_140 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨113,154,49,49,23,37,113⟩,4⟩ := ⟨paired (lo:=3430) (hi:=3509) dat113_154_49_23 sav154_49_23_4_25000 sav154_49_23_37_113 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨179,244,77,77,35,48,195⟩,19⟩ := ⟨paired (lo:=3430) (hi:=3509) dat179_244_77_35 sav244_77_35_19_25000 sav244_77_35_48_195 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨137,187,57,57,26,38,155⟩,11⟩ := ⟨paired (lo:=3430) (hi:=3509) dat137_187_57_26 sav187_57_26_11_25000 sav187_57_26_38_155 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨112,153,47,47,21,31,127⟩,7⟩ := ⟨paired (lo:=3430) (hi:=3509) dat112_153_47_21 sav153_47_21_7_25000 sav153_47_21_31_127 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨195,266,84,84,38,53,215⟩,22⟩ := ⟨paired (lo:=3430) (hi:=3509) dat195_266_84_38 sav266_84_38_22_25000 sav266_84_38_53_215 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨148,202,63,63,28,34,174⟩,18⟩ := ⟨paired (lo:=3430) (hi:=3509) dat148_202_63_28 sav202_63_28_18_25000 sav202_63_28_34_174 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨116,158,49,49,22,27,139⟩,11⟩ := ⟨paired (lo:=3430) (hi:=3509) dat116_158_49_22 sav158_49_22_11_25000 sav158_49_22_27_139 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨98,134,40,40,18,23,119⟩,7⟩ := ⟨paired (lo:=3430) (hi:=3509) dat98_134_40_18 sav134_40_18_7_25000 sav134_40_18_23_119 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨195,266,84,84,38,46,234⟩,29⟩ := ⟨paired (lo:=3430) (hi:=3509) dat195_266_84_38 sav266_84_38_29_25000 sav266_84_38_46_234 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨181,248,74,74,28,39,239⟩,28⟩ := ⟨paired (lo:=3430) (hi:=3509) dat181_248_74_28 sav248_74_28_28_25000 sav248_74_28_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨128,175,54,54,24,26,161⟩,17⟩ := ⟨paired (lo:=3430) (hi:=3509) dat128_175_54_24 sav175_54_24_17_25000 sav175_54_24_26_161 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨96,131,40,40,18,19,119⟩,9⟩ := ⟨paired (lo:=3430) (hi:=3509) dat96_131_40_18 sav131_40_18_9_25000 sav131_40_18_19_119 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨111,152,46,46,20,21,153⟩,15⟩ := ⟨paired (lo:=3430) (hi:=3509) dat111_152_46_20 sav152_46_20_15_25000 sav152_46_20_21_153 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨96,131,40,40,18,17,125⟩,11⟩ := ⟨paired (lo:=3430) (hi:=3509) dat96_131_40_18 sav131_40_18_11_25000 sav131_40_18_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨88,120,37,37,17,15,111⟩,9⟩ := ⟨paired (lo:=3430) (hi:=3509) dat88_120_37_17 sav120_37_17_9_25000 sav120_37_17_15_111 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨193,264,82,82,37,35,251⟩,40⟩ := ⟨paired (lo:=3430) (hi:=3509) dat193_264_82_37 sav264_82_37_40_25000 sav264_82_37_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨107,146,44,44,17,16,152⟩,17⟩ := ⟨paired (lo:=3430) (hi:=3509) dat107_146_44_17 sav146_44_17_17_25000 sav146_44_17_16_152 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨95,130,39,39,17,15,143⟩,14⟩ := ⟨paired (lo:=3430) (hi:=3509) dat95_130_39_17 sav130_39_17_14_25000 sav130_39_17_15_143 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨86,117,35,35,16,13,125⟩,11⟩ := ⟨paired (lo:=3430) (hi:=3509) dat86_117_35_16 sav117_35_16_11_25000 sav117_35_16_13_125 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨91,125,37,37,15,12,142⟩,15⟩ := ⟨paired (lo:=3430) (hi:=3509) dat91_125_37_15 sav125_37_15_15_25000 sav125_37_15_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨87,119,36,36,15,11,131⟩,14⟩ := ⟨paired (lo:=3430) (hi:=3509) dat87_119_36_15 sav119_36_15_14_25000 sav119_36_15_11_131 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨79,108,31,31,13,9,139⟩,13⟩ := ⟨paired (lo:=3430) (hi:=3509) dat79_108_31_13 sav108_31_13_13_25000 sav108_31_13_9_139 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨70,96,28,28,12,6,118⟩,12⟩ := ⟨paired (lo:=3430) (hi:=3509) dat70_96_28_12 sav96_28_12_12_25000 sav96_28_12_6_118 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨62,85,25,25,10,5,119⟩,10⟩ := ⟨paired (lo:=3430) (hi:=3509) dat62_85_25_10 sav85_25_10_10_25000 sav85_25_10_5_119 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨68,93,27,27,12,5,137⟩,14⟩ := ⟨paired (lo:=3430) (hi:=3509) dat68_93_27_12 sav93_27_12_14_25000 sav93_27_12_5_137 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨67,92,26,26,11,5,155⟩,14⟩ := ⟨paired (lo:=3430) (hi:=3509) dat67_92_26_11 sav92_26_11_14_25000 sav92_26_11_5_155 (by decide +kernel),by decide +kernel⟩
end Bank3430

end Koala7049
