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
namespace Bank2601
def W0 : WindowCert := ⟨2601,2750,![⟨233,317,103,103,48,2,89570⟩, ⟨233,317,103,103,48,2,89570⟩, ⟨233,317,103,103,48,2,89570⟩, ⟨405,550,182,182,87,5,2570⟩, ⟨233,317,103,103,48,2,89570⟩, ⟨213,290,93,93,44,1,89570⟩, ⟨233,317,103,103,48,2,67750⟩, ⟨273,371,121,121,57,4,94663⟩, ⟨331,450,147,147,69,7,132836⟩, ⟨332,451,149,149,70,1,1599⟩],⟨60,82,25,25,11,3,117⟩,⟨60,82,25,25,11,3,117⟩,0,0,0,⟨60,247,79,79,36,3,117⟩,⟨60,247,79,79,36,3,117⟩,⟨60,247,79,79,36,3,117⟩,false⟩
private theorem valid3 : rowCheck 2601 2750 1 ⟨405,550,182,182,87,5,2570⟩ := ordinary (l:=1) (lo:=2601) (hi:=2750) dat405_550_182_87 sav550_182_87_5_2570 (by decide +kernel)
private theorem valid4 : rowCheck 2601 2750 1 ⟨233,317,103,103,48,2,89570⟩ := ordinary (l:=1) (lo:=2601) (hi:=2750) dat233_317_103_48 sav317_103_48_2_89570 (by decide +kernel)
private theorem valid5 : rowCheck 2601 2750 1 ⟨213,290,93,93,44,1,89570⟩ := ordinary (l:=1) (lo:=2601) (hi:=2750) dat213_290_93_44 sav290_93_44_1_89570 (by decide +kernel)
private theorem valid6 : rowCheck 2601 2750 1 ⟨233,317,103,103,48,2,67750⟩ := ordinary (l:=1) (lo:=2601) (hi:=2750) dat233_317_103_48 sav317_103_48_2_67750 (by decide +kernel)
private theorem valid7 : rowCheck 2601 2750 1 ⟨273,371,121,121,57,4,94663⟩ := ordinary (l:=1) (lo:=2601) (hi:=2750) dat273_371_121_57 sav371_121_57_4_94663 (by decide +kernel)
private theorem valid8 : rowCheck 2601 2750 1 ⟨331,450,147,147,69,7,132836⟩ := ordinary (l:=1) (lo:=2601) (hi:=2750) dat331_450_147_69 sav450_147_69_7_132836 (by decide +kernel)
private theorem valid9 : rowCheck 2601 2750 1 ⟨332,451,149,149,70,1,1599⟩ := ordinary (l:=1) (lo:=2601) (hi:=2750) dat332_451_149_70 sav451_149_70_1_1599 (by decide +kernel)
private theorem valid10 : rowCheck 2601 2750 2 ⟨60,82,25,25,11,3,117⟩ := ordinary (l:=2) (lo:=2601) (hi:=2750) dat60_82_25_11 sav82_25_11_3_117 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨171,233,75,75,34,78,157⟩,4⟩ := ⟨paired (lo:=2601) (hi:=2750) dat171_233_75_34 sav233_75_34_4_25000 sav233_75_34_78_157 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨159,216,70,70,33,71,143⟩,3⟩ := ⟨paired (lo:=2601) (hi:=2750) dat159_216_70_33 sav216_70_33_3_25000 sav216_70_33_71_143 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨148,202,64,64,30,69,139⟩,2⟩ := ⟨paired (lo:=2601) (hi:=2750) dat148_202_64_30 sav202_64_30_2_25000 sav202_64_30_69_139 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨180,245,78,78,36,58,176⟩,12⟩ := ⟨paired (lo:=2601) (hi:=2750) dat180_245_78_36 sav245_78_36_12_25000 sav245_78_36_58_176 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨145,198,63,63,29,47,143⟩,7⟩ := ⟨paired (lo:=2601) (hi:=2750) dat145_198_63_29 sav198_63_29_7_25000 sav198_63_29_47_143 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨123,168,53,53,24,40,122⟩,4⟩ := ⟨paired (lo:=2601) (hi:=2750) dat123_168_53_24 sav168_53_24_4_25000 sav168_53_24_40_122 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨181,246,78,78,36,48,195⟩,19⟩ := ⟨paired (lo:=2601) (hi:=2750) dat181_246_78_36 sav246_78_36_19_25000 sav246_78_36_48_195 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨131,178,56,56,26,35,143⟩,9⟩ := ⟨paired (lo:=2601) (hi:=2750) dat131_178_56_26 sav178_56_26_9_25000 sav178_56_26_35_143 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨109,148,46,46,22,29,119⟩,5⟩ := ⟨paired (lo:=2601) (hi:=2750) dat109_148_46_22 sav148_46_22_5_25000 sav148_46_22_29_119 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨180,246,77,77,35,42,214⟩,25⟩ := ⟨paired (lo:=2601) (hi:=2750) dat180_246_77_35 sav246_77_35_25_25000 sav246_77_35_42_214 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨137,187,58,58,26,31,159⟩,14⟩ := ⟨paired (lo:=2601) (hi:=2750) dat137_187_58_26 sav187_58_26_14_25000 sav187_58_26_31_159 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨105,143,45,45,21,23,119⟩,7⟩ := ⟨paired (lo:=2601) (hi:=2750) dat105_143_45_21 sav143_45_21_7_25000 sav143_45_21_23_119 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨178,243,76,76,35,37,227⟩,30⟩ := ⟨paired (lo:=2601) (hi:=2750) dat178_243_76_35 sav243_76_35_30_25000 sav243_76_35_37_227 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨135,184,57,57,26,27,167⟩,17⟩ := ⟨paired (lo:=2601) (hi:=2750) dat135_184_57_26 sav184_57_26_17_25000 sav184_57_26_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨105,143,44,44,20,22,137⟩,9⟩ := ⟨paired (lo:=2601) (hi:=2750) dat105_143_44_20 sav143_44_20_9_25000 sav143_44_20_22_137 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨181,247,78,78,35,38,233⟩,31⟩ := ⟨paired (lo:=2601) (hi:=2750) dat181_247_78_35 sav247_78_35_31_25000 sav247_78_35_38_233 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨105,143,44,44,20,18,132⟩,11⟩ := ⟨paired (lo:=2601) (hi:=2750) dat105_143_44_20 sav143_44_20_11_25000 sav143_44_20_18_132 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨98,133,41,41,19,18,132⟩,9⟩ := ⟨paired (lo:=2601) (hi:=2750) dat98_133_41_19 sav133_41_19_9_25000 sav133_41_19_18_132 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨90,123,38,38,17,16,117⟩,7⟩ := ⟨paired (lo:=2601) (hi:=2750) dat90_123_38_17 sav123_38_17_7_25000 sav123_38_17_16_117 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨181,247,78,78,35,34,244⟩,36⟩ := ⟨paired (lo:=2601) (hi:=2750) dat181_247_78_35 sav247_78_35_36_25000 sav247_78_35_34_244 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨102,139,43,43,19,17,143⟩,12⟩ := ⟨paired (lo:=2601) (hi:=2750) dat102_139_43_19 sav139_43_19_12_25000 sav139_43_19_17_143 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨100,137,41,41,19,17,143⟩,11⟩ := ⟨paired (lo:=2601) (hi:=2750) dat100_137_41_19 sav137_41_19_11_25000 sav137_41_19_17_143 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨92,125,39,39,18,15,127⟩,9⟩ := ⟨paired (lo:=2601) (hi:=2750) dat92_125_39_18 sav125_39_18_9_25000 sav125_39_18_15_127 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨180,246,77,77,35,31,255⟩,40⟩ := ⟨paired (lo:=2601) (hi:=2750) dat180_246_77_35 sav246_77_35_40_25000 sav246_77_35_31_255 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨117,160,49,49,22,18,170⟩,19⟩ := ⟨paired (lo:=2601) (hi:=2750) dat117_160_49_22 sav160_49_22_19_25000 sav160_49_22_18_170 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨103,141,43,43,20,16,152⟩,14⟩ := ⟨paired (lo:=2601) (hi:=2750) dat103_141_43_20 sav141_43_20_14_25000 sav141_43_20_16_152 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨95,130,39,39,18,15,143⟩,11⟩ := ⟨paired (lo:=2601) (hi:=2750) dat95_130_39_18 sav130_39_18_11_25000 sav130_39_18_15_143 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨181,247,77,77,35,27,251⟩,44⟩ := ⟨paired (lo:=2601) (hi:=2750) dat181_247_77_35 sav247_77_35_44_25000 sav247_77_35_27_251 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨112,153,46,46,20,15,175⟩,20⟩ := ⟨paired (lo:=2601) (hi:=2750) dat112_153_46_20 sav153_46_20_20_25000 sav153_46_20_15_175 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨103,141,43,43,19,14,164⟩,17⟩ := ⟨paired (lo:=2601) (hi:=2750) dat103_141_43_19 sav141_43_19_17_25000 sav141_43_19_14_164 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨95,130,40,40,18,12,142⟩,14⟩ := ⟨paired (lo:=2601) (hi:=2750) dat95_130_40_18 sav130_40_18_14_25000 sav130_40_18_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨101,138,41,41,18,12,168⟩,18⟩ := ⟨paired (lo:=2601) (hi:=2750) dat101_138_41_18 sav138_41_18_18_25000 sav138_41_18_12_168 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨98,134,40,40,18,11,155⟩,17⟩ := ⟨paired (lo:=2601) (hi:=2750) dat98_134_40_18 sav134_40_18_17_25000 sav134_40_18_11_155 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨86,117,35,35,15,8,152⟩,15⟩ := ⟨paired (lo:=2601) (hi:=2750) dat86_117_35_15 sav117_35_15_15_25000 sav117_35_15_8_152 (by decide +kernel),by decide +kernel⟩
theorem probe34 : Probe.ready W0 ⟨⟨82,112,33,33,15,7,159⟩,15⟩ := ⟨paired (lo:=2601) (hi:=2750) dat82_112_33_15 sav112_33_15_15_25000 sav112_33_15_7_159 (by decide +kernel),by decide +kernel⟩
theorem probe35 : Probe.ready W0 ⟨⟨79,107,33,33,15,6,139⟩,14⟩ := ⟨paired (lo:=2601) (hi:=2750) dat79_107_33_15 sav107_33_15_14_25000 sav107_33_15_6_139 (by decide +kernel),by decide +kernel⟩
theorem probe36 : Probe.ready W0 ⟨⟨76,104,31,31,14,5,137⟩,14⟩ := ⟨paired (lo:=2601) (hi:=2750) dat76_104_31_14 sav104_31_14_14_25000 sav104_31_14_5_137 (by decide +kernel),by decide +kernel⟩
theorem probe37 : Probe.ready W0 ⟨⟨79,108,32,32,14,5,161⟩,17⟩ := ⟨paired (lo:=2601) (hi:=2750) dat79_108_32_14 sav108_32_14_17_25000 sav108_32_14_5_161 (by decide +kernel),by decide +kernel⟩
end Bank2601

end Koala7049
