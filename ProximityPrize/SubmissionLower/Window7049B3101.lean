import ProximityPrize.SubmissionLower.LiftFact7049G3
import ProximityPrize.SubmissionLower.Main7049G1
import ProximityPrize.SubmissionLower.Main7049G10
import ProximityPrize.SubmissionLower.Main7049G11
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G14
import ProximityPrize.SubmissionLower.Main7049G15
import ProximityPrize.SubmissionLower.Main7049G17
import ProximityPrize.SubmissionLower.Main7049G18
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G20
import ProximityPrize.SubmissionLower.Main7049G22
import ProximityPrize.SubmissionLower.Main7049G23
import ProximityPrize.SubmissionLower.Main7049G24
import ProximityPrize.SubmissionLower.Main7049G25
import ProximityPrize.SubmissionLower.Main7049G26
import ProximityPrize.SubmissionLower.Main7049G29
import ProximityPrize.SubmissionLower.Main7049G30
import ProximityPrize.SubmissionLower.Main7049G32
import ProximityPrize.SubmissionLower.Main7049G33
import ProximityPrize.SubmissionLower.Main7049G34
import ProximityPrize.SubmissionLower.Main7049G35
import ProximityPrize.SubmissionLower.Main7049G36
import ProximityPrize.SubmissionLower.Main7049G37
import ProximityPrize.SubmissionLower.Main7049G38
import ProximityPrize.SubmissionLower.Main7049G39
import ProximityPrize.SubmissionLower.Main7049G4
import ProximityPrize.SubmissionLower.Main7049G40
import ProximityPrize.SubmissionLower.Main7049G41
import ProximityPrize.SubmissionLower.Main7049G42
import ProximityPrize.SubmissionLower.Main7049G43
import ProximityPrize.SubmissionLower.Main7049G44
import ProximityPrize.SubmissionLower.Main7049G47
import ProximityPrize.SubmissionLower.Main7049G48
import ProximityPrize.SubmissionLower.Main7049G49
import ProximityPrize.SubmissionLower.Main7049G5
import ProximityPrize.SubmissionLower.Main7049G50
import ProximityPrize.SubmissionLower.Main7049G6
import ProximityPrize.SubmissionLower.Main7049G7
import ProximityPrize.SubmissionLower.Main7049G8
import ProximityPrize.SubmissionLower.Main7049G9
import ProximityPrize.SubmissionLower.Menu7049

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
namespace Bank3101
def W0 : WindowCert := ⟨3101,3200,![⟨221,301,98,98,46,1,98685⟩, ⟨221,301,98,98,46,1,98685⟩, ⟨246,335,109,109,52,2,110527⟩, ⟨420,570,190,190,95,4,2980⟩, ⟨297,404,131,131,62,4,85499⟩, ⟨274,372,120,120,56,3,85499⟩, ⟨273,371,120,120,57,3,69910⟩, ⟨319,434,141,141,67,5,144074⟩, ⟨393,535,174,174,82,8,60346⟩, ⟨352,478,157,157,75,3,3192⟩],⟨49,67,20,20,9,2,97⟩,⟨49,67,20,20,9,2,97⟩,0,0,0,⟨49,270,86,86,40,2,97⟩,⟨49,270,86,86,40,2,97⟩,⟨49,270,86,86,40,2,97⟩,false⟩
private theorem valid0 : rowCheck 3101 3200 1 ⟨221,301,98,98,46,1,98685⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat221_301_98_46 sav301_98_46_1_98685 (by decide +kernel)
private theorem valid1 : rowCheck 3101 3200 1 ⟨221,301,98,98,46,1,98685⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat221_301_98_46 sav301_98_46_1_98685 (by decide +kernel)
private theorem valid2 : rowCheck 3101 3200 1 ⟨246,335,109,109,52,2,110527⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat246_335_109_52 sav335_109_52_2_110527 (by decide +kernel)
private theorem valid3 : rowCheck 3101 3200 1 ⟨420,570,190,190,95,4,2980⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat420_570_190_95 sav570_190_95_4_2980 (by decide +kernel)
private theorem valid4 : rowCheck 3101 3200 1 ⟨297,404,131,131,62,4,85499⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat297_404_131_62 sav404_131_62_4_85499 (by decide +kernel)
private theorem valid5 : rowCheck 3101 3200 1 ⟨274,372,120,120,56,3,85499⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat274_372_120_56 sav372_120_56_3_85499 (by decide +kernel)
private theorem valid6 : rowCheck 3101 3200 1 ⟨273,371,120,120,57,3,69910⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat273_371_120_57 sav371_120_57_3_69910 (by decide +kernel)
private theorem valid7 : rowCheck 3101 3200 1 ⟨319,434,141,141,67,5,144074⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat319_434_141_67 sav434_141_67_5_144074 (by decide +kernel)
private theorem valid8 : rowCheck 3101 3200 1 ⟨393,535,174,174,82,8,60346⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat393_535_174_82 sav535_174_82_8_60346 (by decide +kernel)
private theorem valid9 : rowCheck 3101 3200 1 ⟨352,478,157,157,75,3,3192⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat352_478_157_75 sav478_157_75_3_3192 (by decide +kernel)
private theorem valid10 : rowCheck 3101 3200 2 ⟨49,67,20,20,9,2,97⟩ := ordinary (l:=2) (lo:=3101) (hi:=3200) dat49_67_20_9 sav67_20_9_2_97 (by decide +kernel)
theorem checked : windowCheck W0 := by
  refine ⟨by decide,by decide,by decide,?_,valid10⟩
  intro i
  fin_cases i
  · exact valid0
  · exact valid1
  · exact valid2
  · exact valid3
  · exact valid4
  · exact valid5
  · exact valid6
  · exact valid7
  · exact valid8
  · exact valid9
theorem probe0 : Probe.ready W0 ⟨⟨194,264,85,85,39,86,173⟩,6⟩ := ⟨paired (lo:=3101) (hi:=3200) dat194_264_85_39 sav264_85_39_6_25000 sav264_85_39_86_173 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨168,229,74,74,35,74,149⟩,4⟩ := ⟨paired (lo:=3101) (hi:=3200) dat168_229_74_35 sav229_74_35_4_25000 sav229_74_35_74_149 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨143,194,62,62,29,62,125⟩,2⟩ := ⟨paired (lo:=3101) (hi:=3200) dat143_194_62_29 sav194_62_29_2_25000 sav194_62_29_62_125 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨195,266,85,85,38,64,194⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat195_266_85_38 sav266_85_38_14_25000 sav266_85_38_64_194 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨142,193,62,62,29,46,140⟩,7⟩ := ⟨paired (lo:=3101) (hi:=3200) dat142_193_62_29 sav193_62_29_7_25000 sav193_62_29_46_140 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨118,161,51,51,23,39,119⟩,4⟩ := ⟨paired (lo:=3101) (hi:=3200) dat118_161_51_23 sav161_51_23_4_25000 sav161_51_23_39_119 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨198,270,85,85,39,53,215⟩,22⟩ := ⟨paired (lo:=3101) (hi:=3200) dat198_270_85_39 sav270_85_39_22_25000 sav270_85_39_53_215 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨155,211,67,67,31,41,167⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat155_211_67_31 sav211_67_31_14_25000 sav211_67_31_41_167 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨116,158,50,50,22,30,123⟩,7⟩ := ⟨paired (lo:=3101) (hi:=3200) dat116_158_50_22 sav158_50_22_7_25000 sav158_50_22_30_123 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨121,165,51,51,23,28,144⟩,11⟩ := ⟨paired (lo:=3101) (hi:=3200) dat121_165_51_23 sav165_51_23_11_25000 sav165_51_23_28_144 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨100,136,43,43,20,22,114⟩,7⟩ := ⟨paired (lo:=3101) (hi:=3200) dat100_136_43_20 sav136_43_20_7_25000 sav136_43_20_22_114 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨90,123,38,38,17,20,104⟩,5⟩ := ⟨paired (lo:=3101) (hi:=3200) dat90_123_38_17 sav123_38_17_5_25000 sav123_38_17_20_104 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨197,269,85,85,38,46,234⟩,29⟩ := ⟨paired (lo:=3101) (hi:=3200) dat197_269_85_38 sav269_85_38_29_25000 sav269_85_38_46_234 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨192,263,79,79,30,40,245⟩,30⟩ := ⟨paired (lo:=3101) (hi:=3200) dat192_263_79_30 sav263_79_30_30_25000 sav263_79_30_40_245 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨132,180,56,56,25,27,167⟩,17⟩ := ⟨paired (lo:=3101) (hi:=3200) dat132_180_56_25 sav180_56_25_17_25000 sav180_56_25_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨100,136,42,42,19,20,125⟩,9⟩ := ⟨paired (lo:=3101) (hi:=3200) dat100_136_42_19 sav136_42_19_9_25000 sav136_42_19_20_125 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨115,157,49,49,21,22,160⟩,15⟩ := ⟨paired (lo:=3101) (hi:=3200) dat115_157_49_21 sav157_49_21_15_25000 sav157_49_21_22_160 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨100,137,42,42,19,19,139⟩,11⟩ := ⟨paired (lo:=3101) (hi:=3200) dat100_137_42_19 sav137_42_19_11_25000 sav137_42_19_19_139 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨92,126,39,39,18,17,125⟩,9⟩ := ⟨paired (lo:=3101) (hi:=3200) dat92_126_39_18 sav126_39_18_9_25000 sav126_39_18_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨198,269,83,83,37,35,251⟩,40⟩ := ⟨paired (lo:=3101) (hi:=3200) dat198_269_83_37 sav269_83_37_40_25000 sav269_83_37_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨118,161,48,48,19,18,170⟩,19⟩ := ⟨paired (lo:=3101) (hi:=3200) dat118_161_48_19 sav161_48_19_19_25000 sav161_48_19_18_170 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨98,134,41,41,19,15,143⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat98_134_41_19 sav134_41_19_14_25000 sav134_41_19_15_143 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨89,121,38,38,17,13,125⟩,11⟩ := ⟨paired (lo:=3101) (hi:=3200) dat89_121_38_17 sav121_38_17_11_25000 sav121_38_17_13_125 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨107,146,44,44,17,15,159⟩,17⟩ := ⟨paired (lo:=3101) (hi:=3200) dat107_146_44_17 sav146_44_17_17_25000 sav146_44_17_15_159 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨95,130,39,39,17,13,139⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat95_130_39_17 sav130_39_17_14_25000 sav130_39_17_13_139 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨88,120,36,36,14,10,142⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat88_120_36_14 sav120_36_14_14_25000 sav120_36_14_10_142 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨82,111,33,33,13,8,134⟩,13⟩ := ⟨paired (lo:=3101) (hi:=3200) dat82_111_33_13 sav111_33_13_13_25000 sav111_33_13_8_134 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨76,104,31,31,13,6,125⟩,13⟩ := ⟨paired (lo:=3101) (hi:=3200) dat76_104_31_13 sav104_31_13_13_25000 sav104_31_13_6_125 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨69,94,28,28,11,5,125⟩,11⟩ := ⟨paired (lo:=3101) (hi:=3200) dat69_94_28_11 sav94_28_11_11_25000 sav94_28_11_5_125 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨71,97,29,29,13,5,143⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat71_97_29_13 sav97_29_13_14_25000 sav97_29_13_5_143 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨71,97,29,29,13,5,161⟩,15⟩ := ⟨paired (lo:=3101) (hi:=3200) dat71_97_29_13 sav97_29_13_15_25000 sav97_29_13_5_161 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨68,93,29,29,13,5,161⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat68_93_29_13 sav93_29_13_14_25000 sav93_29_13_5_161 (by decide +kernel),by decide +kernel⟩
end Bank3101

end Koala7049
