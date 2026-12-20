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
namespace Bank3281
def W0 : WindowCert := ⟨3281,3349,![⟨242,329,107,107,50,2,118425⟩, ⟨242,329,107,107,50,2,118425⟩, ⟨242,329,107,107,50,2,118425⟩, ⟨405,550,182,182,87,4,3087⟩, ⟨242,329,107,107,50,2,118425⟩, ⟨217,295,96,96,44,1,93951⟩, ⟨267,363,118,118,56,3,121184⟩, ⟨315,428,140,140,66,5,209932⟩, ⟨387,526,172,172,81,8,176730⟩, ⟨351,477,157,157,75,2,2401⟩],⟨46,63,19,19,9,2,95⟩,⟨46,63,19,19,9,2,95⟩,0,0,0,⟨46,266,86,86,40,2,95⟩,⟨46,266,86,86,40,2,95⟩,⟨46,266,86,86,40,2,95⟩,false⟩
private theorem valid3 : rowCheck 3281 3349 1 ⟨405,550,182,182,87,4,3087⟩ := ordinary (l:=1) (lo:=3281) (hi:=3349) dat405_550_182_87 sav550_182_87_4_3087 (by decide +kernel)
private theorem valid4 : rowCheck 3281 3349 1 ⟨242,329,107,107,50,2,118425⟩ := ordinary (l:=1) (lo:=3281) (hi:=3349) dat242_329_107_50 sav329_107_50_2_118425 (by decide +kernel)
private theorem valid5 : rowCheck 3281 3349 1 ⟨217,295,96,96,44,1,93951⟩ := ordinary (l:=1) (lo:=3281) (hi:=3349) dat217_295_96_44 sav295_96_44_1_93951 (by decide +kernel)
private theorem valid6 : rowCheck 3281 3349 1 ⟨267,363,118,118,56,3,121184⟩ := ordinary (l:=1) (lo:=3281) (hi:=3349) dat267_363_118_56 sav363_118_56_3_121184 (by decide +kernel)
private theorem valid7 : rowCheck 3281 3349 1 ⟨315,428,140,140,66,5,209932⟩ := ordinary (l:=1) (lo:=3281) (hi:=3349) dat315_428_140_66 sav428_140_66_5_209932 (by decide +kernel)
private theorem valid8 : rowCheck 3281 3349 1 ⟨387,526,172,172,81,8,176730⟩ := ordinary (l:=1) (lo:=3281) (hi:=3349) dat387_526_172_81 sav526_172_81_8_176730 (by decide +kernel)
private theorem valid9 : rowCheck 3281 3349 1 ⟨351,477,157,157,75,2,2401⟩ := ordinary (l:=1) (lo:=3281) (hi:=3349) dat351_477_157_75 sav477_157_75_2_2401 (by decide +kernel)
private theorem valid10 : rowCheck 3281 3349 2 ⟨46,63,19,19,9,2,95⟩ := ordinary (l:=2) (lo:=3281) (hi:=3349) dat46_63_19_9 sav63_19_9_2_95 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨195,265,85,85,39,93,187⟩,6⟩ := ⟨paired (lo:=3281) (hi:=3349) dat195_265_85_39 sav265_85_39_6_25000 sav265_85_39_93_187 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨155,211,67,67,32,72,145⟩,3⟩ := ⟨paired (lo:=3281) (hi:=3349) dat155_211_67_32 sav211_67_32_3_25000 sav211_67_32_72_145 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨141,192,61,61,28,65,131⟩,2⟩ := ⟨paired (lo:=3281) (hi:=3349) dat141_192_61_28 sav192_61_28_2_25000 sav192_61_28_65_131 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨194,264,85,85,40,87,175⟩,6⟩ := ⟨paired (lo:=3281) (hi:=3349) dat194_264_85_40 sav264_85_40_6_25000 sav264_85_40_87_175 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨193,263,84,84,38,64,194⟩,14⟩ := ⟨paired (lo:=3281) (hi:=3349) dat193_263_84_38 sav263_84_38_14_25000 sav263_84_38_64_194 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨141,192,60,60,28,47,143⟩,7⟩ := ⟨paired (lo:=3281) (hi:=3349) dat141_192_60_28 sav192_60_28_7_25000 sav192_60_28_47_143 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨115,156,50,50,23,37,113⟩,4⟩ := ⟨paired (lo:=3281) (hi:=3349) dat115_156_50_23 sav156_50_23_4_25000 sav156_50_23_37_113 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨186,254,79,79,35,51,207⟩,20⟩ := ⟨paired (lo:=3281) (hi:=3349) dat186_254_79_35 sav254_79_35_20_25000 sav254_79_35_51_207 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨153,209,65,65,30,42,171⟩,14⟩ := ⟨paired (lo:=3281) (hi:=3349) dat153_209_65_30 sav209_65_30_14_25000 sav209_65_30_42_171 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨112,153,48,48,22,30,123⟩,7⟩ := ⟨paired (lo:=3281) (hi:=3349) dat112_153_48_22 sav153_48_22_7_25000 sav153_48_22_30_123 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨195,266,84,84,38,53,215⟩,22⟩ := ⟨paired (lo:=3281) (hi:=3349) dat195_266_84_38 sav266_84_38_22_25000 sav266_84_38_53_215 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨158,215,67,67,30,36,184⟩,20⟩ := ⟨paired (lo:=3281) (hi:=3349) dat158_215_67_30 sav215_67_30_20_25000 sav215_67_30_36_184 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨117,159,50,50,23,26,134⟩,11⟩ := ⟨paired (lo:=3281) (hi:=3349) dat117_159_50_23 sav159_50_23_11_25000 sav159_50_23_26_134 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨98,134,41,41,19,23,119⟩,7⟩ := ⟨paired (lo:=3281) (hi:=3349) dat98_134_41_19 sav134_41_19_7_25000 sav134_41_19_23_119 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨195,266,84,84,38,46,234⟩,29⟩ := ⟨paired (lo:=3281) (hi:=3349) dat195_266_84_38 sav266_84_38_29_25000 sav266_84_38_46_234 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨183,250,75,75,28,39,239⟩,28⟩ := ⟨paired (lo:=3281) (hi:=3349) dat183_250_75_28 sav250_75_28_28_25000 sav250_75_28_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨130,178,54,54,25,27,167⟩,17⟩ := ⟨paired (lo:=3281) (hi:=3349) dat130_178_54_25 sav178_54_25_17_25000 sav178_54_25_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨97,132,41,41,18,20,125⟩,9⟩ := ⟨paired (lo:=3281) (hi:=3349) dat97_132_41_18 sav132_41_18_9_25000 sav132_41_18_20_125 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨112,153,47,47,20,20,146⟩,15⟩ := ⟨paired (lo:=3281) (hi:=3349) dat112_153_47_20 sav153_47_20_15_25000 sav153_47_20_20_146 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨97,132,41,41,19,17,125⟩,11⟩ := ⟨paired (lo:=3281) (hi:=3349) dat97_132_41_19 sav132_41_19_11_25000 sav132_41_19_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨91,125,37,37,17,17,125⟩,9⟩ := ⟨paired (lo:=3281) (hi:=3349) dat91_125_37_17 sav125_37_17_9_25000 sav125_37_17_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨193,264,82,82,37,35,251⟩,40⟩ := ⟨paired (lo:=3281) (hi:=3349) dat193_264_82_37 sav264_82_37_40_25000 sav264_82_37_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨112,153,45,45,18,18,170⟩,18⟩ := ⟨paired (lo:=3281) (hi:=3349) dat112_153_45_18 sav153_45_18_18_25000 sav153_45_18_18_170 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨96,131,40,40,18,15,143⟩,14⟩ := ⟨paired (lo:=3281) (hi:=3349) dat96_131_40_18 sav131_40_18_14_25000 sav131_40_18_15_143 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨86,118,36,36,17,13,125⟩,11⟩ := ⟨paired (lo:=3281) (hi:=3349) dat86_118_36_17 sav118_36_17_11_25000 sav118_36_17_13_125 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨93,127,38,38,15,12,142⟩,15⟩ := ⟨paired (lo:=3281) (hi:=3349) dat93_127_38_15 sav127_38_15_15_25000 sav127_38_15_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨80,109,32,32,13,8,125⟩,13⟩ := ⟨paired (lo:=3281) (hi:=3349) dat80_109_32_13 sav109_32_13_13_25000 sav109_32_13_8_125 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨71,97,29,29,12,6,118⟩,12⟩ := ⟨paired (lo:=3281) (hi:=3349) dat71_97_29_12 sav97_29_12_12_25000 sav97_29_12_6_118 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨68,93,28,28,12,6,118⟩,11⟩ := ⟨paired (lo:=3281) (hi:=3349) dat68_93_28_12 sav93_28_12_11_25000 sav93_28_12_6_118 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨68,93,27,27,12,5,119⟩,12⟩ := ⟨paired (lo:=3281) (hi:=3349) dat68_93_27_12 sav93_27_12_12_25000 sav93_27_12_5_119 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨65,89,26,26,12,5,136⟩,12⟩ := ⟨paired (lo:=3281) (hi:=3349) dat65_89_26_12 sav89_26_12_12_25000 sav89_26_12_5_136 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨65,89,26,26,12,5,155⟩,13⟩ := ⟨paired (lo:=3281) (hi:=3349) dat65_89_26_12 sav89_26_12_13_25000 sav89_26_12_5_155 (by decide +kernel),by decide +kernel⟩
end Bank3281

end Koala7049
