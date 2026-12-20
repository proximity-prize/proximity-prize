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
namespace Bank3101
def W0 : WindowCert := ⟨3101,3200,![⟨240,326,106,106,50,2,98493⟩, ⟨240,326,106,106,50,2,98493⟩, ⟨240,326,106,106,50,2,98493⟩, ⟨405,550,182,182,87,4,2835⟩, ⟨240,326,106,106,50,2,98493⟩, ⟨216,294,95,95,44,1,86352⟩, ⟨264,359,116,116,55,3,163530⟩, ⟨310,422,137,137,65,5,144603⟩, ⟨355,483,157,157,74,7,285721⟩, ⟨334,454,149,149,71,2,2401⟩],⟨49,67,20,20,9,2,95⟩,⟨49,67,20,20,9,2,95⟩,0,0,0,⟨49,266,86,86,40,2,95⟩,⟨49,266,86,86,40,2,95⟩,⟨49,266,86,86,40,2,95⟩,false⟩
private theorem valid3 : rowCheck 3101 3200 1 ⟨405,550,182,182,87,4,2835⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat405_550_182_87 sav550_182_87_4_2835 (by decide +kernel)
private theorem valid4 : rowCheck 3101 3200 1 ⟨240,326,106,106,50,2,98493⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat240_326_106_50 sav326_106_50_2_98493 (by decide +kernel)
private theorem valid5 : rowCheck 3101 3200 1 ⟨216,294,95,95,44,1,86352⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat216_294_95_44 sav294_95_44_1_86352 (by decide +kernel)
private theorem valid6 : rowCheck 3101 3200 1 ⟨264,359,116,116,55,3,163530⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat264_359_116_55 sav359_116_55_3_163530 (by decide +kernel)
private theorem valid7 : rowCheck 3101 3200 1 ⟨310,422,137,137,65,5,144603⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat310_422_137_65 sav422_137_65_5_144603 (by decide +kernel)
private theorem valid8 : rowCheck 3101 3200 1 ⟨355,483,157,157,74,7,285721⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat355_483_157_74 sav483_157_74_7_285721 (by decide +kernel)
private theorem valid9 : rowCheck 3101 3200 1 ⟨334,454,149,149,71,2,2401⟩ := ordinary (l:=1) (lo:=3101) (hi:=3200) dat334_454_149_71 sav454_149_71_2_2401 (by decide +kernel)
private theorem valid10 : rowCheck 3101 3200 2 ⟨49,67,20,20,9,2,95⟩ := ordinary (l:=2) (lo:=3101) (hi:=3200) dat49_67_20_9 sav67_20_9_2_95 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨194,264,85,85,39,88,177⟩,6⟩ := ⟨paired (lo:=3101) (hi:=3200) dat194_264_85_39 sav264_85_39_6_25000 sav264_85_39_88_177 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨168,229,74,74,35,76,153⟩,4⟩ := ⟨paired (lo:=3101) (hi:=3200) dat168_229_74_35 sav229_74_35_4_25000 sav229_74_35_76_153 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨143,194,62,62,29,64,129⟩,2⟩ := ⟨paired (lo:=3101) (hi:=3200) dat143_194_62_29 sav194_62_29_2_25000 sav194_62_29_64_129 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨193,263,84,84,38,64,194⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat193_263_84_38 sav263_84_38_14_25000 sav263_84_38_64_194 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨141,192,61,61,28,46,140⟩,7⟩ := ⟨paired (lo:=3101) (hi:=3200) dat141_192_61_28 sav192_61_28_7_25000 sav192_61_28_46_140 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨118,161,50,50,23,39,119⟩,4⟩ := ⟨paired (lo:=3101) (hi:=3200) dat118_161_50_23 sav161_50_23_4_25000 sav161_50_23_39_119 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨195,266,84,84,38,53,215⟩,22⟩ := ⟨paired (lo:=3101) (hi:=3200) dat195_266_84_38 sav266_84_38_22_25000 sav266_84_38_53_215 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨153,209,66,66,30,41,167⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat153_209_66_30 sav209_66_30_14_25000 sav209_66_30_41_167 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨114,155,49,49,22,30,123⟩,7⟩ := ⟨paired (lo:=3101) (hi:=3200) dat114_155_49_22 sav155_49_22_7_25000 sav155_49_22_30_123 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨120,164,50,50,22,28,144⟩,11⟩ := ⟨paired (lo:=3101) (hi:=3200) dat120_164_50_22 sav164_50_22_11_25000 sav164_50_22_28_144 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨100,136,42,42,19,22,114⟩,7⟩ := ⟨paired (lo:=3101) (hi:=3200) dat100_136_42_19 sav136_42_19_7_25000 sav136_42_19_22_114 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨89,121,38,38,17,20,104⟩,5⟩ := ⟨paired (lo:=3101) (hi:=3200) dat89_121_38_17 sav121_38_17_5_25000 sav121_38_17_20_104 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨195,266,84,84,38,46,234⟩,29⟩ := ⟨paired (lo:=3101) (hi:=3200) dat195_266_84_38 sav266_84_38_29_25000 sav266_84_38_46_234 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨188,257,77,77,30,40,245⟩,30⟩ := ⟨paired (lo:=3101) (hi:=3200) dat188_257_77_30 sav257_77_30_30_25000 sav257_77_30_40_245 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨131,179,55,55,24,27,167⟩,17⟩ := ⟨paired (lo:=3101) (hi:=3200) dat131_179_55_24 sav179_55_24_17_25000 sav179_55_24_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨98,134,42,42,19,20,125⟩,9⟩ := ⟨paired (lo:=3101) (hi:=3200) dat98_134_42_19 sav134_42_19_9_25000 sav134_42_19_20_125 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨115,157,47,47,21,22,160⟩,15⟩ := ⟨paired (lo:=3101) (hi:=3200) dat115_157_47_21 sav157_47_21_15_25000 sav157_47_21_22_160 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨100,137,41,41,19,19,139⟩,11⟩ := ⟨paired (lo:=3101) (hi:=3200) dat100_137_41_19 sav137_41_19_11_25000 sav137_41_19_19_139 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨92,126,38,38,17,17,125⟩,9⟩ := ⟨paired (lo:=3101) (hi:=3200) dat92_126_38_17 sav126_38_17_9_25000 sav126_38_17_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨194,265,82,82,36,35,251⟩,40⟩ := ⟨paired (lo:=3101) (hi:=3200) dat194_265_82_36 sav265_82_36_40_25000 sav265_82_36_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨116,159,47,47,19,18,170⟩,19⟩ := ⟨paired (lo:=3101) (hi:=3200) dat116_159_47_19 sav159_47_19_19_25000 sav159_47_19_18_170 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨97,132,41,41,19,15,143⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat97_132_41_19 sav132_41_19_14_25000 sav132_41_19_15_143 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨88,120,37,37,17,13,125⟩,11⟩ := ⟨paired (lo:=3101) (hi:=3200) dat88_120_37_17 sav120_37_17_11_25000 sav120_37_17_13_125 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨104,142,43,43,17,15,159⟩,17⟩ := ⟨paired (lo:=3101) (hi:=3200) dat104_142_43_17 sav142_43_17_17_25000 sav142_43_17_15_159 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨93,127,39,39,17,13,139⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat93_127_39_17 sav127_39_17_14_25000 sav127_39_17_13_139 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨86,118,35,35,14,10,142⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat86_118_35_14 sav118_35_14_14_25000 sav118_35_14_10_142 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨80,109,32,32,13,8,134⟩,13⟩ := ⟨paired (lo:=3101) (hi:=3200) dat80_109_32_13 sav109_32_13_13_25000 sav109_32_13_8_134 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨74,101,30,30,13,6,124⟩,13⟩ := ⟨paired (lo:=3101) (hi:=3200) dat74_101_30_13 sav101_30_13_13_25000 sav101_30_13_6_124 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨67,91,27,27,11,5,125⟩,11⟩ := ⟨paired (lo:=3101) (hi:=3200) dat67_91_27_11 sav91_27_11_11_25000 sav91_27_11_5_125 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨70,96,28,28,13,5,143⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat70_96_28_13 sav96_28_13_14_25000 sav96_28_13_5_143 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨70,96,28,28,13,5,161⟩,15⟩ := ⟨paired (lo:=3101) (hi:=3200) dat70_96_28_13 sav96_28_13_15_25000 sav96_28_13_5_161 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨67,92,28,28,13,5,161⟩,14⟩ := ⟨paired (lo:=3101) (hi:=3200) dat67_92_28_13 sav92_28_13_14_25000 sav92_28_13_5_161 (by decide +kernel),by decide +kernel⟩
end Bank3101

end Koala7049
