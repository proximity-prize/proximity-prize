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
namespace Bank3201
def W0 : WindowCert := ⟨3201,3280,![⟨244,332,108,108,51,2,41369⟩, ⟨244,332,108,108,51,2,41369⟩, ⟨244,332,108,108,51,2,41369⟩, ⟨405,550,182,182,87,4,2968⟩, ⟨244,332,108,108,51,2,41369⟩, ⟨218,296,96,96,45,1,41369⟩, ⟨347,472,153,153,72,6,23634⟩, ⟨372,506,165,165,80,7,21546⟩, ⟨397,540,176,176,83,8,21864⟩, ⟨362,492,162,162,76,3,2829⟩],⟨48,65,20,20,9,2,93⟩,⟨48,65,20,20,9,2,93⟩,0,0,0,⟨48,266,85,85,40,2,93⟩,⟨48,266,85,85,40,2,93⟩,⟨48,266,85,85,40,2,93⟩,false⟩
private theorem valid3 : rowCheck 3201 3280 1 ⟨405,550,182,182,87,4,2968⟩ := ordinary (l:=1) (lo:=3201) (hi:=3280) dat405_550_182_87 sav550_182_87_4_2968 (by decide +kernel)
private theorem valid4 : rowCheck 3201 3280 1 ⟨244,332,108,108,51,2,41369⟩ := ordinary (l:=1) (lo:=3201) (hi:=3280) dat244_332_108_51 sav332_108_51_2_41369 (by decide +kernel)
private theorem valid5 : rowCheck 3201 3280 1 ⟨218,296,96,96,45,1,41369⟩ := ordinary (l:=1) (lo:=3201) (hi:=3280) dat218_296_96_45 sav296_96_45_1_41369 (by decide +kernel)
private theorem valid6 : rowCheck 3201 3280 1 ⟨347,472,153,153,72,6,23634⟩ := ordinary (l:=1) (lo:=3201) (hi:=3280) dat347_472_153_72 sav472_153_72_6_23634 (by decide +kernel)
private theorem valid7 : rowCheck 3201 3280 1 ⟨372,506,165,165,80,7,21546⟩ := ordinary (l:=1) (lo:=3201) (hi:=3280) dat372_506_165_80 sav506_165_80_7_21546 (by decide +kernel)
private theorem valid8 : rowCheck 3201 3280 1 ⟨397,540,176,176,83,8,21864⟩ := ordinary (l:=1) (lo:=3201) (hi:=3280) dat397_540_176_83 sav540_176_83_8_21864 (by decide +kernel)
private theorem valid9 : rowCheck 3201 3280 1 ⟨362,492,162,162,76,3,2829⟩ := ordinary (l:=1) (lo:=3201) (hi:=3280) dat362_492_162_76 sav492_162_76_3_2829 (by decide +kernel)
private theorem valid10 : rowCheck 3201 3280 2 ⟨48,65,20,20,9,2,93⟩ := ordinary (l:=2) (lo:=3201) (hi:=3280) dat48_65_20_9 sav65_20_9_2_93 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨194,264,85,85,39,89,179⟩,6⟩ := ⟨paired (lo:=3201) (hi:=3280) dat194_264_85_39 sav264_85_39_6_25000 sav264_85_39_89_179 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨170,232,73,73,34,79,159⟩,4⟩ := ⟨paired (lo:=3201) (hi:=3280) dat170_232_73_34 sav232_73_34_4_25000 sav232_73_34_79_159 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨141,192,62,62,29,62,125⟩,2⟩ := ⟨paired (lo:=3201) (hi:=3280) dat141_192_62_29 sav192_62_29_2_25000 sav192_62_29_62_125 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨193,263,84,84,38,64,194⟩,14⟩ := ⟨paired (lo:=3201) (hi:=3280) dat193_263_84_38 sav263_84_38_14_25000 sav263_84_38_64_194 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨140,191,61,61,28,45,137⟩,7⟩ := ⟨paired (lo:=3201) (hi:=3280) dat140_191_61_28 sav191_61_28_7_25000 sav191_61_28_45_137 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨116,158,50,50,23,36,110⟩,4⟩ := ⟨paired (lo:=3201) (hi:=3280) dat116_158_50_23 sav158_50_23_4_25000 sav158_50_23_36_110 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨195,266,84,84,38,53,215⟩,22⟩ := ⟨paired (lo:=3201) (hi:=3280) dat195_266_84_38 sav266_84_38_22_25000 sav266_84_38_53_215 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨155,211,65,65,30,42,171⟩,14⟩ := ⟨paired (lo:=3201) (hi:=3280) dat155_211_65_30 sav211_65_30_14_25000 sav211_65_30_42_171 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨114,155,48,48,22,31,127⟩,7⟩ := ⟨paired (lo:=3201) (hi:=3280) dat114_155_48_22 sav155_48_22_7_25000 sav155_48_22_31_127 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨127,173,54,54,24,30,154⟩,13⟩ := ⟨paired (lo:=3201) (hi:=3280) dat127_173_54_24 sav173_54_24_13_25000 sav173_54_24_30_154 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨108,147,46,46,21,25,129⟩,9⟩ := ⟨paired (lo:=3201) (hi:=3280) dat108_147_46_21 sav147_46_21_9_25000 sav147_46_21_25_129 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨98,134,42,42,19,22,114⟩,7⟩ := ⟨paired (lo:=3201) (hi:=3280) dat98_134_42_19 sav134_42_19_7_25000 sav134_42_19_22_114 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨195,266,84,84,38,46,234⟩,29⟩ := ⟨paired (lo:=3201) (hi:=3280) dat195_266_84_38 sav266_84_38_29_25000 sav266_84_38_46_234 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨185,253,77,77,30,39,239⟩,30⟩ := ⟨paired (lo:=3201) (hi:=3280) dat185_253_77_30 sav253_77_30_30_25000 sav253_77_30_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨129,176,55,55,25,26,161⟩,17⟩ := ⟨paired (lo:=3201) (hi:=3280) dat129_176_55_25 sav176_55_25_17_25000 sav176_55_25_26_161 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨98,134,41,41,18,20,125⟩,9⟩ := ⟨paired (lo:=3201) (hi:=3280) dat98_134_41_18 sav134_41_18_9_25000 sav134_41_18_20_125 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨113,154,47,47,21,20,146⟩,15⟩ := ⟨paired (lo:=3201) (hi:=3280) dat113_154_47_21 sav154_47_21_15_25000 sav154_47_21_20_146 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨98,134,41,41,18,18,132⟩,11⟩ := ⟨paired (lo:=3201) (hi:=3280) dat98_134_41_18 sav134_41_18_11_25000 sav134_41_18_18_132 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨90,123,38,38,17,16,118⟩,9⟩ := ⟨paired (lo:=3201) (hi:=3280) dat90_123_38_17 sav123_38_17_9_25000 sav123_38_17_16_118 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨194,265,82,82,36,35,251⟩,40⟩ := ⟨paired (lo:=3201) (hi:=3280) dat194_265_82_36 sav265_82_36_40_25000 sav265_82_36_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨112,153,46,46,18,17,161⟩,18⟩ := ⟨paired (lo:=3201) (hi:=3280) dat112_153_46_18 sav153_46_18_18_25000 sav153_46_18_17_161 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨97,133,40,40,18,15,143⟩,14⟩ := ⟨paired (lo:=3201) (hi:=3280) dat97_133_40_18 sav133_40_18_14_25000 sav133_40_18_15_143 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨88,120,36,36,16,13,125⟩,11⟩ := ⟨paired (lo:=3201) (hi:=3280) dat88_120_36_16 sav120_36_16_11_25000 sav120_36_16_13_125 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨103,141,42,42,17,15,159⟩,17⟩ := ⟨paired (lo:=3201) (hi:=3280) dat103_141_42_17 sav141_42_17_17_25000 sav141_42_17_15_159 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨93,127,38,38,17,13,139⟩,14⟩ := ⟨paired (lo:=3201) (hi:=3280) dat93_127_38_17 sav127_38_17_14_25000 sav127_38_17_13_139 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨83,113,35,35,16,11,119⟩,11⟩ := ⟨paired (lo:=3201) (hi:=3280) dat83_113_35_16 sav113_35_16_11_25000 sav113_35_16_11_119 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨95,130,40,40,16,12,142⟩,16⟩ := ⟨paired (lo:=3201) (hi:=3280) dat95_130_40_16 sav130_40_16_16_25000 sav130_40_16_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨89,121,37,37,16,12,142⟩,14⟩ := ⟨paired (lo:=3201) (hi:=3280) dat89_121_37_16 sav121_37_16_14_25000 sav121_37_16_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨83,114,33,33,14,9,139⟩,14⟩ := ⟨paired (lo:=3201) (hi:=3280) dat83_114_33_14 sav114_33_14_14_25000 sav114_33_14_9_139 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨73,100,29,29,12,7,135⟩,12⟩ := ⟨paired (lo:=3201) (hi:=3280) dat73_100_29_12 sav100_29_12_12_25000 sav100_29_12_7_135 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨70,96,28,28,12,6,118⟩,11⟩ := ⟨paired (lo:=3201) (hi:=3280) dat70_96_28_12 sav96_28_12_11_25000 sav96_28_12_6_118 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨67,91,27,27,11,5,119⟩,11⟩ := ⟨paired (lo:=3201) (hi:=3280) dat67_91_27_11 sav91_27_11_11_25000 sav91_27_11_5_119 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨70,96,28,28,12,5,137⟩,14⟩ := ⟨paired (lo:=3201) (hi:=3280) dat70_96_28_12 sav96_28_12_14_25000 sav96_28_12_5_137 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨68,93,27,27,12,5,155⟩,14⟩ := ⟨paired (lo:=3201) (hi:=3280) dat68_93_27_12 sav93_27_12_14_25000 sav93_27_12_5_155 (by decide +kernel),by decide +kernel⟩
end Bank3201

end Koala7049
