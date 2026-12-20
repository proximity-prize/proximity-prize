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
namespace Bank2751
def W0 : WindowCert := ⟨2751,2900,![⟨236,321,104,104,48,2,81242⟩, ⟨236,321,104,104,48,2,81242⟩, ⟨236,321,104,104,48,2,81242⟩, ⟨405,550,182,182,87,5,2855⟩, ⟨236,321,104,104,48,2,81242⟩, ⟨213,290,94,94,44,1,81242⟩, ⟨236,321,104,104,48,2,70649⟩, ⟨277,377,123,123,58,4,122043⟩, ⟨339,461,150,150,71,7,195523⟩, ⟨372,505,167,167,80,1,1601⟩],⟨52,71,22,22,10,2,100⟩,⟨52,71,22,22,10,2,100⟩,0,0,0,⟨52,246,79,79,35,2,100⟩,⟨52,246,79,79,35,2,100⟩,⟨52,246,79,79,35,2,100⟩,false⟩
private theorem valid3 : rowCheck 2751 2900 1 ⟨405,550,182,182,87,5,2855⟩ := ordinary (l:=1) (lo:=2751) (hi:=2900) dat405_550_182_87 sav550_182_87_5_2855 (by decide +kernel)
private theorem valid4 : rowCheck 2751 2900 1 ⟨236,321,104,104,48,2,81242⟩ := ordinary (l:=1) (lo:=2751) (hi:=2900) dat236_321_104_48 sav321_104_48_2_81242 (by decide +kernel)
private theorem valid5 : rowCheck 2751 2900 1 ⟨213,290,94,94,44,1,81242⟩ := ordinary (l:=1) (lo:=2751) (hi:=2900) dat213_290_94_44 sav290_94_44_1_81242 (by decide +kernel)
private theorem valid6 : rowCheck 2751 2900 1 ⟨236,321,104,104,48,2,70649⟩ := ordinary (l:=1) (lo:=2751) (hi:=2900) dat236_321_104_48 sav321_104_48_2_70649 (by decide +kernel)
private theorem valid7 : rowCheck 2751 2900 1 ⟨277,377,123,123,58,4,122043⟩ := ordinary (l:=1) (lo:=2751) (hi:=2900) dat277_377_123_58 sav377_123_58_4_122043 (by decide +kernel)
private theorem valid8 : rowCheck 2751 2900 1 ⟨339,461,150,150,71,7,195523⟩ := ordinary (l:=1) (lo:=2751) (hi:=2900) dat339_461_150_71 sav461_150_71_7_195523 (by decide +kernel)
private theorem valid9 : rowCheck 2751 2900 1 ⟨372,505,167,167,80,1,1601⟩ := ordinary (l:=1) (lo:=2751) (hi:=2900) dat372_505_167_80 sav505_167_80_1_1601 (by decide +kernel)
private theorem valid10 : rowCheck 2751 2900 2 ⟨52,71,22,22,10,2,100⟩ := ordinary (l:=2) (lo:=2751) (hi:=2900) dat52_71_22_10 sav71_22_10_2_100 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨171,233,74,74,35,79,159⟩,4⟩ := ⟨paired (lo:=2751) (hi:=2900) dat171_233_74_35 sav233_74_35_4_25000 sav233_74_35_79_159 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨158,215,69,69,33,72,145⟩,3⟩ := ⟨paired (lo:=2751) (hi:=2900) dat158_215_69_33 sav215_69_33_3_25000 sav215_69_33_72_145 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨146,198,64,64,30,65,131⟩,2⟩ := ⟨paired (lo:=2751) (hi:=2900) dat146_198_64_30 sav198_64_30_2_25000 sav198_64_30_65_131 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨180,245,78,78,35,62,188⟩,12⟩ := ⟨paired (lo:=2751) (hi:=2900) dat180_245_78_35 sav245_78_35_12_25000 sav245_78_35_62_188 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨145,198,62,62,28,49,149⟩,7⟩ := ⟨paired (lo:=2751) (hi:=2900) dat145_198_62_28 sav198_62_28_7_25000 sav198_62_28_49_149 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨121,165,52,52,24,40,122⟩,4⟩ := ⟨paired (lo:=2751) (hi:=2900) dat121_165_52_24 sav165_52_24_4_25000 sav165_52_24_40_122 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨181,246,78,78,35,51,207⟩,19⟩ := ⟨paired (lo:=2751) (hi:=2900) dat181_246_78_35 sav246_78_35_19_25000 sav246_78_35_51_207 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨130,177,55,55,25,35,143⟩,9⟩ := ⟨paired (lo:=2751) (hi:=2900) dat130_177_55_25 sav177_55_25_9_25000 sav177_55_25_35_143 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨107,146,45,45,20,29,119⟩,5⟩ := ⟨paired (lo:=2751) (hi:=2900) dat107_146_45_20 sav146_45_20_5_25000 sav146_45_20_29_119 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨176,240,75,75,34,41,209⟩,24⟩ := ⟨paired (lo:=2751) (hi:=2900) dat176_240_75_34 sav240_75_34_24_25000 sav240_75_34_41_209 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨137,187,57,57,26,32,164⟩,14⟩ := ⟨paired (lo:=2751) (hi:=2900) dat137_187_57_26 sav187_57_26_14_25000 sav187_57_26_32_164 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨104,142,44,44,19,24,124⟩,7⟩ := ⟨paired (lo:=2751) (hi:=2900) dat104_142_44_19 sav142_44_19_7_25000 sav142_44_19_24_124 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨180,245,77,77,35,41,209⟩,25⟩ := ⟨paired (lo:=2751) (hi:=2900) dat180_245_77_35 sav245_77_35_25_25000 sav245_77_35_41_209 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨175,239,74,74,34,37,227⟩,29⟩ := ⟨paired (lo:=2751) (hi:=2900) dat175_239_74_34 sav239_74_34_29_25000 sav239_74_34_37_227 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨134,183,56,56,26,28,173⟩,17⟩ := ⟨paired (lo:=2751) (hi:=2900) dat134_183_56_26 sav183_56_26_17_25000 sav183_56_26_28_173 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨104,142,43,43,20,22,137⟩,9⟩ := ⟨paired (lo:=2751) (hi:=2900) dat104_142_43_20 sav142_43_20_9_25000 sav142_43_20_22_137 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨178,243,76,76,34,37,227⟩,30⟩ := ⟨paired (lo:=2751) (hi:=2900) dat178_243_76_34 sav243_76_34_30_25000 sav243_76_34_37_227 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨123,168,52,52,23,23,167⟩,17⟩ := ⟨paired (lo:=2751) (hi:=2900) dat123_168_52_23 sav168_52_23_17_25000 sav168_52_23_23_167 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨103,141,43,43,20,19,139⟩,11⟩ := ⟨paired (lo:=2751) (hi:=2900) dat103_141_43_20 sav141_43_20_11_25000 sav141_43_20_19_139 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨96,131,40,40,18,17,125⟩,9⟩ := ⟨paired (lo:=2751) (hi:=2900) dat96_131_40_18 sav131_40_18_9_25000 sav131_40_18_17_125 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨178,243,76,76,35,32,230⟩,35⟩ := ⟨paired (lo:=2751) (hi:=2900) dat178_243_76_35 sav243_76_35_35_25000 sav243_76_35_32_230 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨110,150,46,46,20,18,151⟩,15⟩ := ⟨paired (lo:=2751) (hi:=2900) dat110_150_46_20 sav150_46_20_15_25000 sav150_46_20_18_151 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨96,131,41,41,19,16,135⟩,11⟩ := ⟨paired (lo:=2751) (hi:=2900) dat96_131_41_19 sav131_41_19_11_25000 sav131_41_19_16_135 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨90,123,38,38,17,15,127⟩,9⟩ := ⟨paired (lo:=2751) (hi:=2900) dat90_123_38_17 sav123_38_17_9_25000 sav123_38_17_15_127 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨180,245,77,77,35,31,255⟩,40⟩ := ⟨paired (lo:=2751) (hi:=2900) dat180_245_77_35 sav245_77_35_40_25000 sav245_77_35_31_255 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨113,154,47,47,22,17,161⟩,18⟩ := ⟨paired (lo:=2751) (hi:=2900) dat113_154_47_22 sav154_47_22_18_25000 sav154_47_22_17_161 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨102,140,42,42,19,16,152⟩,14⟩ := ⟨paired (lo:=2751) (hi:=2900) dat102_140_42_19 sav140_42_19_14_25000 sav140_42_19_16_152 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨92,125,39,39,18,14,134⟩,11⟩ := ⟨paired (lo:=2751) (hi:=2900) dat92_125_39_18 sav125_39_18_11_25000 sav125_39_18_14_134 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨180,246,77,77,35,27,251⟩,44⟩ := ⟨paired (lo:=2751) (hi:=2900) dat180_246_77_35 sav246_77_35_44_25000 sav246_77_35_27_251 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨112,153,47,47,19,16,169⟩,19⟩ := ⟨paired (lo:=2751) (hi:=2900) dat112_153_47_19 sav153_47_19_19_25000 sav153_47_19_16_169 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨96,131,41,41,19,13,139⟩,14⟩ := ⟨paired (lo:=2751) (hi:=2900) dat96_131_41_19 sav131_41_19_14_25000 sav131_41_19_13_139 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨88,120,37,37,17,12,129⟩,11⟩ := ⟨paired (lo:=2751) (hi:=2900) dat88_120_37_17 sav120_37_17_11_25000 sav120_37_17_12_129 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨105,143,44,44,18,14,164⟩,18⟩ := ⟨paired (lo:=2751) (hi:=2900) dat105_143_44_18 sav143_44_18_18_25000 sav143_44_18_14_164 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨93,127,39,39,18,12,142⟩,14⟩ := ⟨paired (lo:=2751) (hi:=2900) dat93_127_39_18 sav127_39_18_14_25000 sav127_39_18_12_142 (by decide +kernel),by decide +kernel⟩
theorem probe34 : Probe.ready W0 ⟨⟨100,136,41,41,17,12,155⟩,17⟩ := ⟨paired (lo:=2751) (hi:=2900) dat100_136_41_17 sav136_41_17_17_25000 sav136_41_17_12_155 (by decide +kernel),by decide +kernel⟩
theorem probe35 : Probe.ready W0 ⟨⟨90,123,38,38,17,11,143⟩,14⟩ := ⟨paired (lo:=2751) (hi:=2900) dat90_123_38_17 sav123_38_17_14_25000 sav123_38_17_11_143 (by decide +kernel),by decide +kernel⟩
theorem probe36 : Probe.ready W0 ⟨⟨94,129,39,39,16,10,142⟩,16⟩ := ⟨paired (lo:=2751) (hi:=2900) dat94_129_39_16 sav129_39_16_16_25000 sav129_39_16_10_142 (by decide +kernel),by decide +kernel⟩
theorem probe37 : Probe.ready W0 ⟨⟨87,119,36,36,15,8,134⟩,15⟩ := ⟨paired (lo:=2751) (hi:=2900) dat87_119_36_15 sav119_36_15_15_25000 sav119_36_15_8_134 (by decide +kernel),by decide +kernel⟩
theorem probe38 : Probe.ready W0 ⟨⟨85,116,35,35,16,8,152⟩,16⟩ := ⟨paired (lo:=2751) (hi:=2900) dat85_116_35_16 sav116_35_16_16_25000 sav116_35_16_8_152 (by decide +kernel),by decide +kernel⟩
theorem probe39 : Probe.ready W0 ⟨⟨79,108,32,32,14,6,132⟩,14⟩ := ⟨paired (lo:=2751) (hi:=2900) dat79_108_32_14 sav108_32_14_14_25000 sav108_32_14_6_132 (by decide +kernel),by decide +kernel⟩
theorem probe40 : Probe.ready W0 ⟨⟨76,104,31,31,14,6,146⟩,14⟩ := ⟨paired (lo:=2751) (hi:=2900) dat76_104_31_14 sav104_31_14_14_25000 sav104_31_14_6_146 (by decide +kernel),by decide +kernel⟩
theorem probe41 : Probe.ready W0 ⟨⟨72,98,29,29,13,5,143⟩,13⟩ := ⟨paired (lo:=2751) (hi:=2900) dat72_98_29_13 sav98_29_13_13_25000 sav98_29_13_5_143 (by decide +kernel),by decide +kernel⟩
theorem probe42 : Probe.ready W0 ⟨⟨73,100,30,30,13,5,161⟩,15⟩ := ⟨paired (lo:=2751) (hi:=2900) dat73_100_30_13 sav100_30_13_15_25000 sav100_30_13_5_161 (by decide +kernel),by decide +kernel⟩
theorem probe43 : Probe.ready W0 ⟨⟨72,98,29,29,13,5,161⟩,14⟩ := ⟨paired (lo:=2751) (hi:=2900) dat72_98_29_13 sav98_29_13_14_25000 sav98_29_13_5_161 (by decide +kernel),by decide +kernel⟩
theorem probe44 : Probe.ready W0 ⟨⟨66,90,27,27,12,4,144⟩,12⟩ := ⟨paired (lo:=2751) (hi:=2900) dat66_90_27_12 sav90_27_12_12_25000 sav90_27_12_4_144 (by decide +kernel),by decide +kernel⟩
theorem probe45 : Probe.ready W0 ⟨⟨66,90,27,27,13,4,165⟩,13⟩ := ⟨paired (lo:=2751) (hi:=2900) dat66_90_27_13 sav90_27_13_13_25000 sav90_27_13_4_165 (by decide +kernel),by decide +kernel⟩
end Bank2751

end Koala7049
