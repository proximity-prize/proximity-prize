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
namespace Bank1761
def W0 : WindowCert := ⟨1761,2030,![⟨236,321,104,104,49,3,140173⟩, ⟨236,321,104,104,49,3,140173⟩, ⟨236,321,104,104,49,3,140173⟩, ⟨236,321,104,104,49,3,140173⟩, ⟨236,321,104,104,49,3,140173⟩, ⟨222,302,98,98,45,2,58160⟩, ⟨293,399,129,129,61,7,180714⟩, ⟨306,416,136,136,64,8,111946⟩, ⟨333,453,148,148,69,10,118032⟩, ⟨261,355,116,116,54,1,1595⟩],⟨80,109,34,34,15,4,146⟩,⟨80,109,34,34,15,4,146⟩,0,0,0,⟨80,239,77,77,36,4,146⟩,⟨80,239,77,77,36,4,146⟩,⟨80,239,77,77,36,4,146⟩,false⟩
private theorem valid3 : rowCheck 1761 2030 1 ⟨236,321,104,104,49,3,140173⟩ := ordinary (l:=1) (lo:=1761) (hi:=2030) dat236_321_104_49 sav321_104_49_3_140173 (by decide +kernel)
private theorem valid4 : rowCheck 1761 2030 1 ⟨236,321,104,104,49,3,140173⟩ := ordinary (l:=1) (lo:=1761) (hi:=2030) dat236_321_104_49 sav321_104_49_3_140173 (by decide +kernel)
private theorem valid5 : rowCheck 1761 2030 1 ⟨222,302,98,98,45,2,58160⟩ := ordinary (l:=1) (lo:=1761) (hi:=2030) dat222_302_98_45 sav302_98_45_2_58160 (by decide +kernel)
private theorem valid6 : rowCheck 1761 2030 1 ⟨293,399,129,129,61,7,180714⟩ := ordinary (l:=1) (lo:=1761) (hi:=2030) dat293_399_129_61 sav399_129_61_7_180714 (by decide +kernel)
private theorem valid7 : rowCheck 1761 2030 1 ⟨306,416,136,136,64,8,111946⟩ := ordinary (l:=1) (lo:=1761) (hi:=2030) dat306_416_136_64 sav416_136_64_8_111946 (by decide +kernel)
private theorem valid8 : rowCheck 1761 2030 1 ⟨333,453,148,148,69,10,118032⟩ := ordinary (l:=1) (lo:=1761) (hi:=2030) dat333_453_148_69 sav453_148_69_10_118032 (by decide +kernel)
private theorem valid9 : rowCheck 1761 2030 1 ⟨261,355,116,116,54,1,1595⟩ := ordinary (l:=1) (lo:=1761) (hi:=2030) dat261_355_116_54 sav355_116_54_1_1595 (by decide +kernel)
private theorem valid10 : rowCheck 1761 2030 2 ⟨80,109,34,34,15,4,146⟩ := ordinary (l:=2) (lo:=1761) (hi:=2030) dat80_109_34_15 sav109_34_15_4_146 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨176,239,77,77,36,78,157⟩,4⟩ := ⟨paired (lo:=1761) (hi:=2030) dat176_239_77_36 sav239_77_36_4_25000 sav239_77_36_78_157 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨167,227,73,73,34,74,149⟩,3⟩ := ⟨paired (lo:=1761) (hi:=2030) dat167_227_73_34 sav227_73_34_3_25000 sav227_73_34_74_149 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨158,215,69,69,32,75,151⟩,2⟩ := ⟨paired (lo:=1761) (hi:=2030) dat158_215_69_32 sav215_69_32_2_25000 sav215_69_32_75_151 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨173,236,74,74,35,58,176⟩,10⟩ := ⟨paired (lo:=1761) (hi:=2030) dat173_236_74_35 sav236_74_35_10_25000 sav236_74_35_58_176 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨142,193,62,62,29,48,146⟩,5⟩ := ⟨paired (lo:=1761) (hi:=2030) dat142_193_62_29 sav193_62_29_5_25000 sav193_62_29_48_146 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨130,177,57,57,27,50,152⟩,3⟩ := ⟨paired (lo:=1761) (hi:=2030) dat130_177_57_27 sav177_57_27_3_25000 sav177_57_27_50_152 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨171,233,75,75,34,54,164⟩,10⟩ := ⟨paired (lo:=1761) (hi:=2030) dat171_233_75_34 sav233_75_34_10_25000 sav233_75_34_54_164 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨174,237,76,76,36,47,191⟩,17⟩ := ⟨paired (lo:=1761) (hi:=2030) dat174_237_76_36 sav237_76_36_17_25000 sav237_76_36_47_191 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨141,192,61,61,28,38,155⟩,9⟩ := ⟨paired (lo:=1761) (hi:=2030) dat141_192_61_28 sav192_61_28_9_25000 sav192_61_28_38_155 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨122,166,53,53,24,36,147⟩,5⟩ := ⟨paired (lo:=1761) (hi:=2030) dat122_166_53_24 sav166_53_24_5_25000 sav166_53_24_36_147 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨175,238,76,76,35,45,183⟩,17⟩ := ⟨paired (lo:=1761) (hi:=2030) dat175_238_76_35 sav238_76_35_17_25000 sav238_76_35_45_183 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨176,239,76,76,35,40,204⟩,23⟩ := ⟨paired (lo:=1761) (hi:=2030) dat176_239_76_35 sav239_76_35_23_25000 sav239_76_35_40_204 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨135,184,58,58,26,30,154⟩,11⟩ := ⟨paired (lo:=1761) (hi:=2030) dat135_184_58_26 sav184_58_26_11_25000 sav184_58_26_30_154 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨120,163,51,51,24,30,154⟩,7⟩ := ⟨paired (lo:=1761) (hi:=2030) dat120_163_51_24 sav163_51_24_7_25000 sav163_51_24_30_154 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨175,238,76,76,35,39,239⟩,28⟩ := ⟨paired (lo:=1761) (hi:=2030) dat175_238_76_35 sav238_76_35_28_25000 sav238_76_35_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨134,182,58,58,27,27,167⟩,14⟩ := ⟨paired (lo:=1761) (hi:=2030) dat134_182_58_27 sav182_58_27_14_25000 sav182_58_27_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨119,162,50,50,23,25,155⟩,9⟩ := ⟨paired (lo:=1761) (hi:=2030) dat119_162_50_23 sav162_50_23_9_25000 sav162_50_23_25_155 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨175,239,74,74,30,33,237⟩,30⟩ := ⟨paired (lo:=1761) (hi:=2030) dat175_239_74_30 sav239_74_30_30_25000 sav239_74_30_33_237 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨134,183,58,58,27,24,174⟩,17⟩ := ⟨paired (lo:=1761) (hi:=2030) dat134_183_58_27 sav183_58_27_17_25000 sav183_58_27_24_174 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨118,161,50,50,22,22,160⟩,11⟩ := ⟨paired (lo:=1761) (hi:=2030) dat118_161_50_22 sav161_50_22_11_25000 sav161_50_22_22_160 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨121,165,51,51,23,20,167⟩,14⟩ := ⟨paired (lo:=1761) (hi:=2030) dat121_165_51_23 sav165_51_23_14_25000 sav165_51_23_20_167 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨112,152,48,48,22,18,151⟩,11⟩ := ⟨paired (lo:=1761) (hi:=2030) dat112_152_48_22 sav152_48_22_11_25000 sav152_48_22_18_151 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨175,238,76,76,35,29,239⟩,37⟩ := ⟨paired (lo:=1761) (hi:=2030) dat175_238_76_35 sav238_76_35_37_25000 sav238_76_35_29_239 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨116,158,50,50,22,16,169⟩,16⟩ := ⟨paired (lo:=1761) (hi:=2030) dat116_158_50_22 sav158_50_22_16_25000 sav158_50_22_16_169 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨112,153,47,47,22,16,169⟩,14⟩ := ⟨paired (lo:=1761) (hi:=2030) dat112_153_47_22 sav153_47_22_14_25000 sav153_47_22_16_169 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨175,239,74,74,34,24,249⟩,43⟩ := ⟨paired (lo:=1761) (hi:=2030) dat175_239_74_34 sav239_74_34_43_25000 sav239_74_34_24_249 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨117,160,49,49,23,15,191⟩,19⟩ := ⟨paired (lo:=1761) (hi:=2030) dat117_160_49_23 sav160_49_23_19_25000 sav160_49_23_15_191 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨112,152,48,48,22,14,179⟩,17⟩ := ⟨paired (lo:=1761) (hi:=2030) dat112_152_48_22 sav152_48_22_17_25000 sav152_48_22_14_179 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨174,237,75,75,34,20,251⟩,49⟩ := ⟨paired (lo:=1761) (hi:=2030) dat174_237_75_34 sav237_75_34_49_25000 sav237_75_34_20_251 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨116,158,49,49,21,12,181⟩,21⟩ := ⟨paired (lo:=1761) (hi:=2030) dat116_158_49_21 sav158_49_21_21_25000 sav158_49_21_12_181 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨108,148,45,45,21,12,181⟩,17⟩ := ⟨paired (lo:=1761) (hi:=2030) dat108_148_45_21 sav148_45_21_17_25000 sav148_45_21_12_181 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨110,150,46,46,20,11,191⟩,20⟩ := ⟨paired (lo:=1761) (hi:=2030) dat110_150_46_20 sav150_46_20_20_25000 sav150_46_20_11_191 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨110,150,46,46,21,9,189⟩,23⟩ := ⟨paired (lo:=1761) (hi:=2030) dat110_150_46_21 sav150_46_21_23_25000 sav150_46_21_9_189 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨103,140,43,43,20,8,197⟩,21⟩ := ⟨paired (lo:=1761) (hi:=2030) dat103_140_43_20 sav140_43_20_21_25000 sav140_43_20_8_197 (by decide +kernel),by decide +kernel⟩
theorem probe34 : Probe.ready W0 ⟨⟨104,142,44,44,20,7,199⟩,24⟩ := ⟨paired (lo:=1761) (hi:=2030) dat104_142_44_20 sav142_44_20_24_25000 sav142_44_20_7_199 (by decide +kernel),by decide +kernel⟩
end Bank1761

end Koala7049
