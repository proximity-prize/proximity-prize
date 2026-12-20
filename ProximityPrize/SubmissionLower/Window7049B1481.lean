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
namespace Bank1481
def W0 : WindowCert := ⟨1481,1760,![⟨230,313,102,102,47,3,66408⟩, ⟨230,313,102,102,47,3,66408⟩, ⟨230,313,102,102,47,3,66408⟩, ⟨230,313,102,102,47,3,66408⟩, ⟨230,313,102,102,47,3,66408⟩, ⟨217,295,96,96,45,2,62516⟩, ⟨243,331,107,107,50,4,69401⟩, ⟨291,396,128,128,60,8,116495⟩, ⟨336,457,148,148,70,12,186547⟩, ⟨247,336,109,109,51,1,1593⟩],⟨91,124,39,39,18,5,166⟩,⟨91,124,39,39,18,5,166⟩,0,0,0,⟨91,259,84,84,40,5,166⟩,⟨91,259,84,84,40,5,166⟩,⟨91,259,84,84,40,5,166⟩,false⟩
private theorem valid3 : rowCheck 1481 1760 1 ⟨230,313,102,102,47,3,66408⟩ := ordinary (l:=1) (lo:=1481) (hi:=1760) dat230_313_102_47 sav313_102_47_3_66408 (by decide +kernel)
private theorem valid4 : rowCheck 1481 1760 1 ⟨230,313,102,102,47,3,66408⟩ := ordinary (l:=1) (lo:=1481) (hi:=1760) dat230_313_102_47 sav313_102_47_3_66408 (by decide +kernel)
private theorem valid5 : rowCheck 1481 1760 1 ⟨217,295,96,96,45,2,62516⟩ := ordinary (l:=1) (lo:=1481) (hi:=1760) dat217_295_96_45 sav295_96_45_2_62516 (by decide +kernel)
private theorem valid6 : rowCheck 1481 1760 1 ⟨243,331,107,107,50,4,69401⟩ := ordinary (l:=1) (lo:=1481) (hi:=1760) dat243_331_107_50 sav331_107_50_4_69401 (by decide +kernel)
private theorem valid7 : rowCheck 1481 1760 1 ⟨291,396,128,128,60,8,116495⟩ := ordinary (l:=1) (lo:=1481) (hi:=1760) dat291_396_128_60 sav396_128_60_8_116495 (by decide +kernel)
private theorem valid8 : rowCheck 1481 1760 1 ⟨336,457,148,148,70,12,186547⟩ := ordinary (l:=1) (lo:=1481) (hi:=1760) dat336_457_148_70 sav457_148_70_12_186547 (by decide +kernel)
private theorem valid9 : rowCheck 1481 1760 1 ⟨247,336,109,109,51,1,1593⟩ := ordinary (l:=1) (lo:=1481) (hi:=1760) dat247_336_109_51 sav336_109_51_1_1593 (by decide +kernel)
private theorem valid10 : rowCheck 1481 1760 2 ⟨91,124,39,39,18,5,166⟩ := ordinary (l:=2) (lo:=1481) (hi:=1760) dat91_124_39_18 sav124_39_18_5_166 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨185,252,81,81,38,84,169⟩,5⟩ := ⟨paired (lo:=1481) (hi:=1760) dat185_252_81_38 sav252_81_38_5_25000 sav252_81_38_84_169 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨170,231,75,75,35,84,169⟩,3⟩ := ⟨paired (lo:=1481) (hi:=1760) dat170_231_75_35 sav231_75_35_3_25000 sav231_75_35_84_169 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨163,222,71,71,33,84,169⟩,2⟩ := ⟨paired (lo:=1481) (hi:=1760) dat163_222_71_33 sav222_71_33_2_25000 sav222_71_33_84_169 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨187,255,82,82,38,60,182⟩,13⟩ := ⟨paired (lo:=1481) (hi:=1760) dat187_255_82_38 sav255_82_38_13_25000 sav255_82_38_60_182 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨158,215,69,69,32,56,170⟩,7⟩ := ⟨paired (lo:=1481) (hi:=1760) dat158_215_69_32 sav215_69_32_7_25000 sav215_69_32_56_170 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨143,195,62,62,29,56,170⟩,4⟩ := ⟨paired (lo:=1481) (hi:=1760) dat143_195_62_29 sav195_62_29_4_25000 sav195_62_29_56_170 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨173,236,75,75,34,49,199⟩,16⟩ := ⟨paired (lo:=1481) (hi:=1760) dat173_236_75_34 sav236_75_34_16_25000 sav236_75_34_49_199 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨146,199,63,63,30,42,171⟩,9⟩ := ⟨paired (lo:=1481) (hi:=1760) dat146_199_63_30 sav199_63_30_9_25000 sav199_63_30_42_171 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨130,177,56,56,26,42,170⟩,5⟩ := ⟨paired (lo:=1481) (hi:=1760) dat130_177_56_26 sav177_56_26_5_25000 sav177_56_26_42_170 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨190,259,83,83,38,49,199⟩,21⟩ := ⟨paired (lo:=1481) (hi:=1760) dat190_259_83_38 sav259_83_38_21_25000 sav259_83_38_49_199 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨168,229,73,73,33,38,194⟩,20⟩ := ⟨paired (lo:=1481) (hi:=1760) dat168_229_73_33 sav229_73_33_20_25000 sav229_73_33_38_194 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨140,191,60,60,28,33,169⟩,11⟩ := ⟨paired (lo:=1481) (hi:=1760) dat140_191_60_28 sav191_60_28_11_25000 sav191_60_28_33_169 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨126,172,54,54,24,33,169⟩,7⟩ := ⟨paired (lo:=1481) (hi:=1760) dat126_172_54_24 sav172_54_24_7_25000 sav172_54_24_33_169 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨188,256,82,82,37,44,224⟩,27⟩ := ⟨paired (lo:=1481) (hi:=1760) dat188_256_82_37 sav256_82_37_27_25000 sav256_82_37_44_224 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨169,230,73,73,34,33,203⟩,25⟩ := ⟨paired (lo:=1481) (hi:=1760) dat169_230_73_34 sav230_73_34_25_25000 sav230_73_34_33_203 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨139,189,60,60,28,27,167⟩,14⟩ := ⟨paired (lo:=1481) (hi:=1760) dat139_189_60_28 sav189_60_28_14_25000 sav189_60_28_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨124,169,53,53,24,27,167⟩,9⟩ := ⟨paired (lo:=1481) (hi:=1760) dat124_169_53_24 sav169_53_24_9_25000 sav169_53_24_27_167 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨190,259,83,83,39,39,239⟩,34⟩ := ⟨paired (lo:=1481) (hi:=1760) dat190_259_83_39 sav259_83_39_34_25000 sav259_83_39_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨142,194,61,61,28,25,181⟩,18⟩ := ⟨paired (lo:=1481) (hi:=1760) dat142_194_61_28 sav194_61_28_18_25000 sav194_61_28_25_181 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨123,167,53,53,25,23,167⟩,11⟩ := ⟨paired (lo:=1481) (hi:=1760) dat123_167_53_25 sav167_53_25_11_25000 sav167_53_25_23_167 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨119,162,50,50,23,25,181⟩,9⟩ := ⟨paired (lo:=1481) (hi:=1760) dat119_162_50_23 sav162_50_23_9_25000 sav162_50_23_25_181 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨190,258,83,83,39,34,244⟩,39⟩ := ⟨paired (lo:=1481) (hi:=1760) dat190_258_83_39 sav258_83_39_39_25000 sav258_83_39_34_244 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨138,188,59,59,28,23,191⟩,19⟩ := ⟨paired (lo:=1481) (hi:=1760) dat138_188_59_28 sav188_59_28_19_25000 sav188_59_28_23_191 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨126,171,54,54,25,21,175⟩,14⟩ := ⟨paired (lo:=1481) (hi:=1760) dat126_171_54_25 sav171_54_25_14_25000 sav171_54_25_21_175 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨120,164,50,50,23,20,167⟩,11⟩ := ⟨paired (lo:=1481) (hi:=1760) dat120_164_50_23 sav164_50_23_11_25000 sav164_50_23_20_167 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨190,259,83,83,39,31,255⟩,44⟩ := ⟨paired (lo:=1481) (hi:=1760) dat190_259_83_39 sav259_83_39_44_25000 sav259_83_39_31_255 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨128,175,55,55,25,18,189⟩,19⟩ := ⟨paired (lo:=1481) (hi:=1760) dat128_175_55_25 sav175_55_25_19_25000 sav175_55_25_18_189 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨124,169,53,53,24,18,189⟩,17⟩ := ⟨paired (lo:=1481) (hi:=1760) dat124_169_53_24 sav169_53_24_17_25000 sav169_53_24_18_189 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨117,160,50,50,24,17,179⟩,14⟩ := ⟨paired (lo:=1481) (hi:=1760) dat117_160_50_24 sav160_50_24_14_25000 sav160_50_24_17_179 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨190,259,82,82,38,24,249⟩,51⟩ := ⟨paired (lo:=1481) (hi:=1760) dat190_259_82_38 sav259_82_38_51_25000 sav259_82_38_24_249 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨127,173,54,54,25,16,220⟩,23⟩ := ⟨paired (lo:=1481) (hi:=1760) dat127_173_54_25 sav173_54_25_23_25000 sav173_54_25_16_220 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨122,166,53,53,25,14,194⟩,21⟩ := ⟨paired (lo:=1481) (hi:=1760) dat122_166_53_25 sav166_53_25_21_25000 sav166_53_25_14_194 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨115,157,49,49,23,13,181⟩,17⟩ := ⟨paired (lo:=1481) (hi:=1760) dat115_157_49_23 sav157_49_23_17_25000 sav157_49_23_13_181 (by decide +kernel),by decide +kernel⟩
theorem probe33 : Probe.ready W0 ⟨⟨189,257,82,82,38,18,246⟩,59⟩ := ⟨paired (lo:=1481) (hi:=1760) dat189_257_82_38 sav257_82_38_59_25000 sav257_82_38_18_246 (by decide +kernel),by decide +kernel⟩
theorem probe34 : Probe.ready W0 ⟨⟨123,168,53,53,24,12,194⟩,24⟩ := ⟨paired (lo:=1481) (hi:=1760) dat123_168_53_24 sav168_53_24_24_25000 sav168_53_24_12_194 (by decide +kernel),by decide +kernel⟩
theorem probe35 : Probe.ready W0 ⟨⟨120,164,50,50,23,13,209⟩,21⟩ := ⟨paired (lo:=1481) (hi:=1760) dat120_164_50_23 sav164_50_23_21_25000 sav164_50_23_13_209 (by decide +kernel),by decide +kernel⟩
theorem probe36 : Probe.ready W0 ⟨⟨114,156,48,48,21,10,197⟩,21⟩ := ⟨paired (lo:=1481) (hi:=1760) dat114_156_48_21 sav156_48_21_21_25000 sav156_48_21_10_197 (by decide +kernel),by decide +kernel⟩
theorem probe37 : Probe.ready W0 ⟨⟨116,158,49,49,22,9,209⟩,25⟩ := ⟨paired (lo:=1481) (hi:=1760) dat116_158_49_22 sav158_49_22_25_25000 sav158_49_22_9_209 (by decide +kernel),by decide +kernel⟩
theorem probe38 : Probe.ready W0 ⟨⟨115,157,49,49,22,8,215⟩,27⟩ := ⟨paired (lo:=1481) (hi:=1760) dat115_157_49_22 sav157_49_22_27_25000 sav157_49_22_8_215 (by decide +kernel),by decide +kernel⟩
end Bank1481

end Koala7049
