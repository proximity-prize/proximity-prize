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
namespace Bank876
def W0 : WindowCert := ⟨876,1180,![⟨233,317,103,103,48,5,69103⟩, ⟨233,317,103,103,48,5,69103⟩, ⟨233,317,103,103,48,5,69103⟩, ⟨233,317,103,103,48,5,69103⟩, ⟨233,317,103,103,48,5,69103⟩, ⟨225,306,99,99,47,4,69103⟩, ⟨264,359,116,116,55,9,98585⟩, ⟨270,367,120,120,57,10,92163⟩, ⟨270,367,120,120,57,10,92163⟩, ⟨223,303,98,98,47,1,1596⟩],⟨130,177,57,57,26,8,196⟩,⟨130,177,57,57,26,8,196⟩,0,0,0,⟨130,255,83,83,40,8,196⟩,⟨130,255,83,83,40,8,196⟩,⟨130,255,83,83,40,8,196⟩,false⟩
private theorem valid3 : rowCheck 876 1180 1 ⟨233,317,103,103,48,5,69103⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat233_317_103_48 sav317_103_48_5_69103 (by decide +kernel)
private theorem valid4 : rowCheck 876 1180 1 ⟨233,317,103,103,48,5,69103⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat233_317_103_48 sav317_103_48_5_69103 (by decide +kernel)
private theorem valid5 : rowCheck 876 1180 1 ⟨225,306,99,99,47,4,69103⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat225_306_99_47 sav306_99_47_4_69103 (by decide +kernel)
private theorem valid6 : rowCheck 876 1180 1 ⟨264,359,116,116,55,9,98585⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat264_359_116_55 sav359_116_55_9_98585 (by decide +kernel)
private theorem valid7 : rowCheck 876 1180 1 ⟨270,367,120,120,57,10,92163⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat270_367_120_57 sav367_120_57_10_92163 (by decide +kernel)
private theorem valid8 : rowCheck 876 1180 1 ⟨270,367,120,120,57,10,92163⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat270_367_120_57 sav367_120_57_10_92163 (by decide +kernel)
private theorem valid9 : rowCheck 876 1180 1 ⟨223,303,98,98,47,1,1596⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat223_303_98_47 sav303_98_47_1_1596 (by decide +kernel)
private theorem valid10 : rowCheck 876 1180 2 ⟨130,177,57,57,26,8,196⟩ := ordinary (l:=2) (lo:=876) (hi:=1180) dat130_177_57_26 sav177_57_26_8_196 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨188,255,83,83,39,99,199⟩,5⟩ := ⟨paired (lo:=876) (hi:=1180) dat188_255_83_39 sav255_83_39_5_25000 sav255_83_39_99_199 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨180,245,78,78,37,100,201⟩,3⟩ := ⟨paired (lo:=876) (hi:=1180) dat180_245_78_37 sav245_78_37_3_25000 sav245_78_37_100_201 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨175,238,76,76,35,99,199⟩,2⟩ := ⟨paired (lo:=876) (hi:=1180) dat175_238_76_35 sav238_76_35_2_25000 sav238_76_35_99_199 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨185,252,81,81,38,66,200⟩,12⟩ := ⟨paired (lo:=876) (hi:=1180) dat185_252_81_38 sav252_81_38_12_25000 sav252_81_38_66_200 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨169,230,74,74,34,66,200⟩,7⟩ := ⟨paired (lo:=876) (hi:=1180) dat169_230_74_34 sav230_74_34_7_25000 sav230_74_34_66_200 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨162,221,71,71,33,66,199⟩,5⟩ := ⟨paired (lo:=876) (hi:=1180) dat162_221_71_33 sav221_71_33_5_25000 sav221_71_33_66_199 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨185,251,81,81,38,41,209⟩,25⟩ := ⟨paired (lo:=876) (hi:=1180) dat185_251_81_38 sav251_81_38_25_25000 sav251_81_38_41_209 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨154,209,67,67,31,39,199⟩,11⟩ := ⟨paired (lo:=876) (hi:=1180) dat154_209_67_31 sav209_67_31_11_25000 sav209_67_31_39_199 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨143,195,62,62,29,39,199⟩,7⟩ := ⟨paired (lo:=876) (hi:=1180) dat143_195_62_29 sav195_62_29_7_25000 sav195_62_29_39_199 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨186,253,82,82,38,43,219⟩,26⟩ := ⟨paired (lo:=876) (hi:=1180) dat186_253_82_38 sav253_82_38_26_25000 sav253_82_38_43_219 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨175,238,76,76,35,36,221⟩,25⟩ := ⟨paired (lo:=876) (hi:=1180) dat175_238_76_35 sav238_76_35_25_25000 sav238_76_35_36_221 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨147,200,63,63,29,33,203⟩,11⟩ := ⟨paired (lo:=876) (hi:=1180) dat147_200_63_29 sav200_63_29_11_25000 sav200_63_29_33_203 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨141,192,61,61,28,32,197⟩,9⟩ := ⟨paired (lo:=876) (hi:=1180) dat141_192_61_28 sav192_61_28_9_25000 sav192_61_28_32_197 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨187,254,82,82,38,39,239⟩,32⟩ := ⟨paired (lo:=876) (hi:=1180) dat187_254_82_38 sav254_82_38_32_25000 sav254_82_38_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨167,227,73,73,34,30,216⟩,25⟩ := ⟨paired (lo:=876) (hi:=1180) dat167_227_73_34 sav227_73_34_25_25000 sav227_73_34_30_216 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨153,209,66,66,31,28,202⟩,17⟩ := ⟨paired (lo:=876) (hi:=1180) dat153_209_66_31 sav209_66_31_17_25000 sav209_66_31_28_202 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨146,199,64,64,30,28,201⟩,14⟩ := ⟨paired (lo:=876) (hi:=1180) dat146_199_64_30 sav199_64_30_14_25000 sav199_64_30_28_201 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨187,255,82,82,37,33,237⟩,37⟩ := ⟨paired (lo:=876) (hi:=1180) dat187_255_82_37 sav255_82_37_37_25000 sav255_82_37_33_237 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨158,215,69,69,32,21,241⟩,31⟩ := ⟨paired (lo:=876) (hi:=1180) dat158_215_69_32 sav215_69_32_31_25000 sav215_69_32_21_241 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨144,196,62,62,29,19,219⟩,21⟩ := ⟨paired (lo:=876) (hi:=1180) dat144_196_62_29 sav196_62_29_21_25000 sav196_62_29_19_219 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨138,188,59,59,28,18,208⟩,17⟩ := ⟨paired (lo:=876) (hi:=1180) dat138_188_59_28 sav188_59_28_17_25000 sav188_59_28_18_208 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨186,253,82,82,38,22,252⟩,52⟩ := ⟨paired (lo:=876) (hi:=1180) dat186_253_82_38 sav253_82_38_52_25000 sav253_82_38_22_252 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨151,206,66,66,31,18,246⟩,30⟩ := ⟨paired (lo:=876) (hi:=1180) dat151_206_66_31 sav206_66_31_30_25000 sav206_66_31_18_246 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨187,255,81,81,38,18,246⟩,57⟩ := ⟨paired (lo:=876) (hi:=1180) dat187_255_81_38 sav255_81_38_57_25000 sav255_81_38_18_246 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨136,185,59,59,27,32,196⟩,7⟩ := ⟨paired (lo:=876) (hi:=1180) dat136_185_59_27 sav185_59_27_7_25000 sav185_59_27_32_196 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨151,205,66,66,31,20,230⟩,26⟩ := ⟨paired (lo:=876) (hi:=1180) dat151_205_66_31 sav205_66_31_26_25000 sav205_66_31_20_230 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨146,199,63,63,29,17,233⟩,26⟩ := ⟨paired (lo:=876) (hi:=1180) dat146_199_63_29 sav199_63_29_26_25000 sav199_63_29_17_233 (by decide +kernel),by decide +kernel⟩
end Bank876

end Koala7049
