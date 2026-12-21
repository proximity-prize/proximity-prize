import ProximityPrize.SubmissionLower.Main7049G10
import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G13
import ProximityPrize.SubmissionLower.Main7049G17
import ProximityPrize.SubmissionLower.Main7049G18
import ProximityPrize.SubmissionLower.Main7049G19
import ProximityPrize.SubmissionLower.Main7049G20
import ProximityPrize.SubmissionLower.Main7049G22
import ProximityPrize.SubmissionLower.Main7049G27
import ProximityPrize.SubmissionLower.Main7049G28
import ProximityPrize.SubmissionLower.Main7049G29
import ProximityPrize.SubmissionLower.Main7049G3
import ProximityPrize.SubmissionLower.Main7049G30
import ProximityPrize.SubmissionLower.Main7049G31
import ProximityPrize.SubmissionLower.Main7049G32
import ProximityPrize.SubmissionLower.Main7049G33
import ProximityPrize.SubmissionLower.Main7049G4
import ProximityPrize.SubmissionLower.Main7049G42
import ProximityPrize.SubmissionLower.Main7049G43
import ProximityPrize.SubmissionLower.Main7049G44
import ProximityPrize.SubmissionLower.Main7049G45
import ProximityPrize.SubmissionLower.Main7049G46
import ProximityPrize.SubmissionLower.Main7049G47
import ProximityPrize.SubmissionLower.Main7049G48
import ProximityPrize.SubmissionLower.Main7049G49
import ProximityPrize.SubmissionLower.Main7049G6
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
namespace Bank876
def W0 : WindowCert := ⟨876,1180,![⟨204,278,91,91,43,1,80826⟩, ⟨223,303,99,99,47,3,27919⟩, ⟨231,314,102,102,48,4,88562⟩, ⟨239,325,106,106,49,5,169097⟩, ⟨255,347,113,113,53,7,107627⟩, ⟨248,338,109,109,52,6,107627⟩, ⟨273,371,120,120,57,9,34532⟩, ⟨279,379,124,124,59,10,39481⟩, ⟨279,379,124,124,59,10,39481⟩, ⟨235,319,103,103,49,1,1474⟩],⟨130,177,57,57,26,8,204⟩,⟨130,177,57,57,26,8,204⟩,0,0,0,⟨130,261,85,85,40,8,204⟩,⟨130,261,85,85,40,8,204⟩,⟨130,261,85,85,40,8,204⟩,false⟩
private theorem valid0 : rowCheck 876 1180 1 ⟨204,278,91,91,43,1,80826⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat204_278_91_43 sav278_91_43_1_80826 (by decide +kernel)
private theorem valid1 : rowCheck 876 1180 1 ⟨223,303,99,99,47,3,27919⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat223_303_99_47 sav303_99_47_3_27919 (by decide +kernel)
private theorem valid2 : rowCheck 876 1180 1 ⟨231,314,102,102,48,4,88562⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat231_314_102_48 sav314_102_48_4_88562 (by decide +kernel)
private theorem valid3 : rowCheck 876 1180 1 ⟨239,325,106,106,49,5,169097⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat239_325_106_49 sav325_106_49_5_169097 (by decide +kernel)
private theorem valid4 : rowCheck 876 1180 1 ⟨255,347,113,113,53,7,107627⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat255_347_113_53 sav347_113_53_7_107627 (by decide +kernel)
private theorem valid5 : rowCheck 876 1180 1 ⟨248,338,109,109,52,6,107627⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat248_338_109_52 sav338_109_52_6_107627 (by decide +kernel)
private theorem valid6 : rowCheck 876 1180 1 ⟨273,371,120,120,57,9,34532⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat273_371_120_57 sav371_120_57_9_34532 (by decide +kernel)
private theorem valid7 : rowCheck 876 1180 1 ⟨279,379,124,124,59,10,39481⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat279_379_124_59 sav379_124_59_10_39481 (by decide +kernel)
private theorem valid8 : rowCheck 876 1180 1 ⟨279,379,124,124,59,10,39481⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat279_379_124_59 sav379_124_59_10_39481 (by decide +kernel)
private theorem valid9 : rowCheck 876 1180 1 ⟨235,319,103,103,49,1,1474⟩ := ordinary (l:=1) (lo:=876) (hi:=1180) dat235_319_103_49 sav319_103_49_1_1474 (by decide +kernel)
private theorem valid10 : rowCheck 876 1180 2 ⟨130,177,57,57,26,8,204⟩ := ordinary (l:=2) (lo:=876) (hi:=1180) dat130_177_57_26 sav177_57_26_8_204 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨192,261,85,85,40,102,205⟩,5⟩ := ⟨paired (lo:=876) (hi:=1180) dat192_261_85_40 sav261_85_40_5_25000 sav261_85_40_102_205 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨184,251,80,80,38,102,205⟩,3⟩ := ⟨paired (lo:=876) (hi:=1180) dat184_251_80_38 sav251_80_38_3_25000 sav251_80_38_102_205 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨179,244,78,78,36,102,205⟩,2⟩ := ⟨paired (lo:=876) (hi:=1180) dat179_244_78_36 sav244_78_36_2_25000 sav244_78_36_102_205 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨189,257,83,83,39,68,206⟩,12⟩ := ⟨paired (lo:=876) (hi:=1180) dat189_257_83_39 sav257_83_39_12_25000 sav257_83_39_68_206 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨174,236,76,76,35,68,206⟩,7⟩ := ⟨paired (lo:=876) (hi:=1180) dat174_236_76_35 sav236_76_35_7_25000 sav236_76_35_68_206 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨167,227,73,73,34,68,206⟩,5⟩ := ⟨paired (lo:=876) (hi:=1180) dat167_227_73_34 sav227_73_34_5_25000 sav227_73_34_68_206 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨189,257,83,83,39,41,209⟩,25⟩ := ⟨paired (lo:=876) (hi:=1180) dat189_257_83_39 sav257_83_39_25_25000 sav257_83_39_41_209 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨157,214,68,68,32,40,204⟩,11⟩ := ⟨paired (lo:=876) (hi:=1180) dat157_214_68_32 sav214_68_32_11_25000 sav214_68_32_40_204 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨146,198,64,64,30,40,204⟩,7⟩ := ⟨paired (lo:=876) (hi:=1180) dat146_198_64_30 sav198_64_30_7_25000 sav198_64_30_40_204 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨190,259,84,84,39,43,219⟩,26⟩ := ⟨paired (lo:=876) (hi:=1180) dat190_259_84_39 sav259_84_39_26_25000 sav259_84_39_43_219 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨178,242,78,78,36,36,221⟩,25⟩ := ⟨paired (lo:=876) (hi:=1180) dat178_242_78_36 sav242_78_36_25_25000 sav242_78_36_36_221 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨149,203,65,65,30,34,209⟩,11⟩ := ⟨paired (lo:=876) (hi:=1180) dat149_203_65_30 sav203_65_30_11_25000 sav203_65_30_34_209 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨144,196,63,63,29,34,209⟩,9⟩ := ⟨paired (lo:=876) (hi:=1180) dat144_196_63_29 sav196_63_29_9_25000 sav196_63_29_34_209 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨191,260,84,84,39,39,239⟩,32⟩ := ⟨paired (lo:=876) (hi:=1180) dat191_260_84_39 sav260_84_39_32_25000 sav260_84_39_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨170,231,75,75,35,30,216⟩,25⟩ := ⟨paired (lo:=876) (hi:=1180) dat170_231_75_35 sav231_75_35_25_25000 sav231_75_35_30_216 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨157,214,68,68,32,29,209⟩,17⟩ := ⟨paired (lo:=876) (hi:=1180) dat157_214_68_32 sav214_68_32_17_25000 sav214_68_32_29_209 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨149,203,65,65,30,29,209⟩,14⟩ := ⟨paired (lo:=876) (hi:=1180) dat149_203_65_30 sav203_65_30_14_25000 sav203_65_30_29_209 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨192,261,84,84,37,33,237⟩,37⟩ := ⟨paired (lo:=876) (hi:=1180) dat192_261_84_37 sav261_84_37_37_25000 sav261_84_37_33_237 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨154,209,67,67,31,21,241⟩,26⟩ := ⟨paired (lo:=876) (hi:=1180) dat154_209_67_31 sav209_67_31_26_25000 sav209_67_31_21_241 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨146,198,64,64,30,19,219⟩,21⟩ := ⟨paired (lo:=876) (hi:=1180) dat146_198_64_30 sav198_64_30_21_25000 sav198_64_30_19_219 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨139,189,61,61,28,18,208⟩,17⟩ := ⟨paired (lo:=876) (hi:=1180) dat139_189_61_28 sav189_61_28_17_25000 sav189_61_28_18_208 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨190,259,83,83,38,22,252⟩,52⟩ := ⟨paired (lo:=876) (hi:=1180) dat190_259_83_38 sav259_83_38_52_25000 sav259_83_38_22_252 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨139,189,61,61,28,15,207⟩,20⟩ := ⟨paired (lo:=876) (hi:=1180) dat139_189_61_28 sav189_61_28_20_25000 sav189_61_28_15_207 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨190,259,83,83,38,18,246⟩,57⟩ := ⟨paired (lo:=876) (hi:=1180) dat190_259_83_38 sav259_83_38_57_25000 sav259_83_38_18_246 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨139,189,60,60,28,34,209⟩,7⟩ := ⟨paired (lo:=876) (hi:=1180) dat139_189_60_28 sav189_60_28_7_25000 sav189_60_28_34_209 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨154,209,67,67,31,20,230⟩,26⟩ := ⟨paired (lo:=876) (hi:=1180) dat154_209_67_31 sav209_67_31_26_25000 sav209_67_31_20_230 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨142,193,61,61,28,17,233⟩,21⟩ := ⟨paired (lo:=876) (hi:=1180) dat142_193_61_28 sav193_61_28_21_25000 sav193_61_28_17_233 (by decide +kernel),by decide +kernel⟩
end Bank876

end Koala7049
