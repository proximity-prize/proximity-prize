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
namespace Bank1181
def W0 : WindowCert := ⟨1181,1480,![⟨235,320,103,103,48,4,70197⟩, ⟨235,320,103,103,48,4,70197⟩, ⟨235,320,103,103,48,4,70197⟩, ⟨235,320,103,103,48,4,70197⟩, ⟨235,320,103,103,48,4,70197⟩, ⟨224,304,99,99,46,3,65678⟩, ⟨293,399,129,129,61,10,100131⟩, ⟨293,399,129,129,61,10,100131⟩, ⟨293,399,129,129,61,10,100131⟩, ⟨234,318,104,104,48,1,1584⟩],⟨100,136,43,43,19,5,179⟩,⟨100,136,43,43,19,5,179⟩,0,0,0,⟨100,255,83,83,40,5,179⟩,⟨100,255,83,83,40,5,179⟩,⟨100,255,83,83,40,5,179⟩,false⟩
private theorem valid3 : rowCheck 1181 1480 1 ⟨235,320,103,103,48,4,70197⟩ := ordinary (l:=1) (lo:=1181) (hi:=1480) dat235_320_103_48 sav320_103_48_4_70197 (by decide +kernel)
private theorem valid4 : rowCheck 1181 1480 1 ⟨235,320,103,103,48,4,70197⟩ := ordinary (l:=1) (lo:=1181) (hi:=1480) dat235_320_103_48 sav320_103_48_4_70197 (by decide +kernel)
private theorem valid5 : rowCheck 1181 1480 1 ⟨224,304,99,99,46,3,65678⟩ := ordinary (l:=1) (lo:=1181) (hi:=1480) dat224_304_99_46 sav304_99_46_3_65678 (by decide +kernel)
private theorem valid6 : rowCheck 1181 1480 1 ⟨293,399,129,129,61,10,100131⟩ := ordinary (l:=1) (lo:=1181) (hi:=1480) dat293_399_129_61 sav399_129_61_10_100131 (by decide +kernel)
private theorem valid7 : rowCheck 1181 1480 1 ⟨293,399,129,129,61,10,100131⟩ := ordinary (l:=1) (lo:=1181) (hi:=1480) dat293_399_129_61 sav399_129_61_10_100131 (by decide +kernel)
private theorem valid8 : rowCheck 1181 1480 1 ⟨293,399,129,129,61,10,100131⟩ := ordinary (l:=1) (lo:=1181) (hi:=1480) dat293_399_129_61 sav399_129_61_10_100131 (by decide +kernel)
private theorem valid9 : rowCheck 1181 1480 1 ⟨234,318,104,104,48,1,1584⟩ := ordinary (l:=1) (lo:=1181) (hi:=1480) dat234_318_104_48 sav318_104_48_1_1584 (by decide +kernel)
private theorem valid10 : rowCheck 1181 1480 2 ⟨100,136,43,43,19,5,179⟩ := ordinary (l:=2) (lo:=1181) (hi:=1480) dat100_136_43_19 sav136_43_19_5_179 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨186,253,82,82,38,90,180⟩,5⟩ := ⟨paired (lo:=1181) (hi:=1480) dat186_253_82_38 sav253_82_38_5_25000 sav253_82_38_90_180 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨174,237,76,76,36,90,181⟩,3⟩ := ⟨paired (lo:=1181) (hi:=1480) dat174_237_76_36 sav237_76_36_3_25000 sav237_76_36_90_181 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨168,228,74,74,35,90,181⟩,2⟩ := ⟨paired (lo:=1181) (hi:=1480) dat168_228_74_35 sav228_74_35_2_25000 sav228_74_35_90_181 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨184,251,80,80,38,62,188⟩,12⟩ := ⟨paired (lo:=1181) (hi:=1480) dat184_251_80_38 sav251_80_38_12_25000 sav251_80_38_62_188 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨163,222,71,71,33,60,182⟩,7⟩ := ⟨paired (lo:=1181) (hi:=1480) dat163_222_71_33 sav222_71_33_7_25000 sav222_71_33_60_182 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨155,211,67,67,31,60,182⟩,5⟩ := ⟨paired (lo:=1181) (hi:=1480) dat155_211_67_31 sav211_67_31_5_25000 sav211_67_31_60_182 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨179,244,78,78,35,39,199⟩,23⟩ := ⟨paired (lo:=1181) (hi:=1480) dat179_244_78_35 sav244_78_35_23_25000 sav244_78_35_39_199 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨146,199,63,63,29,36,184⟩,11⟩ := ⟨paired (lo:=1181) (hi:=1480) dat146_199_63_29 sav199_63_29_11_25000 sav199_63_29_36_184 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨133,181,58,58,26,35,179⟩,7⟩ := ⟨paired (lo:=1181) (hi:=1480) dat133_181_58_26 sav181_58_26_7_25000 sav181_58_26_35_179 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨186,253,81,81,37,44,224⟩,26⟩ := ⟨paired (lo:=1181) (hi:=1480) dat186_253_81_37 sav253_81_37_26_25000 sav253_81_37_44_224 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨171,233,75,75,34,34,209⟩,25⟩ := ⟨paired (lo:=1181) (hi:=1480) dat171_233_75_34 sav233_75_34_25_25000 sav233_75_34_34_209 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨145,197,63,63,29,29,179⟩,14⟩ := ⟨paired (lo:=1181) (hi:=1480) dat145_197_63_29 sav197_63_29_14_25000 sav197_63_29_29_179 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨131,178,57,57,26,29,179⟩,9⟩ := ⟨paired (lo:=1181) (hi:=1480) dat131_178_57_26 sav178_57_26_9_25000 sav178_57_26_29_179 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨187,255,81,81,37,39,239⟩,32⟩ := ⟨paired (lo:=1181) (hi:=1480) dat187_255_81_37 sav255_81_37_32_25000 sav255_81_37_39_239 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨157,214,68,68,30,31,223⟩,22⟩ := ⟨paired (lo:=1181) (hi:=1480) dat157_214_68_30 sav214_68_30_22_25000 sav214_68_30_31_223 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨145,197,63,63,30,26,188⟩,17⟩ := ⟨paired (lo:=1181) (hi:=1480) dat145_197_63_30 sav197_63_30_17_25000 sav197_63_30_26_188 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨131,179,56,56,26,25,181⟩,11⟩ := ⟨paired (lo:=1181) (hi:=1480) dat131_179_56_26 sav179_56_26_11_25000 sav179_56_26_25_181 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨187,254,81,81,37,34,244⟩,37⟩ := ⟨paired (lo:=1181) (hi:=1480) dat187_254_81_37 sav254_81_37_37_25000 sav254_81_37_34_244 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨151,206,65,65,29,23,215⟩,25⟩ := ⟨paired (lo:=1181) (hi:=1480) dat151_206_65_29 sav206_65_29_25_25000 sav206_65_29_23_215 (by decide +kernel),by decide +kernel⟩
theorem probe19 : Probe.ready W0 ⟨⟨135,184,58,58,27,21,197⟩,17⟩ := ⟨paired (lo:=1181) (hi:=1480) dat135_184_58_27 sav184_58_27_17_25000 sav184_58_27_21_197 (by decide +kernel),by decide +kernel⟩
theorem probe20 : Probe.ready W0 ⟨⟨129,176,55,55,25,20,188⟩,14⟩ := ⟨paired (lo:=1181) (hi:=1480) dat129_176_55_25 sav176_55_25_14_25000 sav176_55_25_20_188 (by decide +kernel),by decide +kernel⟩
theorem probe21 : Probe.ready W0 ⟨⟨187,255,80,80,37,27,251⟩,45⟩ := ⟨paired (lo:=1181) (hi:=1480) dat187_255_80_37 sav255_80_37_45_25000 sav255_80_37_27_251 (by decide +kernel),by decide +kernel⟩
theorem probe22 : Probe.ready W0 ⟨⟨141,192,61,61,27,17,215⟩,26⟩ := ⟨paired (lo:=1181) (hi:=1480) dat141_192_61_27 sav192_61_27_26_25000 sav192_61_27_17_215 (by decide +kernel),by decide +kernel⟩
theorem probe23 : Probe.ready W0 ⟨⟨132,180,57,57,26,16,203⟩,21⟩ := ⟨paired (lo:=1181) (hi:=1480) dat132_180_57_26 sav180_57_26_21_25000 sav180_57_26_16_203 (by decide +kernel),by decide +kernel⟩
theorem probe24 : Probe.ready W0 ⟨⟨125,170,54,54,25,15,191⟩,17⟩ := ⟨paired (lo:=1181) (hi:=1480) dat125_170_54_25 sav170_54_25_17_25000 sav170_54_25_15_191 (by decide +kernel),by decide +kernel⟩
theorem probe25 : Probe.ready W0 ⟨⟨187,254,81,81,38,20,251⟩,55⟩ := ⟨paired (lo:=1181) (hi:=1480) dat187_254_81_38 sav254_81_38_55_25000 sav254_81_38_20_251 (by decide +kernel),by decide +kernel⟩
theorem probe26 : Probe.ready W0 ⟨⟨132,180,57,57,25,14,224⟩,25⟩ := ⟨paired (lo:=1181) (hi:=1480) dat132_180_57_25 sav180_57_25_25_25000 sav180_57_25_14_224 (by decide +kernel),by decide +kernel⟩
theorem probe27 : Probe.ready W0 ⟨⟨125,170,54,54,25,13,209⟩,21⟩ := ⟨paired (lo:=1181) (hi:=1480) dat125_170_54_25 sav170_54_25_21_25000 sav170_54_25_13_209 (by decide +kernel),by decide +kernel⟩
theorem probe28 : Probe.ready W0 ⟨⟨128,175,55,55,25,12,220⟩,25⟩ := ⟨paired (lo:=1181) (hi:=1480) dat128_175_55_25 sav175_55_25_25_25000 sav175_55_25_12_220 (by decide +kernel),by decide +kernel⟩
theorem probe29 : Probe.ready W0 ⟨⟨123,168,52,52,24,12,220⟩,21⟩ := ⟨paired (lo:=1181) (hi:=1480) dat123_168_52_24 sav168_52_24_21_25000 sav168_52_24_12_220 (by decide +kernel),by decide +kernel⟩
theorem probe30 : Probe.ready W0 ⟨⟨124,169,53,53,24,10,207⟩,24⟩ := ⟨paired (lo:=1181) (hi:=1480) dat124_169_53_24 sav169_53_24_24_25000 sav169_53_24_10_207 (by decide +kernel),by decide +kernel⟩
theorem probe31 : Probe.ready W0 ⟨⟨124,169,53,53,26,10,230⟩,26⟩ := ⟨paired (lo:=1181) (hi:=1480) dat124_169_53_26 sav169_53_26_26_25000 sav169_53_26_10_230 (by decide +kernel),by decide +kernel⟩
theorem probe32 : Probe.ready W0 ⟨⟨133,181,57,57,26,9,239⟩,35⟩ := ⟨paired (lo:=1181) (hi:=1480) dat133_181_57_26 sav181_57_26_35_25000 sav181_57_26_9_239 (by decide +kernel),by decide +kernel⟩
end Bank1181

end Koala7049
