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
namespace Bank651
def W0 : WindowCert := ⟨651,875,![⟨233,317,103,103,48,7,67359⟩, ⟨233,317,103,103,48,7,67359⟩, ⟨233,317,103,103,48,7,67359⟩, ⟨233,317,103,103,48,7,67359⟩, ⟨233,317,103,103,48,7,67359⟩, ⟨228,310,100,100,47,6,67359⟩, ⟨306,416,135,135,63,22,59227⟩, ⟨260,354,114,114,54,12,70391⟩, ⟨260,354,114,114,54,12,70391⟩, ⟨212,288,94,94,44,1,1594⟩],⟨141,192,62,62,29,9,219⟩,⟨141,192,62,62,29,9,219⟩,0,0,0,⟨141,300,98,98,47,9,219⟩,⟨141,300,98,98,47,9,219⟩,⟨141,300,98,98,47,9,219⟩,false⟩
private theorem valid3 : rowCheck 651 875 1 ⟨233,317,103,103,48,7,67359⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat233_317_103_48 sav317_103_48_7_67359 (by decide +kernel)
private theorem valid4 : rowCheck 651 875 1 ⟨233,317,103,103,48,7,67359⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat233_317_103_48 sav317_103_48_7_67359 (by decide +kernel)
private theorem valid5 : rowCheck 651 875 1 ⟨228,310,100,100,47,6,67359⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat228_310_100_47 sav310_100_47_6_67359 (by decide +kernel)
private theorem valid6 : rowCheck 651 875 1 ⟨306,416,135,135,63,22,59227⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat306_416_135_63 sav416_135_63_22_59227 (by decide +kernel)
private theorem valid7 : rowCheck 651 875 1 ⟨260,354,114,114,54,12,70391⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat260_354_114_54 sav354_114_54_12_70391 (by decide +kernel)
private theorem valid8 : rowCheck 651 875 1 ⟨260,354,114,114,54,12,70391⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat260_354_114_54 sav354_114_54_12_70391 (by decide +kernel)
private theorem valid9 : rowCheck 651 875 1 ⟨212,288,94,94,44,1,1594⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat212_288_94_44 sav288_94_44_1_1594 (by decide +kernel)
private theorem valid10 : rowCheck 651 875 2 ⟨141,192,62,62,29,9,219⟩ := ordinary (l:=2) (lo:=651) (hi:=875) dat141_192_62_29 sav192_62_29_9_219 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨217,295,95,95,44,74,224⟩,23⟩ := ⟨paired (lo:=651) (hi:=875) dat217_295_95_44 sav295_95_44_23_25000 sav295_95_44_74_224 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨185,252,81,81,37,73,221⟩,11⟩ := ⟨paired (lo:=651) (hi:=875) dat185_252_81_37 sav252_81_37_11_25000 sav252_81_37_73_221 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨180,245,79,79,36,73,221⟩,9⟩ := ⟨paired (lo:=651) (hi:=875) dat180_245_79_36 sav245_79_36_9_25000 sav245_79_36_73_221 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨220,299,96,96,45,74,224⟩,24⟩ := ⟨paired (lo:=651) (hi:=875) dat220_299_96_45 sav299_96_45_24_25000 sav299_96_45_74_224 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨171,233,75,75,35,31,223⟩,25⟩ := ⟨paired (lo:=651) (hi:=875) dat171_233_75_35 sav233_75_35_25_25000 sav233_75_35_31_223 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨159,216,70,70,33,31,222⟩,17⟩ := ⟨paired (lo:=651) (hi:=875) dat159_216_70_33 sav216_70_33_17_25000 sav216_70_33_31_222 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨155,211,67,67,31,31,222⟩,14⟩ := ⟨paired (lo:=651) (hi:=875) dat155_211_67_31 sav211_67_31_14_25000 sav211_67_31_31_222 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨220,299,96,96,44,35,251⟩,58⟩ := ⟨paired (lo:=651) (hi:=875) dat220_299_96_44 sav299_96_44_58_25000 sav299_96_44_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨165,225,72,72,33,22,252⟩,32⟩ := ⟨paired (lo:=651) (hi:=875) dat165_225_72_33 sav225_72_33_32_25000 sav225_72_33_22_252 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨151,206,66,66,31,20,230⟩,21⟩ := ⟨paired (lo:=651) (hi:=875) dat151_206_66_31 sav206_66_31_21_25000 sav206_66_31_20_230 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨146,198,64,64,30,19,219⟩,17⟩ := ⟨paired (lo:=651) (hi:=875) dat146_198_64_30 sav198_64_30_17_25000 sav198_64_30_19_219 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨221,300,97,97,45,22,252⟩,77⟩ := ⟨paired (lo:=651) (hi:=875) dat221_300_97_45 sav300_97_45_77_25000 sav300_97_45_22_252 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨160,218,69,69,32,18,246⟩,31⟩ := ⟨paired (lo:=651) (hi:=875) dat160_218_69_32 sav218_69_32_31_25000 sav218_69_32_18_246 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨220,299,97,97,45,19,256⟩,83⟩ := ⟨paired (lo:=651) (hi:=875) dat220_299_97_45 sav299_97_45_83_25000 sav299_97_45_19_256 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨176,240,76,76,36,73,221⟩,7⟩ := ⟨paired (lo:=651) (hi:=875) dat176_240_76_36 sav240_76_36_7_25000 sav240_76_36_73_221 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨149,203,65,65,30,31,223⟩,11⟩ := ⟨paired (lo:=651) (hi:=875) dat149_203_65_30 sav203_65_30_11_25000 sav203_65_30_31_223 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨143,195,61,61,29,19,219⟩,14⟩ := ⟨paired (lo:=651) (hi:=875) dat143_195_61_29 sav195_61_29_14_25000 sav195_61_29_19_219 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨153,208,67,67,31,18,246⟩,26⟩ := ⟨paired (lo:=651) (hi:=875) dat153_208_67_31 sav208_67_31_26_25000 sav208_67_31_18_246 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨193,263,84,84,39,73,221⟩,14⟩ := ⟨paired (lo:=651) (hi:=875) dat193_263_84_39 sav263_84_39_14_25000 sav263_84_39_73_221 (by decide +kernel),by decide +kernel⟩
end Bank651

end Koala7049
