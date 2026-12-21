import ProximityPrize.SubmissionLower.Main7049G12
import ProximityPrize.SubmissionLower.Main7049G15
import ProximityPrize.SubmissionLower.Main7049G18
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G20
import ProximityPrize.SubmissionLower.Main7049G23
import ProximityPrize.SubmissionLower.Main7049G27
import ProximityPrize.SubmissionLower.Main7049G28
import ProximityPrize.SubmissionLower.Main7049G29
import ProximityPrize.SubmissionLower.Main7049G3
import ProximityPrize.SubmissionLower.Main7049G30
import ProximityPrize.SubmissionLower.Main7049G31
import ProximityPrize.SubmissionLower.Main7049G32
import ProximityPrize.SubmissionLower.Main7049G4
import ProximityPrize.SubmissionLower.Main7049G43
import ProximityPrize.SubmissionLower.Main7049G44
import ProximityPrize.SubmissionLower.Main7049G45
import ProximityPrize.SubmissionLower.Main7049G46
import ProximityPrize.SubmissionLower.Main7049G47
import ProximityPrize.SubmissionLower.Main7049G48
import ProximityPrize.SubmissionLower.Main7049G5
import ProximityPrize.SubmissionLower.Main7049G6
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
namespace Bank651
def W0 : WindowCert := ⟨651,875,![⟨216,293,96,96,45,3,28858⟩, ⟨229,312,100,100,48,5,135054⟩, ⟨234,318,103,103,48,6,133624⟩, ⟨242,329,107,107,50,7,11257⟩, ⟨246,335,109,109,51,8,20737⟩, ⟨241,328,106,106,50,7,20737⟩, ⟨241,328,106,106,50,7,20737⟩, ⟨241,328,106,106,50,7,20737⟩, ⟨241,328,106,106,50,7,20737⟩, ⟨224,304,99,99,46,1,1337⟩],⟨142,193,62,62,29,9,229⟩,⟨142,193,62,62,29,9,229⟩,0,0,0,⟨141,307,99,99,47,9,229⟩,⟨141,307,99,99,47,9,229⟩,⟨141,307,99,99,47,9,229⟩,false⟩
private theorem valid0 : rowCheck 651 875 1 ⟨216,293,96,96,45,3,28858⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat216_293_96_45 sav293_96_45_3_28858 (by decide +kernel)
private theorem valid1 : rowCheck 651 875 1 ⟨229,312,100,100,48,5,135054⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat229_312_100_48 sav312_100_48_5_135054 (by decide +kernel)
private theorem valid2 : rowCheck 651 875 1 ⟨234,318,103,103,48,6,133624⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat234_318_103_48 sav318_103_48_6_133624 (by decide +kernel)
private theorem valid3 : rowCheck 651 875 1 ⟨242,329,107,107,50,7,11257⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat242_329_107_50 sav329_107_50_7_11257 (by decide +kernel)
private theorem valid4 : rowCheck 651 875 1 ⟨246,335,109,109,51,8,20737⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat246_335_109_51 sav335_109_51_8_20737 (by decide +kernel)
private theorem valid5 : rowCheck 651 875 1 ⟨241,328,106,106,50,7,20737⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat241_328_106_50 sav328_106_50_7_20737 (by decide +kernel)
private theorem valid6 : rowCheck 651 875 1 ⟨241,328,106,106,50,7,20737⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat241_328_106_50 sav328_106_50_7_20737 (by decide +kernel)
private theorem valid7 : rowCheck 651 875 1 ⟨241,328,106,106,50,7,20737⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat241_328_106_50 sav328_106_50_7_20737 (by decide +kernel)
private theorem valid8 : rowCheck 651 875 1 ⟨241,328,106,106,50,7,20737⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat241_328_106_50 sav328_106_50_7_20737 (by decide +kernel)
private theorem valid9 : rowCheck 651 875 1 ⟨224,304,99,99,46,1,1337⟩ := ordinary (l:=1) (lo:=651) (hi:=875) dat224_304_99_46 sav304_99_46_1_1337 (by decide +kernel)
private theorem valid10 : rowCheck 651 875 2 ⟨142,193,62,62,29,9,229⟩ := ordinary (l:=2) (lo:=651) (hi:=875) dat142_193_62_29 sav193_62_29_9_229 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨223,303,98,98,45,76,230⟩,23⟩ := ⟨paired (lo:=651) (hi:=875) dat223_303_98_45 sav303_98_45_23_25000 sav303_98_45_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨190,259,83,83,38,76,230⟩,11⟩ := ⟨paired (lo:=651) (hi:=875) dat190_259_83_38 sav259_83_38_11_25000 sav259_83_38_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨186,253,82,82,37,76,230⟩,9⟩ := ⟨paired (lo:=651) (hi:=875) dat186_253_82_37 sav253_82_37_9_25000 sav253_82_37_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨226,307,99,99,46,76,230⟩,24⟩ := ⟨paired (lo:=651) (hi:=875) dat226_307_99_46 sav307_99_46_24_25000 sav307_99_46_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨176,239,77,77,36,32,230⟩,25⟩ := ⟨paired (lo:=651) (hi:=875) dat176_239_77_36 sav239_77_36_25_25000 sav239_77_36_32_230 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨162,221,71,71,33,32,230⟩,17⟩ := ⟨paired (lo:=651) (hi:=875) dat162_221_71_33 sav221_71_33_17_25000 sav221_71_33_32_230 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨157,214,69,69,32,32,230⟩,14⟩ := ⟨paired (lo:=651) (hi:=875) dat157_214_69_32 sav214_69_32_14_25000 sav214_69_32_32_230 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨226,307,99,99,45,35,251⟩,58⟩ := ⟨paired (lo:=651) (hi:=875) dat226_307_99_45 sav307_99_45_58_25000 sav307_99_45_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨157,213,68,68,31,22,252⟩,22⟩ := ⟨paired (lo:=651) (hi:=875) dat157_213_68_31 sav213_68_31_22_25000 sav213_68_31_22_252 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨155,211,67,67,31,20,230⟩,21⟩ := ⟨paired (lo:=651) (hi:=875) dat155_211_67_31 sav211_67_31_21_25000 sav211_67_31_20_230 (by decide +kernel),by decide +kernel⟩
theorem probe10 : Probe.ready W0 ⟨⟨149,203,65,65,30,20,230⟩,17⟩ := ⟨paired (lo:=651) (hi:=875) dat149_203_65_30 sav203_65_30_17_25000 sav203_65_30_20_230 (by decide +kernel),by decide +kernel⟩
theorem probe11 : Probe.ready W0 ⟨⟨225,306,99,99,46,22,252⟩,77⟩ := ⟨paired (lo:=651) (hi:=875) dat225_306_99_46 sav306_99_46_77_25000 sav306_99_46_22_252 (by decide +kernel),by decide +kernel⟩
theorem probe12 : Probe.ready W0 ⟨⟨154,209,67,67,31,17,233⟩,24⟩ := ⟨paired (lo:=651) (hi:=875) dat154_209_67_31 sav209_67_31_24_25000 sav209_67_31_17_233 (by decide +kernel),by decide +kernel⟩
theorem probe13 : Probe.ready W0 ⟨⟨224,305,99,99,46,19,256⟩,83⟩ := ⟨paired (lo:=651) (hi:=875) dat224_305_99_46 sav305_99_46_83_25000 sav305_99_46_19_256 (by decide +kernel),by decide +kernel⟩
theorem probe14 : Probe.ready W0 ⟨⟨180,245,78,78,36,76,230⟩,7⟩ := ⟨paired (lo:=651) (hi:=875) dat180_245_78_36 sav245_78_36_7_25000 sav245_78_36_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe15 : Probe.ready W0 ⟨⟨153,208,67,67,31,32,230⟩,11⟩ := ⟨paired (lo:=651) (hi:=875) dat153_208_67_31 sav208_67_31_11_25000 sav208_67_31_32_230 (by decide +kernel),by decide +kernel⟩
theorem probe16 : Probe.ready W0 ⟨⟨144,196,63,63,29,20,230⟩,14⟩ := ⟨paired (lo:=651) (hi:=875) dat144_196_63_29 sav196_63_29_14_25000 sav196_63_29_20_230 (by decide +kernel),by decide +kernel⟩
theorem probe17 : Probe.ready W0 ⟨⟨149,202,65,65,30,17,233⟩,20⟩ := ⟨paired (lo:=651) (hi:=875) dat149_202_65_30 sav202_65_30_20_25000 sav202_65_30_17_233 (by decide +kernel),by decide +kernel⟩
theorem probe18 : Probe.ready W0 ⟨⟨198,269,86,86,40,76,230⟩,14⟩ := ⟨paired (lo:=651) (hi:=875) dat198_269_86_40 sav269_86_40_14_25000 sav269_86_40_76_230 (by decide +kernel),by decide +kernel⟩
end Bank651

end Koala7049
