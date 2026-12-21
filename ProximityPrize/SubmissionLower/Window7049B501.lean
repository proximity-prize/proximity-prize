import ProximityPrize.SubmissionLower.Main7049G11
import ProximityPrize.SubmissionLower.Main7049G14
import ProximityPrize.SubmissionLower.Main7049G18
import ProximityPrize.SubmissionLower.Main7049G27
import ProximityPrize.SubmissionLower.Main7049G28
import ProximityPrize.SubmissionLower.Main7049G29
import ProximityPrize.SubmissionLower.Main7049G30
import ProximityPrize.SubmissionLower.Main7049G31
import ProximityPrize.SubmissionLower.Main7049G33
import ProximityPrize.SubmissionLower.Main7049G34
import ProximityPrize.SubmissionLower.Main7049G35
import ProximityPrize.SubmissionLower.Main7049G4
import ProximityPrize.SubmissionLower.Main7049G44
import ProximityPrize.SubmissionLower.Main7049G45
import ProximityPrize.SubmissionLower.Main7049G46
import ProximityPrize.SubmissionLower.Main7049G47
import ProximityPrize.SubmissionLower.Main7049G48
import ProximityPrize.SubmissionLower.Main7049G49
import ProximityPrize.SubmissionLower.Main7049G8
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
namespace Bank501
def W0 : WindowCert := ⟨501,650,![⟨205,279,91,91,43,2,26131⟩, ⟨214,291,95,95,45,4,86005⟩, ⟨223,303,99,99,47,6,78406⟩, ⟨235,319,104,104,48,8,8049⟩, ⟨236,321,105,105,48,9,71624⟩, ⟨232,316,103,103,47,8,71624⟩, ⟨273,371,121,121,56,19,18793⟩, ⟨306,416,135,135,62,30,87331⟩, ⟨337,458,149,149,68,41,40972⟩, ⟨218,296,96,96,44,1,1203⟩],⟨151,205,66,66,31,9,236⟩,⟨151,205,66,66,31,9,236⟩,0,0,0,⟨149,308,100,100,47,9,236⟩,⟨149,308,100,100,47,9,236⟩,⟨149,308,100,100,47,9,236⟩,false⟩
private theorem valid0 : rowCheck 501 650 1 ⟨205,279,91,91,43,2,26131⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat205_279_91_43 sav279_91_43_2_26131 (by decide +kernel)
private theorem valid1 : rowCheck 501 650 1 ⟨214,291,95,95,45,4,86005⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat214_291_95_45 sav291_95_45_4_86005 (by decide +kernel)
private theorem valid2 : rowCheck 501 650 1 ⟨223,303,99,99,47,6,78406⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat223_303_99_47 sav303_99_47_6_78406 (by decide +kernel)
private theorem valid3 : rowCheck 501 650 1 ⟨235,319,104,104,48,8,8049⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat235_319_104_48 sav319_104_48_8_8049 (by decide +kernel)
private theorem valid4 : rowCheck 501 650 1 ⟨236,321,105,105,48,9,71624⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat236_321_105_48 sav321_105_48_9_71624 (by decide +kernel)
private theorem valid5 : rowCheck 501 650 1 ⟨232,316,103,103,47,8,71624⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat232_316_103_47 sav316_103_47_8_71624 (by decide +kernel)
private theorem valid6 : rowCheck 501 650 1 ⟨273,371,121,121,56,19,18793⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat273_371_121_56 sav371_121_56_19_18793 (by decide +kernel)
private theorem valid7 : rowCheck 501 650 1 ⟨306,416,135,135,62,30,87331⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat306_416_135_62 sav416_135_62_30_87331 (by decide +kernel)
private theorem valid8 : rowCheck 501 650 1 ⟨337,458,149,149,68,41,40972⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat337_458_149_68 sav458_149_68_41_40972 (by decide +kernel)
private theorem valid9 : rowCheck 501 650 1 ⟨218,296,96,96,44,1,1203⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat218_296_96_44 sav296_96_44_1_1203 (by decide +kernel)
private theorem valid10 : rowCheck 501 650 2 ⟨151,205,66,66,31,9,236⟩ := ordinary (l:=2) (lo:=501) (hi:=650) dat151_205_66_31 sav205_66_31_9_236 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨203,276,89,89,41,78,236⟩,16⟩ := ⟨paired (lo:=501) (hi:=650) dat203_276_89_41 sav276_89_41_16_25000 sav276_89_41_78_236 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨191,260,84,84,39,78,236⟩,11⟩ := ⟨paired (lo:=501) (hi:=650) dat191_260_84_39 sav260_84_39_11_25000 sav260_84_39_78_236 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨187,254,82,82,38,78,236⟩,9⟩ := ⟨paired (lo:=501) (hi:=650) dat187_254_82_38 sav254_82_38_9_25000 sav254_82_38_78_236 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨227,308,100,100,46,78,236⟩,28⟩ := ⟨paired (lo:=501) (hi:=650) dat227_308_100_46 sav308_100_46_28_25000 sav308_100_46_78_236 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨180,245,79,79,37,35,251⟩,25⟩ := ⟨paired (lo:=501) (hi:=650) dat180_245_79_37 sav245_79_37_25_25000 sav245_79_37_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨177,241,78,78,37,34,244⟩,24⟩ := ⟨paired (lo:=501) (hi:=650) dat177_241_78_37 sav241_78_37_24_25000 sav241_78_37_34_244 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨226,307,100,100,47,35,251⟩,64⟩ := ⟨paired (lo:=501) (hi:=650) dat226_307_100_47 sav307_100_47_64_25000 sav307_100_47_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨182,248,80,80,37,78,236⟩,7⟩ := ⟨paired (lo:=501) (hi:=650) dat182_248_80_37 sav248_80_37_7_25000 sav248_80_37_78_236 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨176,239,77,77,37,33,237⟩,22⟩ := ⟨paired (lo:=501) (hi:=650) dat176_239_77_37 sav239_77_37_22_25000 sav239_77_37_33_237 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨174,237,76,76,36,33,237⟩,21⟩ := ⟨paired (lo:=501) (hi:=650) dat174_237_76_36 sav237_76_36_21_25000 sav237_76_36_33_237 (by decide +kernel),by decide +kernel⟩
end Bank501

end Koala7049
