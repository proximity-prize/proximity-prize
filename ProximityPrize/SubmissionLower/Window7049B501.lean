import ProximityPrize.SubmissionLower.Menu7049
import ProximityPrize.SubmissionLower.Main7049G10
import ProximityPrize.SubmissionLower.Main7049G11
import ProximityPrize.SubmissionLower.Main7049G14
import ProximityPrize.SubmissionLower.Main7049G15
import ProximityPrize.SubmissionLower.Main7049G16
import ProximityPrize.SubmissionLower.Main7049G18
import ProximityPrize.SubmissionLower.Main7049G19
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
namespace Bank501
def W0 : WindowCert := ⟨501,650,![⟨226,307,100,100,46,8,35696⟩, ⟨226,307,100,100,46,8,35696⟩, ⟨226,307,100,100,46,8,35696⟩, ⟨226,307,100,100,46,8,35696⟩, ⟨226,307,100,100,46,8,35696⟩, ⟨222,302,98,98,45,7,35447⟩, ⟨264,359,117,117,54,19,39429⟩, ⟨297,404,131,131,60,30,48223⟩, ⟨325,442,144,144,66,41,64003⟩, ⟨206,280,91,91,42,1,1574⟩],⟨149,203,65,65,31,9,229⟩,⟨149,203,65,65,31,9,229⟩,0,0,0,⟨149,300,98,98,47,9,229⟩,⟨149,300,98,98,47,9,229⟩,⟨149,300,98,98,47,9,229⟩,false⟩
private theorem valid3 : rowCheck 501 650 1 ⟨226,307,100,100,46,8,35696⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat226_307_100_46 sav307_100_46_8_35696 (by decide +kernel)
private theorem valid4 : rowCheck 501 650 1 ⟨226,307,100,100,46,8,35696⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat226_307_100_46 sav307_100_46_8_35696 (by decide +kernel)
private theorem valid5 : rowCheck 501 650 1 ⟨222,302,98,98,45,7,35447⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat222_302_98_45 sav302_98_45_7_35447 (by decide +kernel)
private theorem valid6 : rowCheck 501 650 1 ⟨264,359,117,117,54,19,39429⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat264_359_117_54 sav359_117_54_19_39429 (by decide +kernel)
private theorem valid7 : rowCheck 501 650 1 ⟨297,404,131,131,60,30,48223⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat297_404_131_60 sav404_131_60_30_48223 (by decide +kernel)
private theorem valid8 : rowCheck 501 650 1 ⟨325,442,144,144,66,41,64003⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat325_442_144_66 sav442_144_66_41_64003 (by decide +kernel)
private theorem valid9 : rowCheck 501 650 1 ⟨206,280,91,91,42,1,1574⟩ := ordinary (l:=1) (lo:=501) (hi:=650) dat206_280_91_42 sav280_91_42_1_1574 (by decide +kernel)
private theorem valid10 : rowCheck 501 650 2 ⟨149,203,65,65,31,9,229⟩ := ordinary (l:=2) (lo:=501) (hi:=650) dat149_203_65_31 sav203_65_31_9_229 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨219,298,96,96,44,76,230⟩,27⟩ := ⟨paired (lo:=501) (hi:=650) dat219_298_96_44 sav298_96_44_27_25000 sav298_96_44_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨186,253,82,82,38,76,229⟩,11⟩ := ⟨paired (lo:=501) (hi:=650) dat186_253_82_38 sav253_82_38_11_25000 sav253_82_38_76_229 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨182,248,80,80,37,76,230⟩,9⟩ := ⟨paired (lo:=501) (hi:=650) dat182_248_80_37 sav248_80_37_9_25000 sav248_80_37_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe3 : Probe.ready W0 ⟨⟨221,300,97,97,45,76,230⟩,28⟩ := ⟨paired (lo:=501) (hi:=650) dat221_300_97_45 sav300_97_45_28_25000 sav300_97_45_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe4 : Probe.ready W0 ⟨⟨189,257,83,83,39,35,251⟩,38⟩ := ⟨paired (lo:=501) (hi:=650) dat189_257_83_39 sav257_83_39_38_25000 sav257_83_39_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe5 : Probe.ready W0 ⟨⟨182,248,80,80,38,34,244⟩,32⟩ := ⟨paired (lo:=501) (hi:=650) dat182_248_80_38 sav248_80_38_32_25000 sav248_80_38_34_244 (by decide +kernel),by decide +kernel⟩
theorem probe6 : Probe.ready W0 ⟨⟨220,299,97,97,46,35,251⟩,64⟩ := ⟨paired (lo:=501) (hi:=650) dat220_299_97_46 sav299_97_46_64_25000 sav299_97_46_35_251 (by decide +kernel),by decide +kernel⟩
theorem probe7 : Probe.ready W0 ⟨⟨178,242,78,78,36,76,230⟩,7⟩ := ⟨paired (lo:=501) (hi:=650) dat178_242_78_36 sav242_78_36_7_25000 sav242_78_36_76_230 (by decide +kernel),by decide +kernel⟩
theorem probe8 : Probe.ready W0 ⟨⟨176,239,77,77,37,32,230⟩,26⟩ := ⟨paired (lo:=501) (hi:=650) dat176_239_77_37 sav239_77_37_26_25000 sav239_77_37_32_230 (by decide +kernel),by decide +kernel⟩
theorem probe9 : Probe.ready W0 ⟨⟨170,232,74,74,35,32,230⟩,21⟩ := ⟨paired (lo:=501) (hi:=650) dat170_232_74_35 sav232_74_35_21_25000 sav232_74_35_32_230 (by decide +kernel),by decide +kernel⟩
end Bank501

end Koala7049
