import ProximityPrize.SubmissionLower.Menu7049
import ProximityPrize.SubmissionLower.Main7049G1
import ProximityPrize.SubmissionLower.Main7049G13
import ProximityPrize.SubmissionLower.Main7049G17
import ProximityPrize.SubmissionLower.Main7049G18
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
namespace Bank391
def W0 : WindowCert := ⟨391,500,![⟨224,305,98,98,46,10,42748⟩, ⟨224,305,98,98,46,10,42748⟩, ⟨224,305,98,98,46,10,42748⟩, ⟨224,305,98,98,46,10,42748⟩, ⟨224,305,98,98,46,10,42748⟩, ⟨220,299,97,97,46,9,42748⟩, ⟨253,344,111,111,52,22,99219⟩, ⟨295,401,130,130,60,44,78318⟩, ⟨330,449,146,146,69,66,32824⟩, ⟨202,275,89,89,41,1,1575⟩],⟨157,214,69,69,32,9,228⟩,⟨157,214,69,69,32,9,228⟩,0,0,0,⟨157,300,98,98,47,9,228⟩,⟨157,300,98,98,47,9,228⟩,⟨157,300,98,98,47,9,228⟩,false⟩
private theorem valid3 : rowCheck 391 500 1 ⟨224,305,98,98,46,10,42748⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat224_305_98_46 sav305_98_46_10_42748 (by decide +kernel)
private theorem valid4 : rowCheck 391 500 1 ⟨224,305,98,98,46,10,42748⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat224_305_98_46 sav305_98_46_10_42748 (by decide +kernel)
private theorem valid5 : rowCheck 391 500 1 ⟨220,299,97,97,46,9,42748⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat220_299_97_46 sav299_97_46_9_42748 (by decide +kernel)
private theorem valid6 : rowCheck 391 500 1 ⟨253,344,111,111,52,22,99219⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat253_344_111_52 sav344_111_52_22_99219 (by decide +kernel)
private theorem valid7 : rowCheck 391 500 1 ⟨295,401,130,130,60,44,78318⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat295_401_130_60 sav401_130_60_44_78318 (by decide +kernel)
private theorem valid8 : rowCheck 391 500 1 ⟨330,449,146,146,69,66,32824⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat330_449_146_69 sav449_146_69_66_32824 (by decide +kernel)
private theorem valid9 : rowCheck 391 500 1 ⟨202,275,89,89,41,1,1575⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat202_275_89_41 sav275_89_41_1_1575 (by decide +kernel)
private theorem valid10 : rowCheck 391 500 2 ⟨157,214,69,69,32,9,228⟩ := ordinary (l:=2) (lo:=391) (hi:=500) dat157_214_69_32 sav214_69_32_9_228 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨205,279,90,90,42,57,229⟩,32⟩ := ⟨paired (lo:=391) (hi:=500) dat205_279_90_42 sav279_90_42_32_25000 sav279_90_42_57_229 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨221,300,97,97,45,57,231⟩,45⟩ := ⟨paired (lo:=391) (hi:=500) dat221_300_97_45 sav300_97_45_45_25000 sav300_97_45_57_231 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨199,271,86,86,40,58,235⟩,26⟩ := ⟨paired (lo:=391) (hi:=500) dat199_271_86_40 sav271_86_40_26_25000 sav271_86_40_58_235 (by decide +kernel),by decide +kernel⟩
end Bank391

end Koala7049
