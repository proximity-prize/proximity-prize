import ProximityPrize.SubmissionLower.Main7049G18
import ProximityPrize.SubmissionLower.Main7049G2
import ProximityPrize.SubmissionLower.Main7049G21
import ProximityPrize.SubmissionLower.Main7049G29
import ProximityPrize.SubmissionLower.Main7049G30
import ProximityPrize.SubmissionLower.Main7049G31
import ProximityPrize.SubmissionLower.Main7049G33
import ProximityPrize.SubmissionLower.Main7049G34
import ProximityPrize.SubmissionLower.Main7049G35
import ProximityPrize.SubmissionLower.Main7049G4
import ProximityPrize.SubmissionLower.Main7049G44
import ProximityPrize.SubmissionLower.Main7049G47
import ProximityPrize.SubmissionLower.Main7049G48
import ProximityPrize.SubmissionLower.Main7049G49
import ProximityPrize.SubmissionLower.Main7049G7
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
namespace Bank391
def W0 : WindowCert := ⟨391,500,![⟨202,275,90,90,43,2,103390⟩, ⟨210,285,93,93,44,4,74840⟩, ⟨217,295,96,96,45,6,21654⟩, ⟨230,313,101,101,47,10,33593⟩, ⟨230,313,101,101,47,10,72146⟩, ⟨226,307,100,100,47,9,72146⟩, ⟨262,356,115,115,54,22,16482⟩, ⟨307,417,135,135,62,44,18561⟩, ⟨342,465,151,151,71,66,27989⟩, ⟨212,288,93,93,43,1,1223⟩],⟨157,214,69,69,32,8,230⟩,⟨157,214,69,69,32,8,230⟩,0,0,0,⟨157,310,100,100,47,9,230⟩,⟨157,310,100,100,47,9,230⟩,⟨157,310,100,100,47,9,230⟩,false⟩
private theorem valid0 : rowCheck 391 500 1 ⟨202,275,90,90,43,2,103390⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat202_275_90_43 sav275_90_43_2_103390 (by decide +kernel)
private theorem valid1 : rowCheck 391 500 1 ⟨210,285,93,93,44,4,74840⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat210_285_93_44 sav285_93_44_4_74840 (by decide +kernel)
private theorem valid2 : rowCheck 391 500 1 ⟨217,295,96,96,45,6,21654⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat217_295_96_45 sav295_96_45_6_21654 (by decide +kernel)
private theorem valid3 : rowCheck 391 500 1 ⟨230,313,101,101,47,10,33593⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat230_313_101_47 sav313_101_47_10_33593 (by decide +kernel)
private theorem valid4 : rowCheck 391 500 1 ⟨230,313,101,101,47,10,72146⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat230_313_101_47 sav313_101_47_10_72146 (by decide +kernel)
private theorem valid5 : rowCheck 391 500 1 ⟨226,307,100,100,47,9,72146⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat226_307_100_47 sav307_100_47_9_72146 (by decide +kernel)
private theorem valid6 : rowCheck 391 500 1 ⟨262,356,115,115,54,22,16482⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat262_356_115_54 sav356_115_54_22_16482 (by decide +kernel)
private theorem valid7 : rowCheck 391 500 1 ⟨307,417,135,135,62,44,18561⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat307_417_135_62 sav417_135_62_44_18561 (by decide +kernel)
private theorem valid8 : rowCheck 391 500 1 ⟨342,465,151,151,71,66,27989⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat342_465_151_71 sav465_151_71_66_27989 (by decide +kernel)
private theorem valid9 : rowCheck 391 500 1 ⟨212,288,93,93,43,1,1223⟩ := ordinary (l:=1) (lo:=391) (hi:=500) dat212_288_93_43 sav288_93_43_1_1223 (by decide +kernel)
private theorem valid10 : rowCheck 391 500 2 ⟨157,214,69,69,32,8,230⟩ := ordinary (l:=2) (lo:=391) (hi:=500) dat157_214_69_32 sav214_69_32_8_230 (by decide +kernel)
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
theorem probe0 : Probe.ready W0 ⟨⟨211,287,93,93,43,57,231⟩,32⟩ := ⟨paired (lo:=391) (hi:=500) dat211_287_93_43 sav287_93_43_32_25000 sav287_93_43_57_231 (by decide +kernel),by decide +kernel⟩
theorem probe1 : Probe.ready W0 ⟨⟨228,310,100,100,45,57,231⟩,45⟩ := ⟨paired (lo:=391) (hi:=500) dat228_310_100_45 sav310_100_45_45_25000 sav310_100_45_57_231 (by decide +kernel),by decide +kernel⟩
theorem probe2 : Probe.ready W0 ⟨⟨202,275,89,89,41,58,235⟩,26⟩ := ⟨paired (lo:=391) (hi:=500) dat202_275_89_41 sav275_89_41_26_25000 sav275_89_41_58_235 (by decide +kernel),by decide +kernel⟩
end Bank391

end Koala7049
