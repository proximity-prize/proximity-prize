import ProximityPrize.SubmissionLower.Arc033
import ProximityPrize.SubmissionLower.Arc119
import ProximityPrize.SubmissionLower.DebitHigh
import ProximityPrize.SubmissionLower.Slateord9_5
import ProximityPrize.SubmissionLower.FourthStable
import ProximityPrize.SubmissionLower.FourthCompare
import ProximityPrize.SubmissionLower.BevelExact
import ProximityPrize.SubmissionLower.HingeShift
import ProximityPrize.SubmissionLower.EdgeGrid0
import ProximityPrize.SubmissionLower.EdgeGrid1
import ProximityPrize.SubmissionLower.EdgeGrid2
import ProximityPrize.SubmissionLower.FourthPrice
import ProximityPrize.SubmissionLower.HingeEdges
import ProximityPrize.SubmissionLower.Arc181
import ProximityPrize.SubmissionLower.Firm10List0
import ProximityPrize.SubmissionLower.Firm10List1
import ProximityPrize.SubmissionLower.Firm10List2
import ProximityPrize.SubmissionLower.Firm10List3
import ProximityPrize.SubmissionLower.Firm10List4
import ProximityPrize.SubmissionLower.DoubleSeed10
import ProximityPrize.SubmissionLower.TaxChoice
import ProximityPrize.SubmissionLower.Firm11List0
import ProximityPrize.SubmissionLower.Firm11List1
import ProximityPrize.SubmissionLower.TrialChoice
import ProximityPrize.SubmissionLower.Firm5List0
import ProximityPrize.SubmissionLower.Firm5List1
import ProximityPrize.SubmissionLower.Firm5List2
import ProximityPrize.SubmissionLower.Firm5List3
import ProximityPrize.SubmissionLower.DebitEleven
import ProximityPrize.SubmissionLower.Firm6List0
import ProximityPrize.SubmissionLower.Firm6List1
import ProximityPrize.SubmissionLower.Firm6List2
import ProximityPrize.SubmissionLower.Firm6List3
import ProximityPrize.SubmissionLower.DoubleSeed6
import ProximityPrize.SubmissionLower.Firm7List0
import ProximityPrize.SubmissionLower.Firm7List1
import ProximityPrize.SubmissionLower.Firm7List2
import ProximityPrize.SubmissionLower.Firm7List3
import ProximityPrize.SubmissionLower.Firm8List0
import ProximityPrize.SubmissionLower.Firm8List1
import ProximityPrize.SubmissionLower.Firm8List2
import ProximityPrize.SubmissionLower.Firm8List3
import ProximityPrize.SubmissionLower.Firm8List4
import ProximityPrize.SubmissionLower.Firm9List0
import ProximityPrize.SubmissionLower.Firm9List1
import ProximityPrize.SubmissionLower.Firm9List2
import ProximityPrize.SubmissionLower.Firm9List3
import ProximityPrize.SubmissionLower.Firm9List4
import ProximityPrize.SubmissionLower.DoubleSeed9
import ProximityPrize.SubmissionLower.BevelRetries
import ProximityPrize.SubmissionLower.Gate7101
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.AffineQuota
set_option linter.all false
set_option Elab.async false

section AgMerge_EdgeTrial
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def edgeTry : Trial := ⟨1300,22,10,140,[]⟩
namespace PassedgeTry
theorem projection_ok : checkProjection edgeTry = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨1,6,33,200,278612082,1,1⟩,⟨7,111,240,4400,1090251533,4,1⟩,⟨112,207,4440,8240,2679019060,1,1⟩],
  [⟨2,103,99,4080,1734182392,4,1⟩,⟨104,207,4120,8240,3751997432,1,1⟩],
  [⟨2,207,165,8240,3191887680,4,1⟩],
  [⟨2,207,231,8240,3934691529,4,4⟩],
  [⟨3,207,297,8240,4703426929,1,4⟩],
  [⟨3,207,363,8240,5503266475,1,4⟩],
  [⟨3,206,429,8200,6321599966,1,5⟩,⟨207,207,8240,8240,9383685306,1,1⟩],
  [⟨4,200,495,7960,7072325755,1,5⟩,⟨201,207,8000,8240,10599703752,1,1⟩]]
theorem home3_ok : scanChunk edgeTry false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,195,561,7760,7850287816,1,5⟩,⟨196,207,7800,8240,11855375095,1,1⟩],
  [⟨4,192,627,7640,8691806706,1,5⟩,⟨193,207,7680,8240,13154265168,1,1⟩],
  [⟨5,190,693,7560,9587370097,1,5⟩,⟨191,207,7600,8240,14499666075,1,1⟩],
  [⟨5,207,759,8240,18739826995,1,1⟩],
  [⟨5,207,825,8240,22371779687,1,1⟩],
  [⟨6,207,891,8240,24279599648,1,1⟩],
  [⟨6,207,957,8240,26256094608,1,1⟩],
  [⟨6,207,1023,8240,28303879655,1,1⟩]]
theorem home11_ok : scanChunk edgeTry false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,207,1089,8240,30425327918,1,1⟩],
  [⟨7,207,1155,8240,32622585595,4,1⟩],
  [⟨7,207,1221,8240,34897587243,4,1⟩],
  [⟨8,207,1287,8240,37252071043,4,1⟩],
  [⟨8,207,1353,8240,39687593764,4,1⟩],
  [⟨8,207,1419,8240,42205545237,4,1⟩],
  [⟨9,207,1485,8240,44807162187,4,1⟩],
  [⟨9,207,1551,8240,47493541320,4,1⟩]]
theorem home19_ok : scanChunk edgeTry false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,207,1617,8240,50265651595,4,1⟩],
  [⟨10,207,1683,8240,53124345656,4,1⟩],
  [⟨10,207,1749,8240,56070370413,4,1⟩],
  [⟨10,207,1815,8240,63051737517,4,1⟩],
  [⟨11,207,1881,8240,66334302017,4,1⟩],
  [⟨11,207,1947,8240,69708830920,4,1⟩],
  [⟨11,207,2013,8240,73175815373,4,1⟩],
  [⟨12,207,2079,8240,76735676038,4,1⟩]]
theorem home27_ok : scanChunk edgeTry false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,207,2145,8240,80388769444,4,1⟩],
  [⟨12,207,2211,8240,84135393777,4,1⟩],
  [⟨13,207,2277,8240,87975794128,4,1⟩],
  [⟨13,207,2343,8240,91910167270,4,1⟩],
  [⟨13,207,2409,8240,95938665973,4,1⟩],
  [⟨14,207,2475,8240,100061402925,4,1⟩],
  [⟨14,207,2541,8240,104278454268,4,1⟩],
  [⟨14,207,2607,8240,108589862800,5,1⟩]]
theorem home35_ok : scanChunk edgeTry false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,207,2673,8240,112995640870,5,1⟩],
  [⟨15,207,2739,8240,117495772996,5,1⟩],
  [⟨15,207,2805,8240,122090218223,5,1⟩],
  [⟨16,207,2871,8240,126778912264,5,1⟩],
  [⟨16,207,2937,8240,131561769423,5,1⟩],
  [⟨16,207,3003,8240,136438684347,5,1⟩],
  [⟨17,207,3069,8240,141409533597,5,1⟩],
  [⟨17,207,3135,8240,146474177076,5,1⟩]]
theorem home43_ok : scanChunk edgeTry false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,207,3201,8240,155192208849,5,1⟩],
  [⟨18,207,3267,8240,160545909690,5,1⟩],
  [⟨18,207,3333,8240,165994498536,5,1⟩],
  [⟨18,207,3399,8240,171537784196,5,1⟩],
  [⟨19,207,3465,8240,177175563497,5,1⟩],
  [⟨19,207,3531,8240,182907622112,5,1⟩],
  [⟨19,207,3597,8240,188733735315,5,1⟩],
  [⟨20,207,3663,8240,194653668671,6,1⟩]]
theorem home51_ok : scanChunk edgeTry false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,207,3729,8240,200667178657,6,1⟩],
  [⟨20,207,3795,8240,206774013231,6,1⟩],
  [⟨21,207,3861,8240,212973912350,6,1⟩],
  [⟨21,207,3927,8240,219266608439,6,1⟩],
  [⟨21,207,3993,8240,225651826822,6,1⟩],
  [⟨22,207,4059,8240,232129286115,6,1⟩],
  [⟨22,207,4125,8240,238698698579,6,1⟩],
  [⟨22,207,4191,8240,245359770449,6,1⟩]]
theorem home59_ok : scanChunk edgeTry false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,207,4257,8240,252112202231,6,1⟩],
  [⟨23,207,4323,8240,258955688972,6,1⟩],
  [⟨23,207,4389,8240,265889920512,7,1⟩],
  [⟨24,207,4455,8240,272914581709,7,1⟩],
  [⟨24,207,4521,8240,280029352645,7,1⟩],
  [⟨24,207,4587,8240,287233908820,7,1⟩],
  [⟨25,207,4653,8240,294527921324,7,1⟩],
  [⟨25,207,4719,8240,301911056994,7,1⟩]]
theorem home67_ok : scanChunk edgeTry false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,207,4785,8240,309382978565,7,1⟩],
  [⟨26,207,4851,8240,316943344799,8,1⟩],
  [⟨26,207,4917,8240,324591810606,8,1⟩],
  [⟨26,207,4983,8240,332328027162,8,1⟩],
  [⟨27,207,5049,8240,340151642006,8,1⟩],
  [⟨27,207,5115,8240,348062299135,8,1⟩],
  [⟨27,207,5181,8240,356059639092,9,1⟩],
  [⟨28,207,5247,8240,364143299039,9,1⟩]]
theorem home75_ok : scanChunk edgeTry false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,207,5313,8240,372312912836,9,1⟩],
  [⟨28,207,5379,8240,380568111100,9,1⟩],
  [⟨29,207,5445,8240,389663624633,9,1⟩],
  [⟨29,207,5511,8240,398103692120,10,1⟩],
  [⟨29,207,5577,8240,406628361368,10,1⟩],
  [⟨30,207,5643,8240,415237250027,10,1⟩]]
theorem home83_ok : scanChunk edgeTry false 89 83 home83 = true := by decide +kernel
def home : List (List Window) := (home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++[])))))))))))
def far3 : List (List Window) := [
  [⟨1,103,0,0,0,0,0⟩],
  [⟨2,103,0,0,0,0,0⟩],
  [⟨2,103,0,0,0,0,0⟩],
  [⟨2,103,0,0,0,0,0⟩],
  [⟨3,103,0,0,0,0,0⟩],
  [⟨3,103,0,0,0,0,0⟩],
  [⟨3,103,0,0,0,0,0⟩],
  [⟨4,103,0,0,0,0,0⟩]]
theorem far3_ok : scanChunk edgeTry true 11 3 far3 = true := by decide +kernel
def far11 : List (List Window) := [
  [⟨4,103,0,0,0,0,0⟩],
  [⟨4,103,0,0,0,0,0⟩],
  [⟨5,103,0,0,0,0,0⟩],
  [⟨5,103,0,0,0,0,0⟩],
  [⟨5,103,0,0,0,0,0⟩],
  [⟨6,103,0,0,0,0,0⟩],
  [⟨6,103,0,0,0,0,0⟩],
  [⟨6,103,0,0,0,0,0⟩]]
theorem far11_ok : scanChunk edgeTry true 19 11 far11 = true := by decide +kernel
def far19 : List (List Window) := [
  [⟨7,103,0,0,0,0,0⟩],
  [⟨7,103,0,0,0,0,0⟩],
  [⟨7,103,0,0,0,0,0⟩],
  [⟨8,103,0,0,0,0,0⟩],
  [⟨8,103,0,0,0,0,0⟩],
  [⟨8,103,0,0,0,0,0⟩],
  [⟨9,103,0,0,0,0,0⟩],
  [⟨9,103,0,0,0,0,0⟩]]
theorem far19_ok : scanChunk edgeTry true 27 19 far19 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨9,103,0,0,0,0,0⟩],
  [⟨10,103,0,0,0,0,0⟩],
  [⟨10,103,0,0,0,0,0⟩],
  [⟨10,103,0,0,0,0,0⟩],
  [⟨11,103,1881,4080,26550798898,1,1⟩],
  [⟨11,103,1947,4080,27743704690,1,1⟩],
  [⟨11,103,2013,4080,28961936984,1,1⟩],
  [⟨12,103,2079,4080,30205619794,1,1⟩]]
theorem far27_ok : scanChunk edgeTry true 35 27 far27 = true := by decide +kernel
def far35 : List (List Window) := [
  [⟨12,103,2145,4080,31474851243,1,1⟩],
  [⟨12,103,2211,4080,32769705053,1,1⟩],
  [⟨13,103,2277,4080,34090231938,1,1⟩],
  [⟨13,103,2343,4080,35436460940,1,1⟩],
  [⟨13,103,2409,4080,36808400664,1,1⟩],
  [⟨14,103,2475,4080,38206040453,1,1⟩],
  [⟨14,103,2541,4080,39629351482,1,1⟩],
  [⟨14,103,2607,4080,41078287780,1,1⟩]]
theorem far35_ok : scanChunk edgeTry true 43 35 far35 = true := by decide +kernel
def far43 : List (List Window) := [
  [⟨15,103,2673,4080,42552787189,1,1⟩],
  [⟨15,103,2739,4080,44052772252,1,1⟩]]
theorem far43_ok : scanChunk edgeTry true 45 43 far43 = true := by decide +kernel
def far : List (List Window) := (far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage : scans edgeTry home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin (M:=[]) home83_ok (by decide +kernel))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok (by decide +kernel)))))))⟩
theorem valid : edgeTry.Checked := by
  have h := coverage
  let W := edgeTry
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassedgeTry

end Aster71.Tests
end
end AgMerge_EdgeTrial

section AgMerge_Firm9List5
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def firm9x28 : Trial := ⟨1989,28,9,115,[]⟩
namespace Passfirm9x28
def home : List (List Window) := [
  [⟨1,88,270,3480,1199192763,4,1⟩,⟨89,153,3520,6080,2845897813,1,1⟩],
  [⟨2,153,360,6080,2219234414,1,1⟩],
  [⟨2,153,165,6080,3370044894,1,1⟩],
  [⟨2,153,231,6080,4133727689,1,1⟩],
  [⟨3,153,297,6080,4910999572,1,1⟩],
  [⟨3,153,363,6080,5704862634,1,1⟩],
  [⟨3,153,429,6080,6518050466,1,1⟩],
  [⟨4,153,495,6080,7353093827,1,1⟩],
  [⟨4,153,561,6080,8212346167,1,1⟩],
  [⟨4,153,627,6080,9097994953,1,1⟩],
  [⟨5,153,693,6080,10012067982,1,1⟩],
  [⟨5,153,759,6080,18944772148,1,1⟩],
  [⟨5,153,825,6080,22561110725,1,1⟩],
  [⟨6,153,891,6080,24316144742,1,1⟩],
  [⟨6,153,957,6080,26110143457,1,1⟩],
  [⟨6,153,1023,6080,27944924128,1,1⟩],
  [⟨7,153,1089,6080,29822195323,1,1⟩],
  [⟨7,153,1155,6080,31743559449,1,1⟩],
  [⟨7,153,1221,6080,33710515586,1,1⟩],
  [⟨8,153,1287,6080,35724462607,1,1⟩],
  [⟨8,153,1353,6080,37786702555,1,1⟩],
  [⟨8,153,1419,6080,39898444207,1,1⟩],
  [⟨9,153,1485,6080,42060806801,1,1⟩],
  [⟨9,153,1551,6080,44274823862,1,1⟩],
  [⟨9,153,1617,6080,46541447087,1,1⟩],
  [⟨10,153,1683,6080,48861550246,1,1⟩],
  [⟨10,153,1749,6080,51235933066,1,1⟩],
  [⟨10,153,1815,6080,57700716725,1,1⟩],
  [⟨11,153,1881,6080,60333725722,1,1⟩],
  [⟨11,153,1947,6080,63024379643,1,1⟩],
  [⟨11,153,2013,6080,65773277496,1,1⟩],
  [⟨12,153,2079,6080,68580960503,1,1⟩],
  [⟨12,153,2145,6080,71447915259,1,1⟩],
  [⟨12,153,2211,6080,74374576775,1,1⟩],
  [⟨13,153,2277,6080,77361331390,1,1⟩],
  [⟨13,153,2343,6080,80408519552,1,1⟩],
  [⟨13,153,2409,6080,83516438473,1,1⟩],
  [⟨14,153,2475,6080,86685344635,1,1⟩],
  [⟨14,153,2541,6080,89915456184,1,1⟩],
  [⟨14,153,2607,6080,93206955174,1,1⟩],
  [⟨15,153,2673,6080,96559989697,1,1⟩],
  [⟨15,153,2739,6080,99974675881,1,1⟩],
  [⟨15,153,2805,6080,103451099776,1,1⟩],
  [⟨16,153,2871,6080,106989319117,1,1⟩],
  [⟨16,153,2937,6080,110589364985,1,1⟩],
  [⟨16,153,3003,6080,114251243356,1,1⟩],
  [⟨17,153,3069,6080,117974936555,1,1⟩],
  [⟨17,153,3135,6080,121760404616,1,1⟩],
  [⟨17,153,3201,6080,128965089566,1,1⟩],
  [⟨18,153,3267,6080,132956349085,1,1⟩],
  [⟨18,153,3333,6080,137010061176,1,1⟩],
  [⟨18,153,3399,6080,141126115883,1,1⟩],
  [⟨19,153,3465,6080,145304385840,1,1⟩],
  [⟨19,153,3531,6080,149544727189,1,1⟩],
  [⟨19,153,3597,6080,153846980438,1,1⟩],
  [⟨20,153,3663,6080,158210971262,1,1⟩],
  [⟨20,153,3729,6080,162636511246,1,1⟩],
  [⟨20,153,3795,6080,167123398582,1,1⟩],
  [⟨21,153,3861,6080,171671418712,1,1⟩],
  [⟨21,153,3927,6080,176280344935,1,1⟩],
  [⟨21,153,3993,6080,180949938965,1,1⟩],
  [⟨22,153,4059,6080,185679951452,1,1⟩]]
def far : List (List Window) := [
  [⟨1,100,0,0,1,0,0⟩],
  [⟨2,100,0,0,1,0,0⟩],
  [⟨2,100,0,0,1,0,0⟩],
  [⟨2,100,0,0,1,0,0⟩],
  [⟨3,100,0,0,1,0,0⟩],
  [⟨3,100,0,0,1,0,0⟩],
  [⟨3,100,0,0,1,0,0⟩],
  [⟨4,100,0,0,1,0,0⟩],
  [⟨4,100,0,0,1,0,0⟩],
  [⟨4,100,0,0,1,0,0⟩],
  [⟨5,100,0,0,1,0,0⟩],
  [⟨5,100,0,0,1,0,0⟩],
  [⟨5,100,0,0,1,0,0⟩],
  [⟨6,100,0,0,1,0,0⟩],
  [⟨6,100,0,0,1,0,0⟩],
  [⟨6,100,0,0,1,0,0⟩],
  [⟨7,100,0,0,1,0,0⟩],
  [⟨7,100,0,0,1,0,0⟩],
  [⟨7,100,0,0,1,0,0⟩],
  [⟨8,100,0,0,1,0,0⟩],
  [⟨8,100,0,0,1,0,0⟩],
  [⟨8,100,0,0,1,0,0⟩],
  [⟨9,100,0,0,1,0,0⟩],
  [⟨9,100,0,0,1,0,0⟩],
  [⟨9,100,0,0,1,0,0⟩],
  [⟨10,100,0,0,1,0,0⟩],
  [⟨10,100,0,0,1,0,0⟩],
  [⟨10,100,0,0,1,0,0⟩],
  [⟨11,100,0,0,1,0,0⟩],
  [⟨11,100,0,0,1,0,0⟩],
  [⟨11,100,0,0,1,0,0⟩],
  [⟨12,100,0,0,1,0,0⟩],
  [⟨12,100,0,0,1,0,0⟩],
  [⟨12,100,0,0,1,0,0⟩],
  [⟨13,100,0,0,1,0,0⟩],
  [⟨13,100,0,0,1,0,0⟩],
  [⟨13,100,2409,3960,40964179751,1,1⟩],
  [⟨14,100,2475,3960,42406943764,1,1⟩],
  [⟨14,100,2541,3960,43872525163,1,1⟩],
  [⟨14,100,2607,3960,45360937495,1,1⟩],
  [⟨15,100,2673,3960,46872177411,1,1⟩],
  [⟨15,100,2739,3960,48406225379,1,1⟩]]
theorem valid : Trimmed firm9x28 153 64 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end Passfirm9x28

end Aster71.Tests
end
end AgMerge_Firm9List5

section AgMerge_FirmTop
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def firmTop : Trial := ⟨1018,16,6,32,[16, 12, 7]⟩
namespace PassfirmTop
def home : List (List Window) := [
  [⟨17,62,640,2440,718788397,4,1⟩,⟨63,175,2480,6960,2179106935,1,1⟩],
  [⟨13,85,480,3360,1181919832,4,1⟩,⟨86,175,3400,6960,3052842019,1,1⟩],
  [⟨8,49,280,1920,1151589179,4,1⟩,⟨50,175,1960,6960,3935186508,1,1⟩],
  [⟨2,31,311,1200,1136848000,4,1⟩,⟨32,175,1240,6960,4832309702,1,1⟩],
  [⟨3,168,630,6680,3183968554,4,5⟩,⟨169,175,6720,6960,5749017620,1,1⟩],
  [⟨3,160,720,6360,3628816433,4,5⟩,⟨161,175,6400,6960,6689527942,1,1⟩],
  [⟨3,154,810,6120,4090280126,1,5⟩,⟨155,175,6160,6960,7657686085,1,1⟩],
  [⟨4,175,495,6960,10206695425,4,4⟩],
  [⟨4,175,561,6960,11425573889,4,4⟩],
  [⟨4,175,627,6960,12688645193,4,4⟩],
  [⟨5,175,693,6960,13999171275,4,4⟩],
  [⟨5,175,759,6960,15360131099,4,4⟩],
  [⟨5,175,825,6960,18343298266,4,1⟩],
  [⟨6,175,891,6960,19925002958,4,1⟩],
  [⟨6,175,957,6960,21565699584,4,1⟩],
  [⟨6,175,1023,6960,23267513912,4,1⟩],
  [⟨7,175,1089,6960,25032359058,4,1⟩],
  [⟨7,175,1155,6960,26861950067,4,1⟩],
  [⟨7,175,1221,6960,28757818511,4,1⟩],
  [⟨8,175,1287,6960,30721326837,4,1⟩],
  [⟨8,175,1353,6960,32753682251,4,1⟩],
  [⟨8,175,1419,6960,34855949983,4,1⟩],
  [⟨9,175,1485,6960,37029065813,4,1⟩],
  [⟨9,175,1551,6960,39273847798,4,1⟩],
  [⟨9,175,1617,6960,41591007160,4,1⟩],
  [⟨10,175,1683,6960,43981158331,4,1⟩],
  [⟨10,175,1749,6960,46444828169,4,1⟩],
  [⟨10,175,1815,6960,52217855998,4,1⟩],
  [⟨11,175,1881,6960,54962563045,4,1⟩],
  [⟨11,175,1947,6960,57784442834,4,1⟩],
  [⟨11,175,2013,6960,60683808693,5,1⟩],
  [⟨12,175,2079,6960,63660916363,5,1⟩],
  [⟨12,175,2145,6960,66715969333,5,1⟩],
  [⟨12,175,2211,6960,69849123680,5,1⟩],
  [⟨13,175,2277,6960,73060492423,5,1⟩],
  [⟨13,175,2343,6960,76350149467,5,1⟩],
  [⟨13,175,2409,6960,79718133152,5,1⟩],
  [⟨14,175,2475,6960,83164449446,5,1⟩],
  [⟨14,175,2541,6960,86689074829,5,1⟩],
  [⟨14,175,3780,6960,76583150819,1,1⟩],
  [⟨15,175,3870,6960,79705331010,1,1⟩],
  [⟨15,175,3960,6960,82893741784,1,1⟩],
  [⟨15,175,4050,6960,86148283021,1,1⟩],
  [⟨16,175,4140,6960,89468838586,1,1⟩],
  [⟨16,175,4230,6960,92855277622,1,1⟩],
  [⟨16,175,4320,6960,96307455721,1,1⟩],
  [⟨17,175,4410,6960,99825215975,1,1⟩],
  [⟨17,175,4500,6960,103408389920,1,1⟩],
  [⟨17,175,3201,6960,129159700229,6,1⟩],
  [⟨18,175,3267,6960,133622770728,6,1⟩],
  [⟨18,175,3333,6960,138163619366,6,1⟩],
  [⟨18,175,3399,6960,142782003376,7,1⟩],
  [⟨19,175,3465,6960,147477669975,7,1⟩],
  [⟨19,175,3531,6960,152250357008,7,1⟩],
  [⟨19,175,3597,6960,157099793525,7,1⟩],
  [⟨20,175,3663,6960,162025700304,7,1⟩],
  [⟨20,175,3729,6960,167027790329,7,1⟩],
  [⟨20,175,3795,6960,172105769220,8,1⟩],
  [⟨21,175,3861,6960,177259335622,8,1⟩],
  [⟨21,175,3927,6960,182488181563,8,1⟩],
  [⟨21,175,3993,6960,187791992772,8,1⟩],
  [⟨22,175,4059,6960,193170448972,9,1⟩],
  [⟨22,175,4125,6960,198623224147,9,1⟩],
  [⟨22,175,4191,6960,204149986781,9,8⟩],
  [⟨23,175,4257,6960,209750400077,10,8⟩],
  [⟨23,175,4323,6960,215424122158,10,8⟩],
  [⟨23,175,4389,6960,221170806245,11,8⟩],
  [⟨24,175,6300,6960,192526747019,8,8⟩],
  [⟨24,175,6390,6960,197523796460,8,9⟩],
  [⟨24,175,6480,6960,202581824264,9,9⟩],
  [⟨25,175,6570,6960,207700520946,9,9⟩]]
def far : List (List Window) := [
  [⟨1,106,0,0,1,0,0⟩],
  [⟨2,106,0,0,1,0,0⟩],
  [⟨2,106,0,0,1,0,0⟩],
  [⟨2,106,0,0,1,0,0⟩],
  [⟨3,106,0,0,1,0,0⟩],
  [⟨3,106,0,0,1,0,0⟩],
  [⟨3,106,0,0,1,0,0⟩],
  [⟨4,106,0,0,1,0,0⟩],
  [⟨4,106,0,0,1,0,0⟩],
  [⟨4,106,0,0,1,0,0⟩],
  [⟨5,106,0,0,1,0,0⟩],
  [⟨5,106,0,0,1,0,0⟩],
  [⟨5,106,0,0,1,0,0⟩],
  [⟨6,106,0,0,1,0,0⟩],
  [⟨6,106,0,0,1,0,0⟩],
  [⟨6,106,0,0,1,0,0⟩],
  [⟨7,106,0,0,1,0,0⟩],
  [⟨7,106,0,0,1,0,0⟩],
  [⟨7,106,0,0,1,0,0⟩],
  [⟨8,106,0,0,1,0,0⟩],
  [⟨8,106,0,0,1,0,0⟩],
  [⟨8,106,0,0,1,0,0⟩],
  [⟨9,106,0,0,1,0,0⟩],
  [⟨9,106,0,0,1,0,0⟩],
  [⟨9,106,1617,4200,20654866423,4,1⟩],
  [⟨10,106,1683,4200,21728393430,4,1⟩],
  [⟨10,106,1749,4200,22828901871,4,1⟩],
  [⟨10,106,1815,4200,23956597908,4,1⟩],
  [⟨11,106,1881,4200,25111653356,4,1⟩],
  [⟨11,106,1947,4200,26294207998,4,1⟩],
  [⟨11,106,2013,4200,27504371770,4,1⟩],
  [⟨12,106,2079,4200,28742226799,4,1⟩],
  [⟨12,106,2145,4200,30007829316,4,1⟩],
  [⟨12,106,2211,4200,31301211428,4,1⟩],
  [⟨13,106,2277,4200,32622382766,4,1⟩],
  [⟨13,106,2343,4200,33971332011,4,1⟩],
  [⟨13,106,2409,4200,35348028311,4,1⟩],
  [⟨14,106,2475,4200,36752422578,4,1⟩],
  [⟨14,106,2541,4200,38184448692,4,1⟩],
  [⟨14,106,2607,4200,39644024607,4,1⟩],
  [⟨15,106,2673,4200,41131053362,4,1⟩],
  [⟨15,106,2739,4200,42645424019,5,1⟩],
  [⟨15,106,2805,4200,44187012511,5,1⟩],
  [⟨16,106,2871,4200,45755682432,5,1⟩]]
theorem valid : Trimmed firmTop 175 73 :=
  trimTest.sound (M:=home) (N:=far) (by decide +kernel)
end PassfirmTop

end Aster71.Tests
end
end AgMerge_FirmTop

section AgMerge_BevelChord
section BevelChordProof
/-! Pass a chord to a split divisor of degree exactly equal to the gap. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

open Koala73.Slices Koala73.Slices.Orbit

variable {B V : Polynomial K} {F : Decoders} {w₀ : K}

theorem exact_trace [IsAlgClosed k] (ρ : K →+* k)
    (h : Chord fam.r fam.g fam.labels B V F a w₀)
    (lo : a+1≤B.natDegree) (hi : B.natDegree≤a+969) :
    ∃ D : Polynomial k,D.natDegree=B.natDegree-a ∧ Trace ρ fam D (axis ρ F V w₀) := by
  have ht : B.natDegree-a ≤ (B.map ρ).natDegree := by
    rw [Polynomial.natDegree_map]
    exact Nat.sub_le ..
  obtain ⟨D,hD,he⟩ := split_factor ht
  refine ⟨D,he,by omega,by omega,?_,?_,?_,?_⟩
  · intro z hz
    exact (h.degree z hz).trans (by omega)
  · intro i
    apply IsCoprime.of_isCoprime_of_dvd_left _ hD
    apply IsCoprime.symm
    refine (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_
    intro hx
    have hv : (B.map ρ).eval (grid ρ i)=0 := Polynomial.dvd_iff_isRoot.mp hx
    rw [grid,Polynomial.eval_map_apply] at hv
    exact (h.sites i) (ρ.injective (hv.trans (map_zero ρ).symm))
  · have ha := (Polynomial.isCoprime_map ρ).mpr (h.clean w₀ h.anchor)
    rw [h.affine w₀,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ha
    exact IsCoprime.of_isCoprime_of_dvd_left
      (((Polynomial.isCoprime_map ρ).mpr h.slope).mul_right ha) hD
  · intro z hz
    have ht := (Polynomial.map_dvd_map' ρ).mpr (h.residue z hz)
    rw [h.affine z,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_sub ρ,
      Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C] at ht
    unfold Axis.residue Axis.factorAt axis
    dsimp only
    apply hD.trans
    convert dvd_neg.mpr ht using 1
    rw [map_sub]
    ring

end Aster71.Swell
end
end BevelChordProof
end AgMerge_BevelChord

section AgMerge_DebitEnd
section Walk30
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Biv

def payRoad13_8 : List Step := [⟨7430,2757,6166,68,1728854,91545523698080⟩,
    ⟨7430,2757,6264,66,2065017,95875645487920⟩,
    ⟨7333,2801,6244,65,2233098,98272792678662⟩,
    ⟨7333,2801,6290,64,2401180,100554894836474⟩,
    ⟨7333,2801,6334,63,2569261,102829617679437⟩,
    ⟨7197,2864,6291,63,2737343,105379513285283⟩,
    ⟨7197,2864,6333,62,2905424,107765387376097⟩,
    ⟨7034,2940,6250,62,2989465,109612046960471⟩,
    ⟨7034,2940,6280,62,3073506,110908077188967⟩,
    ⟨7034,2940,6309,61,3241587,112944721254911⟩,
    ⟨6870,3016,6245,61,3409669,115653255499257⟩,
    ⟨6870,3016,6303,61,3577751,118296700069620⟩,
    ⟨6713,3088,6222,60,3745413,120847858068605⟩]
theorem payRoad13_8_ok : walk 132040 8 13 1056272 payRoad13_8 = true := by decide +kernel
theorem owed7_4_6_4 : Contact.JointCertificate 132040 4 7 17899000000000000 4 6 9030000000000000 :=
  walked payRoad13_8_ok (by decide +kernel) (by decide +kernel)

def payRoad13_9 : List Step := [⟨7179,2663,6004,65,1872497,81480945874442⟩,
    ⟨7179,2663,6041,63,2043472,83391116419727⟩,
    ⟨7082,2705,6028,63,2214448,85304357512065⟩,
    ⟨7082,2705,6073,62,2385424,87314180460649⟩,
    ⟨7082,2705,6116,61,2556400,89318350187998⟩,
    ⟨6945,2764,6072,61,2727375,91318751613607⟩,
    ⟨6945,2764,6112,60,2898351,93379578988613⟩,
    ⟨6781,2834,6028,60,2983839,94603598413109⟩,
    ⟨6781,2834,6057,60,3069327,95726229865498⟩,
    ⟨6781,2834,6067,59,3154815,96794480949090⟩,
    ⟨6781,2834,6096,59,3240303,97933931181005⟩,
    ⟨6781,2834,6122,58,3411278,99698203567042⟩,
    ⟨6617,2905,6056,58,3582254,101806424356054⟩,
    ⟨6461,2972,5996,58,3753230,103780917876322⟩,
    ⟨6249,3062,5895,58,3923766,105344627418557⟩]
theorem payRoad13_9_ok : walk 132040 9 13 1188306 payRoad13_9 = true := by decide +kernel
theorem owed7_3_6_6 : Contact.JointCertificate 132040 3 7 17899000000000000 6 6 12276000000000000 :=
  walked payRoad13_9_ok (by decide +kernel) (by decide +kernel)
theorem owed7_4_6_5 : Contact.JointCertificate 132040 4 7 17899000000000000 5 6 9030000000000000 :=
  walked payRoad13_9_ok (by decide +kernel) (by decide +kernel)
theorem owed7_5_6_4 : Contact.JointCertificate 132040 5 7 17899000000000000 4 6 8760000000000000 :=
  walked payRoad13_9_ok (by decide +kernel) (by decide +kernel)

end Aster71.Biv
end
end Walk30
end AgMerge_DebitEnd

section AgMerge_DoubleSeed11
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
namespace Aster71.Biv
def reduced_11_7_data : List TwinStep := [⟨1496025,2030,855,1592,10,125,2,1000000,8734295242,786408891498419538⟩,
    ⟨2067588,2030,855,1603,9,130,2,1000000,8992184435,837929051397346945⟩,
    ⟨2639151,2030,855,1629,9,136,2,1000000,8599810093,882014177212194702⟩,
    ⟨3210354,1960,888,1566,7,144,2,1000000,9860221816,983499415212647072⟩]

theorem reduced_11_7 : Contact.TwinPlan 7 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_7_data) (by decide +kernel)

def reduced_11_8_data : List TwinStep := [⟨1639667,1988,837,1568,10,126,2,1000000,7801260263,726743413638264196⟩,
    ⟨2222807,1988,837,1581,9,131,2,1000000,8103977463,777777104163540256⟩,
    ⟨2805947,1988,837,1589,8,139,2,1000000,8162398892,837635141819658372⟩,
    ⟨3388707,1918,869,1542,7,146,2,1000000,8861793891,914327302703269770⟩]

theorem reduced_11_8 : Contact.TwinPlan 8 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_8_data) (by decide +kernel)

def reduced_11_9_data : List TwinStep := [⟨1783310,1948,821,1540,9,128,2,1000000,7568196231,698432423374925034⟩,
    ⟨2378027,1948,821,1560,9,132,2,1000000,7349694521,725733116917262365⟩,
    ⟨2972744,1948,821,1566,8,141,2,1000000,7335995423,782288146582736443⟩,
    ⟨3567060,1879,851,1521,7,147,2,1000000,8061854047,850607439316294161⟩]

theorem reduced_11_9 : Contact.TwinPlan 9 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_9_data) (by decide +kernel)

def reduced_11_10_data : List TwinStep := [⟨1926953,1910,804,1515,9,129,2,1000000,6787505301,645217622959887050⟩,
    ⟨2533246,1910,804,1538,9,134,2,1000000,6525227188,674912952356221296⟩,
    ⟨3139540,1910,804,1546,8,142,2,1000000,6629176649,727645797187608685⟩,
    ⟨3745413,1766,865,1444,7,148,2,1000000,7635323029,794429863050217109⟩]

theorem reduced_11_10 : Contact.TwinPlan 10 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_10_data) (by decide +kernel)

def reduced_11_11_data : List TwinStep := [⟨2070596,1873,789,1495,9,131,2,1000000,6123539587,605614107394483743⟩,
    ⟨2688466,1873,789,1501,8,137,2,1000000,6297165203,646370252122267921⟩,
    ⟨3306336,1873,789,1527,8,143,2,1000000,6035768851,680750780678030112⟩,
    ⟨3923766,1729,847,1401,6,150,2,1000000,7341163774,752023739863440254⟩]

theorem reduced_11_11 : Contact.TwinPlan 11 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_11_data) (by decide +kernel)

def reduced_11_12_data : List TwinStep := [⟨2214238,1838,774,1476,9,132,2,1000000,5522833838,564791185286642470⟩,
    ⟨2843685,1838,774,1483,8,138,2,1000000,5727464269,604705302545221966⟩,
    ⟨3473132,1768,801,1435,7,146,2,1000000,6138404211,654922870614479279⟩,
    ⟨4102119,1694,830,1381,6,153,2,1000000,6582473016,704982629537504784⟩]

theorem reduced_11_12 : Contact.TwinPlan 12 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_12_data) (by decide +kernel)

def reduced_11_13_data : List TwinStep := [⟨2357881,1804,759,1442,8,134,2,1000000,5381336638,539289764029937332⟩,
    ⟨2998905,1804,759,1466,8,139,2,1000000,5205830131,565820521492118159⟩,
    ⟨3639929,1734,786,1417,7,147,2,1000000,5595132953,612302416521264750⟩,
    ⟨4280472,1660,813,1362,6,155,2,1000000,5931277112,657683832399416688⟩]

theorem reduced_11_13 : Contact.TwinPlan 13 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_13_data) (by decide +kernel)

def reduced_11_14_data : List TwinStep := [⟨2501524,1770,746,1425,8,135,2,1000000,4924629128,507025153401204392⟩,
    ⟨2827824,1770,746,1434,8,140,2,1000000,4662316596,519993396070566832⟩,
    ⟨3154124,1702,771,1379,7,144,2,1000000,5192485106,548770181221496582⟩,
    ⟨3806725,1702,771,1401,7,148,2,1000000,5099503594,573312511243707516⟩,
    ⟨4458825,1628,798,1344,6,157,2,1000000,5367844907,616549452164199350⟩]

theorem reduced_11_14 : Contact.TwinPlan 14 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_14_data) (by decide +kernel)

def reduced_11_18_data : List TwinStep := [⟨3076095,1459,615,1202,7,141,2,1000000,2034241991,242228905872853792⟩,
    ⟨3775002,1394,632,1153,6,147,2,1000000,2212529343,254098434831294816⟩,
    ⟨5172237,1309,654,1043,3,134,1,1000000,5778939334,370688859360364608⟩]

theorem reduced_11_18 : Contact.TwinPlan 18 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_18_data) (by decide +kernel)

def reduced_11_19_data : List TwinStep := [⟨3219738,1385,583,1136,6,142,2,1000000,1764830785,202023539268832220⟩,
    ⟨3930222,1254,614,1031,5,149,2,1000000,1870313613,201898886901251057⟩,
    ⟨5350590,1237,618,993,3,135,1,1000000,4474335219,295512694145871057⟩]

theorem reduced_11_19 : Contact.TwinPlan 19 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_19_data) (by decide +kernel)

def reduced_11_20_data : List TwinStep := [⟨3363380,1317,554,1089,6,144,2,1000000,1354499025,165126312502562075⟩,
    ⟨4085441,1254,569,1036,5,151,2,1000000,1464700541,172255649364599649⟩,
    ⟨5528943,1173,586,948,3,136,1,1000000,3481737029,237766513295463385⟩]

theorem reduced_11_20 : Contact.TwinPlan 20 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_20_data) (by decide +kernel)

def reduced_11_21_data : List TwinStep := [⟨3507023,1195,541,985,5,144,2,1000000,1235515020,135317957263946300⟩,
    ⟨4240661,1195,541,997,5,152,2,1000000,1140270156,141376313389694352⟩,
    ⟨5707296,1130,555,950,4,164,2,1000000,1198242211,152035011660233170⟩]

theorem reduced_11_21 : Contact.TwinPlan 21 11 28127000000000000 148 62 :=
  twinTest.sound (xs:=reduced_11_21_data) (by decide +kernel)

end Aster71.Biv
end AgMerge_DoubleSeed11

section AgMerge_DoubleSeed12
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
namespace Aster71.Biv
def reduced_12_14_data : List TwinStep := [⟨2546117,1442,608,1152,6,136,2,1000000,2125754007,231061314290318911⟩,
    ⟨3243311,1442,608,1172,6,142,2,1000000,2036537014,243249581022423442⟩,
    ⟨3940505,1387,628,1128,5,152,2,1000000,2213023408,264617819266542176⟩,
    ⟨4637178,1328,651,1104,5,158,2,1000000,2216171846,278235122951979138⟩]

theorem reduced_12_14 : Contact.TwinPlan 14 12 30684000000000000 148 62 :=
  twinTest.sound (xs:=reduced_12_14_data) (by decide +kernel)

def reduced_12_15_data : List TwinStep := [⟨2689760,1418,597,1141,6,137,2,1000000,1943400082,217719659056610298⟩,
    ⟨3398530,1418,597,1160,6,143,2,1000000,1856189888,228691503117921856⟩,
    ⟨4107301,1363,617,1115,5,153,2,1000000,2028867724,248603045843193000⟩,
    ⟨4815531,1304,639,1091,5,160,2,1000000,1993525150,260954564013565450⟩]

theorem reduced_12_15 : Contact.TwinPlan 15 12 30684000000000000 148 62 :=
  twinTest.sound (xs:=reduced_12_15_data) (by decide +kernel)

end Aster71.Biv
end AgMerge_DoubleSeed12

section AgMerge_DoubleSeed5
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
namespace Aster71.Biv
def reduced_5_2_data : List TwinStep := [⟨756371,16000,6736,12189,76,145,2,1000000,19975842313123,2685448805000352026527⟩,
    ⟨879431,16000,6736,12219,74,148,2,1000000,19624766677541,2753068966772508519903⟩,
    ⟨1002491,16000,6736,12255,72,150,2,1000000,19487375629161,2810153081044865159635⟩,
    ⟨1248471,16000,6736,11979,22,151,2,1000000,21798956273559,3052656621490570313752⟩]

theorem reduced_5_2 : Contact.TwinPlan 2 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_2_data) (by decide +kernel)

def reduced_5_3_data : List TwinStep := [⟨653894,16000,6736,12195,76,146,2,1000000,19797383012229,2701768449468953211007⟩,
    ⟨911591,16000,6736,12244,75,147,2,1000000,19786439728656,2740868098046136859760⟩,
    ⟨1040440,16000,6736,12278,73,150,2,1000000,19460685341794,2811329457257656350216⟩,
    ⟨1169288,16000,6736,12321,72,152,2,1000000,19277138330382,2864666023007417788022⟩,
    ⟨1426824,16000,6736,12015,24,153,2,1000000,21517303228557,3102192951212388767864⟩]

theorem reduced_5_3 : Contact.TwinPlan 3 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_3_data) (by decide +kernel)

def reduced_5_4_data : List TwinStep := [⟨797537,16000,6736,12214,75,147,2,1000000,19709879148166,2728939839427455221668⟩,
    ⟨1066810,16000,6736,12298,74,149,2,1000000,19604456212996,2796846554003390678804⟩,
    ⟨1201447,16000,6736,12336,72,152,2,1000000,19303373429407,2870229624772629049334⟩,
    ⟨1336084,16000,6736,12390,72,153,2,1000000,19247978341682,2906067770950489433470⟩,
    ⟨1605177,16000,7248,12363,59,155,2,1000000,24146192436681,3616011731065125103811⟩]

theorem reduced_5_4 : Contact.TwinPlan 4 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_4_data) (by decide +kernel)

def reduced_5_5_data : List TwinStep := [⟨941180,16000,6736,12262,75,148,2,1000000,19622061906063,2760638422662495123499⟩,
    ⟨1081605,16000,6736,12306,74,150,2,1000000,19429784149699,2813371335816254901017⟩,
    ⟨1222030,16000,6736,12353,73,152,2,1000000,19252530191636,2868025643325643969788⟩,
    ⟨1362455,16000,6736,12391,71,154,2,1000000,19148419815649,2928986511381178598715⟩,
    ⟨1502880,16000,7248,12444,71,155,2,1000000,23410771196003,3546670964079934901340⟩,
    ⟨1783530,16000,7840,12521,69,157,2,1000000,28935036645936,4401251936840003532608⟩]

theorem reduced_5_5 : Contact.TwinPlan 5 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_5_data) (by decide +kernel)

def reduced_5_6_data : List TwinStep := [⟨1084822,16000,6736,12335,74,150,2,1000000,19488443786127,2824430188293947123371⟩,
    ⟨1231036,16000,6736,12358,73,152,2,1000000,19255608036834,2869542480685760273222⟩,
    ⟨1377249,16000,6736,12406,72,154,2,1000000,19090123008078,2925562151657301942474⟩,
    ⟨1523463,16000,7248,12454,71,155,2,1000000,23425213340439,3550903177395554821036⟩,
    ⟨1669676,16000,7840,12487,69,157,2,1000000,28797796624489,4380126052693816198420⟩,
    ⟨1961883,16000,7840,12577,68,159,2,1000000,28709930887282,4491428298348585183142⟩]

theorem reduced_5_6 : Contact.TwinPlan 6 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_6_data) (by decide +kernel)

def reduced_5_7_data : List TwinStep := [⟨1228465,15703,6611,12149,73,151,2,1000000,17963186110412,2645726772227873991172⟩,
    ⟨1380467,15703,6611,12182,71,154,2,1000000,17691799086286,2713525721589419574904⟩,
    ⟨1532469,14966,6780,11658,67,155,2,1000000,17892177590617,2715990935641404546142⟩,
    ⟨1836473,14196,6956,11136,62,157,2,1000000,17901063910614,2730111378785414953240⟩,
    ⟨2140236,14196,6956,11200,59,161,2,1000000,17675252033435,2840751895595876590985⟩]

theorem reduced_5_7 : Contact.TwinPlan 7 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_7_data) (by decide +kernel)

def reduced_5_8_data : List TwinStep := [⟨1372108,13673,5756,10648,63,153,2,1000000,10250767438737,1555369872515732342061⟩,
    ⟨1529898,12988,5884,10115,58,155,2,1000000,10145420227734,1540356004517144680890⟩,
    ⟨1687688,12988,5884,10154,57,157,2,1000000,10073770098696,1571721417473811728104⟩,
    ⟨2003269,12278,6016,9671,53,159,2,1000000,9922375173865,1556723380646198913530⟩,
    ⟨2318589,12278,6016,9721,50,163,2,1000000,9820281920232,1621055330327337769592⟩]

theorem reduced_5_8 : Contact.TwinPlan 8 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_8_data) (by decide +kernel)

def reduced_5_9_data : List TwinStep := [⟨1515751,12107,5097,9455,56,154,2,1000000,6253430455098,963996015667941213692⟩,
    ⟨1842908,11472,5197,9016,51,157,2,1000000,6147737862820,962072669664545897680⟩,
    ⟨2496942,10476,5353,8361,45,161,2,1000000,5886320318141,942233266313972000002⟩]

theorem reduced_5_9 : Contact.TwinPlan 9 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_9_data) (by decide +kernel)

def reduced_5_10_data : List TwinStep := [⟨1659393,10863,4573,8504,49,156,2,1000000,4023823314123,636791249910617048172⟩,
    ⟨1998127,9665,4736,7614,42,159,2,1000000,3794558695954,596545288350983850092⟩,
    ⟨2675295,9665,4736,7747,41,163,2,1000000,3787463740022,629778705910518008284⟩]

theorem reduced_5_10 : Contact.TwinPlan 10 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_10_data) (by decide +kernel)

def reduced_5_11_data : List TwinStep := [⟨1803036,9299,4213,7320,42,156,2,1000000,2666354903461,412752602929954351263⟩,
    ⟨2153347,8735,4280,6915,38,160,2,1000000,2522799081761,402897791356395732804⟩,
    ⟨2853648,8735,4280,7035,37,165,2,1000000,2499844924827,427521765046294168494⟩]

theorem reduced_5_11 : Contact.TwinPlan 11 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_11_data) (by decide +kernel)

def reduced_5_12_data : List TwinStep := [⟨2308566,7968,3904,6364,36,158,2,1000000,1777957579863,277979388692378740629⟩,
    ⟨3032001,7968,3904,6435,33,167,2,1000000,1719161722373,301609635704660106453⟩]

theorem reduced_5_12 : Contact.TwinPlan 12 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_12_data) (by decide +kernel)

def reduced_5_13_data : List TwinStep := [⟨2463786,7325,3589,5886,33,159,2,1000000,1269169870332,201611190078515816096⟩,
    ⟨3210354,7325,3589,5937,30,169,2,1000000,1216700401562,219194837100903508164⟩]

theorem reduced_5_13 : Contact.TwinPlan 13 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_13_data) (by decide +kernel)

def reduced_5_14_data : List TwinStep := [⟨2619005,6778,3321,5456,30,161,2,1000000,920422832193,150202128524531666136⟩,
    ⟨3388707,6778,3321,5527,28,170,2,1000000,889026340244,162697584685019826332⟩]

theorem reduced_5_14 : Contact.TwinPlan 14 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_14_data) (by decide +kernel)

def reduced_5_15_data : List TwinStep := [⟨2774225,6306,3090,5109,28,162,2,1000000,688358690539,114187350102642856487⟩,
    ⟨3567060,6306,3090,5171,26,170,2,1000000,671528953206,123131049633593704812⟩]

theorem reduced_5_15 : Contact.TwinPlan 15 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_15_data) (by decide +kernel)

def reduced_5_16_data : List TwinStep := [⟨3745413,5794,2897,4575,14,152,1,1000000,1150469152582,144581842711337232306⟩]

theorem reduced_5_16 : Contact.TwinPlan 16 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_16_data) (by decide +kernel)

def reduced_5_17_data : List TwinStep := [⟨3923766,5434,2720,4297,13,153,1,1000000,887027183958,113183594058917660514⟩]

theorem reduced_5_17 : Contact.TwinPlan 17 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_17_data) (by decide +kernel)

def reduced_5_18_data : List TwinStep := [⟨4102119,5125,2562,4055,12,154,1,1000000,695739926818,90110457929481912668⟩]

theorem reduced_5_18 : Contact.TwinPlan 18 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_18_data) (by decide +kernel)

def reduced_5_19_data : List TwinStep := [⟨4280472,4845,2422,3833,11,155,1,1000000,553520473745,72705329238134516005⟩]

theorem reduced_5_19 : Contact.TwinPlan 19 5 12785000000000000 187 78 :=
  twinTest.sound (xs:=reduced_5_19_data) (by decide +kernel)

end Aster71.Biv
end AgMerge_DoubleSeed5

section AgMerge_FourthTrace
-- SweepCap
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

theorem Trace.fast_cap [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 74968) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 25 ≤ v₀) (hs' : s ≤ 456)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1800000)
    (h₀ : M.value = 0)
    (ht : Tangent (M.differential d) G)
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hm : ∀ z ∈ T, M.Regular d (j₀ z))
    (hM : Normal d M) (hcros : Parallel d G M (scalarMotion d R))
    (hsp : (scalarMotion d R).Small B₀.T 191)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 229)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hV : V ∉ Ideal.span {U}) (hV' : V ∈ G)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V)
    (hL : ∀ z ∈ T, eval (j₀ z) L ≠ 0)
    (haux : ∃ S ∈ G, active S 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 S) ≠ 0)
    (hsep : Shadow.Isolated d G R U V L)
    (hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G)
    (hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G) :
    RateCap (B₀.chart E) G T j₀ (fun _ => 1) 1 ((Trace.pulse v₀)/(l:ℚ)) := by
  have hpos : 0 < Trace.pulse v₀ := lt_of_lt_of_le (by decide) (Trace.base_pulse v₀).1
  intro D hle hprime hdim
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 3)
  rw [←load_incident]
  by_contra hex
  have h : Trace B₀ D U₁ j₀ l s v₀ (Trace.pulse v₀) :=
    ⟨hprime,hdim,he,hj.inj,fun z hz => (mem_incident.mp hz).2,by simpa using hex⟩
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hz := h.sites y hy
  have hrd : pderiv 3 R ∉ D := by
    intro h'
    have hu : eval (j₀ y) (pderiv 3 R * pderiv 3 R) ≠ 0 := (hreg y (hY hy)).unit
    rw [map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
    exact hu rfl
  have hld : L ∉ D := fun h' => hL _ (hY hy) (by rw [←aeval_eq_eval];exact hz _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  have hmD : M.D ∉ D := fun h' => (hm y (hY hy)).unit (by rw [←aeval_eq_eval]; exact hz _ h')
  have hsD : (scalarMotion d R).D ∉ D := fun h' => (hreg' y hy).unit (by rw [←aeval_eq_eval]; exact hz _ h')
  obtain ⟨hc,hc'⟩ := h.wide_long hj h₀ (fun z hz => hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
    ht hU hU' hU'' hdeg hR hR' hnc
  obtain ⟨Z₀,hZ,hZ',hZ''⟩ := haux
  have htD := hcros.tangent hprime hle hmD hc'
  obtain ⟨hb₀,hx,_⟩ := hr.bounds
  have hcD := (hcros.check hprime hle hmD hsD hc' hM (Aster71.scalar_rate d R)
    (show M.value = (scalarMotion d R).value from h₀)
    hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
  refine h.fast_closed hj (hle hR) hrd hreg' hsp htD hcD
    ⟨Z₀,hle hZ,hZ',fun z hz => hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck' hjt
  have hju := hgen _ (hle hU') hUk
  have hjv := hgen _ (hle hV') hVk
  have hjdim := prime_second hU hju hV hjv
  by_contra! hdim'
  have hjg := hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h' => hrd (hjd h'))
    hjt hju hjv (fun h' => hld (hjd h'))
  exact hcheck (hjg hcheck')

end Aster71
end

-- SweepBand

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem Trace.fast_trim [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 74968) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 153 ≤ v₀) (hsm : 364 ≤ s) (hs' : s ≤ 456)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 49000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb' : b₀ ≤ 229) (hw : w₀ ≤ 98)
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 7652) (hVw : WeightCap Fin.val 3284 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    {b₁ : ℕ} (hLaw : Law R 3 b₁ w₁) (hb₁ : b₁ ≤ 229) (hw' : w₁ ≤ 98)
    (h₀ : M.value = 0) (hM : Normal d M)
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hm : ∀ z ∈ T, M.Regular d (j₀ z))
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 (((Trace.cash v₀ false)/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117300 := by have := hr.tight;omega
  have hs₁ : (scalarMotion d R).Small B₀.S 456 := by
    rw [he.first];exact hLaw.first (by decide) (by omega)
  have hs₂ : (scalarMotion d R).Small B₀.T 191 := by
    rw [he.second];exact hLaw.second (by omega)
  have hreg' (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (hjet.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
  have hmem : V ∈ G := hh.contains (he.ordinary_charge V)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hVz z hz))
  have hdeg := hu.ordinary.trans hb'
  have ht := hh.fast_implies_tangent he (p:=2130706433) (by decide) (by decide)
    hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
  have hpar := hh.parallel he hs' h₁ hs₁ hm hreg'
  have ht₀ : T.Nonempty := by
    by_contra! h
    apply hh.excess
    apply load_unit hh.dim_eq
    rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨y,hy⟩ := ht₀
  have hmG : M.D ∉ G := fun h' => (hm y hy).unit (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hsG : (scalarMotion d R).D ∉ G := fun h' => (hreg' y hy).unit
    (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hst := hpar.tangent hh.prime (le_refl _) hmG ht
  have hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G := by
    intro h'
    have hstable : FastStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R 49000 :=
      ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
    exact hstable.closed (by decide) hι hd' hchar hr hn hn' hv hl h3 he.second
      (by intro i;rwa [he.first,mul_one]) he.vertical hRk
      (chart_two hU' hUk hU hV hmem (Or.inl hVk))
  obtain ⟨hb₂,hx,_⟩ := hr.bounds
  have hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G := fun h' =>
    hcheck ((hpar.check hh.prime (le_refl _) hmG hsG ht hM (Aster71.scalar_rate d R)
      (show M.value = (scalarMotion d R).value from h₀)
      hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
  obtain ⟨L,hL,hcost,haux,hsep⟩ := Shadow.split_fast hh.prime hh.dim_eq hR hR' hst he hsm hs' hv
    hU hi hu hb' hw hV hVd hVw hU' hmem
  have hgd : affineDegree G ≤ 1800000 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 229*7652 ≤ 1800000)
  have hpd := active_partial (hdeg.trans_lt (by decide : 229 < 2130706433)) hi
  let Y₀ := T.filter (fun z => eval (j₀ z) L ≠ 0)
  have hy : Y₀ ⊆ T := filter_subset _ _
  have hj := hjet.sub hy (le_refl 3)
  have hreg₁ := fun z hz => hreg' z (hy hz)
  have hyc := Trace.fast_cap hj he hι hd' hchar hr hn hn' hmax hl h3 ha hs (by omega) hs' hh.prime hh.dim_eq hgd
    h₀ ht h₁ h₂ (fun z hz => hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hnc hcheck
  refine cap_mono ?_ (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (wide_costs v₀ false (l:=l) hc hmax hr.charges.2.2.1.le).2.1 (coeff_nonneg hh.dim_eq.le))
  refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
    (hcost.allowed he.pos he.horizontal he.vertical) ?_
  by_contra hex
  have hplus : 0 < Trace.pulse v₀ := lt_of_lt_of_le (by decide) (Trace.base_pulse v₀).1
  have hheavy : Heavy B₀ G Y₀ j₀ s v₀ l ((Trace.pulse v₀)/(l:ℚ)) r.surface :=
    ⟨hh.prime,hh.dim_eq,fun z hz => hh.sites z (hy hz),he.pos,he.horizontal,he.vertical,
      by positivity,hyc,hex⟩
  exact hnc (hheavy.singular hr (by omega) hj (fun z hz => hm z (hy hz)) h₀ h₁ h₂)

end Aster71
end
end AgMerge_FourthTrace

section AgMerge_HingePulse
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

theorem price_plain (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Setup f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (h₀ : 0 < n)
    (he : Licensed 144500 63000 b u 0 0 0 n (117300^2) freshSum) : T.card < n := by
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets.sub (hS.trans h.inside) (le_refl (3 : Coord))
  exact hb.scene g.rates (by decide) hj ho hw (by positivity)
    (hb.ordinary g.rates (by decide) hj)

theorem price_start (klein : Supply f.labels y 253 110 253 (compactRow k f.labels y 253) compactSum) (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (h₀ : 0 < n) (he : firstFee b u n) (hu : 3≤u) (hnn : n=price7110 u) :
    T.card < n := by
  rcases he with he|⟨hs₀,hsmall,he⟩
  · exact h.price_plain new g.toSetup hp hd ha h₀ he
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  rcases he with he | ⟨_,he⟩
  case inr =>
    unfold price7110 at hnn
    omega
  refine Licensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (peak_pos b u) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  have modes : ∃ F, F ∉ Ideal.span {H} ∧ F.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 F ∧
      (decide (90 ≤ u ∧ 201 ≤ b) = true → 175 ≤ vRate u ∧ 400 ≤ sRate b u ∧
        F.totalDegree ≤ 253 ∧ WeightCap Fin.val 110 F) ∧
      ShortEq k F ∧ ∀ x ∈ S,eval (y x) F = 0 := by
    by_cases hot : 90 ≤ u ∧ 201 ≤ b
    · obtain ⟨G,hG,hdeg,hfw,hsf,hv⟩ := klein.compactAux
        (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
        h.toTypeCap h.derivative (h.coprime hd) (by decide) (hsmall hot)
      exact ⟨G,hG,hdeg.trans (by decide),hfw.mono (by decide),
        fun _ => ⟨by unfold vRate;omega,by unfold sRate;omega,hdeg,hfw⟩,
        hsf,fun x hm => hv _ (h.inside (hS hm))⟩
    obtain ⟨G,hG,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
    exact ⟨G,hG,hdeg.trans (by decide),hfw,by simp [hot],hsf,hv⟩
  obtain ⟨F,hF,hdeg,hfw,hcut,hsf,hv⟩ := modes
  refine hb.scene g.rates (by decide) hj ho hw (peak_pos b u).le ?_
  unfold peakFee
  split
  · rename_i hu
    obtain ⟨κ₀,hι⟩ := g.properties.inclusion
    have hn' := g.properties.length
    have hx' := g.rates.bounds.2.2.1
    have hs' := hb.small
    exact hj.wide_reduced hb.speed hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
      (hb.speed.vertical.trans hb.room.flat.le)
      (by unfold sRate vRate;omega) (by unfold vRate;omega) (by unfold sRate vRate;omega)
      hb.law hb.deg hb.indexSpeed (by unfold sRate vRate;omega) hb.active hb.small hu.2 hb.prime hR hm
      ⟨F,hF,hdeg,hfw,hcut,hsf,hv⟩
  exact hb.solid g.rates g.properties hj hR hm ⟨F,hF,hdeg.trans (by decide),hsf,hv⟩

end Full
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}


structure Launch (ρ : K →+* k) (fam : Family) (F : Form k) (E : Type) [Field E]
    [Algebra (Polynomial k) E] : Prop where
  ne : F ≠ 0
  low : F.totalDegree ≤ 229
  thin : Raw.index F ≤ 98
  head : altitude 132040 F < 170*178353
  vanishes : ∀ z ∈ fam.labels,eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) F) = 0

theorem launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132040) :
    ∃ F : Form k,Launch ρ fam F E := by
  obtain ⟨F,hF,hn⟩ := JointSeed.Entry.small_pick (grid ρ) (word ρ fam) IRSProfile.card_index
  obtain ⟨hp,ha⟩ := mem_vault.mp hF
  obtain ⟨hb,hh⟩ := (physical_iff (by decide)).mp hp
  obtain ⟨hd,hi⟩ := full_box.mp (box_mono le_rfl le_rfl (by decide : 27 ≤ 98) hb)
  refine ⟨F,⟨hn,hd,hi,hh,fun z hz => ?_⟩⟩
  rw [←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46313) hz (fit z hz) (by decide)
    (by rw [mul_zero,add_zero];exact hh) ha

theorem Launch.higher (h : Launch ρ fam F E) : altitude 132040 F < 170*178353 := by
  suffices altitude 132040 F ≤ 170*178353-1 by omega
  apply altitude_iff.mpr
  intro i hi
  have he := ceiling 132040 F i hi
  have hh := h.head
  omega

def Edge (b u : ℕ) :=
  3≤u ∧ u≤13 ∧ u≤3*b ∧ broad.limit u < b ∧ b < bottom7110 u

theorem low_window {u : ℕ} (h : 3≤u) (hi : u≤64) :
    229 ≤ top7110 u ∧ (u≤13 ∨ bottom7110 u ≤ (u+2)/3) := by
  have hc : check (fun i => decide (229 ≤ top7110 (i+3) ∧
      (i+3≤13 ∨ bottom7110 (i+3) ≤ (i+3+2)/3))) 62 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+3 := ⟨u-3,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 62 by omega))

def Outside (ρ : K →+* k) (fam : Family) (E : Type) [Field E]
    [Algebra (Polynomial k) E] : Prop :=
  ∃ F H, Launch ρ fam F E ∧ Atom F H ∧
    65 ≤ Raw.index H ∧ Raw.index H ≤ 98 ∧ H.totalDegree ≤ 229 ∧
    broad.limit (Raw.index H) < H.totalDegree ∧
    (H.totalDegree < bottom7110 (Raw.index H) ∨ top7110 (Raw.index H) < H.totalDegree) ∧
    primary.price (Raw.index H) < (hits fam (fieldJet E ρ fam) H).card

theorem Launch.first (outside : ¬ Outside ρ fam E) (h : Launch ρ fam F E) (hc : fam.labels.card = 250590000000000000)
    (fit : Fits fam 132040) (g : Concrete k fam jets) :
    ∃ H, Atom F H ∧ ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
      Edge H.totalDegree (Raw.index H)) ∧
      primary.price (Raw.index H) < (hits fam jets H).card := by
  by_contra! no
  let W : Trial := ⟨2557,0,0,0,[]⟩
  have cap (H) (hH : Atom F H) : (locus jets fam.labels H).card ≤ W.price (Raw.index H) := by
    by_contra! hn
    have hl : primary.price (Raw.index H) < (hits fam jets H).card := by
      have hle : primary.price (Raw.index H) ≤ W.price (Raw.index H) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      exact hle.trans_lt hn
    have hg : Excess fam jets F 1 H focusOnly := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact hl
    have hd := Reserve.one (W:=focusOnly) fam jets F rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites fam jets 1 H from hx)).1.2
    have hx := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (170*178353) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
    obtain ⟨hf,ha,_⟩ := PassfocusOnly.valid.focus g hg.incidence hd.prior hq hg.positive
      (by change H.totalDegree+0≤229;omega) (by change Raw.index H+0≤98;omega)
      hu (by decide) hg.large.le
    have low := hf.low
    have he : broad.limit (Raw.index H) < H.totalDegree := by
      by_contra! hh
      have small : Raw.index H ≤ 12 := by
        by_contra! hbig
        have hu : broad.limit (Raw.index H) = 0 := by
          unfold broad Trial.limit
          rw [List.getElem?_eq_none (by simp;omega)]
          rfl
        exact hH.degree_pos.not_ge (hh.trans hu.le)
      exact (no H hH (Or.inl ⟨small,hh⟩)).not_gt hl
    have clear : bottom7110 (Raw.index H) ≤ H.totalDegree ∧ H.totalDegree ≤ top7110 (Raw.index H) := by
      by_contra! hbad
      by_cases hover : 65 ≤ Raw.index H
      · exact outside ⟨F,H,h,hH,hover,hi,hx,he,by omega,hl⟩
      have hw := low_window low (by omega)
      have hd := index_le_degree H
      exact (no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hl
    have Hstart := screenScan.sound screened low low hi clear.1 clear.2
    have hp : 0<price7110 (Raw.index H) := by unfold price7110;positivity
    have hh := hf.price_start (compact_supply ρ fam (fun {_} hz => fit _ hz)) (tiny_supply ρ fam (fun {_} hz => fit _ hz)) (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
      g hd.prior hq ha hu (by decide) hp Hstart low rfl
    rw [sites_one] at hh
    exact hn.not_ge hh.le
  have ht := spread W h.ne g.jets.values cap
  have he : locus jets fam.labels F = fam.labels := filter_true_of_mem h.vanishes
  rw [he,hc] at ht
  change 250590000000000000 ≤ F.totalDegree+2557*Raw.index F*1000000000000 at ht
  have := h.low
  have := h.thin
  omega

end Aster71.Contact
end
end AgMerge_HingePulse

section AgMerge_FourthSurface
-- SweepReduced

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

open Contact.JointSeed.Fourth

variable {X₀ Y₀ : MvPolynomial Coord E} {c : ℚ} {w₂ : ℕ}

theorem Heavy.pick_fast [CharP E 2130706433]
    (hh : Heavy B₀ G T j₀ s v₀ l c 49000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 364 ≤ s) (hv : 153 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 229) (hw' : w₀ ≤ 98)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (hh₁ : Bounds X₀ Y₀) (hy : Y₀ ≠ 0) (hy' : PolyBox k w₂ Y₀) (hy'' : w₂ ≤ 1100000000)
    (hrel : ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (M : Motion E Coord), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 229 ∧ a ≤ 98 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      M.value = 0 ∧ Normal d M ∧ M.Small B₀.S s ∧ M.Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ M.Regular d (j₀ z) := by
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 182 76 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 182 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    refine ⟨scalarMotion d R,R,pderiv 3 R,182,a,hf,by decide,by omega,hmem,hunk,
      hder.wide_short hd hy' hy'' (hlaw.ordinary.trans (by decide)),rfl,Aster71.scalar_rate d R,
      ?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first];exact hf.first he.ordinary (by omega)
    · rw [he.second];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨engine d X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.wide_short hd hU hu' (hu.ordinary.trans hb'),rfl,engine_rate d X₀ Y₀,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first];exact hh₁.one d hs
  · rw [he.second];exact hh₁.idx d hv
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

def Trace.fastFee (v : ℕ) := Trace.cash v false + 2 * 117300

theorem Trace.fastCost (v : ℕ) {l : ℕ} (hc : r.c+1 ≤ 117300) :
    ((Trace.cash v false)/(l:ℚ)^2) + ((r.c+1:ℚ)/l)*(((2:ℕ):ℚ)/l) ≤ (Trace.fastFee v)/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117300 := by exact_mod_cast hc
  unfold Trace.fastFee
  rw [pow_two,div_mul_div_comm,←add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  linarith

theorem JetData.fast_reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 74968) (hl : l ≤ 49584) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : v₀ ≤ s) (hv : 153 ≤ v₀) (hsm : 364 ≤ s) (hs' : s ≤ 456)
    (hu : Law U 3 b₀ w₀)
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 229) (hw' : w₀ ≤ 98) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (hh₁ : Bounds X₀ Y₀) (hy : Y₀ ≠ 0) (hy' : PolyBox k w₂ Y₀) (hy'' : w₂ ≤ 1100000000)
    (hrel : ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 ((Trace.fastFee v₀)/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117300 := by have := hr.tight;omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,_⟩ := Trace.wide_costs v₀ false (l:=l) hc hmax hr.charges.2.2.1.le
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(49000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur := hh₁.curves (I₀:=P) hj he hsm hv hy
    (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : (Trace.cash v₀ false)/(l:ℚ)^2 ≤ (Trace.fastFee v₀)/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 49000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨M,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,h₀,hM,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_fast he hj hsm hv hd' hu hi hb' hw' hU hu' hbase hh₁ hy hy' hy''
      (fun z hz => hrel z (hW hz))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (Trace.fastCost v₀ hc) hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 49000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.fast_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hsm hs'
    hheavy hq hbase hi hu hb' hw' hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁ h₀ hM h₁ h₂
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hRk (hU.wide_short hu' (hu.ordinary.trans hb')) hVk

end Aster71
end
end AgMerge_FourthSurface

section AgMerge_EdgeProof
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace Aster71.Contact
open Tests Raw Biv
theorem edge_options {b u : ℕ} (h : Edge b u) :
    Below b u (229+b) (98+u) (primary.price u) ∧
    (GridCertificate 132040 b u (primary.price u) ∨
     (edgeTry.r ≤ b ∧ edgeTry.t ≤ u ∧ Ahead b u (primary.price u) edgeTry.z ∧
       millionBillion 135 + 229 + edgeTry.price (98-u) < target ∧
       GridCertificate 132040 b u (millionBillion 135))) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  interval_cases u
  · rw [show broad.limit 3 = 45 by decide +kernel] at h₄
    rw [show bottom7110 3 = 46 by decide +kernel] at h₅
    omega
  · rw [show broad.limit 4 = 42 by decide +kernel] at h₄
    rw [show bottom7110 4 = 45 by decide +kernel] at h₅
    have hl : 43 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_43_4⟩
    · exact ⟨by decide +kernel,Or.inl edge_44_4⟩
  · rw [show broad.limit 5 = 40 by decide +kernel] at h₄
    rw [show bottom7110 5 = 43 by decide +kernel] at h₅
    have hl : 41 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_41_5⟩
    · exact ⟨by decide +kernel,Or.inl edge_42_5⟩
  · rw [show broad.limit 6 = 38 by decide +kernel] at h₄
    rw [show bottom7110 6 = 41 by decide +kernel] at h₅
    have hl : 39 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_39_6⟩
    · exact ⟨by decide +kernel,Or.inl edge_40_6⟩
  · rw [show broad.limit 7 = 36 by decide +kernel] at h₄
    rw [show bottom7110 7 = 39 by decide +kernel] at h₅
    have hl : 37 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_37_7⟩
    · exact ⟨by decide +kernel,Or.inl edge_38_7⟩
  · rw [show broad.limit 8 = 33 by decide +kernel] at h₄
    rw [show bottom7110 8 = 36 by decide +kernel] at h₅
    have hl : 34 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_34_8⟩
    · exact ⟨by decide +kernel,Or.inl edge_35_8⟩
  · rw [show broad.limit 9 = 30 by decide +kernel] at h₄
    rw [show bottom7110 9 = 33 by decide +kernel] at h₅
    have hl : 31 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_31_9⟩
    · exact ⟨by decide +kernel,Or.inl edge_32_9⟩
  · rw [show broad.limit 10 = 26 by decide +kernel] at h₄
    rw [show bottom7110 10 = 30 by decide +kernel] at h₅
    have hl : 27 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_27_10⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_28_10⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_29_10⟩⟩
  · rw [show broad.limit 11 = 21 by decide +kernel] at h₄
    rw [show bottom7110 11 = 25 by decide +kernel] at h₅
    have hl : 22 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_22_11⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_23_11⟩⟩
    · exact ⟨by decide +kernel,Or.inr ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,edge_24_11⟩⟩
  · rw [show broad.limit 12 = 15 by decide +kernel] at h₄
    rw [show bottom7110 12 = 19 by decide +kernel] at h₅
    have hl : 16 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_16_12⟩
    · exact ⟨by decide +kernel,Or.inl edge_17_12⟩
    · exact ⟨by decide +kernel,Or.inl edge_18_12⟩
  · rw [show broad.limit 13 = 0 by decide +kernel] at h₄
    rw [show bottom7110 13 = 12 by decide +kernel] at h₅
    have hl : 5 ≤ b := by omega
    interval_cases b
    · exact ⟨by decide +kernel,Or.inl edge_5_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_6_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_7_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_8_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_9_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_10_13⟩
    · exact ⟨by decide +kernel,Or.inl edge_11_13⟩

theorem edge_stop {b t : ℕ} (h : possible edgeTry b t) : False := by
  have hh : limits edgeTry (fun _ _ => false) = true := by decide +kernel
  exact Bool.false_ne_true (limits_sound hh h)
end Aster71.Contact
end
end AgMerge_EdgeProof

section AgMerge_FourthLaunch
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem price_fast (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : fastFee b u) (hu : u ≤ 98)
    (hb : Bounds F G) (hg : G ≠ 0) (hG : PolyBox k q G) (hq : q ≤ 1100000000)
    (hlaw : ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3)) :
    T.card ≤ price7110 (enlarged b u) := by
  obtain ⟨n,h₀,hnn,hs₀,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine FastLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by norm_num) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  have he : Speeds B l 364 153 := ht.speed
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117300 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · have hcharge : (Trace.fastFee 153:ℚ) ≤ 6127972100 := by
      exact_mod_cast (show Trace.fastFee 153 ≤ 6127972100 by decide)
    have hred := hj.fast_reduced he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le)
      (by decide) (by decide) (by decide) (by decide)
      (h.toTypeCap.model ht.toRoom).law h.active h.small hu h.prime hR hm
      hb hg hG hq (fun z hz => hlaw z (h.inside (hS hz)))
      ⟨V,hV,hdeg.trans (by decide),hfw,hsf,hv⟩
    exact hred.mono (div_le_div_of_nonneg_right hcharge (by positivity))
  exact (hb.curves hj he (by decide) (by decide) hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Aster71.Layers
end

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests

theorem credit_add (hF : F ≠ 0) (hG : G ≠ 0) :
    price7110 (enlarged F.totalDegree (index F)) + price7110 (enlarged G.totalDegree (index G)) ≤
    price7110 (enlarged (F*G).totalDegree (index (F*G))) := by
  rw [totalDegree_mul_of_isDomain hF hG, index_mul hF hG]
  have h₀ := index_le_degree F
  have h₁ := index_le_degree G
  unfold price7110 enlarged
  omega

theorem spread_fast (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ price7110 (enlarged H.totalDegree (index H))) :
    (locus y T R).card ≤ R.totalDegree + price7110 (enlarged R.totalDegree (index R)) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + price7110 (enlarged H.totalDegree (index H)) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul]
    have h₃ := credit_add hp.ne_zero hF
    have h₄ := totalDegree_mul_of_isDomain hp.ne_zero hF
    exact (card_union_le ..).trans (by omega)

end Aster71.Raw
end

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

open JointSeed.Fourth

def MotionData (g : Concrete k fam jets) : Prop :=
  ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
    w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (jets z) X₀ = eval (jets z) Y₀ * g.d (jets z 3)

set_option maxHeartbeats 3200000 in
theorem fast_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132040) (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧ ((F.totalDegree ≤ 183 ∧ Raw.index F ≤ 80) ∨ MotionData (ρ:=ρ) g) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    refine ⟨A,⟨hn,h.left.1.trans (by decide),h.left.2.trans (by decide),h.fh.trans (by decide),?_⟩,
      Or.inl h.left⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)
    exact (mul_eq_zero.mp hh).resolve_left h₂
  obtain ⟨F,hF⟩ := launch (E:=E) ρ fam fit
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨F,hF,Or.inr ⟨toE A,toE Q,136*178353-132040,h.bounds,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩

theorem small_window {u : ℕ} (h : 65≤u) (hi : u≤80) :
    183 ≤ top7110 u ∧ bottom7110 u ≤ (u+2)/3 := by
  have hc : check (fun i => decide (183 ≤ top7110 (i+65) ∧
      bottom7110 (i+65) ≤ (i+65+2)/3)) 16 = true := by decide +kernel
  obtain ⟨i,rfl⟩ : ∃ i, u = i+65 := ⟨u-65,by omega⟩
  exact of_decide_eq_true (checked hc (show i < 16 by omega))

theorem Launch.fast_first (h : Launch ρ fam F E) (hc : fam.labels.card = 250590000000000000)
    (fit : Fits fam 132040) (g : Concrete k fam jets)
    (mode : (F.totalDegree ≤ 183 ∧ Raw.index F ≤ 80) ∨ MotionData g) :
    ∃ H, Atom F H ∧ ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
      Edge H.totalDegree (Raw.index H)) ∧
      primary.price (Raw.index H) < (hits fam jets H).card := by
  by_contra! no
  have cap (H) (hH : Atom F H) : (locus jets fam.labels H).card ≤ price7110 (enlarged H.totalDegree (Raw.index H)) := by
    by_contra! hn
    have hl : primary.price (Raw.index H) < (hits fam jets H).card := by
      have hle : primary.price (Raw.index H) ≤ price7110 (enlarged H.totalDegree (Raw.index H)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left ..))
      exact hle.trans_lt hn
    have hg : Excess fam jets F 1 H focusOnly := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact hl
    have hd := Reserve.one (W:=focusOnly) fam jets F rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites fam jets 1 H from hx)).1.2
    have hx := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (170*178353) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
    obtain ⟨hf,ha,_⟩ := PassfocusOnly.valid.focus g hg.incidence hd.prior hq hg.positive
      (by change H.totalDegree+0≤229;omega) (by change Raw.index H+0≤98;omega)
      hu (by decide) hg.large.le
    have low := hf.low
    have he : broad.limit (Raw.index H) < H.totalDegree := by
      by_contra! hh
      have small : Raw.index H ≤ 12 := by
        by_contra! hbig
        have hu : broad.limit (Raw.index H) = 0 := by
          unfold broad Trial.limit
          rw [List.getElem?_eq_none (by simp;omega)]
          rfl
        exact hH.degree_pos.not_ge (hh.trans hu.le)
      exact (no H hH (Or.inl ⟨small,hh⟩)).not_gt hl
    have clear : bottom7110 (Raw.index H) ≤ H.totalDegree ∧ H.totalDegree ≤ top7110 (Raw.index H) := by
      by_contra! hbad
      by_cases hover : 65 ≤ Raw.index H
      · rcases mode with ⟨hdeg,hidx⟩|⟨X₀,Y₀,q,hb,hg,hG,hq',hlaw⟩
        · have hs := (index_factor h.ne hH.divides).trans hidx
          have hd := (degree_factor h.ne hH.divides).trans hdeg
          have ht := index_le_degree H
          have hw := small_window hover hs
          omega
        have htest := fastScan.sound fastReady hover hover hi (index_le_degree H) hx (by omega)
        have hh := hf.price_fast (tiny_supply ρ fam (fun {_} hz => fit _ hz))
          (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
          g hd.prior hq ha hu (by decide) htest hi hb hg hG hq' hlaw
        rw [sites_one] at hh
        exact hn.not_ge hh
      have hw := low_window low (by omega)
      have hd := index_le_degree H
      exact (no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hl
    have Hstart := screenScan.sound screened low low hi clear.1 clear.2
    have hp : 0<price7110 (Raw.index H) := by unfold price7110;positivity
    have hh := hf.price_start (compact_supply ρ fam (fun {_} hz => fit _ hz)) (tiny_supply ρ fam (fun {_} hz => fit _ hz)) (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
      g hd.prior hq ha hu (by decide) hp Hstart low rfl
    rw [sites_one] at hh
    exact hl.not_ge hh.le
  have ht := spread_fast h.ne g.jets.values cap
  have he : locus jets fam.labels F = fam.labels := filter_true_of_mem h.vanishes
  rw [he,hc] at ht
  change 250590000000000000 ≤ F.totalDegree+2557*enlarged F.totalDegree (Raw.index F)*1000000000000 at ht
  unfold enlarged at ht
  have := h.low
  have := h.thin
  omega

end Aster71.Contact
end
end AgMerge_FourthLaunch

section AgMerge_DebitExtra
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000

namespace Aster71.Biv
def payAdd12_12 : List Step := [⟨6155,2284,5194,58,1921812,42021438001521⟩,
    ⟨6082,2323,5190,58,2090322,43246808982448⟩,
    ⟨6082,2323,5229,57,2258832,44297796134184⟩,
    ⟨6082,2323,5245,56,2343087,44900693356966⟩,
    ⟨5980,2380,5210,57,2427342,45917623370783⟩,
    ⟨5980,2380,5221,56,2511597,46460246392885⟩,
    ⟨5980,2380,5248,56,2595852,47053299561255⟩,
    ⟨5980,2380,5275,56,2680107,47650001555524⟩,
    ⟨5980,2380,5284,55,2764362,48185167825555⟩,
    ⟨5856,2448,5235,56,2848617,49327038605696⟩,
    ⟨5856,2448,5244,55,2932872,49910739686892⟩,
    ⟨5856,2448,5270,55,3017127,50522049200234⟩,
    ⟨5856,2448,5277,54,3101382,51092779878535⟩,
    ⟨5731,2516,5229,55,3185637,52240908156759⟩,
    ⟨5731,2516,5236,54,3269892,52858776937048⟩,
    ⟨5731,2516,5262,54,3354147,53506471055257⟩,
    ⟨5611,2581,5198,54,3438402,54559170708362⟩,
    ⟨5611,2581,5224,54,3522657,55228580049230⟩,
    ⟨5611,2581,5228,53,3606912,55853424893339⟩,
    ⟨5611,2581,5270,53,3775422,56958201341254⟩,
    ⟨5449,2670,5200,53,3943932,58886284958362⟩,
    ⟨5449,2670,5226,52,4112442,60223416927376⟩,
    ⟨5449,2670,5251,51,4280472,61585788584661⟩]
theorem payAdd12_12_ok : walk 132040 12 12 1584792 payAdd12_12 = true := by decide +kernel
theorem owed6_10_6_2 : Contact.JointCertificate 132040 10 6 15342000000000000 2 6 6978000000000000 :=
  walked payAdd12_12_ok (by decide +kernel) (by decide +kernel)
end Aster71.Biv

namespace Aster71.Biv
def payAdd12_17 : List Step := [⟨5059,2013,4462,48,2611083,24260468078729⟩,
    ⟨5059,2013,4466,47,2702573,24504733143943⟩,
    ⟨5059,2013,4471,46,2794064,24780284376900⟩,
    ⟨5059,2013,4495,46,2885554,25108821709765⟩,
    ⟨4867,2034,4357,45,2977045,23929465852066⟩,
    ⟨4867,2034,4381,45,3068535,24255127355062⟩,
    ⟨4867,2034,4405,45,3160026,24582903137194⟩,
    ⟨4867,2034,4408,44,3251516,24870076697803⟩,
    ⟨4681,2055,4293,44,3343007,23757048236099⟩,
    ⟨4681,2055,4295,43,3434497,24045390618017⟩,
    ⟨4681,2055,4317,43,3525988,24349731426004⟩,
    ⟨4681,2055,4340,43,3617478,24669754286208⟩,
    ⟨4508,2074,4212,42,3708969,23586850561616⟩,
    ⟨4508,2074,4249,42,3891950,24098731438448⟩,
    ⟨4282,2098,4077,40,4074931,22808611542269⟩,
    ⟨4282,2098,4119,40,4257912,23388511506710⟩,
    ⟨4282,2098,4134,39,4440893,23931803589484⟩,
    ⟨4282,2098,4147,38,4623874,24479305997150⟩,
    ⟨4282,2098,4187,38,4806855,25059790026275⟩,
    ⟨4282,2098,4222,37,5172237,25977545879684⟩]
theorem payAdd12_17_ok : walk 132040 17 12 2245122 payAdd12_17 = true := by decide +kernel
theorem owed6_15_6_2 : Contact.JointCertificate 132040 15 6 15342000000000000 2 6 6780000000000000 :=
  walked payAdd12_17_ok (by decide +kernel) (by decide +kernel)
end Aster71.Biv

namespace Aster71.Swell
def tierAdd11_22 : List Coupon := [
  ⟨57500,24000,94875,605039610613104357970,⟨53021,574,3296704,463544483811019466⟩,⟨15499019,23127085,30840217⟩,⟨9016817,14499385,20495443⟩⟩,
  ⟨57500,24000,94875,608979048903438358365,⟨53392,558,3510794,477733205803317283⟩,⟨15717712,23344603,31057173⟩,⟨9016817,14499385,20495443⟩⟩,
  ⟨54500,24000,89925,575794220305318211059,⟨51190,528,3713441,442326466483104322⟩,⟨15628157,23263067,30978149⟩,⟨8870362,14395756,20418812⟩⟩,
  ⟨54500,24000,89925,577843302835637108412,⟨51656,520,3930722,455919937801831554⟩,⟨15747573,23381890,31096687⟩,⟨8870362,14395756,20418812⟩⟩,
  ⟨51500,24000,84975,542205309741393485055,⟨49719,501,4176351,422816541081097611⟩,⟨15494151,23137127,30854772⟩,⟨8724759,14294008,20344001⟩⟩,
  ⟨48500,24000,80025,507285141146627078625,⟨47810,481,4460980,391991302057512574⟩,⟨15248384,22899765,30620159⟩,⟨8580073,14194212,20271047⟩⟩,
  ⟨39500,24000,65175,406572463679953705913,⟨40373,415,4823238,278561609110818082⟩,⟨14551069,22226149,29954212⟩,⟨8152225,13907285,20079087⟩⟩,
  ⟨39500,24000,65175,409428694205213563931,⟨41156,402,5326898,297990765053295666⟩,⟨14768701,22442856,30170499⟩,⟨8152225,13907285,20101693⟩⟩,
  ⟨39500,24000,65175,414201421473312757822,⟨41753,382,5885649,319263144386124593⟩,⟨15132286,22804988,30531959⟩,⟨8152225,13907285,20139475⟩⟩]
theorem tierAdd11_22_ok : ready 22 11 2883562 tierAdd11_22 = true := by decide +kernel
theorem owed6_15_5_7 : JointPlan 15 6 15342000000000000 7 5 5650000000000000 :=
  planned (x:=15262893251) (y:=5629924809) tierAdd11_22_ok (by decide +kernel) (by decide +kernel)
end Aster71.Swell
end AgMerge_DebitExtra

section AgMerge_DebitTen
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
namespace Aster71.Swell

def tierRoad10_22 : List Coupon := [
  ⟨54500,24000,130800,408482478768236184118,⟨51124,605,3215928,392848917264278894⟩,⟨9438083,14803507,20722526⟩,⟨9886881,15138423,20976968⟩⟩,
  ⟨54500,24000,130800,408482478768236184118,⟨52180,605,3526977,413129021163531410⟩,⟨9438083,14803507,20722526⟩,⟨9886881,15138423,20976968⟩⟩,
  ⟨54500,24000,130800,408482478768236184118,⟨51871,563,3695165,422440874113343440⟩,⟨9438083,14803507,20722526⟩,⟨9886881,15138423,20976968⟩⟩,
  ⟨54500,24000,130800,408482478768236184118,⟨52402,563,3863353,433096998833560316⟩,⟨9438083,14803507,20722526⟩,⟨9886881,15138423,20976968⟩⟩,
  ⟨48500,24000,116400,359732572768071818043,⟨48021,516,4228572,365809078039237175⟩,⟨9136587,14584505,20558510⟩,⟨9508115,14855352,20761733⟩⟩,
  ⟨39500,24000,94800,289608378959337760554,⟨40825,443,4697664,265787586310257235⟩,⟨8676882,14260479,20319322⟩,⟨8940700,14445079,20455128⟩⟩,
  ⟨39500,24000,94800,289779125682178629708,⟨41623,419,5307694,289105889376675410⟩,⟨8676882,14260479,20343413⟩,⟨8940700,14445079,20490071⟩⟩,
  ⟨48500,24000,116400,359732572768071818043,⟨50146,449,5707296,443775046119531702⟩,⟨9136587,14584505,20558510⟩,⟨9508115,14855352,20761733⟩⟩]
theorem tierRoad10_22_ok : ready 22 10 2883562 tierRoad10_22 = true := by decide +kernel
theorem owed5_11_5_11 : JointPlan 11 5 12785000000000000 11 5 8590000000000000 :=
  planned (x:=12754710447) (y:=8559710447) tierRoad10_22_ok (by decide +kernel) (by decide +kernel)
theorem owed5_12_5_10 : JointPlan 12 5 12785000000000000 10 5 7725000000000000 :=
  planned (x:=12751843929) (y:=7697576966) tierRoad10_22_ok (by decide +kernel) (by decide +kernel)
theorem owed5_13_5_9 : JointPlan 13 5 12785000000000000 9 5 6855000000000000 :=
  planned (x:=12748977410) (y:=6830443485) tierRoad10_22_ok (by decide +kernel) (by decide +kernel)
theorem owed5_14_5_8 : JointPlan 14 5 12785000000000000 8 5 5985000000000000 :=
  planned (x:=12746110891) (y:=5963310004) tierRoad10_22_ok (by decide +kernel) (by decide +kernel)

def tierRoad10_23 : List Coupon := [
  ⟨51500,24000,123600,392872514369715457019,⟨50007,586,3652484,377647726932506984⟩,⟨9287830,14693758,20640102⟩,⟨10015296,15235675,21051477⟩⟩,
  ⟨51500,24000,123600,392872514369715457019,⟨49889,552,3841694,387552914357564072⟩,⟨9287830,14693758,20640102⟩,⟨10015296,15235675,21051477⟩⟩,
  ⟨51500,24000,123600,392872514369715457019,⟨50475,552,4030904,398806588788358936⟩,⟨9287830,14693758,20640102⟩,⟨10015296,15235675,21051477⟩⟩,
  ⟨42500,24000,102000,320542721335248395399,⟨43070,470,4441250,294119250531371389⟩,⟨8831266,14367889,20398135⟩,⟨9416055,14787456,20710486⟩⟩,
  ⟨39500,24000,94800,297254583873717997064,⟨41336,435,4994073,277507184970512576⟩,⟨8676922,14260506,20319342⟩,⟨9215244,14641261,20602842⟩⟩,
  ⟨39500,24000,94800,297721882397777073048,⟨41985,403,5679918,303450845498914380⟩,⟨8676922,14260506,20381681⟩,⟨9215244,14641261,20699922⟩⟩,
  ⟨51500,24000,123600,392872514369715457019,⟨53099,458,5885649,505251759640143613⟩,⟨9287830,14693758,20640102⟩,⟨10015296,15235675,21051477⟩⟩]
theorem tierRoad10_23_ok : ready 23 10 3014633 tierRoad10_23 = true := by decide +kernel
theorem owed5_12_5_11 : JointPlan 12 5 12785000000000000 11 5 7725000000000000 :=
  planned (x:=12751557277) (y:=7694423796) tierRoad10_23_ok (by decide +kernel) (by decide +kernel)
theorem owed5_13_5_10 : JointPlan 13 5 12785000000000000 10 5 6855000000000000 :=
  planned (x:=12748690758) (y:=6827290314) tierRoad10_23_ok (by decide +kernel) (by decide +kernel)
theorem owed5_14_5_9 : JointPlan 14 5 12785000000000000 9 5 5985000000000000 :=
  planned (x:=12745824239) (y:=5960156833) tierRoad10_23_ok (by decide +kernel) (by decide +kernel)

def tierRoad10_24 : List Coupon := [
  ⟨51500,24000,123600,402047621417813492386,⟨49276,575,3496947,367869507300938691⟩,⟨9287879,14693794,20640129⟩,⟨10319968,15469560,21232106⟩⟩,
  ⟨51500,24000,123600,402047621417813492386,⟨50335,575,3824935,387632796239536273⟩,⟨9287879,14693794,20640129⟩,⟨10319968,15469560,21232106⟩⟩,
  ⟨51500,24000,123600,402047621417813492386,⟨50207,541,4025697,398173935178780105⟩,⟨9287879,14693794,20640129⟩,⟨10319968,15469560,21232106⟩⟩,
  ⟨51500,24000,123600,402047621417813492386,⟨50817,541,4226460,410133050627147687⟩,⟨9287879,14693794,20640129⟩,⟨10319968,15469560,21232106⟩⟩,
  ⟨39500,24000,94800,305058364096971421490,⟨40759,440,4703843,266366105887368102⟩,⟨8676962,14260534,20319363⟩,⟨9478577,14833276,20744959⟩⟩,
  ⟨39500,24000,94800,305357221096030870530,⟨41641,417,5341624,290825584136286357⟩,⟨8676962,14260534,20348077⟩,⟨9478577,14833276,20816135⟩⟩,
  ⟨39500,24000,94800,305914706530636370354,⟨42306,387,6064002,318200186537550072⟩,⟨8676962,14260534,20423112⟩,⟨9478577,14833276,20927434⟩⟩]
theorem tierRoad10_24_ok : ready 24 10 3145704 tierRoad10_24 = true := by decide +kernel
theorem owed5_12_5_12 : JointPlan 12 5 12785000000000000 12 5 7725000000000000 :=
  planned (x:=12751270625) (y:=7691270625) tierRoad10_24_ok (by decide +kernel) (by decide +kernel)
theorem owed5_13_5_11 : JointPlan 13 5 12785000000000000 11 5 6855000000000000 :=
  planned (x:=12748404106) (y:=6824137144) tierRoad10_24_ok (by decide +kernel) (by decide +kernel)
theorem owed5_14_5_10 : JointPlan 14 5 12785000000000000 10 5 5985000000000000 :=
  planned (x:=12745537587) (y:=5957003662) tierRoad10_24_ok (by decide +kernel) (by decide +kernel)

def tierRoad10_25 : List Coupon := [
  ⟨51500,24000,123600,410919840324276810086,⟨49626,569,3643855,376494022391790295⟩,⟨9287929,14693829,20640155⟩,⟨10613065,15698079,21410309⟩⟩,
  ⟨51500,24000,123600,410919840324276810086,⟨50721,569,3986711,397304008115100370⟩,⟨9287929,14693829,20640155⟩,⟨10613065,15698079,21410309⟩⟩,
  ⟨51500,24000,123600,410919840324276810086,⟨50496,531,4199345,408217297462985735⟩,⟨9287929,14693829,20640155⟩,⟨10613065,15698079,21410309⟩⟩,
  ⟨51500,24000,123600,410919840324276810086,⟨51130,531,4411979,420877414006041829⟩,⟨9287929,14693829,20640155⟩,⟨10613065,15698079,21410309⟩⟩,
  ⟨39500,24000,94800,312773316401307417310,⟨41185,431,4979015,277188089896255936⟩,⟨8677002,14260562,20319383⟩,⟨9732036,15021401,20925087⟩⟩,
  ⟨39500,24000,94800,313130652857497627491,⟨42276,411,5695326,304988786427906021⟩,⟨8677002,14260562,20362230⟩,⟨9732036,15021401,21000251⟩⟩,
  ⟨42500,24000,102000,337452498683791878919,⟨45321,399,6242355,371982491269165707⟩,⟨8831351,14367949,20480885⟩,⟨9954760,15189318,21202119⟩⟩]
theorem tierRoad10_25_ok : ready 25 10 3276775 tierRoad10_25 = true := by decide +kernel
theorem owed5_13_5_12 : JointPlan 13 5 12785000000000000 12 5 6855000000000000 :=
  planned (x:=12748117454) (y:=6820983973) tierRoad10_25_ok (by decide +kernel) (by decide +kernel)
theorem owed5_14_5_11 : JointPlan 14 5 12785000000000000 11 5 5985000000000000 :=
  planned (x:=12745250936) (y:=5953850492) tierRoad10_25_ok (by decide +kernel) (by decide +kernel)

def tierRoad10_26 : List Coupon := [
  ⟨54500,24000,130800,448054086783173994482,⟨52346,573,3778657,428209659457077221⟩,⟨9603498,14925596,20814722⟩,⟨11120966,16101627,21728982⟩⟩,
  ⟨54500,24000,130800,448054086783173994482,⟨53458,573,4124275,450889565455993662⟩,⟨9603498,14925596,20814722⟩,⟨11120966,16101627,21728982⟩⟩,
  ⟨42500,24000,102000,346077350342033367013,⟨43521,469,4622790,302728815317307411⟩,⟨8973570,14468134,20472103⟩,⟨10209725,15384118,21165756⟩⟩,
  ⟨39500,24000,94800,321994065859767431232,⟨41688,424,5273207,288911756901869152⟩,⟨8812785,14354919,20405734⟩,⟨9976716,15205880,21109032⟩⟩,
  ⟨39500,24000,94800,322619111294378078522,⟨42579,395,6064156,319152722105054236⟩,⟨8812785,14354919,20481030⟩,⟨9976716,15205880,21235926⟩⟩,
  ⟨48500,24000,116400,396610427336740498868,⟨51326,432,6420708,482337563844915063⟩,⟨9290965,14695979,20655080⟩,⟨10669106,15742007,21547628⟩⟩]
theorem tierRoad10_26_ok : ready 26 10 3407846 tierRoad10_26 = true := by decide +kernel
theorem owed5_13_5_13 : JointPlan 13 5 12785000000000000 13 5 6855000000000000 :=
  planned (x:=12747830802) (y:=6817830802) tierRoad10_26_ok (by decide +kernel) (by decide +kernel)
theorem owed5_14_5_12 : JointPlan 14 5 12785000000000000 12 5 5985000000000000 :=
  planned (x:=12744964284) (y:=5950697321) tierRoad10_26_ok (by decide +kernel) (by decide +kernel)
theorem owed5_15_5_11 : JointPlan 15 5 12785000000000000 11 5 8875000000000000 :=
  planned (x:=12742097765) (y:=8843563840) tierRoad10_26_ok (by decide +kernel) (by decide +kernel)

def tierRoad10_27 : List Coupon := [
  ⟨54500,24000,130800,459113916187311479282,⟨52648,566,3921190,437215612765060625⟩,⟨9764869,15045986,20906166⟩,⟨11402762,16329126,21910676⟩⟩,
  ⟨54500,24000,130800,459113916187311479282,⟨53756,565,4277300,460527431701301772⟩,⟨9764869,15045986,20906166⟩,⟨11402762,16329126,21910676⟩⟩,
  ⟨45500,24000,109200,380531643063747859599,⟨46558,479,4835093,354259738914478274⟩,⟨9277892,14686439,20634584⟩,⟨10696572,15763518,21461526⟩⟩,
  ⟨39500,24000,94800,330990654410542248844,⟨42115,416,5558234,300251580963792453⟩,⟨8945553,14448262,20500554⟩,⟨10213521,15386935,21304048⟩⟩,
  ⟨39500,24000,94800,331892565972625667738,⟨42813,380,6414654,332559888371485733⟩,⟨8945553,14448262,20606694⟩,⟨10213521,15386935,21486242⟩⟩,
  ⟨45500,24000,109200,381763620176277688814,⟨48548,405,6599061,438502068935661713⟩,⟨9277892,14686439,20731878⟩,⟨10696572,15763518,21712727⟩⟩]
theorem tierRoad10_27_ok : ready 27 10 3538917 tierRoad10_27 = true := by decide +kernel
theorem owed5_14_5_13 : JointPlan 14 5 12785000000000000 13 5 5985000000000000 :=
  planned (x:=12744677632) (y:=5947544151) tierRoad10_27_ok (by decide +kernel) (by decide +kernel)
theorem owed5_15_5_12 : JointPlan 15 5 12785000000000000 12 5 8875000000000000 :=
  planned (x:=12741811113) (y:=8840410669) tierRoad10_27_ok (by decide +kernel) (by decide +kernel)
theorem owed5_16_5_11 : JointPlan 16 5 12785000000000000 11 5 8675000000000000 :=
  planned (x:=12738944594) (y:=8643277188) tierRoad10_27_ok (by decide +kernel) (by decide +kernel)

end Aster71.Swell
end AgMerge_DebitTen

section AgMerge_DebitTop
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
namespace Aster71.Swell
def tierTop11_22 : List Coupon := [
  ⟨57500,24000,94875,616914880484578745381,⟨52864,574,3248003,460174487623374884⟩,⟨16028586,23644811,31353670⟩,⟨8911845,14425133,20440545⟩⟩,
  ⟨57500,24000,94875,621485257079254867434,⟨53182,557,3450045,473539309488149405⟩,⟨16276992,23891942,31600167⟩,⟨8911845,14425133,20440545⟩⟩,
  ⟨54500,24000,89925,584918253814949867790,⟨51176,538,3639036,437803439859663981⟩,⟨16017743,23642176,31353559⟩,⟨8763854,14321335,20364098⟩⟩,
  ⟨54500,24000,89925,587072878876010309537,⟨51615,530,3842034,450517829584540233⟩,⟨16140569,23764401,31475486⟩,⟨8763854,14321335,20364098⟩⟩,
  ⟨51500,24000,84975,551163404390098572700,⟨49610,510,4063916,416449930133872110⟩,⟨15890185,23523249,31237395⟩,⟨8617159,14219783,20289740⟩⟩,
  ⟨48500,24000,80025,518546011473492863109,⟨47381,479,4320352,384349176003833687⟩,⟨15810091,23451387,31168130⟩,⟨8471858,14120563,20217514⟩⟩,
  ⟨45500,24000,75075,483696103845865707401,⟨45471,458,4634645,355379266446241287⟩,⟨15560675,23210774,30930423⟩,⟨8328062,14023762,20147461⟩⟩,
  ⟨39500,24000,65175,417258210606769807850,⟨40738,408,5065771,287883284275222681⟩,⟨15170537,22837115,30562105⟩,⟨8045481,13837787,20037810⟩⟩,
  ⟨39500,24000,65175,422350263192568230864,⟨41406,388,5634943,309596738576026726⟩,⟨15548695,23213785,30938067⟩,⟨8045481,13837787,20071716⟩⟩,
  ⟨51500,24000,84975,566349035434948844769,⟨53100,458,5885649,522914208879433760⟩,⟨16800098,24429202,32141356⟩,⟨8617159,14219783,20289740⟩⟩]
theorem tierTop11_22_ok : ready 22 11 2883562 tierTop11_22 = true := by decide +kernel
theorem earn6_16_5_6 : JointPlan 16 6 15342000000000000 6 5 5090000000000000 :=
  planned (x:=15257419347) (y:=5073077980) tierTop11_22_ok (by decide +kernel) (by decide +kernel)
def tierTop11_23 : List Coupon := [
  ⟨57500,24000,94875,627557615748223462629,⟨53252,567,3410684,471179304216672191⟩,⟨16129456,23745150,31453747⟩,⟨9235000,14655989,20612040⟩⟩,
  ⟨57500,24000,94875,632813269652000920065,⟨53522,548,3618079,484843568753678326⟩,⟨16415080,24029342,31737223⟩,⟨9235000,14655989,20612040⟩⟩,
  ⟨54500,24000,89925,595812683463580787385,⟨51568,529,3833803,450006413682477876⟩,⟨16156559,23780308,31491352⟩,⟨9077971,14542973,20527785⟩⟩,
  ⟨51500,24000,84975,559573593356578137259,⟨49582,509,4062442,416398806912264789⟩,⟨15906307,23539289,31253395⟩,⟨8921726,14431909,20445480⟩⟩,
  ⟨48500,24000,80025,526648211641536827862,⟨47364,478,4323414,384571458525270898⟩,⟨15827082,23468296,31185000⟩,⟨8766323,14322878,20365170⟩⟩,
  ⟨48500,24000,80025,528250684352595354595,⟨48035,472,4631883,401042062827308928⟩,⟨15928331,23569093,31285577⟩,⟨8766323,14322878,20365170⟩⟩,
  ⟨39500,24000,65175,424508849324554700829,⟨40694,407,5059390,287802250569734233⟩,⟨15188899,22855398,30580352⟩,⟨8305838,14008815,20171749⟩⟩,
  ⟨39500,24000,65175,429918054125851233084,⟨41337,386,5632846,309635477354754959⟩,⟨15589004,23253939,30978146⟩,⟨8305838,14008815,20214820⟩⟩,
  ⟨42500,24000,70125,471960388348183517120,⟨44340,382,6064002,373462130737080259⟩,⟨16374670,24029226,31749677⟩,⟨8458303,14111244,20309537⟩⟩]
theorem tierTop11_23_ok : ready 23 11 3014633 tierTop11_23 = true := by decide +kernel
theorem earn6_16_5_7 : JointPlan 16 6 15342000000000000 7 5 5090000000000000 :=
  planned (x:=15256745141) (y:=5069638157) tierTop11_23_ok (by decide +kernel) (by decide +kernel)

end Aster71.Swell
end AgMerge_DebitTop

section AgMerge_Arc180
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}

theorem entryGuard : limits broad (fun b u =>
    decide (Below b u (229+b) (98+u) (primary.price u))) = true := by decide +kernel

theorem entryPoint (ρ : K →+* k) (fam : Family) (fit : Fits fam 132040)
    (hc : fam.labels.card = 250590000000000000) (τ : Swell.Trace ρ fam D S) :
    ∃ f : Family, ∃ R : Form k, Source ρ f R E ∧ Fits f 132040 ∧ Swell.Trace ρ f D S ∧
      ∃ H, Excess f (fieldJet E ρ f) R 1 H primary ∧
        (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) := by
  obtain ⟨g⟩ := realized (E:=E) Biv.sources ρ fam (fun {_} hz => (fit _ hz).trans (by decide))
  obtain ⟨F,h,mode⟩ := fast_launch ρ fam fit g
  obtain ⟨H,hH,cap,large⟩ := h.fast_first hc fit g mode
  obtain ⟨sub,hs,hc'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt large)
  have hi : sub ⊆ fam.labels := hs.trans (filter_subset _ _)
  have lim : sub.card ≤ 250590000000000000 := by
    rw [hc']
    have : Raw.index H ≤ 13 := cap.elim (fun h => h.1.trans (by decide)) (fun h => h.2.1)
    change 2557*Raw.index H*1000000000000+1 ≤ 250590000000000000
    omega
  obtain ⟨T,hsub,ht,ct⟩ := exists_subsuperset_card_eq hi lim (by omega)
  let f : Family := ⟨fam.r,fam.g,T,by omega,fun z hz => fam.mass z (ht hz),
    fun {_} hz => fam.degree (ht hz),fun _ hx _ hy he => fam.inj (ht hx) (ht hy) he⟩
  have fit' : Fits f 132040 := fun _ hz => (fit _ (ht hz)).trans (by decide)
  have trace : Swell.Trace ρ f D S := ⟨τ.positive,τ.short,fun _ hz => τ.fits _ (ht hz),
    τ.sites,τ.clean,fun _ hz => τ.residue _ (ht hz)⟩
  have hf : Seed f (fieldJet E ρ f) F :=
    ⟨h.ne,h.low.trans (by decide),h.thin.trans (by decide),h.higher,
      fun _ hz => h.vanishes _ (ht hz),ct.symm⟩
  have hx : Excess f (fieldJet E ρ f) F 1 H primary := by
    refine ⟨hH,by simpa using hH.divides,?_⟩
    rw [sites_one]
    apply lt_of_lt_of_le (show primary.price (Raw.index H) < sub.card by omega)
    refine card_le_card (fun z hz => mem_filter.mpr ⟨hsub hz,?_⟩)
    exact (mem_filter.mp (hs hz)).2
  obtain ⟨R,hR,ha⟩ := new_seed (E:=E) ρ f (fun {_} hz => fit' _ hz) ct.symm
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ f (fun {_} hz => fit' _ hz)
  obtain ⟨rich,_⟩ := (show Excess f (fieldJet E ρ f) F 1 H focusOnly from
    ⟨hx.toAtom,hx.joint,hx.large⟩).focus q hf PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
  have src : Source ρ f R E := ⟨hR,ha,⟨q⟩⟩
  rcases cap with cap | cap
  · have safe := of_decide_eq_true (limits_sound entryGuard (rich.possible (W:=broad) hf cap.2))
    exact ⟨f,R,src,fit',trace,H,hx.return_to hR (one_dvd _) q.toSetup rich safe,cap⟩
  obtain ⟨safe,plan⟩ := edge_options cap
  have hr : Rich f (fieldJet E ρ f) R H (primary.price (Raw.index H)) :=
    ⟨(hx.return_to hR (one_dvd _) q.toSetup rich safe).toAtom,rich.full,rich.large⟩
  exfalso
  rcases plan with hc | ⟨he,hj,ho,hb,hc⟩
  · exact grid_reject src hr hc le_rfl fit'
  apply grid_reject src _ hc le_rfl fit'
  refine ⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀ => ?_⟩
  have hd := hr.reserve q.toSetup he hj ho.sound
  obtain ⟨G,hG⟩ := hR.retry (W:=edgeTry) q.toSetup hr.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 229) _) hb)
  obtain ⟨hg,hk⟩ := hG.focus q hR PassedgeTry.valid hd
  exact edge_stop (hg.possible hR hk)

end Aster71.Contact
end
end AgMerge_Arc180

section AgMerge_Funded10
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid10x4 : Funded 4 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x4,151,63,[],
    finalPath [53477376],⟨by decide, by decide, Biv.reduced_10_4⟩, Passfirm10x4.valid, ?_⟩
  decide +kernel

theorem paid10x5 : Funded 5 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x5,151,63,[],
    finalPath [3145728],⟨by decide, by decide, Biv.reduced_10_5⟩, Passfirm10x5.valid, ?_⟩
  decide +kernel

theorem paid10x6 : Funded 6 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x6,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_6⟩, Passfirm10x6.valid, ?_⟩
  decide +kernel

theorem paid10x7 : Funded 7 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x7,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_7⟩, Passfirm10x7.valid, ?_⟩
  decide +kernel

theorem paid10x8 : Funded 8 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x8,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_8⟩, Passfirm10x8.valid, ?_⟩
  decide +kernel

theorem paid10x9 : Funded 9 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x9,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_9⟩, Passfirm10x9.valid, ?_⟩
  decide +kernel

theorem paid10x10 : Funded 10 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x10,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_10⟩, Passfirm10x10.valid, ?_⟩
  decide +kernel

theorem paid10x11 : Funded 11 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x11,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_11⟩, Passfirm10x11.valid, ?_⟩
  decide +kernel

theorem paid10x12 : Funded 12 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x12,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_12⟩, Passfirm10x12.valid, ?_⟩
  decide +kernel

theorem paid10x13 : Funded 13 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x13,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_13⟩, Passfirm10x13.valid, ?_⟩
  decide +kernel

theorem paid10x14 : Funded 14 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x14,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_14⟩, Passfirm10x14.valid, ?_⟩
  decide +kernel

theorem paid10x15 : Funded 15 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x15,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_15⟩, Passfirm10x15.valid, ?_⟩
  decide +kernel

theorem paid10x16 : Funded 16 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x16,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_16⟩, Passfirm10x16.valid, ?_⟩
  decide +kernel

theorem paid10x17 : Funded 17 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x17,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_17⟩, Passfirm10x17.valid, ?_⟩
  decide +kernel

theorem paid10x18 : Funded 18 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x18,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_18⟩, Passfirm10x18.valid, ?_⟩
  decide +kernel

theorem paid10x19 : Funded 19 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x19,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_19⟩, Passfirm10x19.valid, ?_⟩
  decide +kernel

theorem paid10x20 : Funded 20 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x20,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_20⟩, Passfirm10x20.valid, ?_⟩
  decide +kernel

theorem paid10x21 : Funded 21 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x21,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_21⟩, Passfirm10x21.valid, ?_⟩
  decide +kernel

theorem paid10x22 : Funded 22 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x22,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_22⟩, Passfirm10x22.valid, ?_⟩
  decide +kernel

theorem paid10x23 : Funded 23 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x23,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_23⟩, Passfirm10x23.valid, ?_⟩
  decide +kernel

theorem paid10x24 : Funded 24 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x24,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_24⟩, Passfirm10x24.valid, ?_⟩
  decide +kernel

theorem paid10x25 : Funded 25 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x25,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_25⟩, Passfirm10x25.valid, ?_⟩
  decide +kernel

theorem paid10x26 : Funded 26 10 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm10x26,151,63,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_10_26⟩, Passfirm10x26.valid, ?_⟩
  decide +kernel

theorem fund10 (b : ℕ) (hl : 4≤b) (hh : b≤26)  : Funded b 10 := by
  interval_cases b
  · exact paid10x4
  · exact paid10x5
  · exact paid10x6
  · exact paid10x7
  · exact paid10x8
  · exact paid10x9
  · exact paid10x10
  · exact paid10x11
  · exact paid10x12
  · exact paid10x13
  · exact paid10x14
  · exact paid10x15
  · exact paid10x16
  · exact paid10x17
  · exact paid10x18
  · exact paid10x19
  · exact paid10x20
  · exact paid10x21
  · exact paid10x22
  · exact paid10x23
  · exact paid10x24
  · exact paid10x25
  · exact paid10x26

end Aster71.Tests
end
end AgMerge_Funded10

section AgMerge_Funded11
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid11x7 : Funded 7 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x7,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_7⟩, Passfirm11x7.valid, ?_⟩
  decide +kernel

theorem paid11x8 : Funded 8 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x8,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_8⟩, Passfirm11x8.valid, ?_⟩
  decide +kernel

theorem paid11x9 : Funded 9 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x9,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_9⟩, Passfirm11x9.valid, ?_⟩
  decide +kernel

theorem paid11x10 : Funded 10 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x10,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_10⟩, Passfirm11x10.valid, ?_⟩
  decide +kernel

theorem paid11x11 : Funded 11 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x11,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_11⟩, Passfirm11x11.valid, ?_⟩
  decide +kernel

theorem paid11x12 : Funded 12 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x12,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_12⟩, Passfirm11x12.valid, ?_⟩
  decide +kernel

theorem paid11x13 : Funded 13 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x13,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_13⟩, Passfirm11x13.valid, ?_⟩
  decide +kernel

theorem paid11x14 : Funded 14 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x14,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_14⟩, Passfirm11x14.valid, ?_⟩
  decide +kernel

theorem paid11x18 : Funded 18 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x18,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_18⟩, Passfirm11x18.valid, ?_⟩
  decide +kernel

theorem paid11x19 : Funded 19 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x19,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_19⟩, Passfirm11x19.valid, ?_⟩
  decide +kernel

theorem paid11x20 : Funded 20 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x20,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_20⟩, Passfirm11x20.valid, ?_⟩
  decide +kernel

theorem paid11x21 : Funded 21 11 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm11x21,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_11_21⟩, Passfirm11x21.valid, ?_⟩
  decide +kernel

theorem fund11 (b : ℕ) (hl : 7≤b) (hh : b≤21) (ha : b≤14 ∨ 18≤b) : Funded b 11 := by
  interval_cases b
  · exact paid11x7
  · exact paid11x8
  · exact paid11x9
  · exact paid11x10
  · exact paid11x11
  · exact paid11x12
  · exact paid11x13
  · exact paid11x14
  · omega
  · omega
  · omega
  · exact paid11x18
  · exact paid11x19
  · exact paid11x20
  · exact paid11x21

end Aster71.Tests
end
end AgMerge_Funded11

section AgMerge_Funded12
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid12x14 : Funded 14 12 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm12x14,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_12_14⟩, Passfirm12x14.valid, ?_⟩
  decide +kernel

theorem paid12x15 : Funded 15 12 := by
  refine ⟨175000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm12x15,148,62,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_12_15⟩, Passfirm12x15.valid, ?_⟩
  decide +kernel

theorem fund12 (b : ℕ) (hl : 14≤b) (hh : b≤15)  : Funded b 12 := by
  interval_cases b
  · exact paid12x14
  · exact paid12x15

end Aster71.Tests
end
end AgMerge_Funded12

section AgMerge_Funded5
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid5x2 : Funded 2 5 := by
  refine ⟨21592000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x2,187,78,[⟨28,3,8802000000000000,Or.inr Biv.owed5_2_3_28⟩,
    ⟨29,3,8802000000000000,Or.inr Biv.owed5_2_3_29⟩,
    ⟨30,3,8802000000000000,Or.inr Biv.owed5_2_3_30⟩,
    ⟨31,3,8802000000000000,Or.inr Biv.owed5_2_3_31⟩,
    ⟨32,3,8802000000000000,Or.inr Biv.owed5_2_3_32⟩,
    ⟨28,4,11736000000000000,Or.inr Biv.owed5_2_4_28⟩,
    ⟨29,4,11736000000000000,Or.inr Biv.owed5_2_4_29⟩],
    finalPath [108172851219475575588521278177280, 129807421140990472149361294835712, 506936446087363222571191369728, 322379911118166551429120, 19210667160502272],⟨by decide, by decide, Biv.reduced_5_2⟩, Passfirm5x2.valid, ?_⟩
  decide +kernel

theorem paid5x3 : Funded 3 5 := by
  refine ⟨21593000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x3,187,78,[⟨28,3,8802000000000000,Or.inr Biv.owed5_3_3_28⟩,
    ⟨29,3,8802000000000000,Or.inr Biv.owed5_3_3_29⟩,
    ⟨30,3,8802000000000000,Or.inr Biv.owed5_3_3_30⟩,
    ⟨31,3,8802000000000000,Or.inr Biv.owed5_3_3_31⟩,
    ⟨28,4,11736000000000000,Or.inr Biv.owed5_3_4_28⟩],
    finalPath [108172851219475575588521278177280, 129807421140990472149361294835712, 31567471001777197009927667712, 20148456214509257752576, 1196268651020288],⟨by decide, by decide, Biv.reduced_5_3⟩, Passfirm5x3.valid, ?_⟩
  decide +kernel

theorem paid5x4 : Funded 4 5 := by
  refine ⟨21593000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x4,187,78,[⟨28,3,8802000000000000,Or.inr Biv.owed5_4_3_28⟩,
    ⟨29,3,8802000000000000,Or.inr Biv.owed5_4_3_29⟩,
    ⟨30,3,8802000000000000,Or.inr Biv.owed5_4_3_30⟩],
    finalPath [108172851219475575588521278177280, 129807421140990472149361294835712, 1856910058928070412348686336, 1258990283030676897792, 70368744177664],⟨by decide, by decide, Biv.reduced_5_4⟩, Passfirm5x4.valid, ?_⟩
  decide +kernel

theorem paid5x5 : Funded 5 5 := by
  refine ⟨35139000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x5,187,78,[⟨28,3,8283000000000000,Or.inr Biv.owed5_5_3_28⟩,
    ⟨29,3,8283000000000000,Or.inr Biv.owed5_5_3_29⟩],
    finalPath [108172851219475575588521278177280, 8112963821311904509335080796160, 123310433600692175820029952, 78686892689417306112, 4398046511104],⟨by decide, by decide, Biv.reduced_5_5⟩, Passfirm5x5.valid, ?_⟩
  decide +kernel

theorem paid5x6 : Funded 6 5 := by
  refine ⟨48687000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x6,187,78,[⟨28,3,7761000000000000,Or.inr Biv.owed5_6_3_28⟩],
    finalPath [108172851219475575594018836316160, 507060238831994031833442418688, 7706902100043260988751872, 4917930793088581632],⟨by decide, by decide, Biv.reduced_5_6⟩, Passfirm5x6.valid, ?_⟩
  decide +kernel

theorem paid5x7 : Funded 7 5 := by
  refine ⟨62234000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x7,187,78,[],
    finalPath [108172851219475575594018836316160, 31691265000786603284428357632, 481681381252703811796992, 307370674568036352],⟨by decide, by decide, Biv.reduced_5_7⟩, Passfirm5x7.valid, ?_⟩
  decide +kernel

theorem paid5x8 : Funded 8 5 := by
  refine ⟨75781000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x8,187,78,[],
    finalPath [6760803201217223474626177269760, 1980704062855407479937957888, 30105086328293988237312, 19210667160502272],⟨by decide, by decide, Biv.reduced_5_8⟩, Passfirm5x8.valid, ?_⟩
  decide +kernel

theorem paid5x9 : Funded 9 5 := by
  refine ⟨89329000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x9,187,78,[],
    finalPath [591570280106507054021200576512, 123794003928538009164709888, 1888485424571785150464, 1200666697531392, 67108864],⟨by decide, by decide, Biv.reduced_5_9⟩, Passfirm5x9.valid, ?_⟩
  decide +kernel

theorem paid5x10 : Funded 10 5 := by
  refine ⟨102876000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x10,187,78,[],
    finalPath [36973142506656690874982858752, 7737125245533626717831168, 118030339473823236096, 75041668595712, 4456448],⟨by decide, by decide, Biv.reduced_5_10⟩, Passfirm5x10.valid, ?_⟩
  decide +kernel

theorem paid5x11 : Funded 11 5 := by
  refine ⟨116430000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x11,187,78,[⟨11,5,8590000000000000,Or.inl Swell.owed5_11_5_11⟩],
    finalPath [2310821406666043179686428672, 483570327845851669856256, 7376896973028196352, 4672924418048, 279552],⟨by decide, by decide, Biv.reduced_5_11⟩, Passfirm5x11.valid, ?_⟩
  decide +kernel

theorem paid5x12 : Funded 12 5 := by
  refine ⟨129970000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x12,187,78,[⟨10,5,7725000000000000,Or.inl Swell.owed5_12_5_10⟩,
    ⟨11,5,7725000000000000,Or.inl Swell.owed5_12_5_11⟩,
    ⟨12,5,7725000000000000,Or.inl Swell.owed5_12_5_12⟩],
    finalPath [144426337916627698730401792, 30223145490365729366016, 461056060814262272, 292057776128, 17408],⟨by decide, by decide, Biv.reduced_5_12⟩, Passfirm5x12.valid, ?_⟩
  decide +kernel

theorem paid5x13 : Funded 13 5 := by
  refine ⟨143520000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x13,187,78,[⟨9,5,6855000000000000,Or.inl Swell.owed5_13_5_9⟩,
    ⟨10,5,6855000000000000,Or.inl Swell.owed5_13_5_10⟩,
    ⟨11,5,6855000000000000,Or.inl Swell.owed5_13_5_11⟩,
    ⟨12,5,6855000000000000,Or.inl Swell.owed5_13_5_12⟩,
    ⟨13,5,6855000000000000,Or.inl Swell.owed5_13_5_13⟩],
    finalPath [9026646119789231163310080, 1888946593147858083840, 31525200451731456, 18253611008, 1024],⟨by decide, by decide, Biv.reduced_5_13⟩, Passfirm5x13.valid, ?_⟩
  decide +kernel

theorem paid5x14 : Funded 14 5 := by
  refine ⟨157070000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x14,187,78,[⟨8,5,5985000000000000,Or.inl Swell.owed5_14_5_8⟩,
    ⟨9,5,5985000000000000,Or.inl Swell.owed5_14_5_9⟩,
    ⟨10,5,5985000000000000,Or.inl Swell.owed5_14_5_10⟩,
    ⟨11,5,5985000000000000,Or.inl Swell.owed5_14_5_11⟩,
    ⟨12,5,5985000000000000,Or.inl Swell.owed5_14_5_12⟩,
    ⟨13,5,5985000000000000,Or.inl Swell.owed5_14_5_13⟩],
    finalPath [564165382486826947706880, 118059162071741128704, 191260256, 18325176320],⟨by decide, by decide, Biv.reduced_5_14⟩, Passfirm5x14.valid, ?_⟩
  decide +kernel

theorem paid5x15 : Funded 15 5 := by
  refine ⟨112000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x15,187,78,[⟨11,5,8875000000000000,Or.inl Swell.owed5_15_5_11⟩,
    ⟨12,5,8875000000000000,Or.inl Swell.owed5_15_5_12⟩],
    finalPath [35260336405426558992384, 7378697629483794432, 783294660608],⟨by decide, by decide, Biv.reduced_5_15⟩, Passfirm5x15.valid, ?_⟩
  decide +kernel

theorem paid5x16 : Funded 16 5 := by
  refine ⟨115100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x16,187,78,[⟨11,5,8675000000000000,Or.inl Swell.owed5_16_5_11⟩],
    finalPath [2203771025339042496512, 461168601842712576, 783294660608],⟨by decide, by decide, Biv.reduced_5_16⟩, Passfirm5x16.valid, ?_⟩
  decide +kernel

theorem paid5x17 : Funded 17 5 := by
  refine ⟨117700000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x17,187,78,[],
    finalPath [137735689083572715520, 28823037615144960, 783395323904],⟨by decide, by decide, Biv.reduced_5_17⟩, Passfirm5x17.valid, ?_⟩
  decide +kernel

theorem paid5x18 : Funded 18 5 := by
  refine ⟨118800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x18,187,78,[],
    finalPath [8608480567605854208, 1801439850946560, 27481079808],⟨by decide, by decide, Biv.reduced_5_18⟩, Passfirm5x18.valid, ?_⟩
  decide +kernel

theorem paid5x19 : Funded 19 5 := by
  refine ⟨145000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm5x19,187,78,[],
    finalPath [538030035475365888, 112589990682624, 3060137984],⟨by decide, by decide, Biv.reduced_5_19⟩, Passfirm5x19.valid, ?_⟩
  decide +kernel

theorem fund5 (b : ℕ) (hl : 2≤b) (hh : b≤19)  : Funded b 5 := by
  interval_cases b
  · exact paid5x2
  · exact paid5x3
  · exact paid5x4
  · exact paid5x5
  · exact paid5x6
  · exact paid5x7
  · exact paid5x8
  · exact paid5x9
  · exact paid5x10
  · exact paid5x11
  · exact paid5x12
  · exact paid5x13
  · exact paid5x14
  · exact paid5x15
  · exact paid5x16
  · exact paid5x17
  · exact paid5x18
  · exact paid5x19

end Aster71.Tests
end
end AgMerge_Funded5

section AgMerge_Funded6
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid6x2 : Funded 2 6 := by
  refine ⟨64000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x2,175,73,[⟨28,3,7662000000000000,Or.inr Biv.owed6_2_3_28⟩,
    ⟨29,3,7662000000000000,Or.inr Biv.owed6_2_3_29⟩,
    ⟨15,5,12770000000000000,Or.inl Swell.owed6_2_5_15⟩,
    ⟨16,5,12770000000000000,Or.inl Swell.owed6_2_5_16⟩,
    ⟨17,5,12770000000000000,Or.inl Swell.owed6_2_5_17⟩,
    ⟨18,5,12770000000000000,Or.inl Swell.owed6_2_5_18⟩,
    ⟨19,5,12770000000000000,Or.inl Swell.owed6_2_5_19⟩,
    ⟨20,5,12770000000000000,Or.inl Swell.owed6_2_5_20⟩],
    finalPath [43269140487790230237607534526464, 0, 46232264924725248, 4503599627370496],⟨by decide, by decide, Biv.reduced_6_2⟩, Passfirm6x2.valid, ?_⟩
  decide +kernel

theorem paid6x3 : Funded 3 6 := by
  refine ⟨76000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x3,175,73,[⟨28,3,7170000000000000,Or.inr Biv.owed6_3_3_28⟩,
    ⟨14,5,11950000000000000,Or.inl Swell.owed6_3_5_14⟩,
    ⟨15,5,11950000000000000,Or.inl Swell.owed6_3_5_15⟩,
    ⟨16,5,11950000000000000,Or.inl Swell.owed6_3_5_16⟩,
    ⟨17,5,11950000000000000,Or.inl Swell.owed6_3_5_17⟩,
    ⟨18,5,11950000000000000,Or.inl Swell.owed6_3_5_18⟩,
    ⟨19,5,11950000000000000,Or.inl Swell.owed6_3_5_19⟩],
    finalPath [43269140487790230237744973479936, 0, 1200666697531392, 281474976710656],⟨by decide, by decide, Biv.reduced_6_3⟩, Passfirm6x3.valid, ?_⟩
  decide +kernel

theorem paid6x4 : Funded 4 6 := by
  refine ⟨103600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x4,175,73,[⟨12,5,10060000000000000,Or.inl Swell.owed6_4_5_12⟩,
    ⟨13,5,10060000000000000,Or.inl Swell.owed6_4_5_13⟩,
    ⟨14,5,10060000000000000,Or.inl Swell.owed6_4_5_14⟩,
    ⟨15,5,10060000000000000,Or.inl Swell.owed6_4_5_15⟩,
    ⟨16,5,10060000000000000,Or.inl Swell.owed6_4_5_16⟩,
    ⟨17,5,10060000000000000,Or.inl Swell.owed6_4_5_17⟩,
    ⟨18,5,10060000000000000,Or.inl Swell.owed6_4_5_18⟩],
    finalPath [43269140487790230237753563414528, 0, 4690104287232, 18691697676288],⟨by decide, by decide, Biv.reduced_6_4⟩, Passfirm6x4.valid, ?_⟩
  decide +kernel

theorem paid6x5 : Funded 5 6 := by
  refine ⟨111000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x5,175,73,[⟨12,5,9550000000000000,Or.inl Swell.owed6_5_5_12⟩,
    ⟨13,5,9550000000000000,Or.inl Swell.owed6_5_5_13⟩,
    ⟨14,5,9550000000000000,Or.inl Swell.owed6_5_5_14⟩,
    ⟨15,5,9550000000000000,Or.inl Swell.owed6_5_5_15⟩,
    ⟨16,5,9550000000000000,Or.inl Swell.owed6_5_5_16⟩,
    ⟨17,5,9550000000000000,Or.inl Swell.owed6_5_5_17⟩],
    finalPath [8112963841460668094518334062592, 0, 11288247795712, 1168231174400],⟨by decide, by decide, Biv.reduced_6_5⟩, Passfirm6x5.valid, ?_⟩
  decide +kernel

theorem paid6x6 : Funded 6 6 := by
  refine ⟨123800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x6,175,73,[⟨11,5,8675000000000000,Or.inl Swell.owed6_6_5_11⟩,
    ⟨12,5,8675000000000000,Or.inl Swell.owed6_6_5_12⟩,
    ⟨13,5,8675000000000000,Or.inl Swell.owed6_6_5_13⟩,
    ⟨14,5,8675000000000000,Or.inl Swell.owed6_6_5_14⟩,
    ⟨15,5,8675000000000000,Or.inl Swell.owed6_6_5_15⟩,
    ⟨16,5,8675000000000000,Or.inl Swell.owed6_6_5_16⟩,
    ⟨5,6,10410000000000000,Or.inr Biv.owed6_6_6_5⟩,
    ⟨6,6,10410000000000000,Or.inr Biv.owed6_6_6_6⟩],
    finalPath [507060240091291760598573907968, 0, 705515487232, 68719489296, 256],⟨by decide, by decide, Biv.reduced_6_6⟩, Passfirm6x6.valid, ?_⟩
  decide +kernel

theorem paid6x7 : Funded 7 6 := by
  refine ⟨137800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x7,175,73,[⟨10,5,7715000000000000,Or.inl Swell.owed6_7_5_10⟩,
    ⟨11,5,7715000000000000,Or.inl Swell.owed6_7_5_11⟩,
    ⟨12,5,7715000000000000,Or.inl Swell.owed6_7_5_12⟩,
    ⟨13,5,7715000000000000,Or.inl Swell.owed6_7_5_13⟩,
    ⟨14,5,7715000000000000,Or.inl Swell.owed6_7_5_14⟩,
    ⟨15,5,7715000000000000,Or.inl Swell.owed6_7_5_15⟩,
    ⟨4,6,9258000000000000,Or.inr Biv.owed6_7_6_4⟩,
    ⟨5,6,9258000000000000,Or.inr Biv.owed6_7_6_5⟩,
    ⟨6,6,9258000000000000,Or.inr Biv.owed6_7_6_6⟩,
    ⟨7,6,9258000000000000,Or.inr Biv.owed6_7_6_7⟩],
    finalPath [31691265005705735037410869248, 483569866677249827143680, 44094717952, 4294967568],⟨by decide, by decide, Biv.reduced_6_7⟩, Passfirm6x7.valid, ?_⟩
  decide +kernel

theorem paid6x8 : Funded 8 6 := by
  refine ⟨158800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x8,175,73,[⟨8,5,6280000000000000,Or.inl Swell.owed6_8_5_8⟩,
    ⟨9,5,6280000000000000,Or.inl Swell.owed6_8_5_9⟩,
    ⟨10,5,6280000000000000,Or.inl Swell.owed6_8_5_10⟩,
    ⟨11,5,6280000000000000,Or.inl Swell.owed6_8_5_11⟩,
    ⟨12,5,6280000000000000,Or.inl Swell.owed6_8_5_12⟩,
    ⟨13,5,6280000000000000,Or.inl Swell.owed6_8_5_13⟩,
    ⟨14,5,6280000000000000,Or.inl Swell.owed6_8_5_14⟩,
    ⟨15,5,6280000000000000,Or.inl Swell.owed6_8_5_15⟩,
    ⟨3,6,7536000000000000,Or.inr Biv.owed6_8_6_3⟩,
    ⟨4,6,7536000000000000,Or.inr Biv.owed6_8_6_4⟩,
    ⟨5,6,7536000000000000,Or.inr Biv.owed6_8_6_5⟩,
    ⟨6,6,7536000000000000,Or.inr Biv.owed6_8_6_6⟩,
    ⟨7,6,7536000000000000,Or.inr Biv.owed6_8_6_7⟩,
    ⟨8,6,7536000000000000,Or.inr Biv.owed6_8_6_8⟩],
    finalPath [1980704062856608439838179328, 30223145490364011380736, 71565312, 16],⟨by decide, by decide, Biv.reduced_6_8⟩, Passfirm6x8.valid, ?_⟩
  decide +kernel

theorem paid6x9 : Funded 9 6 := by
  refine ⟨162200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x9,175,73,[⟨8,5,6045000000000000,Or.inl Swell.owed6_9_5_8⟩,
    ⟨9,5,6045000000000000,Or.inl Swell.owed6_9_5_9⟩,
    ⟨10,5,6045000000000000,Or.inl Swell.owed6_9_5_10⟩,
    ⟨11,5,6045000000000000,Or.inl Swell.owed6_9_5_11⟩,
    ⟨12,5,6045000000000000,Or.inl Swell.owed6_9_5_12⟩,
    ⟨13,5,6045000000000000,Or.inl Swell.owed6_9_5_13⟩,
    ⟨14,5,6045000000000000,Or.inl Swell.owed6_9_5_14⟩,
    ⟨3,6,7254000000000000,Or.inr Biv.owed6_9_6_3⟩,
    ⟨4,6,7254000000000000,Or.inr Biv.owed6_9_6_4⟩,
    ⟨5,6,7254000000000000,Or.inr Biv.owed6_9_6_5⟩,
    ⟨6,6,7254000000000000,Or.inr Biv.owed6_9_6_6⟩,
    ⟨7,6,7254000000000000,Or.inr Biv.owed6_9_6_7⟩],
    finalPath [123794003928538027489492992, 3456919839413062598656, 172246080, 48],⟨by decide, by decide, Biv.reduced_6_9⟩, Passfirm6x9.valid, ?_⟩
  decide +kernel

theorem paid6x10 : Funded 10 6 := by
  refine ⟨167100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x10,165,71,[⟨8,5,5815000000000000,Or.inl Swell.owed6_10_5_8⟩,
    ⟨9,5,5815000000000000,Or.inl Swell.owed6_10_5_9⟩,
    ⟨10,5,5815000000000000,Or.inl Swell.owed6_10_5_10⟩,
    ⟨11,5,5815000000000000,Or.inl Swell.owed6_10_5_11⟩,
    ⟨12,5,5815000000000000,Or.inl Swell.owed6_10_5_12⟩,
    ⟨13,5,5815000000000000,Or.inl Swell.owed6_10_5_13⟩,
    ⟨3,6,6978000000000000,Or.inr Biv.owed6_10_6_3⟩,
    ⟨4,6,6978000000000000,Or.inr Biv.owed6_10_6_4⟩,
    ⟨5,6,6978000000000000,Or.inr Biv.owed6_10_6_5⟩,
    ⟨6,6,6978000000000000,Or.inr Biv.owed6_10_6_6⟩,
    ⟨2,6,6978000000000000,Or.inr Biv.owed6_10_6_2⟩],
    finalPath [7737125245533626717700096, 3462684446936096833536, 155468864],⟨by decide, by decide, Biv.reduced_6_10⟩, ⟨Passfirm6x10.valid.globalCheck,
      fun i j hi hj ha hv hlim => Passfirm6x10.valid.charge i j hi hj
        (ha.trans (by decide)) (hv.trans (by decide)) hlim⟩, ?_⟩
  decide +kernel

theorem paid6x11 : Funded 11 6 := by
  refine ⟨169800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x11,175,73,[⟨7,5,5525000000000000,Or.inl Swell.owed6_11_5_7⟩,
    ⟨8,5,5525000000000000,Or.inl Swell.owed6_11_5_8⟩,
    ⟨9,5,5525000000000000,Or.inl Swell.owed6_11_5_9⟩,
    ⟨10,5,5525000000000000,Or.inl Swell.owed6_11_5_10⟩,
    ⟨11,5,5525000000000000,Or.inl Swell.owed6_11_5_11⟩,
    ⟨12,5,5525000000000000,Or.inl Swell.owed6_11_5_12⟩,
    ⟨2,6,6630000000000000,Or.inr Biv.owed6_11_6_2⟩,
    ⟨3,6,6630000000000000,Or.inr Biv.owed6_11_6_3⟩,
    ⟨4,6,6630000000000000,Or.inr Biv.owed6_11_6_4⟩,
    ⟨5,6,6630000000000000,Or.inr Biv.owed6_11_6_5⟩,
    ⟨6,6,6630000000000000,Or.inr Biv.owed6_11_6_6⟩],
    finalPath [483570327845851669463040, 216417777933512343552, 4473920],⟨by decide, by decide, Biv.reduced_6_11⟩, Passfirm6x11.valid, ?_⟩
  decide +kernel

theorem paid6x12 : Funded 12 6 := by
  refine ⟨177100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x12,165,68,[⟨7,5,5390000000000000,Or.inl Swell.owed6_12_5_7⟩,
    ⟨8,5,5390000000000000,Or.inl Swell.owed6_12_5_8⟩,
    ⟨9,5,5390000000000000,Or.inl Swell.owed6_12_5_9⟩,
    ⟨10,5,5390000000000000,Or.inl Swell.owed6_12_5_10⟩,
    ⟨11,5,5390000000000000,Or.inl Swell.owed6_12_5_11⟩,
    ⟨2,6,6468000000000000,Or.inr Biv.owed6_12_6_2⟩,
    ⟨3,6,6468000000000000,Or.inr Biv.owed6_12_6_3⟩,
    ⟨4,6,6468000000000000,Or.inr Biv.owed6_12_6_4⟩,
    ⟨5,6,6468000000000000,Or.inr Biv.owed6_12_6_5⟩],
    finalPath [30223145490365728948224, 13527518495728074752, 9716800],⟨by decide, by decide, Biv.reduced_6_12⟩, ⟨Passfirm6x12.valid.globalCheck,
      fun i j hi hj ha hv hlim => Passfirm6x12.valid.charge i j hi hj
        (ha.trans (by decide)) (hv.trans (by decide)) hlim⟩, ?_⟩
  decide +kernel

theorem paid6x13 : Funded 13 6 := by
  refine ⟨170800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x13,175,73,[⟨7,5,5455000000000000,Or.inl Swell.owed6_13_5_7⟩,
    ⟨8,5,5455000000000000,Or.inl Swell.owed6_13_5_8⟩,
    ⟨9,5,5455000000000000,Or.inl Swell.owed6_13_5_9⟩,
    ⟨10,5,5455000000000000,Or.inl Swell.owed6_13_5_10⟩,
    ⟨2,6,6546000000000000,Or.inr Biv.owed6_13_6_2⟩,
    ⟨3,6,6546000000000000,Or.inr Biv.owed6_13_6_3⟩,
    ⟨4,6,6546000000000000,Or.inr Biv.owed6_13_6_4⟩],
    finalPath [1888946593147857666048, 843974570168811520, 4473920],⟨by decide, by decide, Biv.reduced_6_13⟩, Passfirm6x13.valid, ?_⟩
  decide +kernel

theorem paid6x14 : Funded 14 6 := by
  refine ⟨171800000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x14,175,73,[⟨7,5,5390000000000000,Or.inl Swell.owed6_14_5_7⟩,
    ⟨8,5,5390000000000000,Or.inl Swell.owed6_14_5_8⟩,
    ⟨9,5,5390000000000000,Or.inl Swell.owed6_14_5_9⟩,
    ⟨2,6,6468000000000000,Or.inr Biv.owed6_14_6_2⟩,
    ⟨3,6,6468000000000000,Or.inr Biv.owed6_14_6_3⟩],
    finalPath [1888946593147857666048, 51341035752022016, 4473920],⟨by decide, by decide, Biv.reduced_6_14⟩, Passfirm6x14.valid, ?_⟩
  decide +kernel

theorem paid6x15 : Funded 15 6 := by
  refine ⟨168000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x15,175,73,[⟨8,5,5650000000000000,Or.inl Swell.owed6_15_5_8⟩,
    ⟨2,6,6780000000000000,Or.inr Biv.owed6_15_6_2⟩,
    ⟨7,5,5650000000000000,Or.inl Swell.owed6_15_5_7⟩],
    finalPath [118059162071740710912, 1801439850946560, 4473920],⟨by decide, by decide, Biv.reduced_6_15⟩, Passfirm6x15.valid, ?_⟩
  decide +kernel

theorem paid6x16 : Funded 16 6 := by
  refine ⟨176150000000000000, ?_, by decide +kernel⟩
  refine ⟨firmTop,175,73,[⟨7,5,5090000000000000,Or.inl Swell.earn6_16_5_7⟩,
    ⟨6,5,5090000000000000,Or.inl Swell.earn6_16_5_6⟩],
    finalPath [7378697629483401216, 112589990682624, 279616],⟨by decide, by decide, Biv.reduced_6_16⟩, PassfirmTop.valid, ?_⟩
  decide +kernel

theorem paid6x17 : Funded 17 6 := by
  refine ⟨170000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x17,175,73,[],
    finalPath [461168601842319360, 7036874416128, 4473920],⟨by decide, by decide, Biv.reduced_6_17⟩, Passfirm6x17.valid, ?_⟩
  decide +kernel

theorem paid6x18 : Funded 18 6 := by
  refine ⟨140000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x18,175,73,[],
    finalPath [33626877209870336, 513105424384, 279616],⟨by decide, by decide, Biv.reduced_6_18⟩, Passfirm6x18.valid, ?_⟩
  decide +kernel

theorem paid6x19 : Funded 19 6 := by
  refine ⟨116000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x19,175,73,[],
    finalPath [2101677821788160, 32069058560, 17472],⟨by decide, by decide, Biv.reduced_6_19⟩, Passfirm6x19.valid, ?_⟩
  decide +kernel

theorem paid6x20 : Funded 20 6 := by
  refine ⟨116000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x20,175,73,[],
    finalPath [131352984813568, 2004287488, 1088],⟨by decide, by decide, Biv.reduced_6_20⟩, Passfirm6x20.valid, ?_⟩
  decide +kernel

theorem paid6x21 : Funded 21 6 := by
  refine ⟨116000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm6x21,175,73,[],
    finalPath [8207682502656, 125239296, 64],⟨by decide, by decide, Biv.reduced_6_21⟩, Passfirm6x21.valid, ?_⟩
  decide +kernel

theorem fund6 (b : ℕ) (hl : 2≤b) (hh : b≤21)  : Funded b 6 := by
  interval_cases b
  · exact paid6x2
  · exact paid6x3
  · exact paid6x4
  · exact paid6x5
  · exact paid6x6
  · exact paid6x7
  · exact paid6x8
  · exact paid6x9
  · exact paid6x10
  · exact paid6x11
  · exact paid6x12
  · exact paid6x13
  · exact paid6x14
  · exact paid6x15
  · exact paid6x16
  · exact paid6x17
  · exact paid6x18
  · exact paid6x19
  · exact paid6x20
  · exact paid6x21

end Aster71.Tests
end
end AgMerge_Funded6

section AgMerge_Funded7
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid7x3 : Funded 3 7 := by
  refine ⟨109300000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x3,165,69,[⟨12,5,10230000000000000,Or.inr Biv.owed7_3_5_12⟩,
    ⟨13,5,10230000000000000,Or.inr Biv.owed7_3_5_13⟩,
    ⟨6,6,12276000000000000,Or.inr Biv.owed7_3_6_6⟩],
    finalPath [0, 0, 3371549327360, 69632],⟨by decide, by decide, Biv.reduced_7_3⟩, Passfirm7x3.valid, ?_⟩
  decide +kernel

theorem paid7x4 : Funded 4 7 := by
  refine ⟨146600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x4,165,69,[⟨9,5,7525000000000000,Or.inr Biv.owed7_4_5_9⟩,
    ⟨10,5,7525000000000000,Or.inr Biv.owed7_4_5_10⟩,
    ⟨11,5,7525000000000000,Or.inr Biv.owed7_4_5_11⟩,
    ⟨12,5,7525000000000000,Or.inr Biv.owed7_4_5_12⟩,
    ⟨4,6,9030000000000000,Or.inr Biv.owed7_4_6_4⟩,
    ⟨5,6,9030000000000000,Or.inr Biv.owed7_4_6_5⟩],
    finalPath [0, 20148762459283918946304, 286261248, 272],⟨by decide, by decide, Biv.reduced_7_4⟩, Passfirm7x4.valid, ?_⟩
  decide +kernel

theorem paid7x5 : Funded 5 7 := by
  refine ⟨149700000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x5,165,69,[⟨9,5,7300000000000000,Or.inr Biv.owed7_5_5_9⟩,
    ⟨10,5,7300000000000000,Or.inr Biv.owed7_5_5_10⟩,
    ⟨11,5,7300000000000000,Or.inr Biv.owed7_5_5_11⟩,
    ⟨4,6,8760000000000000,Or.inr Biv.owed7_5_6_4⟩],
    finalPath [0, 1259297653705244934144, 823132160, 272],⟨by decide, by decide, Biv.reduced_7_5⟩, Passfirm7x5.valid, ?_⟩
  decide +kernel

theorem paid7x6 : Funded 6 7 := by
  refine ⟨149700000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x6,165,69,[⟨9,5,7300000000000000,Or.inr Biv.owed7_6_5_9⟩,
    ⟨10,5,7300000000000000,Or.inr Biv.owed7_6_5_10⟩],
    finalPath [0, 78706032987833630720, 823132160, 272],⟨by decide, by decide, Biv.reduced_7_6⟩, Passfirm7x6.valid, ?_⟩
  decide +kernel

theorem paid7x7 : Funded 7 7 := by
  refine ⟨149700000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x7,165,69,[⟨9,5,7300000000000000,Or.inr Biv.owed7_7_5_9⟩],
    finalPath [0, 4919056692995424256, 823132160, 16],⟨by decide, by decide, Biv.reduced_7_7⟩, Passfirm7x7.valid, ?_⟩
  decide +kernel

theorem paid7x8 : Funded 8 7 := by
  refine ⟨151200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x8,165,69,[],
    finalPath [0, 307370674568036352, 823132160],⟨by decide, by decide, Biv.reduced_7_8⟩, Passfirm7x8.valid, ?_⟩
  decide +kernel

theorem paid7x9 : Funded 9 7 := by
  refine ⟨151200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x9,165,69,[],
    finalPath [0, 19140298416324608, 823132160],⟨by decide, by decide, Biv.reduced_7_9⟩, Passfirm7x9.valid, ?_⟩
  decide +kernel

theorem paid7x10 : Funded 10 7 := by
  refine ⟨129000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x10,165,69,[],
    finalPath [1888946593147750711296, 1200959900614656, 17895696],⟨by decide, by decide, Biv.reduced_7_10⟩, Passfirm7x10.valid, ?_⟩
  decide +kernel

theorem paid7x11 : Funded 11 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x11,165,69,[],
    finalPath [118059162071734419456, 75059993788416, 1118480],⟨by decide, by decide, Biv.reduced_7_11⟩, Passfirm7x11.valid, ?_⟩
  decide +kernel

theorem paid7x12 : Funded 12 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x12,165,69,[],
    finalPath [7378697629477109760, 4691249610752, 69904],⟨by decide, by decide, Biv.reduced_7_12⟩, Passfirm7x12.valid, ?_⟩
  decide +kernel

theorem paid7x13 : Funded 13 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x13,165,69,[],
    finalPath [461168601836027904, 293203099648, 4368],⟨by decide, by decide, Biv.reduced_7_13⟩, Passfirm7x13.valid, ?_⟩
  decide +kernel

theorem paid7x14 : Funded 14 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x14,165,69,[],
    finalPath [33626877209870336, 18325192704, 272],⟨by decide, by decide, Biv.reduced_7_14⟩, Passfirm7x14.valid, ?_⟩
  decide +kernel

theorem paid7x15 : Funded 15 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x15,165,69,[],
    finalPath [2101679818276864, 1145323520, 16],⟨by decide, by decide, Biv.reduced_7_15⟩, Passfirm7x15.valid, ?_⟩
  decide +kernel

theorem paid7x16 : Funded 16 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x16,165,69,[],
    finalPath [131354981302272, 1145323520, 48],⟨by decide, by decide, Biv.reduced_7_16⟩, Passfirm7x16.valid, ?_⟩
  decide +kernel

theorem paid7x17 : Funded 17 7 := by
  refine ⟨155000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x17,165,69,[],
    finalPath [8209678991360, 71581696],⟨by decide, by decide, Biv.reduced_7_17⟩, Passfirm7x17.valid, ?_⟩
  decide +kernel

theorem paid7x18 : Funded 18 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x18,165,69,[],
    finalPath [511101108224, 7798784],⟨by decide, by decide, Biv.reduced_7_18⟩, Passfirm7x18.valid, ?_⟩
  decide +kernel

theorem paid7x19 : Funded 19 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x19,165,69,[],
    finalPath [511101108224, 458752],⟨by decide, by decide, Biv.reduced_7_19⟩, Passfirm7x19.valid, ?_⟩
  decide +kernel

theorem paid7x20 : Funded 20 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x20,165,69,[],
    finalPath [51539607552],⟨by decide, by decide, Biv.reduced_7_20⟩, Passfirm7x20.valid, ?_⟩
  decide +kernel

theorem paid7x21 : Funded 21 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x21,165,69,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_7_21⟩, Passfirm7x21.valid, ?_⟩
  decide +kernel

theorem paid7x22 : Funded 22 7 := by
  refine ⟨116200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x22,165,69,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_7_22⟩, Passfirm7x22.valid, ?_⟩
  decide +kernel

theorem paid7x23 : Funded 23 7 := by
  refine ⟨176000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x23,165,69,[],
    finalPath [12582912],⟨by decide, by decide, Biv.reduced_7_23⟩, Passfirm7x23.valid, ?_⟩
  decide +kernel

theorem paid7x24 : Funded 24 7 := by
  refine ⟨176000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm7x24,165,69,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_7_24⟩, Passfirm7x24.valid, ?_⟩
  decide +kernel

theorem fund7 (b : ℕ) (hl : 3≤b) (hh : b≤24)  : Funded b 7 := by
  interval_cases b
  · exact paid7x3
  · exact paid7x4
  · exact paid7x5
  · exact paid7x6
  · exact paid7x7
  · exact paid7x8
  · exact paid7x9
  · exact paid7x10
  · exact paid7x11
  · exact paid7x12
  · exact paid7x13
  · exact paid7x14
  · exact paid7x15
  · exact paid7x16
  · exact paid7x17
  · exact paid7x18
  · exact paid7x19
  · exact paid7x20
  · exact paid7x21
  · exact paid7x22
  · exact paid7x23
  · exact paid7x24

end Aster71.Tests
end
end AgMerge_Funded7

section AgMerge_Funded8
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid8x3 : Funded 3 8 := by
  refine ⟨115600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x3,158,66,[],
    finalPath [322380218563899967930368, 4803839602524160, 1118480],⟨by decide, by decide, Biv.reduced_8_3⟩, Passfirm8x3.valid, ?_⟩
  decide +kernel

theorem paid8x4 : Funded 4 8 := by
  refine ⟨115600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x4,158,66,[],
    finalPath [20148763660242674253824, 300239975153664, 69904],⟨by decide, by decide, Biv.reduced_8_4⟩, Passfirm8x4.valid, ?_⟩
  decide +kernel

theorem paid8x5 : Funded 5 8 := by
  refine ⟨115600000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x5,158,66,[],
    finalPath [1259297728764093399040, 18764998443008, 4368],⟨by decide, by decide, Biv.reduced_8_5⟩, Passfirm8x5.valid, ?_⟩
  decide +kernel

theorem paid8x6 : Funded 6 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x6,158,66,[],
    finalPath [78706108046682095616, 1172812398592, 272],⟨by decide, by decide, Biv.reduced_8_6⟩, Passfirm8x6.valid, ?_⟩
  decide +kernel

theorem paid8x7 : Funded 7 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x7,158,66,[],
    finalPath [4919131751843889152, 73300770816, 16],⟨by decide, by decide, Biv.reduced_8_7⟩, Passfirm8x7.valid, ?_⟩
  decide +kernel

theorem paid8x8 : Funded 8 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x8,158,66,[],
    finalPath [307445733416501248, 4581294080, 16],⟨by decide, by decide, Biv.reduced_8_8⟩, Passfirm8x8.valid, ?_⟩
  decide +kernel

theorem paid8x9 : Funded 9 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x9,158,66,[],
    finalPath [19215357264789504, 286326784],⟨by decide, by decide, Biv.reduced_8_9⟩, Passfirm8x9.valid, ?_⟩
  decide +kernel

theorem paid8x10 : Funded 10 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x10,158,66,[],
    finalPath [1200958755307520, 17891328],⟨by decide, by decide, Biv.reduced_8_10⟩, Passfirm8x10.valid, ?_⟩
  decide +kernel

theorem paid8x11 : Funded 11 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x11,158,66,[],
    finalPath [75058848464896, 1114112],⟨by decide, by decide, Biv.reduced_8_11⟩, Passfirm8x11.valid, ?_⟩
  decide +kernel

theorem paid8x12 : Funded 12 8 := by
  refine ⟨117100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x12,158,66,[],
    finalPath [75058848464896, 65536],⟨by decide, by decide, Biv.reduced_8_12⟩, Passfirm8x12.valid, ?_⟩
  decide +kernel

theorem paid8x13 : Funded 13 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x13,158,66,[],
    finalPath [4690104287232, 196608],⟨by decide, by decide, Biv.reduced_8_13⟩, Passfirm8x13.valid, ?_⟩
  decide +kernel

theorem paid8x14 : Funded 14 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x14,158,66,[],
    finalPath [511101108224],⟨by decide, by decide, Biv.reduced_8_14⟩, Passfirm8x14.valid, ?_⟩
  decide +kernel

theorem paid8x15 : Funded 15 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x15,158,66,[],
    finalPath [30064771072],⟨by decide, by decide, Biv.reduced_8_15⟩, Passfirm8x15.valid, ?_⟩
  decide +kernel

theorem paid8x16 : Funded 16 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x16,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_16⟩, Passfirm8x16.valid, ?_⟩
  decide +kernel

theorem paid8x17 : Funded 17 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x17,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_17⟩, Passfirm8x17.valid, ?_⟩
  decide +kernel

theorem paid8x18 : Funded 18 8 := by
  refine ⟨120100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x18,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_18⟩, Passfirm8x18.valid, ?_⟩
  decide +kernel

theorem paid8x19 : Funded 19 8 := by
  refine ⟨123100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x19,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_19⟩, Passfirm8x19.valid, ?_⟩
  decide +kernel

theorem paid8x20 : Funded 20 8 := by
  refine ⟨123100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x20,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_20⟩, Passfirm8x20.valid, ?_⟩
  decide +kernel

theorem paid8x21 : Funded 21 8 := by
  refine ⟨123100000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x21,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_21⟩, Passfirm8x21.valid, ?_⟩
  decide +kernel

theorem paid8x22 : Funded 22 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x22,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_22⟩, Passfirm8x22.valid, ?_⟩
  decide +kernel

theorem paid8x23 : Funded 23 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x23,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_23⟩, Passfirm8x23.valid, ?_⟩
  decide +kernel

theorem paid8x24 : Funded 24 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x24,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_24⟩, Passfirm8x24.valid, ?_⟩
  decide +kernel

theorem paid8x25 : Funded 25 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x25,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_25⟩, Passfirm8x25.valid, ?_⟩
  decide +kernel

theorem paid8x26 : Funded 26 8 := by
  refine ⟨122400000000000000, ?_, by decide +kernel⟩
  refine ⟨firm8x26,158,66,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_8_26⟩, Passfirm8x26.valid, ?_⟩
  decide +kernel

theorem fund8 (b : ℕ) (hl : 3≤b) (hh : b≤26)  : Funded b 8 := by
  interval_cases b
  · exact paid8x3
  · exact paid8x4
  · exact paid8x5
  · exact paid8x6
  · exact paid8x7
  · exact paid8x8
  · exact paid8x9
  · exact paid8x10
  · exact paid8x11
  · exact paid8x12
  · exact paid8x13
  · exact paid8x14
  · exact paid8x15
  · exact paid8x16
  · exact paid8x17
  · exact paid8x18
  · exact paid8x19
  · exact paid8x20
  · exact paid8x21
  · exact paid8x22
  · exact paid8x23
  · exact paid8x24
  · exact paid8x25
  · exact paid8x26

end Aster71.Tests
end
end AgMerge_Funded8

section AgMerge_Funded9
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

theorem paid9x3 : Funded 3 9 := by
  refine ⟨166000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x3,153,64,[],
    finalPath [76861433639337984, 17895424],⟨by decide, by decide, Biv.reduced_9_3⟩, Passfirm9x3.valid, ?_⟩
  decide +kernel

theorem paid9x4 : Funded 4 9 := by
  refine ⟨166000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x4,153,64,[],
    finalPath [4803839601410048, 1118208],⟨by decide, by decide, Biv.reduced_9_4⟩, Passfirm9x4.valid, ?_⟩
  decide +kernel

theorem paid9x5 : Funded 5 9 := by
  refine ⟨166000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x5,153,64,[],
    finalPath [300239974039552, 69632],⟨by decide, by decide, Biv.reduced_9_5⟩, Passfirm9x5.valid, ?_⟩
  decide +kernel

theorem paid9x6 : Funded 6 9 := by
  refine ⟨147000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x6,153,64,[],
    finalPath [56294941655040, 12288],⟨by decide, by decide, Biv.reduced_9_6⟩, Passfirm9x6.valid, ?_⟩
  decide +kernel

theorem paid9x7 : Funded 7 9 := by
  refine ⟨147000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x7,153,64,[],
    finalPath [3518383521792],⟨by decide, by decide, Biv.reduced_9_7⟩, Passfirm9x7.valid, ?_⟩
  decide +kernel

theorem paid9x8 : Funded 8 9 := by
  refine ⟨147000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x8,153,64,[],
    finalPath [219848638464],⟨by decide, by decide, Biv.reduced_9_8⟩, Passfirm9x8.valid, ?_⟩
  decide +kernel

theorem paid9x9 : Funded 9 9 := by
  refine ⟨147000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x9,153,64,[],
    finalPath [13690208256],⟨by decide, by decide, Biv.reduced_9_9⟩, Passfirm9x9.valid, ?_⟩
  decide +kernel

theorem paid9x10 : Funded 10 9 := by
  refine ⟨147000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x10,153,64,[],
    finalPath [805306368],⟨by decide, by decide, Biv.reduced_9_10⟩, Passfirm9x10.valid, ?_⟩
  decide +kernel

theorem paid9x11 : Funded 11 9 := by
  refine ⟨138000000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x11,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_11⟩, Passfirm9x11.valid, ?_⟩
  decide +kernel

theorem paid9x12 : Funded 12 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x12,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_12⟩, Passfirm9x12.valid, ?_⟩
  decide +kernel

theorem paid9x13 : Funded 13 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x13,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_13⟩, Passfirm9x13.valid, ?_⟩
  decide +kernel

theorem paid9x14 : Funded 14 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x14,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_14⟩, Passfirm9x14.valid, ?_⟩
  decide +kernel

theorem paid9x15 : Funded 15 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x15,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_15⟩, Passfirm9x15.valid, ?_⟩
  decide +kernel

theorem paid9x16 : Funded 16 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x16,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_16⟩, Passfirm9x16.valid, ?_⟩
  decide +kernel

theorem paid9x17 : Funded 17 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x17,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_17⟩, Passfirm9x17.valid, ?_⟩
  decide +kernel

theorem paid9x18 : Funded 18 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x18,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_18⟩, Passfirm9x18.valid, ?_⟩
  decide +kernel

theorem paid9x19 : Funded 19 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x19,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_19⟩, Passfirm9x19.valid, ?_⟩
  decide +kernel

theorem paid9x20 : Funded 20 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x20,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_20⟩, Passfirm9x20.valid, ?_⟩
  decide +kernel

theorem paid9x21 : Funded 21 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x21,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_21⟩, Passfirm9x21.valid, ?_⟩
  decide +kernel

theorem paid9x22 : Funded 22 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x22,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_22⟩, Passfirm9x22.valid, ?_⟩
  decide +kernel

theorem paid9x23 : Funded 23 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x23,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_23⟩, Passfirm9x23.valid, ?_⟩
  decide +kernel

theorem paid9x24 : Funded 24 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x24,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_24⟩, Passfirm9x24.valid, ?_⟩
  decide +kernel

theorem paid9x25 : Funded 25 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x25,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_25⟩, Passfirm9x25.valid, ?_⟩
  decide +kernel

theorem paid9x26 : Funded 26 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x26,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_26⟩, Passfirm9x26.valid, ?_⟩
  decide +kernel

theorem paid9x27 : Funded 27 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x27,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_27⟩, Passfirm9x27.valid, ?_⟩
  decide +kernel

theorem paid9x28 : Funded 28 9 := by
  refine ⟨123200000000000000, ?_, by decide +kernel⟩
  refine ⟨firm9x28,153,64,[],
    finalPath [],⟨by decide, by decide, Biv.reduced_9_28⟩, Passfirm9x28.valid, ?_⟩
  decide +kernel

theorem fund9 (b : ℕ) (hl : 3≤b) (hh : b≤28)  : Funded b 9 := by
  interval_cases b
  · exact paid9x3
  · exact paid9x4
  · exact paid9x5
  · exact paid9x6
  · exact paid9x7
  · exact paid9x8
  · exact paid9x9
  · exact paid9x10
  · exact paid9x11
  · exact paid9x12
  · exact paid9x13
  · exact paid9x14
  · exact paid9x15
  · exact paid9x16
  · exact paid9x17
  · exact paid9x18
  · exact paid9x19
  · exact paid9x20
  · exact paid9x21
  · exact paid9x22
  · exact paid9x23
  · exact paid9x24
  · exact paid9x25
  · exact paid9x26
  · exact paid9x27
  · exact paid9x28

end Aster71.Tests
end
end AgMerge_Funded9

section AgMerge_Paid
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}


theorem wide_funded {b u : ℕ} (hg : wideGarden b u) : Funded b u := by
  unfold wideGarden narrow at hg
  have hl : 5 ≤ u := by omega
  have hu : u ≤ 12 := by omega
  interval_cases u
  · exact fund5 _ (by omega) (by omega)
  · exact fund6 _ (by omega) (by omega)
  · exact fund7 _ (by omega) (by omega)
  · exact fund8 _ (by omega) (by omega)
  · exact fund9 _ (by omega) (by omega)
  · exact fund10 _ (by omega) (by omega)
  · exact fund11 _ (by omega) (by omega) (by omega)
  · exact fund12 _ (by omega) (by omega)

theorem settle (src : Source ρ fam R E) (fit : Fits fam 132040)
    (τ : Swell.Trace ρ fam D S)
    (h : First fam jets R H) (pick : ShortPick fam jets R H)
    (hg : wideGarden H.totalDegree (Raw.index H)) :
    ∃ G, PrimeCase fam jets R G := by
  have g : Inlet ρ fam R E := ⟨src.seed,fit,src.table⟩
  by_contra halt
  have six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G=6 →
      2 ≤ G.totalDegree → G.totalDegree ≤ 5 →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G) := by
    intro G n he ha hb hc
    by_contra! hi
    have hn : narrow G.totalDegree (Raw.index G) := by unfold narrow;omega
    obtain ⟨_,_,_,_,hp⟩ := wide_funded (Or.inl hn)
    exact halt ⟨G,⟨he.toAtom,he.full,hi⟩,⟨Or.inl hn,by omega⟩,by omega,hp.sound⟩
  obtain ⟨n,bill,rule,gr,ht⟩ := wide_funded hg
  have hr := advanceCompact src fit τ h.toRich pick
    (fun hx => g.early_bound hx) (fun hx => six hx) bill
  obtain ⟨q⟩ := src.table
  have htall : Raw.index H = 5 → 15 ≤ H.totalDegree := by
    intro hu
    by_contra! hs
    have hv := gr hu
    rw [decide_eq_true (by omega : H.totalDegree ≤ 14)] at hv
    exact hr.reject q src.seed (graph_sound hv)
  have he : n=income H.totalDegree (Raw.index H) := rule.resolve_left (by omega)
  have hm : Raw.index H = 5 → mixedLead E H := by
    intro hu
    by_contra hx
    exact hr.large.not_ge (hr.graph q src.seed (graph_sound (gr hu)) (fun he => (hx he).elim))
  rw [he] at hr
  exact halt ⟨H,hr,⟨hg,htall⟩,hm,ht.sound⟩

end Aster71.Contact
end
end AgMerge_Paid

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
namespace Affine7111
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
local notation "sitesK" => fieldJet extK embedK

def Inner : Prop :=
  ∃ (fam : Family) (D : Polynomial baseK) (S : Banner.Axis baseK)
    (R H : Form baseK), Swell.Trace embedK fam D S ∧
    Source embedK fam R extK ∧ Fits fam 132040 ∧
    First fam (sitesK fam) R H ∧ ShortPick fam (sitesK fam) R H ∧
    5 ≤ Raw.index H ∧ Raw.index H ≤ 12 ∧ wideGarden H.totalDegree (Raw.index H)

theorem low (inside : ¬ Inner) :
    GoalPacket7101.ExcludeAt 250590000000000000 1 969 := by
  intro r g t B V F a w h hn hm lo hi
  have hd : 131071+B.natDegree-a≤132040 := by omega
  let fam : Family := ⟨r,g,t,by rw [← hn];decide,hm,fun {_} hz =>
    (h.degree _ hz).trans (hd.trans (by decide)),h.inj⟩
  let k := AlgebraicClosure K
  let ρ := algebraMap K k
  let E := FractionRing (Polynomial k)
  let _ : CharP k 2130706433 := charP_of_injective_ringHom ρ.injective 2130706433
  let _ : CharP E 2130706433 :=
    charP_of_injective_ringHom (lifted E (F:=k)).injective 2130706433
  let _ : Infinite E := Infinite.of_injective (algebraMap (Polynomial k) E)
    (IsFractionRing.injective ..)
  obtain ⟨D,hD,τ⟩ := Swell.exact_trace (fam:=fam) ρ h lo hi
  have hs : Fits fam 132040 := fun z hz => (h.degree z hz).trans hd
  obtain ⟨f,R,src,fit,τ',hit⟩ := entryPoint (E:=E) ρ fam hs hn.symm τ
  have inlet : Inlet ρ f R E := ⟨src.seed,fit,src.table⟩
  obtain ⟨q⟩ := src.table
  obtain ⟨H,rich,cap,high,pick⟩ := src.seed.start_max q hit
  rcases routes cap high with hg|hg|hg
  · have hlo := inlet.beyond_four rich pick hg
    have hh : First f (fieldJet E ρ f) R H := ⟨rich,cap,fun h => False.elim (by omega)⟩
    rcases reduce_pairs hg hlo with hn|hc
    · exact inside ⟨f,D,_,R,H,τ',src,fit,hh,pick,hlo,high,hn⟩
    exact inlet.grid_reject (inlet.improve hh hlo hg) hc le_rfl fit
  · exact rich.reject q src.seed (graph_sound hg)
  exact inlet.grid_reject rich hg le_rfl fit

theorem lower (plans : Swell.Affine.All) : GoalPacket7101.ExcludeAt 250590000000000000 1 969 := by
  apply low
  rintro ⟨f,D,S,R,H,τ,src,fit,first,pick,lo,hi,hg⟩
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  obtain ⟨G,hh⟩ := settle src fit τ first pick hg
  have g : Inlet embedK f R extK := ⟨src.seed,fit,src.table⟩
  exact τ.reject_affine g hh plans

end Affine7111
