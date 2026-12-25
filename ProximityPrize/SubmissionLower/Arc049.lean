import ProximityPrize.SubmissionLower.Arc033
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def afterThree : Trial := ⟨273,10,3,3,[22, 20, 17, 13, 7]⟩
namespace PassafterThree
theorem projection_ok : checkProjection afterThree = true := by decide +kernel
def home81 : List (List Window) := [
  [⟨28,196,5379,7800,335265705385,10,1⟩],
  [⟨29,196,5445,7800,342317802760,11,1⟩]]
theorem home81_ok : scanChunk afterThree false 86 84 home81 = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,196,4785,7800,274990718256,8,12⟩],
  [⟨26,196,4851,7800,281400465878,8,12⟩],
  [⟨26,196,4917,7800,287882754335,9,12⟩],
  [⟨26,196,4983,7800,294437302784,9,12⟩],
  [⟨27,196,5049,7800,301063825292,9,1⟩],
  [⟨27,196,5115,7800,307762031009,9,1⟩],
  [⟨27,196,5181,7800,314531624323,10,1⟩],
  [⟨28,196,5247,7800,321372305012,10,1⟩],
  [⟨28,196,5313,7800,328283768380,10,1⟩]]
theorem home72_ok : scanChunk afterThree false 84 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,196,4191,7800,220610881890,6,12⟩],
  [⟨23,196,4257,7800,226356067935,7,12⟩],
  [⟨23,196,4323,7800,232176057571,7,12⟩],
  [⟨23,196,4389,7800,238070626048,7,12⟩],
  [⟨24,196,4455,7800,244039541247,7,12⟩],
  [⟨24,196,4521,7800,250082564014,7,12⟩],
  [⟨24,196,4587,7800,256199448471,8,12⟩],
  [⟨25,196,4653,7800,262389942306,8,12⟩],
  [⟨25,196,4719,7800,268653787035,8,12⟩]]
theorem home63_ok : scanChunk afterThree false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,196,3597,7800,172303289362,5,12⟩],
  [⟨20,196,3663,7800,177366547920,5,12⟩],
  [⟨20,196,3729,7800,182506231432,6,12⟩],
  [⟨20,196,3795,7800,187722201548,6,12⟩],
  [⟨21,196,3861,7800,193014308088,6,12⟩],
  [⟨21,196,3927,7800,198382389706,6,12⟩],
  [⟨21,196,3993,7800,203826274489,6,12⟩],
  [⟨22,196,4059,7800,209345780532,6,12⟩],
  [⟨22,196,4125,7800,214940716454,6,12⟩]]
theorem home54_ok : scanChunk afterThree false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,196,3003,7800,130189044295,5,12⟩],
  [⟨17,196,3069,7800,134560602684,5,12⟩],
  [⟨17,196,3135,7800,139009161663,5,12⟩],
  [⟨17,196,3201,7800,143534728839,5,12⟩],
  [⟨18,196,3267,7800,148137291218,5,12⟩],
  [⟨18,196,3333,7800,152816816494,5,12⟩],
  [⟨18,196,3399,7800,157573254251,5,12⟩],
  [⟨19,196,3465,7800,162406537072,5,12⟩],
  [⟨19,196,3531,7800,167316581574,5,12⟩]]
theorem home45_ok : scanChunk afterThree false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,196,2409,7800,94296607466,5,9⟩],
  [⟨14,196,2475,7800,97979681575,5,9⟩],
  [⟨14,196,2541,7800,101738492743,5,10⟩],
  [⟨14,196,2607,7800,105573310909,5,10⟩],
  [⟨15,196,2673,7800,109484368428,5,10⟩],
  [⟨15,196,2739,7800,113471862531,5,11⟩],
  [⟨15,196,2805,7800,117535957619,5,11⟩],
  [⟨16,196,2871,7800,121676787401,5,11⟩],
  [⟨16,196,2937,7800,125894456897,5,12⟩]]
theorem home36_ok : scanChunk afterThree false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,196,1815,7800,64490276128,5,7⟩],
  [⟨11,196,1881,7800,67511508340,5,7⟩],
  [⟨11,196,1947,7800,70603863521,5,7⟩],
  [⟨11,196,2013,7800,73768090072,5,7⟩],
  [⟨12,196,2079,7800,77004868491,5,8⟩],
  [⟨12,196,2145,7800,80314815504,5,8⟩],
  [⟨12,196,2211,7800,83698488009,5,8⟩],
  [⟨13,196,2277,7800,87156386830,5,8⟩],
  [⟨13,196,2343,7800,90688960268,5,9⟩]]
theorem home27_ok : scanChunk afterThree false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,196,1221,7800,40336825086,5,5⟩],
  [⟨8,196,1287,7800,42765077780,5,5⟩],
  [⟨8,196,1353,7800,45253906640,5,5⟩],
  [⟨8,196,1419,7800,47804880054,5,5⟩],
  [⟨9,196,1485,7800,50419455915,5,6⟩],
  [⟨9,196,1551,7800,53098986443,5,6⟩],
  [⟨9,196,1617,7800,55844723088,5,6⟩],
  [⟨10,196,1683,7800,58657821466,5,6⟩],
  [⟨10,196,1749,7800,61539346272,5,6⟩]]
theorem home18_ok : scanChunk afterThree false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,196,627,7800,20889453313,5,5⟩],
  [⟨5,196,693,7800,22863419695,5,5⟩],
  [⟨5,196,759,7800,24878200072,5,5⟩],
  [⟨5,196,825,7800,26936530747,5,5⟩],
  [⟨6,196,891,7800,29041007087,5,5⟩],
  [⟨6,196,957,7800,31194085586,5,5⟩],
  [⟨6,196,1023,7800,33398086087,5,5⟩],
  [⟨7,196,1089,7800,35655194338,5,5⟩],
  [⟨7,196,1155,7800,37967465003,5,5⟩]]
theorem home9_ok : scanChunk afterThree false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨23,24,880,920,728709992,5,5⟩,⟨25,46,960,1800,1797216712,5,5⟩,⟨47,196,1840,7800,3736158317,5,5⟩],
  [⟨21,108,800,4280,2192966876,5,5⟩,⟨109,196,4320,7800,5225394630,5,5⟩],
  [⟨18,107,680,4240,2807237793,5,5⟩,⟨108,196,4280,7800,6717966922,5,5⟩],
  [⟨14,105,520,4160,3403359489,5,5⟩,⟨106,196,4200,7800,8220354113,5,5⟩],
  [⟨8,31,297,1200,2578656460,5,5⟩,⟨32,196,1240,7800,9736909670,5,5⟩],
  [⟨3,51,363,2000,3830110222,5,5⟩,⟨52,196,2040,7800,11271222731,5,5⟩],
  [⟨3,99,429,3920,10705041405,5,5⟩,⟨100,196,3960,7800,12826514600,5,5⟩],
  [⟨4,196,495,7800,17052297025,5,5⟩],
  [⟨4,196,561,7800,18953421293,5,5⟩]]
theorem home0_ok : scanChunk afterThree false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++(home81++[]))))))))))
def far36 : List (List Window) := [
  [⟨13,98,2409,3880,1,0,0⟩],
  [⟨14,98,2475,3880,1,0,0⟩],
  [⟨14,98,2541,3880,1,0,0⟩],
  [⟨14,98,2607,3880,1,0,0⟩]]
theorem far36_ok : scanChunk afterThree true 43 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,98,1815,3880,1,0,0⟩],
  [⟨11,98,1881,3880,1,0,0⟩],
  [⟨11,98,1947,3880,1,0,0⟩],
  [⟨11,98,2013,3880,1,0,0⟩],
  [⟨12,98,2079,3880,1,0,0⟩],
  [⟨12,98,2145,3880,1,0,0⟩],
  [⟨12,98,2211,3880,1,0,0⟩],
  [⟨13,98,2277,3880,1,0,0⟩],
  [⟨13,98,2343,3880,1,0,0⟩]]
theorem far27_ok : scanChunk afterThree true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,98,1221,3880,1,0,0⟩],
  [⟨8,98,1287,3880,1,0,0⟩],
  [⟨8,98,1353,3880,1,0,0⟩],
  [⟨8,98,1419,3880,1,0,0⟩],
  [⟨9,98,1485,3880,1,0,0⟩],
  [⟨9,98,1551,3880,1,0,0⟩],
  [⟨9,98,1617,3880,1,0,0⟩],
  [⟨10,98,1683,3880,1,0,0⟩],
  [⟨10,98,1749,3880,1,0,0⟩]]
theorem far18_ok : scanChunk afterThree true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,98,627,3880,1,0,0⟩],
  [⟨5,98,693,3880,1,0,0⟩],
  [⟨5,98,759,3880,1,0,0⟩],
  [⟨5,98,825,3880,1,0,0⟩],
  [⟨6,98,891,3880,1,0,0⟩],
  [⟨6,98,957,3880,1,0,0⟩],
  [⟨6,98,1023,3880,1,0,0⟩],
  [⟨7,98,1089,3880,1,0,0⟩],
  [⟨7,98,1155,3880,1,0,0⟩]]
theorem far9_ok : scanChunk afterThree true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,98,33,3880,1,0,0⟩],
  [⟨2,98,99,3880,1,0,0⟩],
  [⟨2,98,165,3880,1,0,0⟩],
  [⟨2,98,231,3880,1,0,0⟩],
  [⟨3,98,297,3880,1,0,0⟩],
  [⟨3,98,363,3880,1,0,0⟩],
  [⟨3,98,429,3880,1,0,0⟩],
  [⟨4,98,495,3880,1,0,0⟩],
  [⟨4,98,561,3880,1,0,0⟩]]
theorem far0_ok : scanChunk afterThree true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++(far36++[])))))
theorem coverage : scans afterThree home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin home72_ok (scanJoin (M:=[]) home81_ok (by decide +kernel)))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin far27_ok (scanJoin (M:=[]) far36_ok (by decide +kernel))))))⟩
theorem valid : afterThree.Checked := by
  have h := coverage
  let W := afterThree
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassafterThree

end Aster71.Tests
end
