import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def afterThree : Trial := ⟨290,10,3,3,[24, 21, 18, 14, 9]⟩
namespace PassafterThree
theorem projection_ok : checkProjection afterThree = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,187,4785,7440,265829235291,8,12⟩],
  [⟨26,187,4851,7440,271947206278,8,12⟩],
  [⟨26,187,4917,7440,278133344118,8,12⟩],
  [⟨26,187,4983,7440,284387368977,8,12⟩],
  [⟨27,187,5049,7440,290708995486,9,12⟩],
  [⟨27,187,5115,7440,297097932923,9,12⟩],
  [⟨27,187,5181,7440,303553885382,9,12⟩]]
theorem home72_ok : scanChunk afterThree false 82 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,187,4191,7440,213878160169,6,12⟩],
  [⟨23,187,4257,7440,219371059159,6,12⟩],
  [⟨23,187,4323,7440,224934356976,7,12⟩],
  [⟨23,187,4389,7440,230567834353,7,12⟩],
  [⟨24,187,4455,7440,236271264115,7,12⟩],
  [⟨24,187,4521,7440,242044411519,7,12⟩],
  [⟨24,187,4587,7440,247887034576,7,12⟩],
  [⟨25,187,4653,7440,253798884356,8,12⟩],
  [⟨25,187,4719,7440,259779705261,8,12⟩]]
theorem home63_ok : scanChunk afterThree false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,187,3597,7440,167641748327,5,12⟩],
  [⟨20,187,3663,7440,172492704680,5,12⟩],
  [⟨20,187,3729,7440,177415605610,5,12⟩],
  [⟨20,187,3795,7440,182410323613,6,12⟩],
  [⟨21,187,3861,7440,187476718729,6,12⟩],
  [⟨21,187,3927,7440,192614639204,6,12⟩],
  [⟨21,187,3993,7440,197823922108,6,12⟩],
  [⟨22,187,4059,7440,203104393904,6,12⟩],
  [⟨22,187,4125,7440,208455870985,6,12⟩]]
theorem home54_ok : scanChunk afterThree false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,187,3003,7440,127234506809,5,11⟩],
  [⟨17,187,3069,7440,131434677144,5,12⟩],
  [⟨17,187,3135,7440,135707242392,5,12⟩],
  [⟨17,187,3201,7440,140052226373,5,12⟩],
  [⟨18,187,3267,7440,144469631791,5,12⟩],
  [⟨18,187,3333,7440,148959441493,5,12⟩],
  [⟨18,187,3399,7440,153521619634,5,12⟩],
  [⟨19,187,3465,7440,158156112773,5,12⟩],
  [⟨19,187,3531,7440,162862850889,5,12⟩]]
theorem home45_ok : scanChunk afterThree false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,187,2409,7440,92674455580,5,8⟩],
  [⟨14,187,2475,7440,96228375278,5,9⟩],
  [⟨14,187,2541,7440,99853268862,5,9⟩],
  [⟨14,187,2607,7440,103549423506,5,9⟩],
  [⟨15,187,2673,7440,107317089207,5,10⟩],
  [⟨15,187,2739,7440,111156481062,5,10⟩],
  [⟨15,187,2805,7440,115067781413,5,10⟩],
  [⟨16,187,2871,7440,119051141851,5,11⟩],
  [⟨16,187,2937,7440,123106685106,5,11⟩]]
theorem home36_ok : scanChunk afterThree false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,187,1815,7440,63813849527,5,6⟩],
  [⟨11,187,1881,7440,66749376145,5,6⟩],
  [⟨11,187,1947,7440,69751170957,5,7⟩],
  [⟨11,187,2013,7440,72819982440,5,7⟩],
  [⟨12,187,2079,7440,75956494768,5,7⟩],
  [⟨12,187,2145,7440,79161331408,5,7⟩],
  [⟨12,187,2211,7440,82435058586,5,8⟩],
  [⟨13,187,2277,7440,85778188601,5,8⟩],
  [⟨13,187,2343,7440,89191182998,5,8⟩]]
theorem home27_ok : scanChunk afterThree false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,187,1221,7440,40215902907,5,5⟩],
  [⟨8,187,1287,7440,42601218544,5,5⟩],
  [⟨8,187,1353,7440,45042531685,5,5⟩],
  [⟨8,187,1419,7440,47541345532,5,5⟩],
  [⟨9,187,1485,7440,50099063554,5,5⟩],
  [⟨9,187,1551,7440,52716993339,5,6⟩],
  [⟨9,187,1617,7440,55396350559,5,6⟩],
  [⟨10,187,1683,7440,58138262996,5,6⟩],
  [⟨10,187,1749,7440,60943774599,5,6⟩]]
theorem home18_ok : scanChunk afterThree false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,187,627,7440,20966246210,5,5⟩],
  [⟨5,187,693,7440,22933303677,5,5⟩],
  [⟨5,187,759,7440,24937821009,5,5⟩],
  [⟨5,187,825,7440,26982332450,5,5⟩],
  [⟨6,187,891,7440,29069249103,5,5⟩],
  [⟨6,187,957,7440,31200860674,5,5⟩],
  [⟨6,187,1023,7440,33379337164,5,5⟩],
  [⟨7,187,1089,7440,35606730782,5,5⟩],
  [⟨7,187,1155,7440,37884978157,5,5⟩]]
theorem home9_ok : scanChunk afterThree false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨25,45,960,1760,1034188590,5,5⟩,⟨46,187,1800,7440,3749203393,5,5⟩],
  [⟨22,104,840,4120,2211762133,5,5⟩,⟨105,187,4160,7440,5243286824,5,5⟩],
  [⟨19,103,720,4080,2830506787,5,5⟩,⟨104,187,4120,7440,6739986075,5,5⟩],
  [⟨15,58,560,2280,2592261599,5,5⟩,⟨59,187,2320,7440,8245498736,5,5⟩],
  [⟨10,54,360,2120,3193013300,5,5⟩,⟨55,187,2160,7440,9763896783,5,5⟩],
  [⟨3,26,363,1000,2819089354,5,5⟩,⟨27,187,1040,7440,11298495118,5,5⟩],
  [⟨3,95,429,3760,10803478034,5,5⟩,⟨96,187,3800,7440,12852251225,5,5⟩],
  [⟨4,187,495,7440,17133743078,5,5⟩],
  [⟨4,187,561,7440,19033988956,5,5⟩]]
theorem home0_ok : scanChunk afterThree false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far36 : List (List Window) := [
  [⟨13,93,2409,3680,1,0,0⟩],
  [⟨14,93,2475,3680,1,0,0⟩]]
theorem far36_ok : scanChunk afterThree true 41 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,93,1815,3680,1,0,0⟩],
  [⟨11,93,1881,3680,1,0,0⟩],
  [⟨11,93,1947,3680,1,0,0⟩],
  [⟨11,93,2013,3680,1,0,0⟩],
  [⟨12,93,2079,3680,1,0,0⟩],
  [⟨12,93,2145,3680,1,0,0⟩],
  [⟨12,93,2211,3680,1,0,0⟩],
  [⟨13,93,2277,3680,1,0,0⟩],
  [⟨13,93,2343,3680,1,0,0⟩]]
theorem far27_ok : scanChunk afterThree true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,93,1221,3680,1,0,0⟩],
  [⟨8,93,1287,3680,1,0,0⟩],
  [⟨8,93,1353,3680,1,0,0⟩],
  [⟨8,93,1419,3680,1,0,0⟩],
  [⟨9,93,1485,3680,1,0,0⟩],
  [⟨9,93,1551,3680,1,0,0⟩],
  [⟨9,93,1617,3680,1,0,0⟩],
  [⟨10,93,1683,3680,1,0,0⟩],
  [⟨10,93,1749,3680,1,0,0⟩]]
theorem far18_ok : scanChunk afterThree true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,93,627,3680,1,0,0⟩],
  [⟨5,93,693,3680,1,0,0⟩],
  [⟨5,93,759,3680,1,0,0⟩],
  [⟨5,93,825,3680,1,0,0⟩],
  [⟨6,93,891,3680,1,0,0⟩],
  [⟨6,93,957,3680,1,0,0⟩],
  [⟨6,93,1023,3680,1,0,0⟩],
  [⟨7,93,1089,3680,1,0,0⟩],
  [⟨7,93,1155,3680,1,0,0⟩]]
theorem far9_ok : scanChunk afterThree true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,93,33,3680,1,0,0⟩],
  [⟨2,93,99,3680,1,0,0⟩],
  [⟨2,93,165,3680,1,0,0⟩],
  [⟨2,93,231,3680,1,0,0⟩],
  [⟨3,93,297,3680,1,0,0⟩],
  [⟨3,93,363,3680,1,0,0⟩],
  [⟨3,93,429,3680,1,0,0⟩],
  [⟨4,93,495,3680,1,0,0⟩],
  [⟨4,93,561,3680,1,0,0⟩]]
theorem far0_ok : scanChunk afterThree true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++(far36++[])))))
theorem coverage : scans afterThree home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin far27_ok (scanJoin (M:=[]) far36_ok (by decide +kernel))))))⟩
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
