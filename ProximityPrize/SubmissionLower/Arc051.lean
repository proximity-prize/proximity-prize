import ProximityPrize.SubmissionLower.Arc033
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastSix : Trial := ⟨2492,21,6,7,[10, 6]⟩
namespace PasslastSix
theorem projection_ok : checkProjection lastSix = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨11,44,400,1720,944483301,1,1⟩,⟨45,208,1760,8280,3716916475,1,1⟩],
  [⟨7,82,240,3240,1812685068,4,1⟩,⟨83,208,3280,8280,5199125749,1,1⟩],
  [⟨2,45,165,1760,2030098611,4,1⟩,⟨46,208,1800,8280,6685816113,1,1⟩],
  [⟨2,204,231,8120,5347592140,4,1⟩,⟨205,208,8160,8280,8183900032,1,1⟩],
  [⟨3,208,297,8280,11434187139,4,1⟩],
  [⟨3,208,363,8280,13243309962,4,1⟩],
  [⟨3,208,429,8280,15080501623,1,1⟩],
  [⟨4,208,495,8280,16949741283,1,1⟩]]
theorem home3_ok : scanChunk lastSix false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,208,561,8280,18854783671,1,1⟩],
  [⟨4,208,627,8280,20799187659,1,1⟩],
  [⟨5,208,693,8280,22786329274,1,1⟩],
  [⟨5,208,759,8280,24819408074,1,1⟩],
  [⟨5,208,825,8280,29561863578,1,1⟩],
  [⟨6,208,891,8280,31881132808,1,1⟩],
  [⟨6,208,957,8280,34255633828,1,1⟩],
  [⟨6,208,1023,8280,36687994128,1,1⟩]]
theorem home11_ok : scanChunk lastSix false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,208,1089,8280,39180686315,1,1⟩],
  [⟨7,208,1155,8280,41736031783,1,1⟩],
  [⟨7,208,1221,8280,44356204897,1,1⟩],
  [⟨8,208,1287,8280,47043237670,1,1⟩],
  [⟨8,208,1353,8280,49799024820,1,1⟩],
  [⟨8,208,1419,8280,52625329154,1,1⟩],
  [⟨9,208,1485,8280,55523787185,1,1⟩],
  [⟨9,208,1551,8280,58495914891,1,1⟩]]
theorem home19_ok : scanChunk lastSix false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,208,1617,8280,61543113562,1,1⟩],
  [⟨10,208,1683,8280,64666675655,1,1⟩],
  [⟨10,208,1749,8280,67867790599,1,1⟩],
  [⟨10,208,1815,8280,76417615307,1,1⟩],
  [⟨11,208,1881,8280,79971810289,1,1⟩],
  [⟨11,208,1947,8280,83608599269,1,1⟩],
  [⟨11,208,2013,8280,87328902894,4,1⟩],
  [⟨12,208,2079,8280,91133562741,4,1⟩]]
theorem home27_ok : scanChunk lastSix false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,208,2145,8280,95023345976,4,1⟩],
  [⟨12,208,2211,8280,98998949804,4,1⟩],
  [⟨13,208,2277,8280,103061005732,4,1⟩],
  [⟨13,208,2343,8280,107210083618,4,1⟩],
  [⟨13,208,2409,8280,111446695509,4,1⟩],
  [⟨14,208,2475,8280,115771299283,4,1⟩],
  [⟨14,208,2541,8280,120184302076,4,1⟩],
  [⟨14,208,2607,8280,124686063514,4,1⟩]]
theorem home35_ok : scanChunk lastSix false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,208,2673,8280,129276898758,4,1⟩],
  [⟨15,208,2739,8280,133957081347,4,1⟩],
  [⟨15,208,2805,8280,138726845881,4,1⟩],
  [⟨16,208,2871,8280,143586390513,4,1⟩],
  [⟨16,208,2937,8280,148535879294,4,1⟩],
  [⟨16,208,3003,8280,153575444357,4,1⟩],
  [⟨17,208,3069,8280,158705187949,4,1⟩],
  [⟨17,208,3135,8280,163925184338,4,1⟩]]
theorem home43_ok : scanChunk lastSix false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,208,3201,8280,173659623051,4,1⟩],
  [⟨18,208,3267,8280,179171551415,4,1⟩],
  [⟨18,208,3333,8280,184775186432,4,1⟩],
  [⟨18,208,3399,8280,190470519303,4,1⟩],
  [⟨19,208,3465,8280,196257520048,4,1⟩],
  [⟨19,208,3531,8280,202136138777,4,1⟩],
  [⟨19,208,3597,8280,208106306873,4,1⟩],
  [⟨20,208,3663,8280,214167938094,1,1⟩]]
theorem home51_ok : scanChunk lastSix false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,208,3729,8280,220320929598,1,1⟩],
  [⟨20,208,3795,8280,226565162899,1,1⟩],
  [⟨21,208,3861,8280,232900504749,1,1⟩],
  [⟨21,208,3927,8280,239326807972,1,1⟩],
  [⟨21,208,3993,8280,245843912222,1,1⟩],
  [⟨22,208,4059,8280,252451644704,1,1⟩],
  [⟨22,208,4125,8280,259149820836,1,1⟩],
  [⟨22,208,4191,8280,265938244869,1,1⟩]]
theorem home59_ok : scanChunk lastSix false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,208,4257,8280,272816710459,1,1⟩],
  [⟨23,208,4323,8280,279785001205,1,1⟩],
  [⟨23,208,4389,8280,286842891147,1,1⟩],
  [⟨24,208,4455,8280,293990145227,1,1⟩],
  [⟨24,208,4521,8280,301226519724,1,1⟩],
  [⟨24,208,4587,8280,308551762651,1,1⟩],
  [⟨25,208,4653,8280,315965614136,1,1⟩],
  [⟨25,208,4719,8280,323467806762,1,1⟩]]
theorem home67_ok : scanChunk lastSix false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,208,4785,8280,331058065897,1,1⟩],
  [⟨26,208,4851,8280,338736109996,1,1⟩],
  [⟨26,208,4917,8280,346501650879,1,1⟩],
  [⟨26,208,4983,8280,354354393995,1,1⟩],
  [⟨27,208,5049,8280,362294038667,1,1⟩],
  [⟨27,208,5115,8280,370320278320,1,1⟩],
  [⟨27,208,5181,8280,378432800690,1,1⟩],
  [⟨28,208,5247,8280,386631288024,1,1⟩]]
theorem home75_ok : scanChunk lastSix false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,208,5313,8280,394915417267,5,1⟩],
  [⟨28,208,5379,8280,403284860226,5,1⟩],
  [⟨29,208,5445,8280,412600594004,6,1⟩],
  [⟨29,208,5511,8280,421154997934,6,1⟩],
  [⟨29,208,5577,8280,429793841245,6,1⟩],
  [⟨30,208,5643,8280,438516776384,6,1⟩],
  [⟨30,208,5709,8280,447323451341,6,1⟩],
  [⟨30,208,5775,8280,456213509768,6,1⟩]]
theorem home83_ok : scanChunk lastSix false 91 83 home83 = true := by decide +kernel
def home91 : List (List Window) := [
  [⟨31,208,5841,8280,465186591082,6,1⟩],
  [⟨31,208,5907,8280,474242330561,6,1⟩]]
theorem home91_ok : scanChunk lastSix false 93 91 home91 = true := by decide +kernel
def home : List (List Window) := (home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3 : List (List Window) := [
  [⟨1,104,0,0,0,0,0⟩],
  [⟨2,104,0,0,0,0,0⟩],
  [⟨2,104,0,0,0,0,0⟩],
  [⟨2,104,0,0,0,0,0⟩],
  [⟨3,104,0,0,0,0,0⟩],
  [⟨3,104,0,0,0,0,0⟩],
  [⟨3,104,0,0,0,0,0⟩],
  [⟨4,104,0,0,0,0,0⟩]]
theorem far3_ok : scanChunk lastSix true 11 3 far3 = true := by decide +kernel
def far11 : List (List Window) := [
  [⟨4,104,0,0,0,0,0⟩],
  [⟨4,104,0,0,0,0,0⟩],
  [⟨5,104,0,0,0,0,0⟩],
  [⟨5,104,0,0,0,0,0⟩],
  [⟨5,104,0,0,0,0,0⟩],
  [⟨6,104,0,0,0,0,0⟩],
  [⟨6,104,0,0,0,0,0⟩],
  [⟨6,104,0,0,0,0,0⟩]]
theorem far11_ok : scanChunk lastSix true 19 11 far11 = true := by decide +kernel
def far19 : List (List Window) := [
  [⟨7,104,0,0,0,0,0⟩],
  [⟨7,104,0,0,0,0,0⟩],
  [⟨7,104,0,0,0,0,0⟩],
  [⟨8,104,0,0,0,0,0⟩],
  [⟨8,104,0,0,0,0,0⟩],
  [⟨8,104,0,0,0,0,0⟩],
  [⟨9,104,0,0,0,0,0⟩],
  [⟨9,104,0,0,0,0,0⟩]]
theorem far19_ok : scanChunk lastSix true 27 19 far19 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨9,104,0,0,0,0,0⟩],
  [⟨10,104,0,0,0,0,0⟩],
  [⟨10,104,0,0,0,0,0⟩],
  [⟨10,104,0,0,0,0,0⟩],
  [⟨11,104,0,0,0,0,0⟩],
  [⟨11,104,0,0,0,0,0⟩],
  [⟨11,104,0,0,0,0,0⟩],
  [⟨12,104,0,0,0,0,0⟩]]
theorem far27_ok : scanChunk lastSix true 35 27 far27 = true := by decide +kernel
def far35 : List (List Window) := [
  [⟨12,104,0,0,0,0,0⟩],
  [⟨12,104,0,0,0,0,0⟩],
  [⟨13,104,0,0,0,0,0⟩],
  [⟨13,104,0,0,0,0,0⟩],
  [⟨13,104,0,0,0,0,0⟩],
  [⟨14,104,0,0,0,0,0⟩],
  [⟨14,104,0,0,0,0,0⟩],
  [⟨14,104,2607,4120,50127970930,1,1⟩]]
theorem far35_ok : scanChunk lastSix true 43 35 far35 = true := by decide +kernel
def far43 : List (List Window) := [
  [⟨15,104,2673,4120,51753078691,1,1⟩],
  [⟨15,104,2739,4120,53401445740,1,1⟩],
  [⟨15,104,2805,4120,55073077284,1,1⟩],
  [⟨16,104,2871,4120,56767963192,1,1⟩]]
theorem far43_ok : scanChunk lastSix true 47 43 far43 = true := by decide +kernel
def far : List (List Window) := (far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage : scans lastSix home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok (by decide +kernel)))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok (by decide +kernel)))))))⟩
theorem valid : lastSix.Checked := by
  have h := coverage
  let W := lastSix
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasslastSix


def lastLow : Trial := ⟨2078,15,7,27,[13, 8, 2]⟩
namespace PasslastLow
theorem projection_ok : checkProjection lastLow = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨14,50,520,1960,920483540,4,1⟩,⟨51,214,2000,8520,3443248958,1,1⟩],
  [⟨9,86,320,3400,1695971273,4,1⟩,⟨87,214,3440,8520,4817781173,1,1⟩],
  [⟨3,44,165,1720,1833402876,4,1⟩,⟨45,214,1760,8520,6198505288,1,1⟩],
  [⟨2,170,231,6760,4457251949,4,1⟩,⟨171,214,6800,8520,7592582220,1,1⟩],
  [⟨3,214,297,8520,5971869632,4,1⟩],
  [⟨3,214,363,8520,6953100906,4,4⟩],
  [⟨3,214,429,8520,14033859029,4,1⟩],
  [⟨4,214,495,8520,15794254003,1,1⟩]]
theorem home3_ok : scanChunk lastLow false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,214,561,8520,17594960981,1,1⟩],
  [⟨4,214,627,8520,19439892042,1,1⟩],
  [⟨5,214,693,8520,21332733947,1,1⟩],
  [⟨5,214,759,8520,23276954199,1,1⟩],
  [⟨5,214,825,8520,27742144924,1,1⟩],
  [⟨6,214,891,8520,29971274087,1,1⟩],
  [⟨6,214,957,8520,32261815905,1,1⟩],
  [⟨6,214,1023,8520,34616535020,1,1⟩]]
theorem home11_ok : scanChunk lastLow false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,214,1089,8520,37038008062,1,1⟩],
  [⟨7,214,1155,8520,39528629995,1,1⟩],
  [⟨7,214,1221,8520,42090621107,1,1⟩],
  [⟨8,214,1287,8520,44726034508,1,1⟩],
  [⟨8,214,1353,8520,47436764011,4,1⟩],
  [⟨8,214,1419,8520,50224552234,4,1⟩],
  [⟨9,214,1485,8520,53090998820,4,1⟩],
  [⟨9,214,1551,8520,56037568655,4,1⟩]]
theorem home19_ok : scanChunk lastLow false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,214,1617,8520,59065599981,4,1⟩],
  [⟨10,214,1683,8520,62176312343,4,1⟩],
  [⟨10,214,1749,8520,65370814298,4,1⟩],
  [⟨10,214,1815,8520,73576061298,4,1⟩],
  [⟨11,214,1881,8520,77127738343,4,1⟩],
  [⟨11,214,1947,8520,80768344591,4,1⟩],
  [⟨11,214,2013,8520,84498706934,4,1⟩],
  [⟨12,214,2079,8520,88319570763,4,1⟩]]
theorem home27_ok : scanChunk lastLow false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,214,2145,8520,92231605583,4,1⟩],
  [⟨12,214,2211,8520,96235410310,4,1⟩],
  [⟨13,214,2277,8520,100331518245,4,1⟩],
  [⟨13,214,2343,8520,104520401737,4,1⟩],
  [⟨13,214,2409,8520,108802476534,4,1⟩],
  [⟨14,214,2475,8520,113178105848,4,1⟩],
  [⟨14,214,2541,8520,117647604133,4,1⟩],
  [⟨14,214,2607,8520,122211240599,4,1⟩]]
theorem home35_ok : scanChunk lastLow false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,214,2673,8520,126869242469,4,1⟩],
  [⟨15,214,2739,8520,131621797998,4,1⟩],
  [⟨15,214,2805,8520,136469059273,4,1⟩],
  [⟨16,214,2871,8520,141411144792,4,1⟩],
  [⟨16,214,2937,8520,146448141859,4,1⟩],
  [⟨16,214,3003,8520,151580108790,4,1⟩],
  [⟨17,214,3069,8520,156807076945,4,1⟩],
  [⟨17,214,3135,8520,162129052612,5,1⟩]]
theorem home43_ok : scanChunk lastLow false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,214,3201,8520,171767459964,5,1⟩],
  [⟨18,214,3267,8520,177390188207,5,1⟩],
  [⟨18,214,3333,8520,183109330217,5,1⟩],
  [⟨18,214,3399,8520,188924818076,5,1⟩],
  [⟨19,214,3465,8520,194836565319,5,1⟩],
  [⟨19,214,3531,8520,200844468133,5,1⟩],
  [⟨19,214,3597,8520,206948406464,5,1⟩],
  [⟨20,214,3663,8520,213148245043,5,1⟩]]
theorem home51_ok : scanChunk lastLow false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,214,3729,8520,219443834323,5,1⟩],
  [⟨20,214,3795,8520,225835011355,5,1⟩],
  [⟨21,214,3861,8520,232321600592,5,1⟩],
  [⟨21,214,3927,8520,238903414629,5,1⟩],
  [⟨21,214,3993,8520,245580254895,5,1⟩],
  [⟨22,214,4059,8520,252351912281,5,1⟩],
  [⟨22,214,4125,8520,259218167730,5,1⟩],
  [⟨22,214,4191,8520,266178792777,5,1⟩]]
theorem home59_ok : scanChunk lastLow false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,214,4257,8520,273233550051,5,1⟩],
  [⟨23,214,4323,8520,280382193737,6,1⟩],
  [⟨23,214,4389,8520,287624470005,6,1⟩],
  [⟨24,214,4455,8520,294960117407,6,1⟩],
  [⟨24,214,4521,8520,302388867242,6,1⟩],
  [⟨24,214,4587,8520,309910443900,6,1⟩],
  [⟨25,214,4653,8520,317524565169,6,1⟩],
  [⟨25,214,4719,8520,325230942536,6,1⟩]]
theorem home67_ok : scanChunk lastLow false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,214,4785,8520,333029281448,6,1⟩],
  [⟨26,214,4851,8520,340919281567,6,1⟩],
  [⟨26,214,4917,8520,348900637002,6,1⟩],
  [⟨26,214,4983,8520,356973036522,6,1⟩],
  [⟨27,214,5049,8520,365136163755,6,1⟩],
  [⟨27,214,5115,8520,373389697373,7,1⟩],
  [⟨27,214,5181,8520,381733311267,7,1⟩],
  [⟨28,214,5247,8520,390166674700,7,1⟩]]
theorem home75_ok : scanChunk lastLow false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,214,5313,8520,398689452457,7,1⟩],
  [⟨28,214,5379,8520,407301304984,7,1⟩],
  [⟨29,214,5445,8520,416848053003,7,1⟩],
  [⟨29,214,5511,8520,425652657054,7,1⟩],
  [⟨29,214,5577,8520,434545440108,8,1⟩],
  [⟨30,214,5643,8520,443526046022,8,1⟩],
  [⟨30,214,5709,8520,452594114845,8,1⟩],
  [⟨30,214,5775,8520,461749282903,8,1⟩]]
theorem home83_ok : scanChunk lastLow false 91 83 home83 = true := by decide +kernel
def home91 : List (List Window) := [
  [⟨31,214,5841,8520,470991182884,8,1⟩]]
theorem home91_ok : scanChunk lastLow false 92 91 home91 = true := by decide +kernel
def home : List (List Window) := (home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++(home91++[]))))))))))))
def far3 : List (List Window) := [
  [⟨1,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩]]
theorem far3_ok : scanChunk lastLow true 11 3 far3 = true := by decide +kernel
def far11 : List (List Window) := [
  [⟨4,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩]]
theorem far11_ok : scanChunk lastLow true 19 11 far11 = true := by decide +kernel
def far19 : List (List Window) := [
  [⟨7,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩]]
theorem far19_ok : scanChunk lastLow true 27 19 far19 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨9,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨11,107,0,0,0,0,0⟩],
  [⟨11,107,0,0,0,0,0⟩],
  [⟨11,107,0,0,0,0,0⟩],
  [⟨12,107,0,0,0,0,0⟩]]
theorem far27_ok : scanChunk lastLow true 35 27 far27 = true := by decide +kernel
def far35 : List (List Window) := [
  [⟨12,107,0,0,0,0,0⟩],
  [⟨12,107,0,0,0,0,0⟩],
  [⟨13,107,0,0,0,0,0⟩],
  [⟨13,107,2343,4240,42010424022,1,1⟩],
  [⟨13,107,2409,4240,43529307953,1,1⟩],
  [⟨14,107,2475,4240,45073242769,1,1⟩],
  [⟨14,107,2541,4240,46642284259,1,1⟩],
  [⟨14,107,2607,4240,48236469662,1,1⟩]]
theorem far35_ok : scanChunk lastLow true 43 35 far35 = true := by decide +kernel
def far43 : List (List Window) := [
  [⟨15,107,2673,4240,49855818483,1,1⟩],
  [⟨15,107,2739,4240,51500333269,1,1⟩],
  [⟨15,107,2805,4240,53170000357,1,1⟩]]
theorem far43_ok : scanChunk lastLow true 46 43 far43 = true := by decide +kernel
def far : List (List Window) := (far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage : scans lastLow home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin home83_ok (scanJoin (M:=[]) home91_ok (by decide +kernel)))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok (by decide +kernel)))))))⟩
theorem valid : lastLow.Checked := by
  have h := coverage
  let W := lastLow
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasslastLow

end Aster71.Tests
end
