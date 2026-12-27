import ProximityPrize.SubmissionLower.Arc033
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastSix : Trial := ⟨2492,21,6,7,[10, 6]⟩
namespace PasslastSix
theorem projection_ok : checkProjection lastSix = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨11,44,400,1720,944483301,4,1⟩,⟨45,208,1760,8280,3719343346,1,1⟩],
  [⟨7,82,240,3240,1812685068,4,1⟩,⟨83,208,3280,8280,5202515750,1,1⟩],
  [⟨2,45,165,1760,2030098611,4,1⟩,⟨46,208,1800,8280,6690165942,1,1⟩],
  [⟨2,204,231,8120,5347592140,4,1⟩,⟨205,208,8160,8280,8189208613,1,1⟩],
  [⟨3,208,297,8280,11441576174,4,1⟩],
  [⟨3,208,363,8280,13251829599,4,1⟩],
  [⟨3,208,429,8280,15090152710,1,1⟩],
  [⟨4,208,495,8280,16960525052,1,1⟩]]
theorem home3_ok : scanChunk lastSix false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,208,561,8280,18866701742,1,1⟩],
  [⟨4,208,627,8280,20812242073,1,1⟩],
  [⟨5,208,693,8280,22800522531,1,1⟩],
  [⟨5,208,759,8280,24834743180,1,1⟩],
  [⟨5,208,825,8280,29572330860,1,1⟩],
  [⟨6,208,891,8280,31892328956,1,1⟩],
  [⟨6,208,957,8280,34267561486,1,1⟩],
  [⟨6,208,1023,8280,36700656309,1,1⟩]]
theorem home11_ok : scanChunk lastSix false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,208,1089,8280,39194086423,1,1⟩],
  [⟨7,208,1155,8280,41750173624,1,1⟩],
  [⟨7,208,1221,8280,44371092698,1,1⟩],
  [⟨8,208,1287,8280,47058876083,1,1⟩],
  [⟨8,208,1353,8280,49815418932,1,1⟩],
  [⟨8,208,1419,8280,52642484492,1,1⟩],
  [⟨9,208,1485,8280,55541709710,1,1⟩],
  [⟨9,208,1551,8280,58514611005,1,1⟩]]
theorem home19_ok : scanChunk lastSix false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,208,1617,8280,61562590098,1,1⟩],
  [⟨10,208,1683,8280,64686939872,1,1⟩],
  [⟨10,208,1749,8280,67888850175,1,1⟩],
  [⟨10,208,1815,8280,76440663465,1,1⟩],
  [⟨11,208,1881,8280,79995706500,1,1⟩],
  [⟨11,208,1947,8280,83633351998,4,1⟩],
  [⟨11,208,2013,8280,87354520978,4,1⟩],
  [⟨12,208,2079,8280,91160055379,4,1⟩]]
theorem home27_ok : scanChunk lastSix false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,208,2145,8280,95050722716,4,1⟩],
  [⟨12,208,2211,8280,99027220531,4,1⟩],
  [⟨13,208,2277,8280,103090180654,4,1⟩],
  [⟨13,208,2343,8280,107240173251,4,1⟩],
  [⟨13,208,2409,8280,111477710667,4,1⟩],
  [⟨14,208,2475,8280,115803251061,4,1⟩],
  [⟨14,208,2541,8280,120217201837,4,1⟩],
  [⟨14,208,2607,8280,124719922877,4,1⟩]]
theorem home35_ok : scanChunk lastSix false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,208,2673,8280,129311729582,4,1⟩],
  [⟨15,208,2739,8280,133992895723,4,1⟩],
  [⟨15,208,2805,8280,138763656113,4,1⟩],
  [⟨16,208,2871,8280,143624209111,4,1⟩],
  [⟨16,208,2937,8280,148574718959,4,1⟩],
  [⟨16,208,3003,8280,153615317969,4,1⟩],
  [⟨17,208,3069,8280,158746108559,4,1⟩],
  [⟨17,208,3135,8280,163967165153,4,1⟩]]
theorem home43_ok : scanChunk lastSix false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,208,3201,8280,173715121233,4,1⟩],
  [⟨18,208,3267,8280,179228440883,4,1⟩],
  [⟨18,208,3333,8280,184833484294,4,1⟩],
  [⟨18,208,3399,8280,190530242826,4,1⟩],
  [⟨19,208,3465,8280,196318686644,4,1⟩],
  [⟨19,208,3531,8280,202198765991,4,1⟩],
  [⟨19,208,3597,8280,208170412376,4,1⟩],
  [⟨20,208,3663,8280,214233539671,1,1⟩]]
theorem home51_ok : scanChunk lastSix false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,208,3729,8280,220388045139,1,1⟩],
  [⟨20,208,3795,8280,226633810390,1,1⟩],
  [⟨21,208,3861,8280,232970702265,1,1⟩],
  [⟨21,208,3927,8280,239398573663,1,1⟩],
  [⟨21,208,3993,8280,245917264312,1,1⟩],
  [⟨22,208,4059,8280,252526601480,1,1⟩],
  [⟨22,208,4125,8280,259226400641,1,1⟩],
  [⟨22,208,4191,8280,266016466097,1,1⟩]]
theorem home59_ok : scanChunk lastSix false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,208,4257,8280,272896591545,1,1⟩],
  [⟨23,208,4323,8280,279866560623,1,1⟩],
  [⟨23,208,4389,8280,286926147400,1,1⟩],
  [⟨24,208,4455,8280,294075116844,1,1⟩],
  [⟨24,208,4521,8280,301313225253,1,1⟩],
  [⟨24,208,4587,8280,308640220656,1,1⟩],
  [⟨25,208,4653,8280,316055843189,1,1⟩],
  [⟨25,208,4719,8280,323559825441,1,1⟩]]
theorem home67_ok : scanChunk lastSix false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,208,4785,8280,331151892782,1,1⟩],
  [⟨26,208,4851,8280,338831763661,1,1⟩],
  [⟨26,208,4917,8280,346599149890,1,1⟩],
  [⟨26,208,4983,8280,354453756908,1,1⟩],
  [⟨27,208,5049,8280,362395284022,1,1⟩],
  [⟨27,208,5115,8280,370423424636,1,1⟩],
  [⟨27,208,5181,8280,378537866465,1,1⟩],
  [⟨28,208,5247,8280,386738291731,1,1⟩]]
theorem home75_ok : scanChunk lastSix false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,208,5313,8280,395024377347,5,1⟩],
  [⟨28,208,5379,8280,403395795092,5,1⟩],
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
  [⟨14,50,520,1960,920483540,4,1⟩,⟨51,214,2000,8520,3445496950,1,1⟩],
  [⟨9,86,320,3400,1695971273,4,1⟩,⟨87,214,3440,8520,4820921250,1,1⟩],
  [⟨3,44,165,1720,1833402876,4,1⟩,⟨45,214,1760,8520,6202534386,1,1⟩],
  [⟨2,170,231,6760,4457251949,4,1⟩,⟨171,214,6800,8520,7597499357,1,1⟩],
  [⟨3,214,297,8520,5971869632,4,1⟩],
  [⟨3,214,363,8520,6953100906,4,4⟩],
  [⟨3,214,429,8520,14042799010,4,1⟩],
  [⟨4,214,495,8520,15804243808,1,1⟩]]
theorem home3_ok : scanChunk lastLow false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,214,561,8520,17606002548,1,1⟩],
  [⟨4,214,627,8520,19451987852,1,1⟩],
  [⟨5,214,693,8520,21345887073,1,1⟩],
  [⟨5,214,759,8520,23291168373,1,1⟩],
  [⟨5,214,825,8520,27751847823,1,1⟩],
  [⟨6,214,891,8520,29981655235,1,1⟩],
  [⟨6,214,957,8520,32272878602,1,1⟩],
  [⟨6,214,1023,8520,34628283032,1,1⟩]]
theorem home11_ok : scanChunk lastLow false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,214,1089,8520,37050445639,1,1⟩],
  [⟨7,214,1155,8520,39541761885,1,1⟩],
  [⟨7,214,1221,8520,42104452564,1,1⟩],
  [⟨8,214,1287,8520,44740571298,1,1⟩],
  [⟨8,214,1353,8520,47452012411,4,1⟩],
  [⟨8,214,1419,8520,50240519033,4,1⟩],
  [⟨9,214,1485,8520,53107691311,4,1⟩],
  [⟨9,214,1551,8520,56054994625,4,1⟩]]
theorem home19_ok : scanChunk lastLow false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,214,1617,8520,59083767702,4,1⟩],
  [⟨10,214,1683,8520,62195230558,4,1⟩],
  [⟨10,214,1749,8520,65390492205,4,1⟩],
  [⟨10,214,1815,8520,73597592700,4,1⟩],
  [⟨11,214,1881,8520,77150081194,4,1⟩],
  [⟨11,214,1947,8520,80791508933,4,1⟩],
  [⟨11,214,2013,8520,84522703206,4,1⟩],
  [⟨12,214,2079,8520,88344409778,4,1⟩]]
theorem home27_ok : scanChunk lastLow false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,214,2145,8520,92257298512,4,1⟩],
  [⟨12,214,2211,8520,96261968665,4,1⟩],
  [⟨13,214,2277,8520,100358953863,4,1⟩],
  [⟨13,214,2343,8520,104548726760,4,1⟩],
  [⟨13,214,2409,8520,108831703393,4,1⟩],
  [⟨14,214,2475,8520,113208247248,4,1⟩],
  [⟨14,214,2541,8520,117678673036,4,1⟩],
  [⟨14,214,2607,8520,122243250207,4,1⟩]]
theorem home35_ok : scanChunk lastLow false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,214,2673,8520,126902206209,4,1⟩],
  [⟨15,214,2739,8520,131655729511,4,1⟩],
  [⟨15,214,2805,8520,136503972394,4,1⟩],
  [⟨16,214,2871,8520,141447053542,4,1⟩],
  [⟨16,214,2937,8520,146485060430,4,1⟩],
  [⟨16,214,3003,8520,151618051530,4,1⟩],
  [⟨17,214,3069,8520,156846058350,4,1⟩],
  [⟨17,214,3135,8520,162169087315,5,1⟩]]
theorem home43_ok : scanChunk lastLow false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,214,3201,8520,171820388158,5,1⟩],
  [⟨18,214,3267,8520,177444500543,5,1⟩],
  [⟨18,214,3333,8520,183165045551,5,1⟩],
  [⟨18,214,3399,8520,188981955393,5,1⟩],
  [⟨19,214,3465,8520,194895143721,5,1⟩],
  [⟨19,214,3531,8520,200904506830,5,1⟩],
  [⟨19,214,3597,8520,207009924763,5,1⟩],
  [⟨20,214,3663,8520,213211262336,5,1⟩]]
theorem home51_ok : scanChunk lastLow false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,214,3729,8520,219508370082,5,1⟩],
  [⟨20,214,3795,8520,225901085122,5,1⟩],
  [⟨21,214,3861,8520,232389231969,5,1⟩],
  [⟨21,214,3927,8520,238972623273,5,1⟩],
  [⟨21,214,3993,8520,245651060510,5,1⟩],
  [⟨22,214,4059,8520,252424334610,5,1⟩],
  [⟨22,214,4125,8520,259292226550,5,1⟩],
  [⟨22,214,4191,8520,266254507892,5,1⟩]]
theorem home59_ok : scanChunk lastLow false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,214,4257,8520,273310941286,5,1⟩],
  [⟨23,214,4323,8520,280461280932,6,1⟩],
  [⟨23,214,4389,8520,287705273011,6,1⟩],
  [⟨24,214,4455,8520,295042656080,6,1⟩],
  [⟨24,214,4521,8520,302473161439,6,1⟩],
  [⟨24,214,4587,8520,309996513474,6,1⟩],
  [⟨25,214,4653,8520,317612429965,6,1⟩],
  [⟨25,214,4719,8520,325320622385,6,1⟩]]
theorem home67_ok : scanChunk lastLow false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,214,4785,8520,333120796166,6,1⟩],
  [⟨26,214,4851,8520,341012650952,6,1⟩],
  [⟨26,214,4917,8520,348995880826,6,1⟩],
  [⟨26,214,4983,8520,357070174530,6,1⟩],
  [⟨27,214,5049,8520,365235215664,6,1⟩],
  [⟨27,214,5115,8520,373490682866,7,1⟩],
  [⟨27,214,5181,8520,381836249991,7,1⟩],
  [⟨28,214,5247,8520,390271586263,7,1⟩]]
theorem home75_ok : scanChunk lastLow false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,214,5313,8520,398796356426,7,1⟩],
  [⟨28,214,5379,8520,407410220883,7,1⟩],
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
