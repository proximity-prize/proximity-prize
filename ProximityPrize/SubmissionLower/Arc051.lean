import ProximityPrize.SubmissionLower.Arc033
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastLow : Trial := ⟨185,15,6,14,[8, 2]⟩
namespace PasslastLow
theorem projection_ok : checkProjection lastLow = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,191,4785,7600,257810713843,10,12⟩],
  [⟨26,191,4851,7600,263997809380,11,12⟩],
  [⟨26,191,4917,7600,270255509743,11,12⟩],
  [⟨26,191,4983,7600,276583502359,11,12⟩],
  [⟨27,191,5049,7600,282981470783,12,12⟩],
  [⟨27,191,5115,7600,289449094797,12,12⟩],
  [⟨27,191,5181,7600,295986050506,12,12⟩],
  [⟨28,191,5247,7600,302592010421,12,12⟩]]
theorem home72_ok : scanChunk lastLow false 83 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,191,4191,7600,205353566345,8,12⟩],
  [⟨23,191,4257,7600,210891855611,8,12⟩],
  [⟨23,191,4323,7600,216503366492,8,12⟩],
  [⟨23,191,4389,7600,222187827668,9,12⟩],
  [⟨24,191,4455,7600,227944962508,9,12⟩],
  [⟨24,191,4521,7600,233774489287,9,12⟩],
  [⟨24,191,4587,7600,239676121387,9,12⟩],
  [⟨25,191,4653,7600,245649567484,10,12⟩],
  [⟨25,191,4719,7600,251694531717,10,12⟩]]
theorem home63_ok : scanChunk lastLow false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,191,3597,7600,158845726468,6,12⟩],
  [⟨20,191,3663,7600,163713825300,6,12⟩],
  [⟨20,191,3729,7600,168657301176,6,12⟩],
  [⟨20,191,3795,7600,173675944340,7,12⟩],
  [⟨21,191,3861,7600,178769536621,7,12⟩],
  [⟨21,191,3927,7600,183937851908,7,12⟩],
  [⟨21,191,3993,7600,189180656581,7,12⟩],
  [⟨22,191,4059,7600,194497709920,8,12⟩],
  [⟨22,191,4125,7600,199888764462,8,12⟩]]
theorem home54_ok : scanChunk lastLow false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,191,3003,7600,118454487866,5,12⟩],
  [⟨17,191,3069,7600,122636442816,5,12⟩],
  [⟨17,191,3135,7600,126895179987,5,12⟩],
  [⟨17,191,3201,7600,131230595582,5,12⟩],
  [⟨18,191,3267,7600,135642570543,6,12⟩],
  [⟨18,191,3333,7600,140130971608,6,12⟩],
  [⟨18,191,3399,7600,144695652278,6,12⟩],
  [⟨19,191,3465,7600,149336453705,6,12⟩],
  [⟨19,191,3531,7600,154053205498,6,12⟩]]
theorem home45_ok : scanChunk lastLow false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,191,2409,7600,84279966088,5,11⟩],
  [⟨14,191,2475,7600,87769399242,5,12⟩],
  [⟨14,191,2541,7600,91335629422,5,12⟩],
  [⟨14,191,2607,7600,94978757877,5,12⟩],
  [⟨15,191,2673,7600,98698855245,5,12⟩],
  [⟨15,191,2739,7600,102495963919,5,12⟩],
  [⟨15,191,2805,7600,106370100230,5,12⟩],
  [⟨16,191,2871,7600,110321256429,5,12⟩],
  [⟨16,191,2937,7600,114349402509,5,12⟩]]
theorem home36_ok : scanChunk lastLow false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,191,1815,7600,56295296154,5,8⟩],
  [⟨11,191,1881,7600,59104652699,5,8⟩],
  [⟨11,191,1947,7600,61988002530,5,9⟩],
  [⟨11,191,2013,7600,64945871517,5,9⟩],
  [⟨12,191,2079,7600,67978721469,5,9⟩],
  [⟨12,191,2145,7600,71086955143,5,10⟩],
  [⟨12,191,2211,7600,74270920897,5,10⟩],
  [⟨13,191,2277,7600,77530916979,5,10⟩],
  [⟨13,191,2343,7600,80867195501,5,11⟩]]
theorem home27_ok : scanChunk lastLow false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,191,1221,7600,34214707720,5,5⟩],
  [⟨8,191,1287,7600,36395331219,5,6⟩],
  [⟨8,191,1353,7600,38641317114,5,6⟩],
  [⟨8,191,1419,7600,40954055623,5,6⟩],
  [⟨9,191,1485,7600,43334811184,5,6⟩],
  [⟨9,191,1551,7600,45784730554,5,7⟩],
  [⟨9,191,1617,7600,48304850697,5,7⟩],
  [⟨10,191,1683,7600,50896106403,5,7⟩],
  [⟨10,191,1749,7600,53559337573,5,8⟩]]
theorem home18_ok : scanChunk lastLow false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,191,627,7600,17228327539,5,5⟩],
  [⟨5,191,693,7600,18907983517,5,5⟩],
  [⟨5,191,759,7600,20633521364,5,5⟩],
  [⟨5,191,825,7600,22407809951,5,5⟩],
  [⟨6,191,891,7600,24233528204,5,5⟩],
  [⟨6,191,957,7600,26113169978,5,5⟩],
  [⟨6,191,1023,7600,28049049685,5,5⟩],
  [⟨7,191,1089,7600,30043308694,5,5⟩],
  [⟨7,191,1155,7600,32097922383,5,5⟩]]
theorem home9_ok : scanChunk lastLow false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨9,31,320,1200,684499198,5,5⟩,⟨32,191,1240,7600,3036378241,5,5⟩],
  [⟨3,8,99,280,562282970,5,5⟩,⟨9,191,320,7600,2409032738,5,5⟩],
  [⟨2,96,165,3800,2593291871,5,5⟩,⟨97,191,3840,7600,5467235628,5,5⟩],
  [⟨2,96,231,3800,5594404342,5,5⟩,⟨97,191,3840,7600,6697543844,5,5⟩],
  [⟨3,191,297,7600,9403958737,5,5⟩],
  [⟨3,191,363,7600,10904242992,5,5⟩],
  [⟨3,191,429,7600,12433021194,5,5⟩],
  [⟨4,191,495,7600,13994210172,5,5⟩],
  [⟨4,191,561,7600,15591490313,5,5⟩]]
theorem home0_ok : scanChunk lastLow false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far36 : List (List Window) := [
  [⟨13,95,2409,3760,38998364051,5,6⟩],
  [⟨14,95,2475,3760,40372292557,5,6⟩],
  [⟨14,95,2541,3760,41767763573,5,7⟩]]
theorem far36_ok : scanChunk lastLow true 42 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,95,1815,3760,1,0,0⟩],
  [⟨11,95,1881,3760,1,0,0⟩],
  [⟨11,95,1947,3760,1,0,0⟩],
  [⟨11,95,2013,3760,1,0,0⟩],
  [⟨12,95,2079,3760,1,0,0⟩],
  [⟨12,95,2145,3760,1,0,0⟩],
  [⟨12,95,2211,3760,1,0,0⟩],
  [⟨13,95,2277,3760,1,0,0⟩],
  [⟨13,95,2343,3760,1,0,0⟩]]
theorem far27_ok : scanChunk lastLow true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,95,1221,3760,1,0,0⟩],
  [⟨8,95,1287,3760,1,0,0⟩],
  [⟨8,95,1353,3760,1,0,0⟩],
  [⟨8,95,1419,3760,1,0,0⟩],
  [⟨9,95,1485,3760,1,0,0⟩],
  [⟨9,95,1551,3760,1,0,0⟩],
  [⟨9,95,1617,3760,1,0,0⟩],
  [⟨10,95,1683,3760,1,0,0⟩],
  [⟨10,95,1749,3760,1,0,0⟩]]
theorem far18_ok : scanChunk lastLow true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,95,627,3760,1,0,0⟩],
  [⟨5,95,693,3760,1,0,0⟩],
  [⟨5,95,759,3760,1,0,0⟩],
  [⟨5,95,825,3760,1,0,0⟩],
  [⟨6,95,891,3760,1,0,0⟩],
  [⟨6,95,957,3760,1,0,0⟩],
  [⟨6,95,1023,3760,1,0,0⟩],
  [⟨7,95,1089,3760,1,0,0⟩],
  [⟨7,95,1155,3760,1,0,0⟩]]
theorem far9_ok : scanChunk lastLow true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,95,33,3760,1,0,0⟩],
  [⟨2,95,99,3760,1,0,0⟩],
  [⟨2,95,165,3760,1,0,0⟩],
  [⟨2,95,231,3760,1,0,0⟩],
  [⟨3,95,297,3760,1,0,0⟩],
  [⟨3,95,363,3760,1,0,0⟩],
  [⟨3,95,429,3760,1,0,0⟩],
  [⟨4,95,495,3760,1,0,0⟩],
  [⟨4,95,561,3760,1,0,0⟩]]
theorem far0_ok : scanChunk lastLow true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++(far36++[])))))
theorem coverage : scans lastLow home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin far27_ok (scanJoin (M:=[]) far36_ok (by decide +kernel))))))⟩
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
