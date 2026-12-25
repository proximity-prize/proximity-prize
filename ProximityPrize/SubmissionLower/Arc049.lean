import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def afterThree : Trial := ⟨287,10,3,3,[22, 19, 16, 12, 7]⟩
namespace PassafterThree
theorem projection_ok : checkProjection afterThree = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,188,4785,7480,264905827882,8,12⟩],
  [⟨26,188,4851,7480,271006299668,8,12⟩],
  [⟨26,188,4917,7480,277174658721,8,12⟩],
  [⟨26,188,4983,7480,283410622465,9,12⟩],
  [⟨27,188,5049,7480,289713902932,9,12⟩],
  [⟨27,188,5115,7480,296084206941,9,12⟩],
  [⟨27,188,5181,7480,302521236259,9,12⟩],
  [⟨28,188,5247,7480,309024687764,10,1⟩]]
theorem home72_ok : scanChunk afterThree false 83 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,188,4191,7480,213100189458,6,12⟩],
  [⟨23,188,4257,7480,218577957653,6,12⟩],
  [⟨23,188,4323,7480,224125876533,7,12⟩],
  [⟨23,188,4389,7480,229743722701,7,12⟩],
  [⟨24,188,4455,7480,235431265016,7,12⟩],
  [⟨24,188,4521,7480,241188264932,7,12⟩],
  [⟨24,188,4587,7480,247014476822,7,12⟩],
  [⟨25,188,4653,7480,252909648271,8,12⟩],
  [⟨25,188,4719,7480,258873520351,8,12⟩]]
theorem home63_ok : scanChunk afterThree false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,188,3597,7480,166989557356,5,12⟩],
  [⟨20,188,3663,7480,171827400936,5,12⟩],
  [⟨20,188,3729,7480,176736986250,5,12⟩],
  [⟨20,188,3795,7480,181718179992,6,12⟩],
  [⟨21,188,3861,7480,186770836603,6,12⟩],
  [⟨21,188,3927,7480,191894798928,6,12⟩],
  [⟨21,188,3993,7480,197089898825,6,12⟩],
  [⟨22,188,4059,7480,202355957740,6,12⟩],
  [⟨22,188,4125,7480,207692787229,6,12⟩]]
theorem home54_ok : scanChunk afterThree false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,188,3003,7480,126692264129,5,11⟩],
  [⟨17,188,3069,7480,130880851304,5,12⟩],
  [⟨17,188,3135,7480,135141692380,5,12⟩],
  [⟨17,188,3201,7480,139474803418,5,12⟩],
  [⟨18,188,3267,7480,143880179588,5,12⟩],
  [⟨18,188,3333,7480,148357796430,5,12⟩],
  [⟨18,188,3399,7480,152907611016,5,12⟩],
  [⟨19,188,3465,7480,157529563044,5,12⟩],
  [⟨19,188,3531,7480,162223575851,5,12⟩]]
theorem home45_ok : scanChunk afterThree false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,188,2409,7480,92231507080,5,9⟩],
  [⟨14,188,2475,7480,95774726829,5,9⟩],
  [⟨14,188,2541,7480,99388859158,5,9⟩],
  [⟨14,188,2607,7480,103074181579,5,9⟩],
  [⟨15,188,2673,7480,106830934607,5,10⟩],
  [⟨15,188,2739,7480,110659324047,5,10⟩],
  [⟨15,188,2805,7480,114559523152,5,10⟩],
  [⟨16,188,2871,7480,118531674634,5,11⟩],
  [⟨16,188,2937,7480,122575892563,5,11⟩]]
theorem home36_ok : scanChunk afterThree false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,188,1815,7480,63466096578,5,6⟩],
  [⟨11,188,1881,7480,66391021975,5,6⟩],
  [⟨11,188,1947,7480,69382245239,5,7⟩],
  [⟨11,188,2013,7480,72440504803,5,7⟩],
  [⟨12,188,2079,7480,75566474676,5,7⟩],
  [⟨12,188,2145,7480,78760768089,5,8⟩],
  [⟨12,188,2211,7480,82023941013,5,8⟩],
  [⟨13,188,2277,7480,85356495515,5,8⟩],
  [⟨13,188,2343,7480,88758882964,5,8⟩]]
theorem home27_ok : scanChunk afterThree false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,188,1221,7480,39966402858,5,5⟩],
  [⟨8,188,1287,7480,42340453928,5,5⟩],
  [⟨8,188,1353,7480,44770604801,5,5⟩],
  [⟨8,188,1419,7480,47258353275,5,5⟩],
  [⟨9,188,1485,7480,49805096508,5,5⟩],
  [⟨9,188,1551,7480,52412134984,5,6⟩],
  [⟨9,188,1617,7480,55080676581,5,6⟩],
  [⟨10,188,1683,7480,57811840698,5,6⟩],
  [⟨10,188,1749,7480,60606662405,5,6⟩]]
theorem home18_ok : scanChunk afterThree false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,188,627,7480,20823029851,5,5⟩],
  [⟨5,188,693,7480,22777863318,5,5⟩],
  [⟨5,188,759,7480,24770248796,5,5⟩],
  [⟨5,188,825,7480,26802728013,5,5⟩],
  [⟨6,188,891,7480,28877717806,5,5⟩],
  [⟨6,188,957,7480,30997511901,5,5⟩],
  [⟨6,188,1023,7480,33164282681,5,5⟩],
  [⟨7,188,1089,7480,35380083172,5,5⟩],
  [⟨7,188,1155,7480,37646849360,5,5⟩]]
theorem home9_ok : scanChunk afterThree false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨23,43,880,1680,1007249317,5,5⟩,⟨44,188,1720,7480,3750040808,5,5⟩],
  [⟨20,62,760,2440,1698206531,5,5⟩,⟨63,188,2480,7480,5244330264,5,5⟩],
  [⟨17,59,640,2320,2129833959,5,5⟩,⟨60,188,2360,7480,6741250436,5,5⟩],
  [⟨13,56,480,2200,2537881081,5,5⟩,⟨57,188,2240,7480,8247038471,5,5⟩],
  [⟨8,53,297,2080,3444873120,5,5⟩,⟨54,188,2120,7480,9765804566,5,5⟩],
  [⟨3,49,363,1920,3828845516,5,5⟩,⟨50,188,1960,7480,11300900221,5,5⟩],
  [⟨3,188,429,7480,15156490755,5,5⟩],
  [⟨4,188,495,7480,17015212425,5,5⟩],
  [⟨4,188,561,7480,18903079494,5,5⟩]]
theorem home0_ok : scanChunk afterThree false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far36 : List (List Window) := [
  [⟨13,94,2409,3720,1,0,0⟩],
  [⟨14,94,2475,3720,1,0,0⟩],
  [⟨14,94,2541,3720,1,0,0⟩]]
theorem far36_ok : scanChunk afterThree true 42 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,94,1815,3720,1,0,0⟩],
  [⟨11,94,1881,3720,1,0,0⟩],
  [⟨11,94,1947,3720,1,0,0⟩],
  [⟨11,94,2013,3720,1,0,0⟩],
  [⟨12,94,2079,3720,1,0,0⟩],
  [⟨12,94,2145,3720,1,0,0⟩],
  [⟨12,94,2211,3720,1,0,0⟩],
  [⟨13,94,2277,3720,1,0,0⟩],
  [⟨13,94,2343,3720,1,0,0⟩]]
theorem far27_ok : scanChunk afterThree true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,94,1221,3720,1,0,0⟩],
  [⟨8,94,1287,3720,1,0,0⟩],
  [⟨8,94,1353,3720,1,0,0⟩],
  [⟨8,94,1419,3720,1,0,0⟩],
  [⟨9,94,1485,3720,1,0,0⟩],
  [⟨9,94,1551,3720,1,0,0⟩],
  [⟨9,94,1617,3720,1,0,0⟩],
  [⟨10,94,1683,3720,1,0,0⟩],
  [⟨10,94,1749,3720,1,0,0⟩]]
theorem far18_ok : scanChunk afterThree true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,94,627,3720,1,0,0⟩],
  [⟨5,94,693,3720,1,0,0⟩],
  [⟨5,94,759,3720,1,0,0⟩],
  [⟨5,94,825,3720,1,0,0⟩],
  [⟨6,94,891,3720,1,0,0⟩],
  [⟨6,94,957,3720,1,0,0⟩],
  [⟨6,94,1023,3720,1,0,0⟩],
  [⟨7,94,1089,3720,1,0,0⟩],
  [⟨7,94,1155,3720,1,0,0⟩]]
theorem far9_ok : scanChunk afterThree true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,94,33,3720,1,0,0⟩],
  [⟨2,94,99,3720,1,0,0⟩],
  [⟨2,94,165,3720,1,0,0⟩],
  [⟨2,94,231,3720,1,0,0⟩],
  [⟨3,94,297,3720,1,0,0⟩],
  [⟨3,94,363,3720,1,0,0⟩],
  [⟨3,94,429,3720,1,0,0⟩],
  [⟨4,94,495,3720,1,0,0⟩],
  [⟨4,94,561,3720,1,0,0⟩]]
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
