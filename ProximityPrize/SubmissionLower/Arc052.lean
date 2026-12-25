import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastHigh : Trial := ⟨185,7,9,29,[]⟩
namespace PasslastHigh
theorem projection_ok : checkProjection lastHigh = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,190,4785,7560,257183040564,10,12⟩]]
theorem home72_ok : scanChunk lastHigh false 76 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,190,4191,7560,204850781853,8,12⟩],
  [⟨23,190,4257,7560,210375815399,8,12⟩],
  [⟨23,190,4323,7560,215973914051,8,12⟩],
  [⟨23,190,4389,7560,221644807109,9,12⟩],
  [⟨24,190,4455,7560,227388218520,9,12⟩],
  [⟨24,190,4521,7560,233203867099,9,12⟩],
  [⟨24,190,4587,7560,239091466730,10,12⟩],
  [⟨25,190,4653,7560,245050726550,10,12⟩],
  [⟨25,190,4719,7560,251081351116,10,12⟩]]
theorem home63_ok : scanChunk lastHigh false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,190,3597,7560,158455080726,6,12⟩],
  [⟨20,190,3663,7560,163311366133,6,12⟩],
  [⟨20,190,3729,7560,168242864928,7,12⟩],
  [⟨20,190,3795,7560,173249368279,7,12⟩],
  [⟨21,190,3861,7560,178330658908,7,12⟩],
  [⟨21,190,3927,7560,183486511567,7,12⟩],
  [⟨21,190,3993,7560,188716693468,7,12⟩],
  [⟨22,190,4059,7560,194020964688,8,12⟩],
  [⟨22,190,4125,7560,199399078528,8,12⟩]]
theorem home54_ok : scanChunk lastHigh false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,190,3003,7560,118162633383,5,12⟩],
  [⟨17,190,3069,7560,122334293455,5,12⟩],
  [⟨17,190,3135,7560,126582562730,5,12⟩],
  [⟨17,190,3201,7560,130907338518,5,12⟩],
  [⟨18,190,3267,7560,135308502857,6,12⟩],
  [⟨18,190,3333,7560,139785923567,6,12⟩],
  [⟨18,190,3399,7560,144339455218,6,12⟩],
  [⟨19,190,3465,7560,148968940007,6,12⟩],
  [⟨19,190,3531,7560,153674208572,6,12⟩]]
theorem home45_ok : scanChunk lastHigh false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,190,2409,7560,84072797284,5,11⟩],
  [⟨14,190,2475,7560,87553542130,5,12⟩],
  [⟨14,190,2541,7560,91110901289,5,12⟩],
  [⟨14,190,2607,7560,94744976997,5,12⟩],
  [⟨15,190,2673,7560,98455840913,5,12⟩],
  [⟨15,190,2739,7560,102243536488,5,12⟩],
  [⟨15,190,2805,7560,106108081131,5,12⟩],
  [⟨16,190,2871,7560,110049468193,5,12⟩],
  [⟨16,190,2937,7560,114067668773,5,12⟩]]
theorem home36_ok : scanChunk lastHigh false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,190,1815,7560,56157971142,5,8⟩],
  [⟨11,190,1881,7560,58960316035,5,8⟩],
  [⟨11,190,1947,7560,61836466353,5,8⟩],
  [⟨11,190,2013,7560,64786948026,5,9⟩],
  [⟨12,190,2079,7560,67812223093,5,9⟩],
  [⟨12,190,2145,7560,70912694693,5,10⟩],
  [⟨12,190,2211,7560,74088711694,5,10⟩],
  [⟨13,190,2277,7560,77340572971,5,10⟩],
  [⟨13,190,2343,7560,80668531357,5,11⟩]]
theorem home27_ok : scanChunk lastHigh false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,190,1221,7560,34132143342,5,5⟩],
  [⟨8,190,1287,7560,36307406749,5,6⟩],
  [⟨8,190,1353,7560,38547856559,5,6⟩],
  [⟨8,190,1419,7560,40854880155,5,6⟩],
  [⟨9,190,1485,7560,43229739609,5,6⟩],
  [⟨9,190,1551,7560,45673579739,5,7⟩],
  [⟨9,190,1617,7560,48187435965,5,7⟩],
  [⟨10,190,1683,7560,50772241876,5,7⟩],
  [⟨10,190,1749,7560,53428836488,5,8⟩]]
theorem home18_ok : scanChunk lastHigh false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,190,627,7560,17186845510,5,5⟩],
  [⟨5,190,693,7560,18862496961,5,5⟩],
  [⟨5,190,759,7560,20583908632,5,5⟩],
  [⟨5,190,825,7560,22353940274,5,5⟩],
  [⟨6,190,891,7560,24175262552,5,5⟩],
  [⟨6,190,957,7560,26050361886,5,5⟩],
  [⟨6,190,1023,7560,27981546046,5,5⟩],
  [⟨7,190,1089,7560,29970950508,5,5⟩],
  [⟨7,190,1155,7560,32020545460,5,5⟩]]
theorem home9_ok : scanChunk lastHigh false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,3,33,80,218385829,1,1⟩,⟨4,27,120,1040,635903334,5,1⟩,⟨28,190,1080,7560,3019057129,5,5⟩],
  [⟨2,49,99,1920,1435304358,5,5⟩,⟨50,190,1960,7560,4224797756,5,5⟩],
  [⟨2,96,165,3800,2595124336,5,5⟩,⟨97,190,3840,7560,5436217312,5,5⟩],
  [⟨2,190,231,7560,4507889531,5,5⟩],
  [⟨3,190,297,7560,9381056996,5,5⟩],
  [⟨3,190,363,7560,10877776443,5,5⟩],
  [⟨3,190,429,7560,12402927486,5,5⟩],
  [⟨4,190,495,7560,13960413193,5,5⟩],
  [⟨4,190,561,7560,15553901173,5,5⟩]]
theorem home0_ok : scanChunk lastHigh false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far27 : List (List Window) := [
  [⟨10,95,1815,3760,1,0,0⟩],
  [⟨11,95,1881,3760,1,0,0⟩],
  [⟨11,95,1947,3760,1,0,0⟩],
  [⟨11,95,2013,3760,1,0,0⟩],
  [⟨12,95,2079,3760,1,0,0⟩],
  [⟨12,95,2145,3760,1,0,0⟩],
  [⟨12,95,2211,3760,1,0,0⟩],
  [⟨13,95,2277,3760,1,0,0⟩]]
theorem far27_ok : scanChunk lastHigh true 38 30 far27 = true := by decide +kernel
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
theorem far18_ok : scanChunk lastHigh true 30 21 far18 = true := by decide +kernel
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
theorem far9_ok : scanChunk lastHigh true 21 12 far9 = true := by decide +kernel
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
theorem far0_ok : scanChunk lastHigh true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++[]))))
theorem coverage : scans lastHigh home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin (M:=[]) far27_ok (by decide +kernel)))))⟩
theorem valid : lastHigh.Checked := by
  have h := coverage
  let W := lastHigh
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasslastHigh
def lastMiddle : Trial := ⟨189,10,8,21,[3]⟩
namespace PasslastMiddle
theorem projection_ok : checkProjection lastMiddle = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,187,4785,7440,253719478147,10,12⟩],
  [⟨26,187,4851,7440,259785413617,11,12⟩]]
theorem home72_ok : scanChunk lastMiddle false 77 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,187,4191,7440,202275695181,8,12⟩],
  [⟨23,187,4257,7440,207708243420,8,12⟩],
  [⟨23,187,4323,7440,213212297880,8,12⟩],
  [⟨23,187,4389,7440,218787588238,9,12⟩],
  [⟨24,187,4455,7440,224433838660,9,12⟩],
  [⟨24,187,4521,7440,230150768016,9,12⟩],
  [⟨24,187,4587,7440,235938090095,9,12⟩],
  [⟨25,187,4653,7440,241795513789,10,12⟩],
  [⟨25,187,4719,7440,247722743270,10,12⟩]]
theorem home63_ok : scanChunk lastMiddle false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,187,3597,7440,156642059429,6,12⟩],
  [⟨20,187,3663,7440,161419937005,6,12⟩],
  [⟨20,187,3729,7440,166271457154,6,12⟩],
  [⟨20,187,3795,7440,171196413216,7,12⟩],
  [⟨21,187,3861,7440,176194589856,7,12⟩],
  [⟨21,187,3927,7440,181265763543,7,12⟩],
  [⟨21,187,3993,7440,186409702995,7,12⟩],
  [⟨22,187,4059,7440,191626169587,8,12⟩],
  [⟨22,187,4125,7440,196914917724,8,12⟩]]
theorem home54_ok : scanChunk lastMiddle false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,187,3003,7440,116984112388,5,12⟩],
  [⟨17,187,3069,7440,121091642009,5,12⟩],
  [⟨17,187,3135,7440,125274178667,5,12⟩],
  [⟨17,187,3201,7440,129531624308,5,12⟩],
  [⟨18,187,3267,7440,133863865299,6,12⟩],
  [⟨18,187,3333,7440,138270773489,6,12⟩],
  [⟨18,187,3399,7440,142752207187,6,12⟩],
  [⟨19,187,3465,7440,147308012046,6,12⟩],
  [⟨19,187,3531,7440,151938021884,6,12⟩]]
theorem home45_ok : scanChunk lastMiddle false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,187,2409,7440,83398433004,5,11⟩],
  [⟨14,187,2475,7440,86829727054,5,11⟩],
  [⟨14,187,2541,7440,90335977568,5,12⟩],
  [⟨14,187,2607,7440,93917294140,5,12⟩],
  [⟨15,187,2673,7440,97573755524,5,12⟩],
  [⟨15,187,2739,7440,101305411990,5,12⟩],
  [⟨15,187,2805,7440,105112287464,5,12⟩],
  [⟨16,187,2871,7440,108994381508,5,12⟩],
  [⟨16,187,2937,7440,112951671120,5,12⟩]]
theorem home36_ok : scanChunk lastMiddle false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,187,1815,7440,55852776121,5,8⟩],
  [⟨11,187,1881,7440,58620940983,5,8⟩],
  [⟨11,187,1947,7440,61461184297,5,8⟩],
  [⟨11,187,2013,7440,64374038875,5,9⟩],
  [⟨12,187,2079,7440,67359974130,5,9⟩],
  [⟨12,187,2145,7440,70419400907,5,9⟩],
  [⟨12,187,2211,7440,73552675978,5,10⟩],
  [⟨13,187,2277,7440,76760106214,5,10⟩],
  [⟨13,187,2343,7440,80041952441,5,11⟩]]
theorem home27_ok : scanChunk lastMiddle false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,187,1221,7440,34056255416,5,5⟩],
  [⟨8,187,1287,7440,36212992643,5,6⟩],
  [⟨8,187,1353,7440,38433191122,5,6⟩],
  [⟨8,187,1419,7440,40718228184,5,6⟩],
  [⟨9,187,1485,7440,43069359320,5,6⟩],
  [⟨9,187,1551,7440,45487725742,5,6⟩],
  [⟨9,187,1617,7440,47974361779,5,7⟩],
  [⟨10,187,1683,7440,50530202042,5,7⟩],
  [⟨10,187,1749,7440,53156088313,5,7⟩]]
theorem home18_ok : scanChunk lastMiddle false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,187,627,7440,17204179285,5,5⟩],
  [⟨5,187,693,7440,18875518466,5,5⟩],
  [⟨5,187,759,7440,20591236036,5,5⟩],
  [⟨5,187,825,7440,22354123911,5,5⟩],
  [⟨6,187,891,7440,24166793641,5,5⟩],
  [⟨6,187,957,7440,26031680767,5,5⟩],
  [⟨6,187,1023,7440,27951049867,5,5⟩],
  [⟨7,187,1089,7440,29927000306,5,5⟩],
  [⟨7,187,1155,7440,31961472620,5,5⟩]]
theorem home9_ok : scanChunk lastMiddle false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨4,15,120,560,473088448,5,1⟩,⟨16,187,600,7440,1714877639,5,5⟩],
  [⟨2,48,99,1880,1435637004,5,5⟩,⟨49,187,1920,7440,4235948806,5,5⟩],
  [⟨2,94,165,3720,2595004723,5,5⟩,⟨95,187,3760,7440,5450073028,5,5⟩],
  [⟨2,187,231,7440,7927725863,5,5⟩],
  [⟨3,187,297,7440,9402243076,5,5⟩],
  [⟨3,187,363,7440,10900219391,5,5⟩],
  [⟨3,187,429,7440,12425722938,5,5⟩],
  [⟨4,187,495,7440,13982543003,5,5⟩],
  [⟨4,187,561,7440,15574242302,5,5⟩]]
theorem home0_ok : scanChunk lastMiddle false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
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
theorem far27_ok : scanChunk lastMiddle true 39 30 far27 = true := by decide +kernel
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
theorem far18_ok : scanChunk lastMiddle true 30 21 far18 = true := by decide +kernel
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
theorem far9_ok : scanChunk lastMiddle true 21 12 far9 = true := by decide +kernel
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
theorem far0_ok : scanChunk lastMiddle true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++[]))))
theorem coverage : scans lastMiddle home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin (M:=[]) far27_ok (by decide +kernel)))))⟩
theorem valid : lastMiddle.Checked := by
  have h := coverage
  let W := lastMiddle
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasslastMiddle

end Aster71.Tests
end
