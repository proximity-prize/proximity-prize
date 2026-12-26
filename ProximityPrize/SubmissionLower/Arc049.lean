import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def afterThree : Trial := ⟨2700,10,3,3,[24, 22, 19, 15, 10, 4]⟩
namespace PassafterThree
theorem projection_ok : checkProjection afterThree = true := by decide +kernel
def home81 : List (List Window) := [
  [⟨28,199,5379,7920,393347403260,9,1⟩],
  [⟨29,199,5445,7920,401464956677,9,1⟩],
  [⟨29,199,5511,7920,409662295438,9,1⟩],
  [⟨29,199,5577,7920,417939076389,9,1⟩]]
theorem home81_ok : scanChunk afterThree false 88 84 home81 = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,199,4785,7920,323933653926,7,12⟩],
  [⟨26,199,4851,7920,331318619200,7,12⟩],
  [⟨26,199,4917,7920,338786201115,8,12⟩],
  [⟨26,199,4983,7920,346336110314,8,12⟩],
  [⟨27,199,5049,7920,353968050606,8,12⟩],
  [⟨27,199,5115,7920,361681719211,8,12⟩],
  [⟨27,199,5181,7920,369476806996,8,12⟩],
  [⟨28,199,5247,7920,377352998692,8,12⟩],
  [⟨28,199,5313,7920,385309973094,9,12⟩]]
theorem home72_ok : scanChunk afterThree false 84 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,199,4191,7920,261230697189,6,12⟩],
  [⟨23,199,4257,7920,267860367822,6,12⟩],
  [⟨23,199,4323,7920,274574900834,6,12⟩],
  [⟨23,199,4389,7920,281374082939,6,12⟩],
  [⟨24,199,4455,7920,288257690822,6,12⟩],
  [⟨24,199,4521,7920,295225491593,6,12⟩],
  [⟨24,199,4587,7920,302277243218,7,12⟩],
  [⟨25,199,4653,7920,309412694918,7,12⟩],
  [⟨25,199,4719,7920,316631587544,7,12⟩]]
theorem home63_ok : scanChunk afterThree false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,199,3597,7920,205411999547,5,12⟩],
  [⟨20,199,3663,7920,211270238827,5,12⟩],
  [⟨20,199,3729,7920,217214715065,5,12⟩],
  [⟨20,199,3795,7920,223245332036,5,12⟩],
  [⟨21,199,3861,7920,229361977599,5,12⟩],
  [⟨21,199,3927,7920,235564524542,5,12⟩],
  [⟨21,199,3993,7920,241852831373,6,12⟩],
  [⟨22,199,4059,7920,248226743055,6,12⟩],
  [⟨22,199,4125,7920,254686091695,6,12⟩]]
theorem home54_ok : scanChunk afterThree false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,199,3003,7920,132216411118,5,12⟩],
  [⟨17,199,3069,7920,136665538774,5,12⟩],
  [⟨17,199,3135,7920,141193247105,5,12⟩],
  [⟨17,199,3201,7920,172076682208,5,11⟩],
  [⟨18,199,3267,7920,177416492227,5,12⟩],
  [⟨18,199,3333,7920,182842727167,5,12⟩],
  [⟨18,199,3399,7920,188355407593,5,12⟩],
  [⟨19,199,3465,7920,193954531712,5,12⟩],
  [⟨19,199,3531,7920,199640076633,5,12⟩]]
theorem home45_ok : scanChunk afterThree false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,199,2409,7920,95697097270,5,9⟩],
  [⟨14,199,2475,7920,99443489649,5,10⟩],
  [⟨14,199,2541,7920,103267201405,5,10⟩],
  [⟨14,199,2607,7920,107168503708,5,10⟩],
  [⟨15,199,2673,7920,111147629664,5,11⟩],
  [⟨15,199,2739,7920,115204776821,5,11⟩],
  [⟨15,199,2805,7920,119340109523,5,11⟩],
  [⟨16,199,2871,7920,123553761092,5,12⟩],
  [⟨16,199,2937,7920,127845835871,5,12⟩]]
theorem home36_ok : scanChunk afterThree false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,199,1815,7920,65391569566,5,7⟩],
  [⟨11,199,1881,7920,68462051395,5,7⟩],
  [⟨11,199,1947,7920,71605192830,5,7⟩],
  [⟨11,199,2013,7920,74821751595,5,7⟩],
  [⟨12,199,2079,7920,78112416179,5,8⟩],
  [⟨12,199,2145,7920,81477810096,5,8⟩],
  [⟨12,199,2211,7920,84918495954,5,8⟩],
  [⟨13,199,2277,7920,88434979313,5,9⟩],
  [⟨13,199,2343,7920,92027712341,5,9⟩]]
theorem home27_ok : scanChunk afterThree false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,199,1221,7920,40861624438,5,5⟩],
  [⟨8,199,1287,7920,43326014011,5,5⟩],
  [⟨8,199,1353,7920,45852346009,5,5⟩],
  [⟨8,199,1419,7920,48442217645,5,5⟩],
  [⟨9,199,1485,7920,51097112698,5,6⟩],
  [⟨9,199,1551,7920,53818406545,5,6⟩],
  [⟨9,199,1617,7920,56607371266,5,6⟩],
  [⟨10,199,1683,7920,59465180778,5,6⟩],
  [⟨10,199,1749,7920,62392915935,5,6⟩]]
theorem home18_ok : scanChunk afterThree false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,199,627,7920,21144032901,5,5⟩],
  [⟨5,199,693,7920,23143720019,5,5⟩],
  [⟨5,199,759,7920,25185163752,5,5⟩],
  [⟨5,199,825,7920,27271163998,5,5⟩],
  [⟨6,199,891,7920,29404375305,5,5⟩],
  [⟨6,199,957,7920,31587309028,5,5⟩],
  [⟨6,199,1023,7920,33822335644,5,5⟩],
  [⟨7,199,1089,7920,36111687457,5,5⟩],
  [⟨7,199,1155,7920,38457461759,5,5⟩]]
theorem home9_ok : scanChunk afterThree false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨25,30,960,1160,810006810,5,5⟩,⟨31,115,1200,4560,2880750751,5,5⟩,⟨116,199,4600,7920,3795754842,5,5⟩],
  [⟨23,111,880,4400,2202937966,5,5⟩,⟨112,199,4440,7920,5308680113,5,5⟩],
  [⟨20,109,760,4320,2807447389,5,5⟩,⟨110,199,4360,7920,6825050316,5,5⟩],
  [⟨16,38,600,1480,2018374660,5,5⟩,⟨39,199,1520,7920,8351490694,5,5⟩],
  [⟨11,16,400,600,1573193296,5,5⟩,⟨17,199,640,7920,9892466497,5,5⟩],
  [⟨5,17,363,640,2180799046,5,5⟩,⟨18,199,680,7920,11451665140,5,5⟩],
  [⟨3,101,429,4000,6082739663,5,5⟩,⟨102,199,4040,7920,13032398684,5,5⟩],
  [⟨4,199,495,7920,17257986299,5,5⟩],
  [⟨4,199,561,7920,19183154710,5,5⟩]]
theorem home0_ok : scanChunk afterThree false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++(home81++[]))))))))))
def far36 : List (List Window) := [
  [⟨13,99,2409,3920,1,0,0⟩],
  [⟨14,99,2475,3920,1,0,0⟩],
  [⟨14,99,2541,3920,1,0,0⟩],
  [⟨14,99,2607,3920,1,0,0⟩],
  [⟨15,99,2673,3920,1,0,0⟩]]
theorem far36_ok : scanChunk afterThree true 44 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,99,1815,3920,1,0,0⟩],
  [⟨11,99,1881,3920,1,0,0⟩],
  [⟨11,99,1947,3920,1,0,0⟩],
  [⟨11,99,2013,3920,1,0,0⟩],
  [⟨12,99,2079,3920,1,0,0⟩],
  [⟨12,99,2145,3920,1,0,0⟩],
  [⟨12,99,2211,3920,1,0,0⟩],
  [⟨13,99,2277,3920,1,0,0⟩],
  [⟨13,99,2343,3920,1,0,0⟩]]
theorem far27_ok : scanChunk afterThree true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,99,1221,3920,1,0,0⟩],
  [⟨8,99,1287,3920,1,0,0⟩],
  [⟨8,99,1353,3920,1,0,0⟩],
  [⟨8,99,1419,3920,1,0,0⟩],
  [⟨9,99,1485,3920,1,0,0⟩],
  [⟨9,99,1551,3920,1,0,0⟩],
  [⟨9,99,1617,3920,1,0,0⟩],
  [⟨10,99,1683,3920,1,0,0⟩],
  [⟨10,99,1749,3920,1,0,0⟩]]
theorem far18_ok : scanChunk afterThree true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,99,627,3920,1,0,0⟩],
  [⟨5,99,693,3920,1,0,0⟩],
  [⟨5,99,759,3920,1,0,0⟩],
  [⟨5,99,825,3920,1,0,0⟩],
  [⟨6,99,891,3920,1,0,0⟩],
  [⟨6,99,957,3920,1,0,0⟩],
  [⟨6,99,1023,3920,1,0,0⟩],
  [⟨7,99,1089,3920,1,0,0⟩],
  [⟨7,99,1155,3920,1,0,0⟩]]
theorem far9_ok : scanChunk afterThree true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,99,33,3920,1,0,0⟩],
  [⟨2,99,99,3920,1,0,0⟩],
  [⟨2,99,165,3920,1,0,0⟩],
  [⟨2,99,231,3920,1,0,0⟩],
  [⟨3,99,297,3920,1,0,0⟩],
  [⟨3,99,363,3920,1,0,0⟩],
  [⟨3,99,429,3920,1,0,0⟩],
  [⟨4,99,495,3920,1,0,0⟩],
  [⟨4,99,561,3920,1,0,0⟩]]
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
