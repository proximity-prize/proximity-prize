import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastLow : Trial := ⟨216,15,6,14,[7, 2]⟩
namespace PasslastLow
theorem projection_ok : checkProjection lastLow = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,183,4785,7280,249935916133,9,12⟩],
  [⟨26,183,4851,7280,255820477025,10,12⟩],
  [⟨26,183,4917,7280,261770899803,10,12⟩],
  [⟨26,183,4983,7280,267786874687,10,12⟩],
  [⟨27,183,5049,7280,273868087443,10,12⟩]]
theorem home72_ok : scanChunk lastLow false 80 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,183,4191,7280,199987364176,7,12⟩],
  [⟨23,183,4257,7280,205266040748,8,12⟩],
  [⟨23,183,4323,7280,210613139934,8,12⟩],
  [⟨23,183,4389,7280,216028399798,8,12⟩],
  [⟨24,183,4455,7280,221511552215,8,12⟩],
  [⟨24,183,4521,7280,227062323132,8,12⟩],
  [⟨24,183,4587,7280,232680432805,9,12⟩],
  [⟨25,183,4653,7280,238365596024,9,12⟩],
  [⟨25,183,4719,7280,244117522317,9,12⟩]]
theorem home63_ok : scanChunk lastLow false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,183,3597,7280,155598042136,6,12⟩],
  [⟨20,183,3663,7280,160250309251,6,12⟩],
  [⟨20,183,3729,7280,164973022662,6,12⟩],
  [⟨20,183,3795,7280,169765992098,6,12⟩],
  [⟨21,183,3861,7280,174629017527,6,12⟩],
  [⟨21,183,3927,7280,179561889687,6,12⟩],
  [⟨21,183,3993,7280,184564390586,7,12⟩],
  [⟨22,183,4059,7280,189636293957,7,12⟩],
  [⟨22,183,4125,7280,194777365682,7,12⟩]]
theorem home54_ok : scanChunk lastLow false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,183,3003,7280,116923438726,5,12⟩],
  [⟨17,183,3069,7280,120935070518,5,12⟩],
  [⟨17,183,3135,7280,125018306834,5,12⟩],
  [⟨17,183,3201,7280,129173078494,5,12⟩],
  [⟨18,183,3267,7280,133399299106,5,12⟩],
  [⟨18,183,3333,7280,137696866185,5,12⟩],
  [⟨18,183,3399,7280,142065662197,5,12⟩],
  [⟨19,183,3465,7280,146505555502,6,12⟩],
  [⟨19,183,3531,7280,151016401240,6,12⟩]]
theorem home45_ok : scanChunk lastLow false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,183,2409,7280,84042087851,5,10⟩],
  [⟨14,183,2475,7280,87409699936,5,10⟩],
  [⟨14,183,2541,7280,90848525022,5,11⟩],
  [⟨14,183,2607,7280,94358718062,5,11⟩],
  [⟨15,183,2673,7280,97940401315,5,11⟩],
  [⟨15,183,2739,7280,101593666662,5,12⟩],
  [⟨15,183,2805,7280,105318577745,5,12⟩],
  [⟨16,183,2871,7280,109115171943,5,12⟩],
  [⟨16,183,2937,7280,112983462204,5,12⟩]]
theorem home36_ok : scanChunk lastLow false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,183,1815,7280,56892844846,5,7⟩],
  [⟨11,183,1881,7280,59633308507,5,7⟩],
  [⟨11,183,1947,7280,62441637748,5,8⟩],
  [⟨11,183,2013,7280,65318419859,5,8⟩],
  [⟨12,183,2079,7280,68264179048,5,8⟩],
  [⟨12,183,2145,7280,71279380779,5,9⟩],
  [⟨12,183,2211,7280,74364435851,5,9⟩],
  [⟨13,183,2277,7280,77519704228,5,9⟩],
  [⟨13,183,2343,7280,80745498624,5,10⟩]]
theorem home27_ok : scanChunk lastLow false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,183,1221,7280,35148186690,5,5⟩],
  [⟨8,183,1287,7280,37317151388,5,5⟩],
  [⟨8,183,1353,7280,39545025418,5,5⟩],
  [⟨8,183,1419,7280,41833196549,5,6⟩],
  [⟨9,183,1485,7280,44182940842,5,6⟩],
  [⟨9,183,1551,7280,46595428582,5,6⟩],
  [⟨9,183,1617,7280,49071730170,5,6⟩],
  [⟨10,183,1683,7280,51612821934,5,6⟩],
  [⟨10,183,1749,7280,54219591810,5,7⟩]]
theorem home18_ok : scanChunk lastLow false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,183,627,7280,17986944201,5,5⟩],
  [⟨5,183,693,7280,19709338151,5,5⟩],
  [⟨5,183,759,7280,21472234952,5,5⟩],
  [⟨5,183,825,7280,23278259938,5,5⟩],
  [⟨6,183,891,7280,25129884946,5,5⟩],
  [⟨6,183,957,7280,27029431247,5,5⟩],
  [⟨6,183,1023,7280,28979072894,5,5⟩],
  [⟨7,183,1089,7280,30980840571,5,5⟩],
  [⟨7,183,1155,7280,33036625980,5,5⟩]]
theorem home9_ok : scanChunk lastLow false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨8,13,280,480,469571203,1,1⟩,⟨14,98,520,3880,1326641972,5,5⟩,⟨99,183,3920,7280,3209815301,5,5⟩],
  [⟨3,25,99,960,1095207102,5,5⟩,⟨26,183,1000,7280,4490352912,5,5⟩],
  [⟨2,92,165,3640,2728167217,5,5⟩,⟨93,183,3680,7280,5775080989,5,5⟩],
  [⟨2,183,231,7280,4742646994,5,5⟩],
  [⟨3,183,297,7280,9879392624,5,5⟩],
  [⟨3,183,363,7280,11444324075,5,5⟩],
  [⟨3,183,429,7280,13034157162,5,5⟩],
  [⟨4,183,495,7280,14652378145,5,5⟩],
  [⟨4,183,561,7280,16302271400,5,5⟩]]
theorem home0_ok : scanChunk lastLow false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far36 : List (List Window) := [
  [⟨13,91,2409,3600,1,0,0⟩]]
theorem far36_ok : scanChunk lastLow true 40 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,91,1815,3600,1,0,0⟩],
  [⟨11,91,1881,3600,1,0,0⟩],
  [⟨11,91,1947,3600,1,0,0⟩],
  [⟨11,91,2013,3600,1,0,0⟩],
  [⟨12,91,2079,3600,1,0,0⟩],
  [⟨12,91,2145,3600,1,0,0⟩],
  [⟨12,91,2211,3600,1,0,0⟩],
  [⟨13,91,2277,3600,1,0,0⟩],
  [⟨13,91,2343,3600,1,0,0⟩]]
theorem far27_ok : scanChunk lastLow true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,91,1221,3600,1,0,0⟩],
  [⟨8,91,1287,3600,1,0,0⟩],
  [⟨8,91,1353,3600,1,0,0⟩],
  [⟨8,91,1419,3600,1,0,0⟩],
  [⟨9,91,1485,3600,1,0,0⟩],
  [⟨9,91,1551,3600,1,0,0⟩],
  [⟨9,91,1617,3600,1,0,0⟩],
  [⟨10,91,1683,3600,1,0,0⟩],
  [⟨10,91,1749,3600,1,0,0⟩]]
theorem far18_ok : scanChunk lastLow true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,91,627,3600,1,0,0⟩],
  [⟨5,91,693,3600,1,0,0⟩],
  [⟨5,91,759,3600,1,0,0⟩],
  [⟨5,91,825,3600,1,0,0⟩],
  [⟨6,91,891,3600,1,0,0⟩],
  [⟨6,91,957,3600,1,0,0⟩],
  [⟨6,91,1023,3600,1,0,0⟩],
  [⟨7,91,1089,3600,1,0,0⟩],
  [⟨7,91,1155,3600,1,0,0⟩]]
theorem far9_ok : scanChunk lastLow true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,91,33,3600,1,0,0⟩],
  [⟨2,91,99,3600,1,0,0⟩],
  [⟨2,91,165,3600,1,0,0⟩],
  [⟨2,91,231,3600,1,0,0⟩],
  [⟨3,91,297,3600,1,0,0⟩],
  [⟨3,91,363,3600,1,0,0⟩],
  [⟨3,91,429,3600,1,0,0⟩],
  [⟨4,91,495,3600,1,0,0⟩],
  [⟨4,91,561,3600,1,0,0⟩]]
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
