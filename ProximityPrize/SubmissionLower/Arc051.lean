import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastLow : Trial := ⟨160,13,6,5,[7, 2]⟩
namespace Pass51
theorem lastLow_projection : checkProjection lastLow = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨8,8,280,280,34046057,1,1⟩,⟨9,42,320,1640,81506701,4,1⟩,⟨43,181,1680,7200,301611905,1,1⟩],
  [⟨3,30,99,1160,114153481,4,1⟩,⟨31,181,1200,7200,422147348,1,1⟩],
  [⟨2,94,165,3720,462681191,4,1⟩,⟨95,181,3760,7200,543342391,1,1⟩],
  [⟨2,181,231,7200,789482820,4,1⟩],
  [⟨3,181,297,7200,936888310,4,1⟩],
  [⟨3,181,363,7200,1086929388,1,1⟩],
  [⟨3,181,429,7200,1240055410,1,1⟩],
  [⟨4,181,495,7200,1396684459,1,1⟩],
  [⟨4,181,561,7200,1557208398,1,1⟩],
  [⟨4,181,627,7200,1721995010,1,1⟩]]
theorem home0_ok : scanChunk lastLow false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,181,693,7200,1891389035,1,1⟩],
  [⟨5,181,759,7200,2065712796,1,1⟩],
  [⟨5,181,825,7200,2245266740,1,1⟩],
  [⟨6,181,891,7200,2430329992,1,1⟩],
  [⟨6,181,957,7200,2621161007,1,1⟩],
  [⟨6,181,1023,7200,2817998303,1,1⟩],
  [⟨7,181,1089,7200,3021061280,1,1⟩],
  [⟨7,181,1155,7200,3230551110,1,1⟩],
  [⟨7,181,1221,7200,3446651675,1,1⟩],
  [⟨8,181,1287,7200,3669530534,1,1⟩]]
theorem home10_ok : scanChunk lastLow false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,181,1353,7200,3899339910,4,1⟩],
  [⟨8,181,1419,7200,4136217663,4,1⟩],
  [⟨9,181,1485,7200,4380288258,4,1⟩],
  [⟨9,181,1551,7200,4631663700,4,1⟩],
  [⟨9,181,1617,7200,4890444438,4,1⟩],
  [⟨10,181,1683,7200,5156720226,4,1⟩],
  [⟨10,181,1749,7200,5430570941,4,1⟩],
  [⟨10,181,1815,7200,5712067356,4,1⟩],
  [⟨11,181,1881,7200,6001271859,4,1⟩],
  [⟨11,181,1947,7200,6298239125,4,1⟩]]
theorem home20_ok : scanChunk lastLow false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,181,2013,7200,6603016748,4,1⟩],
  [⟨12,181,2079,7200,6915645814,4,1⟩],
  [⟨12,181,2145,7200,7236161440,4,1⟩],
  [⟨12,181,2211,7200,7564593265,4,1⟩],
  [⟨13,181,2277,7200,7900965900,4,1⟩],
  [⟨13,181,2343,7200,8245299347,4,1⟩],
  [⟨13,181,2409,7200,8597609376,4,1⟩],
  [⟨14,181,2475,7200,8957907871,4,1⟩],
  [⟨14,181,2541,7200,9326203150,4,1⟩],
  [⟨14,181,2607,7200,9702500250,4,1⟩]]
theorem home30_ok : scanChunk lastLow false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,181,2673,7200,10086801195,4,1⟩],
  [⟨15,181,2739,7200,10479105232,4,1⟩],
  [⟨15,181,2805,7200,10879409052,5,1⟩],
  [⟨16,181,2871,7200,11287706988,5,1⟩],
  [⟨16,181,2937,7200,11703991198,5,1⟩],
  [⟨16,181,3003,7200,12128251826,5,1⟩],
  [⟨17,181,3069,7200,12560477156,5,1⟩],
  [⟨17,181,3135,7200,13000653746,5,1⟩],
  [⟨17,181,3201,7200,13448766554,5,1⟩],
  [⟨18,181,3267,7200,13904799049,5,1⟩]]
theorem home40_ok : scanChunk lastLow false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,181,3333,7200,14368733316,5,1⟩],
  [⟨18,181,3399,7200,14840550150,5,1⟩],
  [⟨19,181,3465,7200,15320229137,5,1⟩],
  [⟨19,181,3531,7200,15807748739,5,1⟩],
  [⟨19,181,3597,7200,16303086358,5,1⟩],
  [⟨20,181,3663,7200,16806218407,5,1⟩],
  [⟨20,181,3729,7200,17317120364,6,1⟩],
  [⟨20,181,3795,7200,17835766827,6,1⟩],
  [⟨21,181,3861,7200,18362131566,6,1⟩],
  [⟨21,181,3927,7200,18896187563,6,1⟩]]
theorem home50_ok : scanChunk lastLow false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,181,3993,7200,19437907059,6,1⟩],
  [⟨22,181,4059,7200,19987261586,6,1⟩],
  [⟨22,181,4125,7200,20544222003,6,1⟩],
  [⟨22,181,4191,7200,21108758529,6,1⟩],
  [⟨23,181,4257,7200,21680840769,6,1⟩],
  [⟨23,181,4323,7200,22260437744,7,1⟩],
  [⟨23,181,4389,7200,22847517910,7,1⟩],
  [⟨24,181,4455,7200,23442049182,7,1⟩],
  [⟨24,181,4521,7200,24043998956,7,1⟩],
  [⟨24,181,4587,7200,24653334125,7,1⟩]]
theorem home60_ok : scanChunk lastLow false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,181,4653,7200,25270021095,7,1⟩],
  [⟨25,181,4719,7200,25894025804,7,1⟩],
  [⟨25,181,4785,7200,26525313733,8,1⟩],
  [⟨26,181,4851,7200,27163849920,8,1⟩],
  [⟨26,181,4917,7200,27809598969,8,1⟩]]
theorem home70_ok : scanChunk lastLow false 78 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk lastLow true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,90,0,0,0,0,0⟩],
  [⟨5,90,0,0,0,0,0⟩],
  [⟨5,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨8,90,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk lastLow true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,90,0,0,0,0,0⟩],
  [⟨8,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨10,90,0,0,0,0,0⟩],
  [⟨10,90,0,0,0,0,0⟩],
  [⟨10,90,0,0,0,0,0⟩],
  [⟨11,90,0,0,0,0,0⟩],
  [⟨11,90,0,0,0,0,0⟩]]
theorem far20_ok : scanChunk lastLow true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,90,0,0,0,0,0⟩],
  [⟨12,90,0,0,0,0,0⟩],
  [⟨12,90,0,0,0,0,0⟩],
  [⟨12,90,0,0,0,0,0⟩],
  [⟨13,90,2277,3560,3661634363,1,1⟩],
  [⟨13,90,2343,3560,3797401309,1,1⟩]]
theorem far30_ok : scanChunk lastLow true 39 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem lastLow_scan : scans lastLow home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem lastLow_checked : lastLow.Checked := by
  have h := lastLow_scan
  let W := lastLow
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound lastLow_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass51
end Aster71.Tests
end
