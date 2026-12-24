import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry110 : Trial := ⟨90,9,10,7,[]⟩
namespace Pass110
theorem retry110_projection : checkProjection retry110 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,45492949,4,1⟩,⟨7,100,240,3960,167831076,4,1⟩,⟨101,185,4000,7360,228800154,1,1⟩],
  [⟨2,79,99,3120,247392871,4,1⟩,⟨80,185,3160,7360,320717398,1,1⟩],
  [⟨2,185,165,7360,490603716,4,1⟩],
  [⟨2,185,231,7360,603174974,4,1⟩],
  [⟨3,185,297,7360,718669042,1,1⟩],
  [⟨3,185,363,7360,837698011,1,1⟩],
  [⟨3,185,429,7360,960818708,1,1⟩],
  [⟨4,185,495,7360,1088541334,1,1⟩],
  [⟨4,185,561,7360,1221332918,1,1⟩],
  [⟨4,185,627,7360,1359619257,1,1⟩]]
theorem home0_ok : scanChunk retry110 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,185,693,7360,1503786587,1,1⟩],
  [⟨5,185,759,7360,1654183380,1,1⟩],
  [⟨5,185,825,7360,1811122382,1,1⟩],
  [⟨6,185,891,7360,1974882851,1,1⟩],
  [⟨6,185,957,7360,2145712948,4,1⟩],
  [⟨6,185,1023,7360,2323832193,4,1⟩],
  [⟨7,185,1089,7360,2509433915,4,1⟩],
  [⟨7,185,1155,7360,2702687652,4,1⟩],
  [⟨7,185,1221,7360,2903741440,4,1⟩],
  [⟨8,185,1287,7360,3112723975,4,1⟩]]
theorem home10_ok : scanChunk retry110 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,185,1353,7360,3329746616,4,1⟩],
  [⟨8,185,1419,7360,3554905233,4,1⟩],
  [⟨9,185,1485,7360,3788281888,4,1⟩],
  [⟨9,185,1551,7360,4029946357,4,1⟩],
  [⟨9,185,1617,7360,4279957500,4,1⟩],
  [⟨10,185,1683,7360,4538364478,4,1⟩],
  [⟨10,185,1749,7360,4805207853,4,1⟩],
  [⟨10,185,1815,7360,5080520549,4,1⟩],
  [⟨11,185,1881,7360,5364328713,4,1⟩],
  [⟨11,185,1947,7360,5656652475,5,1⟩]]
theorem home20_ok : scanChunk retry110 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,185,2013,7360,5957506614,5,1⟩],
  [⟨12,185,2079,7360,6266901153,5,1⟩],
  [⟨12,185,2145,7360,6584841874,5,1⟩],
  [⟨12,185,2211,7360,6911330782,5,1⟩],
  [⟨13,185,2277,7360,7246366502,5,1⟩],
  [⟨13,185,2343,7360,7589944640,5,1⟩],
  [⟨13,185,2409,7360,7942058094,5,1⟩],
  [⟨14,185,2475,7360,8302697327,5,1⟩],
  [⟨14,185,2541,7360,8671850614,5,1⟩],
  [⟨14,185,2607,7360,9049504252,5,1⟩]]
theorem home30_ok : scanChunk retry110 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,185,2673,7360,9435642755,6,1⟩],
  [⟨15,185,2739,7360,9830249014,6,1⟩],
  [⟨15,185,2805,7360,10233304452,6,1⟩],
  [⟨16,185,2871,7360,10644789149,6,1⟩],
  [⟨16,185,2937,7360,11064681960,6,1⟩],
  [⟨16,185,3003,7360,11492960619,6,1⟩],
  [⟨17,185,3069,7360,11929601827,6,1⟩],
  [⟨17,185,3135,7360,12374581337,6,1⟩],
  [⟨17,185,3201,7360,12827874022,7,1⟩],
  [⟨18,185,3267,7360,13289453940,7,1⟩]]
theorem home40_ok : scanChunk retry110 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,185,3333,7360,13759294393,7,1⟩],
  [⟨18,185,3399,7360,14237367976,7,1⟩],
  [⟨19,185,3465,7360,14723646623,7,1⟩],
  [⟨19,185,3531,7360,15218101648,8,1⟩],
  [⟨19,185,3597,7360,15720703779,8,1⟩],
  [⟨20,185,3663,7360,16231423193,8,1⟩],
  [⟨20,185,3729,7360,16750229545,8,1⟩],
  [⟨20,185,3795,7360,17277091993,9,1⟩],
  [⟨21,185,3861,7360,17811979218,9,1⟩],
  [⟨21,185,3927,7360,18354859453,9,1⟩]]
theorem home50_ok : scanChunk retry110 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,185,3993,7360,18905700493,10,1⟩],
  [⟨22,185,4059,7360,19464469718,10,1⟩],
  [⟨22,185,4125,7360,20031134105,11,1⟩],
  [⟨22,185,4191,7360,20605660244,11,1⟩],
  [⟨23,185,4257,7360,21188014344,12,1⟩],
  [⟨23,185,4323,7360,21778162254,12,1⟩],
  [⟨23,185,4389,7360,22376069464,13,1⟩],
  [⟨24,185,4455,7360,22981701116,14,1⟩],
  [⟨24,185,4521,7360,23595022016,16,1⟩],
  [⟨24,166,4587,6600,21685830381,16,1⟩,⟨167,185,6640,7360,20424063291,1,1⟩]]
theorem home60_ok : scanChunk retry110 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,156,4653,6200,20871128109,17,1⟩,⟨157,185,6240,7360,21453890032,1,1⟩]]
theorem home70_ok : scanChunk retry110 false 74 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,92,0,0,0,0,0⟩],
  [⟨2,92,0,0,0,0,0⟩],
  [⟨2,92,0,0,0,0,0⟩],
  [⟨2,92,0,0,0,0,0⟩],
  [⟨3,92,0,0,0,0,0⟩],
  [⟨3,92,0,0,0,0,0⟩],
  [⟨3,92,0,0,0,0,0⟩],
  [⟨4,92,0,0,0,0,0⟩],
  [⟨4,92,0,0,0,0,0⟩],
  [⟨4,92,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry110 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,92,0,0,0,0,0⟩],
  [⟨5,92,0,0,0,0,0⟩],
  [⟨5,92,0,0,0,0,0⟩],
  [⟨6,92,0,0,0,0,0⟩],
  [⟨6,92,0,0,0,0,0⟩],
  [⟨6,92,0,0,0,0,0⟩],
  [⟨7,92,0,0,0,0,0⟩],
  [⟨7,92,0,0,0,0,0⟩],
  [⟨7,92,0,0,0,0,0⟩],
  [⟨8,92,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry110 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,92,0,0,0,0,0⟩],
  [⟨8,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,1617,3640,1996353257,1,1⟩],
  [⟨10,92,1683,3640,2099247254,1,1⟩],
  [⟨10,92,1749,3640,2204644861,1,1⟩],
  [⟨10,92,1815,3640,2312561941,1,1⟩],
  [⟨11,92,1881,3640,2423011015,1,1⟩],
  [⟨11,92,1947,3640,2536001478,1,1⟩]]
theorem far20_ok : scanChunk retry110 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,92,2013,3640,2651539804,1,1⟩],
  [⟨12,92,2079,3640,2769629733,1,1⟩],
  [⟨12,92,2145,3640,2890272450,1,1⟩],
  [⟨12,92,2211,3640,3013466746,1,1⟩]]
theorem far30_ok : scanChunk retry110 true 37 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry110_scan : scans retry110 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry110_checked : retry110.Checked := by
  have h := retry110_scan
  let W := retry110
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry110_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass110
end Aster71.Tests
end
