import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry99 : Trial := ⟨92,15,8,7,[]⟩
namespace Pass99
theorem retry99_projection : checkProjection retry99 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,5,33,160,41326538,1,1⟩,⟨6,62,200,2440,133249312,4,1⟩,⟨63,179,2480,7120,227518248,1,1⟩],
  [⟨2,71,99,2800,236980042,4,1⟩,⟨72,179,2840,7120,318870887,1,1⟩],
  [⟨2,179,165,7120,487649126,4,1⟩],
  [⟨2,179,231,7120,599322113,4,1⟩],
  [⟨3,179,297,7120,713750899,1,1⟩],
  [⟨3,179,363,7120,831516660,1,1⟩],
  [⟨3,179,429,7120,953148513,1,1⟩],
  [⟨4,179,495,7120,1079132229,1,1⟩],
  [⟨4,179,561,7120,1209913667,1,1⟩],
  [⟨4,179,627,7120,1345900599,1,1⟩]]
theorem home0_ok : scanChunk retry99 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,179,693,7120,1487464189,1,1⟩],
  [⟨5,179,759,7120,1634940549,1,1⟩],
  [⟨5,179,825,7120,1788632484,1,1⟩],
  [⟨6,179,891,7120,1948811450,1,1⟩],
  [⟨6,179,957,7120,2115719640,1,1⟩],
  [⟨6,179,1023,7120,2289572164,4,1⟩],
  [⟨7,179,1089,7120,2470559241,4,1⟩],
  [⟨7,179,1155,7120,2658848364,4,1⟩],
  [⟨7,179,1221,7120,2854586383,4,1⟩],
  [⟨8,179,1287,7120,3057901488,4,1⟩]]
theorem home10_ok : scanChunk retry99 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,179,1353,7120,3268905063,4,1⟩],
  [⟨8,179,1419,7120,3487693408,4,1⟩],
  [⟨9,179,1485,7120,3714349312,4,1⟩],
  [⟨9,179,1551,7120,3948943492,4,1⟩],
  [⟨9,179,1617,7120,4191535891,4,1⟩],
  [⟨10,179,1683,7120,4442176846,4,1⟩],
  [⟨10,179,1749,7120,4700908136,4,1⟩],
  [⟨10,179,1815,7120,4967763921,4,1⟩],
  [⟨11,179,1881,7120,5242771566,4,1⟩],
  [⟨11,179,1947,7120,5525952391,4,1⟩]]
theorem home20_ok : scanChunk retry99 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,179,2013,7120,5817322318,4,1⟩],
  [⟨12,179,2079,7120,6116892457,5,1⟩],
  [⟨12,179,2145,7120,6424669616,5,1⟩],
  [⟨12,179,2211,7120,6740656760,5,1⟩],
  [⟨13,179,2277,7120,7064853406,5,1⟩],
  [⟨13,179,2343,7120,7397255985,5,1⟩],
  [⟨13,179,2409,7120,7737858147,5,1⟩],
  [⟨14,179,2475,7120,8086651045,5,1⟩],
  [⟨14,179,2541,7120,8443623576,5,1⟩],
  [⟨14,179,2607,7120,8808762600,5,1⟩]]
theorem home30_ok : scanChunk retry99 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,179,2673,7120,9182053129,5,1⟩],
  [⟨15,179,2739,7120,9563478498,5,1⟩],
  [⟨15,179,2805,7120,9953020516,5,1⟩],
  [⟨16,179,2871,7120,10350659599,6,1⟩],
  [⟨16,179,2937,7120,10756374888,6,1⟩],
  [⟨16,179,3003,7120,11170144355,6,1⟩],
  [⟨17,179,3069,7120,11591944894,6,1⟩],
  [⟨17,179,3135,7120,12021752409,6,1⟩],
  [⟨17,179,3201,7120,12459541885,6,1⟩],
  [⟨18,179,3267,7120,12905287452,6,1⟩]]
theorem home40_ok : scanChunk retry99 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,179,3333,7120,13358962450,6,1⟩],
  [⟨18,179,3399,7120,13820539477,7,1⟩],
  [⟨19,179,3465,7120,14289990435,7,1⟩],
  [⟨19,179,3531,7120,14767286577,7,1⟩],
  [⟨19,179,3597,7120,15252398542,7,1⟩],
  [⟨20,179,3663,7120,15745296388,7,1⟩],
  [⟨20,179,3729,7120,16245949622,7,1⟩],
  [⟨20,179,3795,7120,16754327230,8,1⟩],
  [⟨21,179,3861,7120,17270397698,8,1⟩],
  [⟨21,179,3927,7120,17794129036,8,1⟩]]
theorem home50_ok : scanChunk retry99 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,179,3993,7120,18325488798,8,1⟩],
  [⟨22,179,4059,7120,18864444096,9,1⟩],
  [⟨22,179,4125,7120,19410961620,9,1⟩],
  [⟨22,179,4191,7120,19965007650,9,1⟩],
  [⟨23,179,4257,7120,20526548070,10,1⟩],
  [⟨23,179,4323,7120,21095548377,10,1⟩],
  [⟨23,179,4389,7120,21671973696,10,1⟩],
  [⟨24,179,4455,7120,22255788782,11,1⟩],
  [⟨24,179,4521,7120,22846958037,11,1⟩],
  [⟨24,179,4587,7120,23445445508,12,1⟩]]
theorem home60_ok : scanChunk retry99 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,179,4653,7120,24051214903,13,1⟩],
  [⟨25,179,4719,7120,24664229590,14,1⟩],
  [⟨25,179,4785,7120,25284452604,15,6⟩]]
theorem home70_ok : scanChunk retry99 false 76 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,89,0,0,0,0,0⟩],
  [⟨2,89,0,0,0,0,0⟩],
  [⟨2,89,0,0,0,0,0⟩],
  [⟨2,89,0,0,0,0,0⟩],
  [⟨3,89,0,0,0,0,0⟩],
  [⟨3,89,0,0,0,0,0⟩],
  [⟨3,89,0,0,0,0,0⟩],
  [⟨4,89,0,0,0,0,0⟩],
  [⟨4,89,0,0,0,0,0⟩],
  [⟨4,89,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry99 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,89,0,0,0,0,0⟩],
  [⟨5,89,0,0,0,0,0⟩],
  [⟨5,89,0,0,0,0,0⟩],
  [⟨6,89,0,0,0,0,0⟩],
  [⟨6,89,0,0,0,0,0⟩],
  [⟨6,89,0,0,0,0,0⟩],
  [⟨7,89,0,0,0,0,0⟩],
  [⟨7,89,0,0,0,0,0⟩],
  [⟨7,89,0,0,0,0,0⟩],
  [⟨8,89,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry99 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,89,0,0,0,0,0⟩],
  [⟨8,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨10,89,1683,3520,2067091895,1,1⟩],
  [⟨10,89,1749,3520,2169804411,1,1⟩],
  [⟨10,89,1815,3520,2274907680,1,1⟩],
  [⟨11,89,1881,3520,2382413654,1,1⟩],
  [⟨11,89,1947,3520,2492331245,1,1⟩]]
theorem far20_ok : scanChunk retry99 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,89,2013,3520,2604666515,1,1⟩],
  [⟨12,89,2079,3520,2719422848,1,1⟩],
  [⟨12,89,2145,3520,2836601118,1,1⟩],
  [⟨12,89,2211,3520,2956199845,1,1⟩],
  [⟨13,89,2277,3520,3078215336,1,1⟩]]
theorem far30_ok : scanChunk retry99 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry99_scan : scans retry99 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry99_checked : retry99.Checked := by
  have h := retry99_scan
  let W := retry99
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry99_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass99
end Aster71.Tests
end
