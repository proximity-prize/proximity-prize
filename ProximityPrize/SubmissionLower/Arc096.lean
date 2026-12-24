import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry96 : Trial := ⟨118,10,8,7,[]⟩
namespace Pass96
theorem retry96_projection : checkProjection retry96 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,5,33,160,26462334,4,1⟩,⟨6,45,200,1760,128226028,4,1⟩,⟨46,184,1800,7320,261214878,1,1⟩],
  [⟨2,52,99,2040,229207172,4,1⟩,⟨53,184,2080,7320,365858490,1,1⟩],
  [⟨2,143,165,5680,491812821,4,1⟩,⟨144,184,5720,7320,471415317,1,1⟩],
  [⟨2,184,231,7320,686002394,4,1⟩],
  [⟨3,184,297,7320,815612659,1,1⟩],
  [⟨3,184,363,7320,948326205,1,1⟩],
  [⟨3,184,429,7320,1084651596,1,1⟩],
  [⟨4,184,495,7320,1225059363,1,1⟩],
  [⟨4,184,561,7320,1369986015,1,1⟩],
  [⟨4,184,627,7320,1519835854,1,1⟩]]
theorem home0_ok : scanChunk retry96 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,184,693,7320,1674982082,1,1⟩],
  [⟨5,184,759,7320,1835767793,1,1⟩],
  [⟨5,184,825,7320,2002507053,1,1⟩],
  [⟨6,184,891,7320,2175486124,1,1⟩],
  [⟨6,184,957,7320,2354964838,1,1⟩],
  [⟨6,184,1023,7320,2541178095,4,1⟩],
  [⟨7,184,1089,7320,2734337430,4,1⟩],
  [⟨7,184,1155,7320,2934632625,4,1⟩],
  [⟨7,184,1221,7320,3142233320,4,1⟩],
  [⟨8,184,1287,7320,3357290600,4,1⟩]]
theorem home10_ok : scanChunk retry96 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,184,1353,7320,3579938519,4,1⟩],
  [⟨8,184,1419,7320,3810295574,4,1⟩],
  [⟨9,184,1485,7320,4048466078,4,1⟩],
  [⟨9,184,1551,7320,4294541454,4,1⟩],
  [⟨9,184,1617,7320,4548601437,4,1⟩],
  [⟨10,184,1683,7320,4810715177,4,1⟩],
  [⟨10,184,1749,7320,5080942253,4,1⟩],
  [⟨10,184,1815,7320,5359333598,4,1⟩],
  [⟨11,184,1881,7320,5645932344,4,1⟩],
  [⟨11,184,1947,7320,5940774576,4,1⟩]]
theorem home20_ok : scanChunk retry96 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,184,2013,7320,6243890029,4,1⟩],
  [⟨12,184,2079,7320,6555302701,4,1⟩],
  [⟨12,184,2145,7320,6875031417,4,1⟩],
  [⟨12,184,2211,7320,7203090324,5,1⟩],
  [⟨13,184,2277,7320,7539489350,5,1⟩],
  [⟨13,184,2343,7320,7884234599,5,1⟩],
  [⟨13,184,2409,7320,8237328715,5,1⟩],
  [⟨14,184,2475,7320,8598771210,5,1⟩],
  [⟨14,184,2541,7320,8968558747,5,1⟩],
  [⟨14,184,2607,7320,9346685404,5,1⟩]]
theorem home30_ok : scanChunk retry96 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,184,2673,7320,9733142907,5,1⟩],
  [⟨15,184,2739,7320,10127920832,5,1⟩],
  [⟨15,184,2805,7320,10531006801,5,1⟩],
  [⟨16,184,2871,7320,10942386638,5,1⟩],
  [⟨16,184,2937,7320,11362044527,5,1⟩],
  [⟨16,184,3003,7320,11789963142,6,1⟩],
  [⟨17,184,3069,7320,12226123771,6,1⟩],
  [⟨17,184,3135,7320,12670506418,6,1⟩],
  [⟨17,184,3201,7320,13123089907,6,1⟩],
  [⟨18,184,3267,7320,13583851963,6,1⟩]]
theorem home40_ok : scanChunk retry96 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,184,3333,7320,14052769296,6,1⟩],
  [⟨18,184,3399,7320,14529817666,6,1⟩],
  [⟨19,184,3465,7320,15014971954,6,1⟩],
  [⟨19,184,3531,7320,15508206211,6,1⟩],
  [⟨19,184,3597,7320,16009493715,7,1⟩],
  [⟨20,184,3663,7320,16518807016,7,1⟩],
  [⟨20,184,3729,7320,17036117979,7,1⟩],
  [⟨20,184,3795,7320,17561397821,7,1⟩],
  [⟨21,184,3861,7320,18094617145,7,1⟩],
  [⟨21,184,3927,7320,18635745973,8,1⟩]]
theorem home50_ok : scanChunk retry96 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,184,3993,7320,19184753771,8,1⟩],
  [⟨22,184,4059,7320,19741609478,8,1⟩],
  [⟨22,184,4125,7320,20306281526,8,1⟩],
  [⟨22,184,4191,7320,20878737863,9,1⟩],
  [⟨23,184,4257,7320,21458945971,9,1⟩],
  [⟨23,184,4323,7320,22046872883,9,1⟩],
  [⟨23,184,4389,7320,22642485199,10,1⟩],
  [⟨24,184,4455,7320,23245749099,10,1⟩],
  [⟨24,184,4521,7320,23856630356,10,1⟩],
  [⟨24,184,4587,7320,24475094349,11,1⟩]]
theorem home60_ok : scanChunk retry96 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,184,4653,7320,25101106073,11,1⟩],
  [⟨25,184,4719,7320,25734630146,12,1⟩],
  [⟨25,184,4785,7320,26375630821,13,1⟩]]
theorem home70_ok : scanChunk retry96 false 76 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry96 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry96 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,92,0,0,0,0,0⟩],
  [⟨8,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨10,92,0,0,0,0,0⟩],
  [⟨10,92,0,0,0,0,0⟩],
  [⟨10,92,0,0,0,0,0⟩],
  [⟨11,92,1881,3640,2639567167,1,1⟩],
  [⟨11,92,1947,3640,2757262979,1,1⟩]]
theorem far20_ok : scanChunk retry96 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,92,2013,3640,2877380982,1,1⟩],
  [⟨12,92,2079,3640,2999930032,1,1⟩],
  [⟨12,92,2145,3640,3124916384,1,1⟩],
  [⟨12,92,2211,3640,3252343830,1,1⟩],
  [⟨13,92,2277,3640,3382213832,1,1⟩]]
theorem far30_ok : scanChunk retry96 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry96_scan : scans retry96 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry96_checked : retry96.Checked := by
  have h := retry96_scan
  let W := retry96
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry96_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass96
end Aster71.Tests
end
