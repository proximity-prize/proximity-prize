import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry97 : Trial := ⟨105,12,8,7,[]⟩
namespace Pass97
theorem retry97_projection : checkProjection retry97 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,7,33,240,30341891,4,1⟩,⟨8,79,280,3120,160922729,4,1⟩,⟨80,182,3160,7240,245076356,1,1⟩],
  [⟨2,60,99,2360,232474280,4,1⟩,⟨61,182,2400,7240,343355397,1,1⟩],
  [⟨2,158,165,6280,488381245,4,1⟩,⟨159,182,6320,7240,442622399,1,1⟩],
  [⟨2,182,231,7240,644498738,4,1⟩],
  [⟨3,182,297,7240,766848585,1,1⟩],
  [⟨3,182,363,7240,892419170,1,1⟩],
  [⟨3,182,429,7240,1021730328,1,1⟩],
  [⟨4,182,495,7240,1155261432,1,1⟩],
  [⟨4,182,561,7240,1293455092,1,1⟩],
  [⟨4,182,627,7240,1436718934,1,1⟩]]
theorem home0_ok : scanChunk retry97 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,182,693,7240,1585426855,1,1⟩],
  [⟨5,182,759,7240,1739920234,1,1⟩],
  [⟨5,182,825,7240,1900509308,1,1⟩],
  [⟨6,182,891,7240,2067474710,1,1⟩],
  [⟨6,182,957,7240,2241069169,1,1⟩],
  [⟨6,182,1023,7240,2421519320,4,1⟩],
  [⟨7,182,1089,7240,2609027563,4,1⟩],
  [⟨7,182,1155,7240,2803773934,4,1⟩],
  [⟨7,182,1221,7240,3005917952,4,1⟩],
  [⟨8,182,1287,7240,3215600399,4,1⟩]]
theorem home10_ok : scanChunk retry97 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,182,1353,7240,3432945011,4,1⟩],
  [⟨8,182,1419,7240,3658060082,4,1⟩],
  [⟨9,182,1485,7240,3891039946,4,1⟩],
  [⟨9,182,1551,7240,4131966349,4,1⟩],
  [⟨9,182,1617,7240,4380909711,4,1⟩],
  [⟨10,182,1683,7240,4637930272,4,1⟩],
  [⟨10,182,1749,7240,4903079131,4,1⟩],
  [⟨10,182,1815,7240,5176399186,4,1⟩],
  [⟨11,182,1881,7240,5457925978,4,1⟩],
  [⟨11,182,1947,7240,5747688453,4,1⟩]]
theorem home20_ok : scanChunk retry97 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,182,2013,7240,6045709637,4,1⟩],
  [⟨12,182,2079,7240,6352007244,4,1⟩],
  [⟨12,182,2145,7240,6666594221,5,1⟩],
  [⟨12,182,2211,7240,6989479225,5,1⟩],
  [⟨13,182,2277,7240,7320667058,5,1⟩],
  [⟨13,182,2343,7240,7660159047,5,1⟩],
  [⟨13,182,2409,7240,8007953385,5,1⟩],
  [⟨14,182,2475,7240,8364045436,5,1⟩],
  [⟨14,182,2541,7240,8728428002,5,1⟩],
  [⟨14,182,2607,7240,9101091566,5,1⟩]]
theorem home30_ok : scanChunk retry97 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,182,2673,7240,9482024503,5,1⟩],
  [⟨15,182,2739,7240,9871213272,5,1⟩],
  [⟨15,182,2805,7240,10268642585,5,1⟩],
  [⟨16,182,2871,7240,10674295559,5,1⟩],
  [⟨16,182,2937,7240,11088153850,6,1⟩],
  [⟨16,182,3003,7240,11510197774,6,1⟩],
  [⟨17,182,3069,7240,11940406414,6,1⟩],
  [⟨17,182,3135,7240,12378757716,6,1⟩],
  [⟨17,182,3201,7240,12825228578,6,1⟩],
  [⟨18,182,3267,7240,13279794921,6,1⟩]]
theorem home40_ok : scanChunk retry97 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,182,3333,7240,13742431765,6,1⟩],
  [⟨18,182,3399,7240,14213113284,6,1⟩],
  [⟨19,182,3465,7240,14691812869,7,1⟩],
  [⟨19,182,3531,7240,15178503169,7,1⟩],
  [⟨19,182,3597,7240,15673156146,7,1⟩],
  [⟨20,182,3663,7240,16175743105,7,1⟩],
  [⟨20,182,3729,7240,16686234737,7,1⟩],
  [⟨20,182,3795,7240,17204601151,7,1⟩],
  [⟨21,182,3861,7240,17730811900,8,1⟩],
  [⟨21,182,3927,7240,18264836010,8,1⟩]]
theorem home50_ok : scanChunk retry97 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,182,3993,7240,18806642004,8,1⟩],
  [⟨22,182,4059,7240,19356197922,8,1⟩],
  [⟨22,182,4125,7240,19913471343,9,1⟩],
  [⟨22,182,4191,7240,20478429398,9,1⟩],
  [⟨23,182,4257,7240,21051038792,9,1⟩],
  [⟨23,182,4323,7240,21631265812,10,1⟩],
  [⟨23,182,4389,7240,22219076344,10,1⟩],
  [⟨24,182,4455,7240,22814435884,11,1⟩],
  [⟨24,182,4521,7240,23417309546,11,1⟩],
  [⟨24,182,4587,7240,24027662075,12,1⟩]]
theorem home60_ok : scanChunk retry97 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,182,4653,7240,24645457853,12,1⟩],
  [⟨25,182,4719,7240,25270660907,13,1⟩],
  [⟨25,182,4785,7240,25903234918,15,1⟩]]
theorem home70_ok : scanChunk retry97 false 76 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,91,0,0,0,0,0⟩],
  [⟨2,91,0,0,0,0,0⟩],
  [⟨2,91,0,0,0,0,0⟩],
  [⟨2,91,0,0,0,0,0⟩],
  [⟨3,91,0,0,0,0,0⟩],
  [⟨3,91,0,0,0,0,0⟩],
  [⟨3,91,0,0,0,0,0⟩],
  [⟨4,91,0,0,0,0,0⟩],
  [⟨4,91,0,0,0,0,0⟩],
  [⟨4,91,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry97 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,91,0,0,0,0,0⟩],
  [⟨5,91,0,0,0,0,0⟩],
  [⟨5,91,0,0,0,0,0⟩],
  [⟨6,91,0,0,0,0,0⟩],
  [⟨6,91,0,0,0,0,0⟩],
  [⟨6,91,0,0,0,0,0⟩],
  [⟨7,91,0,0,0,0,0⟩],
  [⟨7,91,0,0,0,0,0⟩],
  [⟨7,91,0,0,0,0,0⟩],
  [⟨8,91,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry97 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,91,0,0,0,0,0⟩],
  [⟨8,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨10,91,0,0,0,0,0⟩],
  [⟨10,91,0,0,0,0,0⟩],
  [⟨10,91,1815,3600,2410202787,1,1⟩],
  [⟨11,91,1881,3600,2522150797,1,1⟩],
  [⟨11,91,1947,3600,2636528188,1,1⟩]]
theorem far20_ok : scanChunk retry97 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,91,2013,3600,2753344128,1,1⟩],
  [⟨12,91,2079,3600,2872605047,1,1⟩],
  [⟨12,91,2145,3600,2994314797,1,1⟩],
  [⟨12,91,2211,3600,3118474804,1,1⟩],
  [⟨13,91,2277,3600,3245084206,1,1⟩]]
theorem far30_ok : scanChunk retry97 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry97_scan : scans retry97 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry97_checked : retry97.Checked := by
  have h := retry97_scan
  let W := retry97
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry97_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass97
end Aster71.Tests
end
