import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry90 : Trial := ⟨89,20,8,7,[]⟩
namespace Pass90
theorem retry90_projection : checkProjection retry90 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,135397979,1,1⟩,⟨7,91,240,3600,476243723,4,1⟩,⟨92,181,3640,7200,673463189,1,1⟩],
  [⟨2,87,99,3440,773085797,4,1⟩,⟨88,181,3480,7200,944007357,1,1⟩],
  [⟨2,181,165,7200,1444129586,4,1⟩],
  [⟨2,181,231,7200,1775406475,1,1⟩],
  [⟨3,181,297,7200,2115221749,1,1⟩],
  [⟨3,181,363,7200,2465363719,1,1⟩],
  [⟨3,181,429,7200,2827459163,1,1⟩],
  [⟨4,181,495,7200,3202998835,1,1⟩],
  [⟨4,181,561,7200,3593347655,1,1⟩],
  [⟨4,181,627,7200,3999750413,1,1⟩]]
theorem home0_ok : scanChunk retry90 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,181,693,7200,4423336613,1,1⟩],
  [⟨5,181,759,7200,4865125683,1,1⟩],
  [⟨5,181,825,7200,5326032854,1,1⟩],
  [⟨6,181,891,7200,5806875644,1,1⟩],
  [⟨6,181,957,7200,6308380770,1,1⟩],
  [⟨6,181,1023,7200,6831191260,1,1⟩],
  [⟨7,181,1089,7200,7375873568,4,1⟩],
  [⟨7,181,1155,7200,7942924533,4,1⟩],
  [⟨7,181,1221,7200,8532778033,4,1⟩],
  [⟨8,181,1287,7200,9145811270,4,1⟩]]
theorem home10_ok : scanChunk retry90 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,181,1353,7200,9782350614,4,1⟩],
  [⟨8,181,1419,7200,10442676981,4,1⟩],
  [⟨9,181,1485,7200,11127030742,4,1⟩],
  [⟨9,181,1551,7200,11835616160,4,1⟩],
  [⟨9,181,1617,7200,12568605396,4,1⟩],
  [⟨10,181,1683,7200,13326142081,4,1⟩],
  [⟨10,181,1749,7200,14108344514,4,1⟩],
  [⟨10,181,1815,7200,14915308493,4,1⟩],
  [⟨11,181,1881,7200,15747109839,4,1⟩],
  [⟨11,181,1947,7200,16603806612,4,1⟩]]
theorem home20_ok : scanChunk retry90 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,181,2013,7200,17485441083,4,1⟩],
  [⟨12,181,2079,7200,18392041465,4,1⟩],
  [⟨12,181,2145,7200,19323623443,4,1⟩],
  [⟨12,181,2211,7200,20280191520,5,1⟩],
  [⟨13,181,2277,7200,21261740205,5,1⟩],
  [⟨13,181,2343,7200,22268255057,5,1⟩],
  [⟨13,181,2409,7200,23299713609,5,1⟩],
  [⟨14,181,2475,7200,24356086177,5,1⟩],
  [⟨14,181,2541,7200,25437336578,5,1⟩],
  [⟨14,181,2607,7200,26543422760,5,1⟩]]
theorem home30_ok : scanChunk retry90 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,181,2673,7200,27674297362,5,1⟩],
  [⟨15,181,2739,7200,28829908208,5,1⟩],
  [⟨15,181,2805,7200,30010198738,5,1⟩],
  [⟨16,181,2871,7200,31215108400,5,1⟩],
  [⟨16,181,2937,7200,32444572988,5,1⟩],
  [⟨16,181,3003,7200,33698524946,5,1⟩],
  [⟨17,181,3069,7200,34976893637,5,1⟩],
  [⟨17,181,3135,7200,36279605585,6,1⟩],
  [⟨17,181,3201,7200,37606584683,6,1⟩],
  [⟨18,181,3267,7200,38957752386,6,1⟩]]
theorem home40_ok : scanChunk retry90 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,181,3333,7200,40333027875,6,1⟩],
  [⟨18,181,3399,7200,41732328215,6,1⟩],
  [⟨19,181,3465,7200,43155568481,6,1⟩],
  [⟨19,181,3531,7200,44602661882,6,1⟩],
  [⟨19,181,3597,7200,46073519868,6,1⟩],
  [⟨20,181,3663,7200,47568052226,6,1⟩],
  [⟨20,181,3729,7200,49086167164,7,1⟩],
  [⟨20,181,3795,7200,50627771388,7,1⟩],
  [⟨21,181,3861,7200,52192770173,7,1⟩],
  [⟨21,181,3927,7200,53781067423,7,1⟩]]
theorem home50_ok : scanChunk retry90 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,181,3993,7200,55392565725,7,1⟩],
  [⟨22,181,4059,7200,57027166403,7,1⟩],
  [⟨22,181,4125,7200,58684769557,7,1⟩],
  [⟨22,181,4191,7200,60365274106,8,1⟩],
  [⟨23,181,4257,7200,62068577825,8,1⟩],
  [⟨23,181,4323,7200,63794577374,8,1⟩],
  [⟨23,181,4389,7200,65543168327,8,1⟩],
  [⟨24,181,4455,7200,67314245201,8,1⟩],
  [⟨24,181,4521,7200,69107701477,9,1⟩],
  [⟨24,181,4587,7200,70923429618,9,1⟩]]
theorem home60_ok : scanChunk retry90 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,181,4653,7200,72761321092,9,1⟩],
  [⟨25,181,4719,7200,74621266386,9,1⟩],
  [⟨25,181,4785,7200,76503155018,10,1⟩],
  [⟨26,181,4851,7200,78406875556,10,1⟩],
  [⟨26,181,4917,7200,80332315624,11,1⟩]]
theorem home70_ok : scanChunk retry90 false 78 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry90 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry90 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,90,0,0,0,0,0⟩],
  [⟨8,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨9,90,1617,3560,5871915136,1,1⟩],
  [⟨10,90,1683,3560,6173884750,1,1⟩],
  [⟨10,90,1749,3560,6483146364,1,1⟩],
  [⟨10,90,1815,3560,6799744621,1,1⟩],
  [⟨11,90,1881,3560,7123714345,1,1⟩],
  [⟨11,90,1947,3560,7455081157,1,1⟩]]
theorem far20_ok : scanChunk retry90 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,90,2013,3560,7793862072,1,1⟩],
  [⟨12,90,2079,3560,8140066044,1,1⟩],
  [⟨12,90,2145,3560,8493694482,1,1⟩],
  [⟨12,90,2211,3560,8854741731,1,1⟩],
  [⟨13,90,2277,3560,9223195518,1,1⟩],
  [⟨13,90,2343,3560,9599037359,1,1⟩]]
theorem far30_ok : scanChunk retry90 true 39 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry90_scan : scans retry90 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry90_checked : retry90.Checked := by
  have h := retry90_scan
  let W := retry90
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry90_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end Pass90
end Aster71.Tests
end
