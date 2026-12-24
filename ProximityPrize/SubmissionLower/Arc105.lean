import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry105 : Trial := ⟨92,12,9,7,[]⟩
namespace Pass105
theorem retry105_projection : checkProjection retry105 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,5,33,160,41326538,1,1⟩,⟨6,72,200,2840,143732794,4,1⟩,⟨73,182,2880,7240,229428862,1,1⟩],
  [⟨2,75,99,2960,243635740,4,1⟩,⟨76,182,3000,7240,321561852,1,1⟩],
  [⟨2,182,165,7240,491801466,4,1⟩],
  [⟨2,182,231,7240,604489538,4,1⟩],
  [⟨3,182,297,7240,720001438,1,1⟩],
  [⟨3,182,363,7240,838931654,1,1⟩],
  [⟨3,182,429,7240,961821347,1,1⟩],
  [⟨4,182,495,7240,1089167096,1,1⟩],
  [⟨4,182,561,7240,1221424349,1,1⟩],
  [⟨4,182,627,7240,1359009291,1,1⟩]]
theorem home0_ok : scanChunk retry105 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,182,693,7240,1502300388,1,1⟩],
  [⟨5,182,759,7240,1651640013,1,1⟩],
  [⟨5,182,825,7240,1807336290,1,1⟩],
  [⟨6,182,891,7240,1969665143,1,1⟩],
  [⟨6,182,957,7240,2138872485,4,1⟩],
  [⟨6,182,1023,7240,2315176494,4,1⟩],
  [⟨7,182,1089,7240,2498769893,4,1⟩],
  [⟨7,182,1155,7240,2689822200,4,1⟩],
  [⟨7,182,1221,7240,2888481890,4,1⟩],
  [⟨8,182,1287,7240,3094878437,4,1⟩]]
theorem home10_ok : scanChunk retry105 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,182,1353,7240,3309124234,4,1⟩],
  [⟨8,182,1419,7240,3531316361,4,1⟩],
  [⟨9,182,1485,7240,3761538201,4,1⟩],
  [⟨9,182,1551,7240,3999860916,4,1⟩],
  [⟨9,182,1617,7240,4246344774,4,1⟩],
  [⟨10,182,1683,7240,4501040344,4,1⟩],
  [⟨10,182,1749,7240,4763989563,4,1⟩],
  [⟨10,182,1815,7240,5035226691,4,1⟩],
  [⟨11,182,1881,7240,5314779154,4,1⟩],
  [⟨11,182,1947,7240,5602668297,4,1⟩]]
theorem home20_ok : scanChunk retry105 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,182,2013,7240,5898910048,5,1⟩],
  [⟨12,182,2079,7240,6203515506,5,1⟩],
  [⟨12,182,2145,7240,6516491460,5,1⟩],
  [⟨12,182,2211,7240,6837840852,5,1⟩],
  [⟨13,182,2277,7240,7167563172,5,1⟩],
  [⟨13,182,2343,7240,7505654828,5,1⟩],
  [⟨13,182,2409,7240,7852109450,5,1⟩],
  [⟨14,182,2475,7240,8206918179,5,1⟩],
  [⟨14,182,2541,7240,8570069903,5,1⟩],
  [⟨14,182,2607,7240,8941551484,5,1⟩]]
theorem home30_ok : scanChunk retry105 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,182,2673,7240,9321347942,5,1⟩],
  [⟨15,182,2739,7240,9709442630,5,1⟩],
  [⟨15,182,2805,7240,10105817386,6,1⟩],
  [⟨16,182,2871,7240,10510452661,6,1⟩],
  [⟨16,182,2937,7240,10923327642,6,1⟩],
  [⟨16,182,3003,7240,11344420358,6,1⟩],
  [⟨17,182,3069,7240,11773707768,6,1⟩],
  [⟨17,182,3135,7240,12211165850,6,1⟩],
  [⟨17,182,3201,7240,12656769671,6,1⟩],
  [⟨18,182,3267,7240,13110493458,6,1⟩]]
theorem home40_ok : scanChunk retry105 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,182,3333,7240,13572310648,7,1⟩],
  [⟨18,182,3399,7240,14042193952,7,1⟩],
  [⟨19,182,3465,7240,14520115391,7,1⟩],
  [⟨19,182,3531,7240,15006046345,7,1⟩],
  [⟨19,182,3597,7240,15499957589,7,1⟩],
  [⟨20,182,3663,7240,16001819324,7,1⟩],
  [⟨20,182,3729,7240,16511601211,8,1⟩],
  [⟨20,182,3795,7240,17029272395,8,1⟩],
  [⟨21,182,3861,7240,17554801531,8,1⟩],
  [⟨21,182,3927,7240,18088156803,8,1⟩]]
theorem home50_ok : scanChunk retry105 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,182,3993,7240,18629305948,9,1⟩],
  [⟨22,182,4059,7240,19178216270,9,1⟩],
  [⟨22,182,4125,7240,19734854657,9,1⟩],
  [⟨22,182,4191,7240,20299187593,10,1⟩],
  [⟨23,182,4257,7240,20871181176,10,1⟩],
  [⟨23,182,4323,7240,21450801122,11,1⟩],
  [⟨23,182,4389,7240,22038012783,11,1⟩],
  [⟨24,182,4455,7240,22632781149,12,1⟩],
  [⟨24,182,4521,7240,23235070862,13,1⟩],
  [⟨24,182,4587,7240,23844846220,14,1⟩]]
theorem home60_ok : scanChunk retry105 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,182,4653,7240,24462071184,15,1⟩],
  [⟨25,182,4719,7240,25086709385,16,1⟩]]
theorem home70_ok : scanChunk retry105 false 75 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry105 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry105 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,91,0,0,0,0,0⟩],
  [⟨8,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨10,91,1683,3600,2098575752,1,1⟩],
  [⟨10,91,1749,3600,2203321694,1,1⟩],
  [⟨10,91,1815,3600,2310536852,1,1⟩],
  [⟨11,91,1881,3600,2420233863,1,1⟩],
  [⟨11,91,1947,3600,2532422265,1,1⟩]]
theorem far20_ok : scanChunk retry105 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,91,2013,3600,2647108696,1,1⟩],
  [⟨12,91,2079,3600,2764297074,1,1⟩],
  [⟨12,91,2145,3600,2883988770,1,1⟩],
  [⟨12,91,2211,3600,3006182770,1,1⟩],
  [⟨13,91,2277,3600,3130875821,1,1⟩]]
theorem far30_ok : scanChunk retry105 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry105_scan : scans retry105 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry105_checked : retry105.Checked := by
  have h := retry105_scan
  let W := retry105
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry105_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass105
end Aster71.Tests
end
