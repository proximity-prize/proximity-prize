import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def highB : Trial := ⟨89,22,7,26,[]⟩
namespace Pass54
theorem highB_projection : checkProjection highB = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,9,33,320,96257315,4,1⟩,⟨10,179,360,7120,379241890,4,1⟩],
  [⟨2,120,99,4760,515741640,4,1⟩,⟨121,179,4800,7120,938717410,1,1⟩],
  [⟨2,179,165,7120,818437582,4,1⟩],
  [⟨2,179,231,7120,1765235832,4,1⟩],
  [⟨3,179,297,7120,2102909876,1,1⟩],
  [⟨3,179,363,7120,2450745729,1,1⟩],
  [⟨3,179,429,7120,2810345944,1,1⟩],
  [⟨4,179,495,7120,3183179605,1,1⟩],
  [⟨4,179,561,7120,3570592471,1,1⟩],
  [⟨4,179,627,7120,3973812584,1,1⟩]]
theorem home0_ok : scanChunk highB false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,179,693,7120,4393954981,1,1⟩],
  [⟨5,179,759,7120,4832026733,1,1⟩],
  [⟨5,179,825,7120,5288932634,1,1⟩],
  [⟨6,179,891,7120,5765481471,1,1⟩],
  [⟨6,179,957,7120,6262392738,1,1⟩],
  [⟨6,179,1023,7120,6780303539,4,1⟩],
  [⟨7,179,1089,7120,7319775526,4,1⟩],
  [⟨7,179,1155,7120,7881301673,4,1⟩],
  [⟨7,179,1221,7120,8465312791,4,1⟩],
  [⟨8,179,1287,7120,9072183667,4,1⟩]]
theorem home10_ok : scanChunk highB false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,179,1353,7120,9702238799,4,1⟩],
  [⟨8,179,1419,7120,10355757669,4,1⟩],
  [⟨9,179,1485,7120,11032979568,4,1⟩],
  [⟨9,179,1551,7120,11734107966,4,1⟩],
  [⟨9,179,1617,7120,12459314452,4,1⟩],
  [⟨10,179,1683,7120,13208742265,4,1⟩],
  [⟨10,179,1749,7120,13982509443,4,1⟩],
  [⟨10,179,1815,7120,14780711634,4,1⟩],
  [⟨11,179,1881,7120,15603424576,4,1⟩],
  [⟨11,179,1947,7120,16450706310,4,1⟩]]
theorem home20_ok : scanChunk highB false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,179,2013,7120,17322599122,4,1⟩],
  [⟨12,179,2079,7120,18219131265,4,1⟩],
  [⟨12,179,2145,7120,19140318479,5,1⟩],
  [⟨12,179,2211,7120,20086165326,5,1⟩],
  [⟨13,179,2277,7120,21056666375,5,1⟩],
  [⟨13,179,2343,7120,22051807237,5,1⟩],
  [⟨13,179,2409,7120,23071565487,5,1⟩],
  [⟨14,179,2475,7120,24115911469,5,1⟩],
  [⟨14,179,2541,7120,25184809014,5,1⟩],
  [⟨14,179,2607,7120,26278216069,5,1⟩]]
theorem home30_ok : scanChunk highB false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,179,2673,7120,27396085250,5,1⟩],
  [⟨15,179,2739,7120,28538364340,5,1⟩],
  [⟨15,179,2805,7120,29704996721,5,1⟩],
  [⟨16,179,2871,7120,30895921763,5,1⟩],
  [⟨16,179,2937,7120,32111075161,5,1⟩],
  [⟨16,179,3003,7120,33350389242,6,1⟩],
  [⟨17,179,3069,7120,34613793234,6,1⟩],
  [⟨17,179,3135,7120,35901213505,6,1⟩],
  [⟨17,179,3201,7120,37212573774,6,1⟩],
  [⟨18,179,3267,7120,38547795304,6,1⟩]]
theorem home40_ok : scanChunk highB false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,179,3333,7120,39906797068,6,1⟩],
  [⟨18,179,3399,7120,41289495900,6,1⟩],
  [⟨19,179,3465,7120,42695806633,6,1⟩],
  [⟨19,179,3531,7120,44125642215,6,1⟩],
  [⟨19,179,3597,7120,45578913816,7,1⟩],
  [⟨20,179,3663,7120,47055530928,7,1⟩],
  [⟨20,179,3729,7120,48555401450,7,1⟩],
  [⟨20,179,3795,7120,50078431760,7,1⟩],
  [⟨21,179,3861,7120,51624526793,7,1⟩],
  [⟨21,179,3927,7120,53193590093,7,1⟩]]
theorem home50_ok : scanChunk highB false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,179,3993,7120,54785523878,8,1⟩],
  [⟨22,179,4059,7120,56400229081,8,1⟩],
  [⟨22,179,4125,7120,58037605403,8,1⟩],
  [⟨22,179,4191,7120,59697551345,8,1⟩],
  [⟨23,179,4257,7120,61379964250,8,1⟩],
  [⟨23,179,4323,7120,63084740333,9,6⟩],
  [⟨23,179,4389,7120,64811774709,9,6⟩],
  [⟨24,179,4455,7120,66560961419,9,6⟩],
  [⟨24,179,4521,7120,68332193455,9,6⟩],
  [⟨24,179,4587,7120,70125362780,10,6⟩]]
theorem home60_ok : scanChunk highB false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,179,4653,7120,71940360343,10,6⟩],
  [⟨25,179,4719,7120,73777076100,11,6⟩],
  [⟨25,179,4785,7120,75635399026,11,6⟩],
  [⟨26,179,4851,7120,77515217128,12,6⟩],
  [⟨26,179,4917,7120,79416417458,12,6⟩],
  [⟨26,179,4983,7120,81338886118,14,6⟩]]
theorem home70_ok : scanChunk highB false 79 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk highB true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk highB true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,89,0,0,0,0,0⟩],
  [⟨8,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨10,89,1683,3520,6126879785,1,1⟩],
  [⟨10,89,1749,3520,6433090493,1,1⟩],
  [⟨10,89,1815,3520,6746519788,1,1⟩],
  [⟨11,89,1881,3520,7067201494,1,1⟩],
  [⟨11,89,1947,3520,7395160321,1,1⟩]]
theorem far20_ok : scanChunk highB true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,89,2013,3520,7730412443,1,1⟩],
  [⟨12,89,2079,3520,8072966036,1,1⟩],
  [⟨12,89,2145,3520,8422821784,1,1⟩],
  [⟨12,89,2211,3520,8779973352,1,1⟩],
  [⟨13,89,2277,3520,9144407819,1,1⟩],
  [⟨13,89,2343,3520,9516106090,1,1⟩],
  [⟨13,89,2409,3520,9895043264,1,1⟩]]
theorem far30_ok : scanChunk highB true 40 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem highB_scan : scans highB home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem highB_checked : highB.Checked := by
  have h := highB_scan
  let W := highB
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound highB_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end Pass54
end Aster71.Tests
end
