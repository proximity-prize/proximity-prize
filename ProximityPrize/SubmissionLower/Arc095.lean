import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry95 : Trial := ⟨137,7,8,6,[1]⟩
namespace Pass95
theorem retry95_projection : checkProjection retry95 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨2,5,40,160,25898397,1,1⟩,⟨6,35,200,1360,121522726,4,1⟩,⟨36,187,1400,7440,283731088,1,1⟩],
  [⟨2,43,99,1680,224280992,4,1⟩,⟨44,187,1720,7440,397263512,1,1⟩],
  [⟨2,123,165,4880,490660891,4,1⟩,⟨124,187,4920,7440,511617607,1,1⟩],
  [⟨2,187,231,7440,743990217,4,1⟩],
  [⟨3,187,297,7440,883800480,4,1⟩],
  [⟨3,187,363,7440,1026577958,1,1⟩],
  [⟨3,187,429,7440,1172817990,1,1⟩],
  [⟨4,187,495,7440,1322980369,1,1⟩],
  [⟨4,187,561,7440,1477493838,1,1⟩],
  [⟨4,187,627,7440,1636758029,1,1⟩]]
theorem home0_ok : scanChunk retry95 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,187,693,7440,1801144503,1,1⟩],
  [⟨5,187,759,7440,1970997536,1,1⟩],
  [⟨5,187,825,7440,2146634920,1,1⟩],
  [⟨6,187,891,7440,2328348872,1,1⟩],
  [⟨6,187,957,7440,2516407065,1,1⟩],
  [⟨6,187,1023,7440,2711053782,4,1⟩],
  [⟨7,187,1089,7440,2912511160,4,1⟩],
  [⟨7,187,1155,7440,3120980496,4,1⟩],
  [⟨7,187,1221,7440,3336643582,4,1⟩],
  [⟨8,187,1287,7440,3559664050,4,1⟩]]
theorem home10_ok : scanChunk retry95 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,187,1353,7440,3790188692,4,1⟩],
  [⟨8,187,1419,7440,4028348750,4,1⟩],
  [⟨9,187,1485,7440,4274261150,4,1⟩],
  [⟨9,187,1551,7440,4528029682,4,1⟩],
  [⟨9,187,1617,7440,4789746102,4,1⟩],
  [⟨10,187,1683,7440,5059491175,4,1⟩],
  [⟨10,187,1749,7440,5337335638,4,1⟩],
  [⟨10,187,1815,7440,5623341091,4,1⟩],
  [⟨11,187,1881,7440,5917560819,4,1⟩],
  [⟨11,187,1947,7440,6220040546,4,1⟩]]
theorem home20_ok : scanChunk retry95 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,187,2013,7440,6530819120,4,1⟩],
  [⟨12,187,2079,7440,6849929146,4,1⟩],
  [⟨12,187,2145,7440,7177397549,4,1⟩],
  [⟨12,187,2211,7440,7513246101,4,1⟩],
  [⟨13,187,2277,7440,7857491879,4,1⟩],
  [⟨13,187,2343,7440,8210147699,5,1⟩],
  [⟨13,187,2409,7440,8571222495,5,1⟩],
  [⟨14,187,2475,7440,8940721665,5,1⟩],
  [⟨14,187,2541,7440,9318647384,5,1⟩],
  [⟨14,187,2607,7440,9704998888,5,1⟩]]
theorem home30_ok : scanChunk retry95 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,187,2673,7440,10099772727,5,1⟩],
  [⟨15,187,2739,7440,10502962994,5,1⟩],
  [⟨15,187,2805,7440,10914561532,5,1⟩],
  [⟨16,187,2871,7440,11334558120,5,1⟩],
  [⟨16,187,2937,7440,11762940643,5,1⟩],
  [⟨16,187,3003,7440,12199695241,5,1⟩],
  [⟨17,187,3069,7440,12644806449,5,1⟩],
  [⟨17,187,3135,7440,13098257319,6,1⟩],
  [⟨17,187,3201,7440,13560029531,6,1⟩],
  [⟨18,187,3267,7440,14030103495,6,1⟩]]
theorem home40_ok : scanChunk retry95 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,187,3333,7440,14508458440,6,1⟩],
  [⟨18,187,3399,7440,14995072501,6,1⟩],
  [⟨19,187,3465,7440,15489922789,6,1⟩],
  [⟨19,187,3531,7440,15992985461,6,1⟩],
  [⟨19,187,3597,7440,16504235778,6,1⟩],
  [⟨20,187,3663,7440,17023648167,6,1⟩],
  [⟨20,187,3729,7440,17551196264,7,1⟩],
  [⟨20,187,3795,7440,18086852963,7,1⟩],
  [⟨21,187,3861,7440,18630590458,7,1⟩],
  [⟨21,187,3927,7440,19182380279,7,1⟩]]
theorem home50_ok : scanChunk retry95 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,187,3993,7440,19742193326,7,1⟩],
  [⟨22,187,4059,7440,20309999903,8,1⟩],
  [⟨22,187,4125,7440,20885769742,8,1⟩],
  [⟨22,187,4191,7440,21469472031,8,1⟩],
  [⟨23,187,4257,7440,22061075437,8,1⟩],
  [⟨23,187,4323,7440,22660548128,8,1⟩],
  [⟨23,187,4389,7440,23267857790,9,1⟩],
  [⟨24,187,4455,7440,23882971648,9,1⟩],
  [⟨24,187,4521,7440,24505856480,9,1⟩],
  [⟨24,187,4587,7440,25136478629,10,1⟩]]
theorem home60_ok : scanChunk retry95 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,187,4653,7440,25774804022,10,1⟩],
  [⟨25,187,4719,7440,26420798179,11,1⟩],
  [⟨25,187,4785,7440,27074426223,11,1⟩]]
theorem home70_ok : scanChunk retry95 false 76 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,93,0,0,0,0,0⟩],
  [⟨2,93,0,0,0,0,0⟩],
  [⟨2,93,0,0,0,0,0⟩],
  [⟨2,93,0,0,0,0,0⟩],
  [⟨3,93,0,0,0,0,0⟩],
  [⟨3,93,0,0,0,0,0⟩],
  [⟨3,93,0,0,0,0,0⟩],
  [⟨4,93,0,0,0,0,0⟩],
  [⟨4,93,0,0,0,0,0⟩],
  [⟨4,93,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry95 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,93,0,0,0,0,0⟩],
  [⟨5,93,0,0,0,0,0⟩],
  [⟨5,93,0,0,0,0,0⟩],
  [⟨6,93,0,0,0,0,0⟩],
  [⟨6,93,0,0,0,0,0⟩],
  [⟨6,93,0,0,0,0,0⟩],
  [⟨7,93,0,0,0,0,0⟩],
  [⟨7,93,0,0,0,0,0⟩],
  [⟨7,93,0,0,0,0,0⟩],
  [⟨8,93,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry95 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,93,0,0,0,0,0⟩],
  [⟨8,93,0,0,0,0,0⟩],
  [⟨9,93,0,0,0,0,0⟩],
  [⟨9,93,0,0,0,0,0⟩],
  [⟨9,93,0,0,0,0,0⟩],
  [⟨10,93,0,0,0,0,0⟩],
  [⟨10,93,0,0,0,0,0⟩],
  [⟨10,93,0,0,0,0,0⟩],
  [⟨11,93,0,0,0,0,0⟩],
  [⟨11,93,0,0,0,0,0⟩]]
theorem far20_ok : scanChunk retry95 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,93,2013,3680,3043177140,1,1⟩],
  [⟨12,93,2079,3680,3169964921,1,1⟩],
  [⟨12,93,2145,3680,3299158902,1,1⟩],
  [⟨12,93,2211,3680,3430765741,1,1⟩],
  [⟨13,93,2277,3680,3564789745,1,1⟩]]
theorem far30_ok : scanChunk retry95 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry95_scan : scans retry95 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry95_checked : retry95.Checked := by
  have h := retry95_scan
  let W := retry95
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry95_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass95
end Aster71.Tests
end
