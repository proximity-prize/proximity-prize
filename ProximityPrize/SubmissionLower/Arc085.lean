import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry85 : Trial := ⟨92,16,8,21,[]⟩
namespace Pass85
theorem retry85_projection : checkProjection retry85 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,9,33,320,97865962,4,1⟩,⟨10,185,360,7360,392018565,4,1⟩],
  [⟨2,114,99,4520,510818428,4,1⟩,⟨115,185,4560,7360,970318871,1,1⟩],
  [⟨2,179,165,7120,1459515345,4,1⟩,⟨180,185,7160,7360,1251752457,1,1⟩],
  [⟨2,185,231,7360,1824600129,4,1⟩],
  [⟨3,185,297,7360,2173603693,1,1⟩],
  [⟨3,185,363,7360,2533109253,1,1⟩],
  [⟨3,185,429,7360,2904776057,1,1⟩],
  [⟨4,185,495,7360,3290125696,1,1⟩],
  [⟨4,185,561,7360,3690552520,1,1⟩],
  [⟨4,185,627,7360,4107329379,1,1⟩]]
theorem home0_ok : scanChunk retry85 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,185,693,7360,4541612441,1,1⟩],
  [⟨5,185,759,7360,4994446361,1,1⟩],
  [⟨5,185,825,7360,5466770120,1,1⟩],
  [⟨6,185,891,7360,5959423486,1,1⟩],
  [⟨6,185,957,7360,6473153927,4,1⟩],
  [⟨6,185,1023,7360,7008623738,4,1⟩],
  [⟨7,185,1089,7360,7566417199,4,1⟩],
  [⟨7,185,1155,7360,8147047577,4,1⟩],
  [⟨7,185,1221,7360,8750963852,4,1⟩],
  [⟨8,185,1287,7360,9378557074,4,1⟩]]
theorem home10_ok : scanChunk retry85 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,185,1353,7360,10030166280,4,1⟩],
  [⟨8,185,1419,7360,10706083961,4,1⟩],
  [⟨9,185,1485,7360,11406561044,4,1⟩],
  [⟨9,185,1551,7360,12131811422,4,1⟩],
  [⟨9,185,1617,7360,12882016025,4,1⟩],
  [⟨10,185,1683,7360,13657326479,4,1⟩],
  [⟨10,185,1749,7360,14457868364,4,1⟩],
  [⟨10,185,1815,7360,15283744123,4,1⟩],
  [⟨11,185,1881,7360,16135035632,4,1⟩],
  [⟨11,185,1947,7360,17011806488,4,1⟩]]
theorem home20_ok : scanChunk retry85 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,185,2013,7360,17914104023,5,1⟩],
  [⟨12,185,2079,7360,18841961088,5,1⟩],
  [⟨12,185,2145,7360,19795397619,5,1⟩],
  [⟨12,185,2211,7360,20774422032,5,1⟩],
  [⟨13,185,2277,7360,21779032437,5,1⟩],
  [⟨13,185,2343,7360,22809217721,5,1⟩],
  [⟨13,185,2409,7360,23864958496,5,1⟩],
  [⟨14,185,2475,7360,24946227936,5,1⟩],
  [⟨14,185,2541,7360,26052992518,5,1⟩],
  [⟨14,185,2607,7360,27185212675,5,1⟩]]
theorem home30_ok : scanChunk retry85 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,185,2673,7360,28342843371,5,1⟩],
  [⟨15,185,2739,7360,29525834613,5,1⟩],
  [⟨15,185,2805,7360,30734131903,6,1⟩],
  [⟨16,185,2871,7360,31967676632,6,1⟩],
  [⟨16,185,2937,7360,33226406443,6,1⟩],
  [⟨16,185,3003,7360,34510255537,6,1⟩],
  [⟨17,185,3069,7360,35819154959,6,1⟩],
  [⟨17,185,3135,7360,37153032842,6,1⟩],
  [⟨17,185,3201,7360,38511814627,6,1⟩],
  [⟨18,185,3267,7360,39895423264,6,1⟩]]
theorem home40_ok : scanChunk retry85 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,185,3333,7360,41303779383,7,1⟩],
  [⟨18,185,3399,7360,42736801453,7,1⟩],
  [⟨19,185,3465,7360,44194405918,7,1⟩],
  [⟨19,185,3531,7360,45676507328,7,1⟩],
  [⟨19,185,3597,7360,47183018444,7,1⟩],
  [⟨20,185,3663,7360,48713850341,7,1⟩],
  [⟨20,185,3729,7360,50268912499,8,1⟩],
  [⟨20,185,3795,7360,51848112880,8,1⟩],
  [⟨21,185,3861,7360,53451358001,8,1⟩],
  [⟨21,185,3927,7360,55078552999,8,1⟩]]
theorem home50_ok : scanChunk retry85 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,185,3993,7360,56729601689,8,1⟩],
  [⟨22,185,4059,7360,58404406615,9,1⟩],
  [⟨22,185,4125,7360,60102869097,9,1⟩],
  [⟨22,185,4191,7360,61824889275,9,1⟩],
  [⟨23,185,4257,7360,63570366144,10,1⟩],
  [⟨23,185,4323,7360,65339197586,10,1⟩],
  [⟨23,185,4389,7360,67131280408,11,1⟩],
  [⟨24,185,4455,7360,68946510359,11,6⟩],
  [⟨24,185,4521,7360,70784782163,12,6⟩],
  [⟨24,185,4587,7360,72645989537,12,6⟩]]
theorem home60_ok : scanChunk retry85 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,185,4653,7360,74530025211,14,6⟩],
  [⟨25,185,4719,7360,76436780944,14,6⟩],
  [⟨25,185,4785,7360,78366147543,16,6⟩],
  [⟨26,185,4851,7360,80318014873,16,6⟩],
  [⟨26,185,4917,7360,82292271873,18,6⟩]]
theorem home70_ok : scanChunk retry85 false 78 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry85 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry85 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,92,0,0,0,0,0⟩],
  [⟨8,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨10,92,1683,3640,6335403185,1,1⟩],
  [⟨10,92,1749,3640,6652415800,1,1⟩],
  [⟨10,92,1815,3640,6976952324,1,1⟩],
  [⟨11,92,1881,3640,7309051545,1,1⟩],
  [⟨11,92,1947,3640,7648742884,1,1⟩]]
theorem far20_ok : scanChunk retry85 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,92,2013,3640,7996046983,1,1⟩],
  [⟨12,92,2079,3640,8350976275,1,1⟩],
  [⟨12,92,2145,3640,8713535503,1,1⟩],
  [⟨12,92,2211,3640,9083722212,1,1⟩],
  [⟨13,92,2277,3640,9461527204,1,1⟩],
  [⟨13,92,2343,3640,9846934958,1,1⟩]]
theorem far30_ok : scanChunk retry85 true 39 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry85_scan : scans retry85 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry85_checked : retry85.Checked := by
  have h := retry85_scan
  let W := retry85
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry85_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end Pass85
end Aster71.Tests
end
