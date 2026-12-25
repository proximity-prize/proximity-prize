import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastLow : Trial := ⟨155,14,6,6,[7]⟩
namespace Pass51
theorem lastLow_projection : checkProjection lastLow = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨8,23,280,880,176350524,1,1⟩,⟨24,187,920,7440,903102784,4,1⟩],
  [⟨2,11,99,400,200493137,4,1⟩,⟨12,187,440,7440,1264149330,1,1⟩],
  [⟨2,97,165,3840,1384858788,4,1⟩,⟨98,187,3880,7440,1627380476,1,1⟩],
  [⟨2,187,231,7440,2365419842,4,1⟩],
  [⟨3,187,297,7440,2808008278,4,1⟩],
  [⟨3,187,363,7440,3259008200,1,1⟩],
  [⟨3,187,429,7440,3719845290,1,1⟩],
  [⟨4,187,495,7440,4191845513,1,1⟩],
  [⟨4,187,561,7440,4676249912,1,1⟩],
  [⟨4,187,627,7440,5174220891,1,1⟩]]
theorem home0_ok : scanChunk lastLow false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,187,693,7440,5686845314,1,1⟩],
  [⟨5,187,759,7440,6215136536,1,1⟩],
  [⟨5,187,825,7440,6760036244,1,1⟩],
  [⟨6,187,891,7440,7322416484,1,1⟩],
  [⟨6,187,957,7440,7903081985,1,1⟩],
  [⟨6,187,1023,7440,8502772798,1,1⟩],
  [⟨7,187,1089,7440,9122167213,1,1⟩],
  [⟨7,187,1155,7440,9761884885,1,1⟩],
  [⟨7,187,1221,7440,10422490103,1,1⟩],
  [⟨8,187,1287,7440,11104495128,4,1⟩]]
theorem home10_ok : scanChunk lastLow false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,187,1353,7440,11808363552,4,1⟩],
  [⟨8,187,1419,7440,12534513615,4,1⟩],
  [⟨9,187,1485,7440,13283321443,4,1⟩],
  [⟨9,187,1551,7440,14055124174,4,1⟩],
  [⟨9,187,1617,7440,14850222946,4,1⟩],
  [⟨10,187,1683,7440,15668885727,4,1⟩],
  [⟨10,187,1749,7440,16511349991,4,1⟩],
  [⟨10,187,1815,7440,17377825210,4,1⟩],
  [⟨11,187,1881,7440,18268495184,4,1⟩],
  [⟨11,187,1947,7440,19183520199,4,1⟩]]
theorem home20_ok : scanChunk lastLow false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,187,2013,7440,20123039018,4,1⟩],
  [⟨12,187,2079,7440,21087170719,4,1⟩],
  [⟨12,187,2145,7440,22076016377,4,1⟩],
  [⟨12,187,2211,7440,23089660610,4,1⟩],
  [⟨13,187,2277,7440,24128172987,4,1⟩],
  [⟨13,187,2343,7440,25191609318,4,1⟩],
  [⟨13,187,2409,7440,26280012826,4,1⟩],
  [⟨14,187,2475,7440,27393415213,4,1⟩],
  [⟨14,187,2541,7440,28531837635,4,1⟩],
  [⟨14,187,2607,7440,29695291581,4,1⟩]]
theorem home30_ok : scanChunk lastLow false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,187,2673,7440,30883779675,5,1⟩],
  [⟨15,187,2739,7440,32097296402,5,1⟩],
  [⟨15,187,2805,7440,33335828771,5,1⟩],
  [⟨16,187,2871,7440,34599356912,5,1⟩],
  [⟨16,187,2937,7440,35887854617,5,1⟩],
  [⟨16,187,3003,7440,37201289837,5,1⟩],
  [⟨17,187,3069,7440,38539625125,5,1⟩],
  [⟨17,187,3135,7440,39902818045,5,1⟩],
  [⟨17,187,3201,7440,41290821538,5,1⟩],
  [⟨18,187,3267,7440,42703584256,5,1⟩]]
theorem home40_ok : scanChunk lastLow false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,187,3333,7440,44141050868,5,1⟩],
  [⟨18,187,3399,7440,45603162334,5,1⟩],
  [⟨19,187,3465,7440,47089856154,5,1⟩],
  [⟨19,187,3531,7440,48601066601,5,1⟩],
  [⟨19,187,3597,7440,50136724921,6,1⟩],
  [⟨20,187,3663,7440,51696759530,6,1⟩],
  [⟨20,187,3729,7440,53281096176,6,1⟩],
  [⟨20,187,3795,7440,54889658104,6,1⟩],
  [⟨21,187,3861,7440,56522366194,6,1⟩],
  [⟨21,187,3927,7440,58179139090,6,1⟩]]
theorem home50_ok : scanChunk lastLow false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,187,3993,7440,59859893322,6,1⟩],
  [⟨22,187,4059,7440,61564543412,6,1⟩],
  [⟨22,187,4125,7440,63293001969,6,1⟩],
  [⟨22,187,4191,7440,65045179785,6,1⟩],
  [⟨23,187,4257,7440,66820985915,7,1⟩],
  [⟨23,187,4323,7440,68620327748,7,1⟩],
  [⟨23,187,4389,7440,70443111083,7,1⟩],
  [⟨24,187,4455,7440,72289240183,7,1⟩],
  [⟨24,187,4521,7440,74158617840,7,1⟩],
  [⟨24,187,4587,7440,76051145422,7,1⟩]]
theorem home60_ok : scanChunk lastLow false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,187,4653,7440,77966722923,7,1⟩],
  [⟨25,187,4719,7440,79905249006,8,1⟩],
  [⟨25,187,4785,7440,81866621043,8,1⟩],
  [⟨26,187,4851,7440,83850735153,8,1⟩],
  [⟨26,187,4917,7440,85857486232,8,1⟩],
  [⟨26,187,4983,7440,87886767986,9,1⟩],
  [⟨27,187,5049,7440,89938472959,9,1⟩]]
theorem home70_ok : scanChunk lastLow false 80 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk lastLow true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk lastLow true 23 13 far10 = true := by decide +kernel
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
theorem far20_ok : scanChunk lastLow true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,93,0,0,0,0,0⟩],
  [⟨12,93,0,0,0,0,0⟩],
  [⟨12,93,0,0,0,0,0⟩],
  [⟨12,93,2211,3680,10696315506,1,1⟩],
  [⟨13,93,2277,3680,11106080814,1,1⟩],
  [⟨13,93,2343,3680,11522935646,1,1⟩],
  [⟨13,93,2409,3680,11946885714,1,1⟩]]
theorem far30_ok : scanChunk lastLow true 40 33 far30 = true := by decide +kernel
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
