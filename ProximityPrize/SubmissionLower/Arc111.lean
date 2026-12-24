import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry111 : Trial := ⟨86,12,10,7,[]⟩
namespace Pass111
theorem retry111_projection : checkProjection retry111 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,7,33,240,48567120,4,1⟩,⟨8,125,280,4960,183601696,4,1⟩,⟨126,182,5000,7240,221834992,1,1⟩],
  [⟨2,88,99,3480,255403450,4,1⟩,⟨89,182,3520,7240,310988610,1,1⟩],
  [⟨2,182,165,7240,475800260,4,1⟩],
  [⟨2,182,231,7240,585101746,1,1⟩],
  [⟨3,182,297,7240,697318977,1,1⟩],
  [⟨3,182,363,7240,813059191,1,1⟩],
  [⟨3,182,429,7240,932874326,1,1⟩],
  [⟨4,182,495,7240,1057269359,1,1⟩],
  [⟨4,182,561,7240,1186705683,1,1⟩],
  [⟨4,182,627,7240,1321603078,1,1⟩]]
theorem home0_ok : scanChunk retry111 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,182,693,7240,1462341453,1,1⟩],
  [⟨5,182,759,7240,1609262741,1,1⟩],
  [⟨5,182,825,7240,1762673037,1,1⟩],
  [⟨6,182,891,7240,1922844941,1,1⟩],
  [⟨6,182,957,7240,2090020032,4,1⟩],
  [⟨6,182,1023,7240,2264411400,4,1⟩],
  [⟨7,182,1089,7240,2446206162,4,1⟩],
  [⟨7,182,1155,7240,2635567904,4,1⟩],
  [⟨7,182,1221,7240,2832639005,4,1⟩],
  [⟨8,182,1287,7240,3037542816,4,1⟩]]
theorem home10_ok : scanChunk retry111 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,182,1353,7240,3250385682,4,1⟩],
  [⟨8,182,1419,7240,3471258785,4,1⟩],
  [⟨9,182,1485,7240,3700239826,4,1⟩],
  [⟨9,182,1551,7240,3937394533,4,1⟩],
  [⟨9,182,1617,7240,4182778020,4,1⟩],
  [⟨10,182,1683,7240,4436435992,4,1⟩],
  [⟨10,182,1749,7240,4698405824,4,1⟩],
  [⟨10,182,1815,7240,4968717506,4,1⟩],
  [⟨11,182,1881,7240,5247394487,4,1⟩],
  [⟨11,182,1947,7240,5534454413,4,1⟩]]
theorem home20_ok : scanChunk retry111 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,182,2013,7240,5829909784,5,1⟩],
  [⟨12,182,2079,7240,6133768522,5,1⟩],
  [⟨12,182,2145,7240,6446034482,5,1⟩],
  [⟨12,182,2211,7240,6766707890,5,1⟩],
  [⟨13,182,2277,7240,7095785736,5,1⟩],
  [⟨13,182,2343,7240,7433262115,5,1⟩],
  [⟨13,182,2409,7240,7779128531,5,1⟩],
  [⟨14,182,2475,7240,8133374158,5,1⟩],
  [⟨14,182,2541,7240,8495986077,5,1⟩],
  [⟨14,182,2607,7240,8866949478,5,1⟩]]
theorem home30_ok : scanChunk retry111 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,182,2673,7240,9246247844,5,1⟩],
  [⟨15,182,2739,7240,9633863107,6,1⟩],
  [⟨15,182,2805,7240,10029775795,6,1⟩],
  [⟨16,182,2871,7240,10433965149,6,1⟩],
  [⟨16,182,2937,7240,10846409239,6,1⟩],
  [⟨16,182,3003,7240,11267085061,6,1⟩],
  [⟨17,182,3069,7240,11695968620,6,1⟩],
  [⟨17,182,3135,7240,12133035010,6,1⟩],
  [⟨17,182,3201,7240,12578258481,6,1⟩],
  [⟨18,182,3267,7240,13031612500,6,1⟩]]
theorem home40_ok : scanChunk retry111 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,182,3333,7240,13493069804,7,1⟩],
  [⟨18,182,3399,7240,13962602450,7,1⟩],
  [⟨19,182,3465,7240,14440181855,7,1⟩],
  [⟨19,182,3531,7240,14925778837,7,1⟩],
  [⟨19,182,3597,7240,15419363646,7,1⟩],
  [⟨20,182,3663,7240,15920906000,8,1⟩],
  [⟨20,182,3729,7240,16430375103,8,1⟩],
  [⟨20,182,3795,7240,16947739680,8,1⟩],
  [⟨21,182,3861,7240,17472967991,8,1⟩],
  [⟨21,182,3927,7240,18006027853,8,1⟩]]
theorem home50_ok : scanChunk retry111 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,182,3993,7240,18546886659,9,1⟩],
  [⟨22,182,4059,7240,19095511391,9,1⟩],
  [⟨22,182,4125,7240,19651868638,9,1⟩],
  [⟨22,182,4191,7240,20215924603,10,1⟩],
  [⟨23,182,4257,7240,20787645118,10,1⟩],
  [⟨23,182,4323,7240,21366995654,11,1⟩],
  [⟨23,182,4389,7240,21953941330,11,1⟩],
  [⟨24,182,4455,7240,22548446919,12,1⟩],
  [⟨24,182,4521,7240,23150476857,13,1⟩],
  [⟨24,182,4587,7240,23759995249,14,1⟩]]
theorem home60_ok : scanChunk retry111 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,182,4653,7240,24376965876,14,1⟩]]
theorem home70_ok : scanChunk retry111 false 74 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry111 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry111 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,91,0,0,0,0,0⟩],
  [⟨8,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨9,91,1617,3600,1952105297,1,1⟩],
  [⟨10,91,1683,3600,2053263518,1,1⟩],
  [⟨10,91,1749,3600,2156909308,1,1⟩],
  [⟨10,91,1815,3600,2263057249,1,1⟩],
  [⟨11,91,1881,3600,2371718611,1,1⟩],
  [⟨11,91,1947,3600,2482901571,1,1⟩]]
theorem far20_ok : scanChunk retry111 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,91,2013,3600,2596611420,1,1⟩],
  [⟨12,91,2079,3600,2712850749,1,1⟩],
  [⟨12,91,2145,3600,2831619633,1,1⟩],
  [⟨12,91,2211,3600,2952915788,1,1⟩]]
theorem far30_ok : scanChunk retry111 true 37 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry111_scan : scans retry111 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry111_checked : retry111.Checked := by
  have h := retry111_scan
  let W := retry111
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry111_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass111
end Aster71.Tests
end
