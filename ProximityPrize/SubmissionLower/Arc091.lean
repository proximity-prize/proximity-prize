import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry91 : Trial := ⟨85,15,9,10,[]⟩
namespace Pass91
theorem retry91_projection : checkProjection retry91 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,44211261,1,1⟩,⟨7,93,240,3680,157240687,4,1⟩,⟨94,179,3720,7120,218707041,1,1⟩],
  [⟨2,83,99,3280,246525366,5,1⟩,⟨84,179,3320,7120,306602095,1,1⟩],
  [⟨2,179,165,7120,469080664,4,1⟩],
  [⟨2,179,231,7120,576821751,1,1⟩],
  [⟨3,179,297,7120,687424159,1,1⟩],
  [⟨3,179,363,7120,801483739,1,1⟩],
  [⟨3,179,429,7120,919542053,1,1⟩],
  [⟨4,179,495,7120,1042094606,1,1⟩],
  [⟨4,179,561,7120,1169594190,1,1⟩],
  [⟨4,179,627,7120,1302452820,1,1⟩]]
theorem home0_ok : scanChunk retry91 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,179,693,7120,1441043436,1,1⟩],
  [⟨5,179,759,7120,1585701763,1,1⟩],
  [⟨5,179,825,7120,1736728385,1,1⟩],
  [⟨6,179,891,7120,1894391040,1,1⟩],
  [⟨6,179,957,7120,2058927028,4,1⟩],
  [⟨6,179,1023,7120,2230545691,4,1⟩],
  [⟨7,179,1089,7120,2409430863,4,1⟩],
  [⟨7,179,1155,7120,2595743266,4,1⟩],
  [⟨7,179,1221,7120,2789622778,4,1⟩],
  [⟨8,179,1287,7120,2991190568,4,1⟩]]
theorem home10_ok : scanChunk retry91 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,179,1353,7120,3200551078,4,1⟩],
  [⟨8,179,1419,7120,3417793827,4,1⟩],
  [⟨9,179,1485,7120,3642995061,4,1⟩],
  [⟨9,179,1551,7120,3876219234,4,1⟩],
  [⟨9,179,1617,7120,4117520340,4,1⟩],
  [⟨10,179,1683,7120,4366943099,4,1⟩],
  [⟨10,179,1749,7120,4624524013,4,1⟩],
  [⟨10,179,1815,7120,4890292299,4,1⟩],
  [⟨11,179,1881,7120,5164270716,4,1⟩],
  [⟨11,179,1947,7120,5446476294,4,1⟩]]
theorem home20_ok : scanChunk retry91 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,179,2013,7120,5736920978,5,1⟩],
  [⟨12,179,2079,7120,6035612189,5,1⟩],
  [⟨12,179,2145,7120,6342553325,5,1⟩],
  [⟨12,179,2211,7120,6657744194,5,1⟩],
  [⟨13,179,2277,7120,6981181403,5,1⟩],
  [⟨13,179,2343,7120,7312858692,5,1⟩],
  [⟨13,179,2409,7120,7652767233,5,1⟩],
  [⟨14,179,2475,7120,8000895889,5,1⟩],
  [⟨14,179,2541,7120,8357231447,5,1⟩],
  [⟨14,179,2607,7120,8721758819,5,1⟩]]
theorem home30_ok : scanChunk retry91 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,179,2673,7120,9094461220,5,1⟩],
  [⟨15,179,2739,7120,9475320328,5,1⟩],
  [⟨15,179,2805,7120,9864316421,6,1⟩],
  [⟨16,179,2871,7120,10261428502,6,1⟩],
  [⟨16,179,2937,7120,10666634404,6,1⟩],
  [⟨16,179,3003,7120,11079910892,6,1⟩],
  [⟨17,179,3069,7120,11501233745,6,1⟩],
  [⟨17,179,3135,7120,11930577830,6,1⟩],
  [⟨17,179,3201,7120,12367917176,6,1⟩],
  [⟨18,179,3267,7120,12813225025,6,1⟩]]
theorem home40_ok : scanChunk retry91 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,179,3333,7120,13266473895,7,1⟩],
  [⟨18,179,3399,7120,13727635617,7,1⟩],
  [⟨19,179,3465,7120,14196681387,7,1⟩],
  [⟨19,179,3531,7120,14673581797,7,1⟩],
  [⟨19,179,3597,7120,15158306872,7,1⟩],
  [⟨20,179,3663,7120,15650826099,7,1⟩],
  [⟨20,179,3729,7120,16151108455,8,1⟩],
  [⟨20,179,3795,7120,16659122428,8,1⟩],
  [⟨21,179,3861,7120,17174836043,8,1⟩],
  [⟨21,179,3927,7120,17698216878,8,1⟩]]
theorem home50_ok : scanChunk retry91 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,179,3993,7120,18229232081,9,1⟩],
  [⟨22,179,4059,7120,18767848389,9,1⟩],
  [⟨22,179,4125,7120,19314032139,9,1⟩],
  [⟨22,179,4191,7120,19867749279,10,1⟩],
  [⟨23,179,4257,7120,20428965382,10,1⟩],
  [⟨23,179,4323,7120,20997645657,11,1⟩],
  [⟨23,179,4389,7120,21573754953,11,1⟩],
  [⟨24,179,4455,7120,22157257771,12,5⟩],
  [⟨24,179,4521,7120,22748118269,12,5⟩],
  [⟨24,179,4587,7120,23346300270,13,5⟩]]
theorem home60_ok : scanChunk retry91 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,179,4653,7120,23951767266,14,5⟩],
  [⟨25,179,4719,7120,24564482424,16,5⟩]]
theorem home70_ok : scanChunk retry91 false 75 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry91 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry91 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,89,0,0,0,0,0⟩],
  [⟨8,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨9,89,1617,3520,1915445942,1,1⟩],
  [⟨10,89,1683,3520,2014454401,1,1⟩],
  [⟨10,89,1749,3520,2115877754,1,1⟩],
  [⟨10,89,1815,3520,2219729649,1,1⟩],
  [⟨11,89,1881,3520,2326020488,1,1⟩],
  [⟨11,89,1947,3520,2434757636,1,1⟩]]
theorem far20_ok : scanChunk retry91 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,89,2013,3520,2545945619,1,1⟩],
  [⟨12,89,2079,3520,2659586313,1,1⟩],
  [⟨12,89,2145,3520,2775679107,1,1⟩],
  [⟨12,89,2211,3520,2894221072,1,1⟩],
  [⟨13,89,2277,3520,3015207105,1,1⟩]]
theorem far30_ok : scanChunk retry91 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry91_scan : scans retry91 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry91_checked : retry91.Checked := by
  have h := retry91_scan
  let W := retry91
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry91_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass91
end Aster71.Tests
end
