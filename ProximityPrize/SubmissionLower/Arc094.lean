import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry94 : Trial := ⟨91,14,10,10,[]⟩
namespace Pass94
theorem retry94_projection : checkProjection retry94 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,7,33,240,149522566,4,1⟩,⟨8,126,280,5000,567455648,4,1⟩,⟨127,187,5040,7440,692239895,1,1⟩],
  [⟨2,91,99,3600,799639999,4,1⟩,⟨92,187,3640,7440,970337994,1,1⟩],
  [⟨2,187,165,7440,1484465892,4,1⟩],
  [⟨2,187,231,7440,1825105941,1,1⟩],
  [⟨3,187,297,7440,2174608914,1,1⟩],
  [⟨3,187,363,7440,2534831169,1,1⟩],
  [⟨3,187,429,7440,2907461575,1,1⟩],
  [⟨4,187,495,7440,3294047594,1,1⟩],
  [⟨4,187,561,7440,3696005717,1,1⟩],
  [⟨4,187,627,7440,4114627336,1,1⟩]]
theorem home0_ok : scanChunk retry94 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,187,693,7440,4551083809,1,1⟩],
  [⟨5,187,759,7440,5006431923,1,1⟩],
  [⟨5,187,825,7440,5481620074,1,1⟩],
  [⟨6,187,891,7440,5977495091,1,1⟩],
  [⟨6,187,957,7440,6494809488,1,1⟩],
  [⟨6,187,1023,7440,7034228928,4,1⟩],
  [⟨7,187,1089,7440,7596339678,4,1⟩],
  [⟨7,187,1155,7440,8181655887,4,1⟩],
  [⟨7,187,1221,7440,8790626544,4,1⟩],
  [⟨8,187,1287,7440,9423642034,4,1⟩]]
theorem home10_ok : scanChunk retry94 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,187,1353,7440,10081040230,4,1⟩],
  [⟨8,187,1419,7440,10763112093,4,1⟩],
  [⟨9,187,1485,7440,11470106774,4,1⟩],
  [⟨9,187,1551,7440,12202236228,4,1⟩],
  [⟨9,187,1617,7440,12959679366,4,1⟩],
  [⟨10,187,1683,7440,13742585761,4,1⟩],
  [⟨10,187,1749,7440,14551078957,4,1⟩],
  [⟨10,187,1815,7440,15385259400,4,1⟩],
  [⟨11,187,1881,7440,16245207045,4,1⟩],
  [⟨11,187,1947,7440,17130983648,4,1⟩]]
theorem home20_ok : scanChunk retry94 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,187,2013,7440,18042634796,4,1⟩],
  [⟨12,187,2079,7440,18980191697,4,1⟩],
  [⟨12,187,2145,7440,19943672751,5,1⟩],
  [⟨12,187,2211,7440,20933084942,5,1⟩],
  [⟨13,187,2277,7440,21948425057,5,1⟩],
  [⟨13,187,2343,7440,22989680759,5,1⟩],
  [⟨13,187,2409,7440,24056831538,5,1⟩],
  [⟨14,187,2475,7440,25149849540,5,1⟩],
  [⟨14,187,2541,7440,26268700309,5,1⟩],
  [⟨14,187,2607,7440,27413343428,5,1⟩]]
theorem home30_ok : scanChunk retry94 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,187,2673,7440,28583733096,5,1⟩],
  [⟨15,187,2739,7440,29779818632,5,1⟩],
  [⟨15,187,2805,7440,31001544920,5,1⟩],
  [⟨16,187,2871,7440,32248852810,5,1⟩],
  [⟨16,187,2937,7440,33521679462,6,1⟩],
  [⟨16,187,3003,7440,34819958658,6,1⟩],
  [⟨17,187,3069,7440,36143621079,6,1⟩],
  [⟨17,187,3135,7440,37492594550,6,1⟩],
  [⟨17,187,3201,7440,38866804256,6,1⟩],
  [⟨18,187,3267,7440,40266172934,6,1⟩]]
theorem home40_ok : scanChunk retry94 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,187,3333,7440,41690621049,6,1⟩],
  [⟨18,187,3399,7440,43140066947,6,1⟩],
  [⟨19,187,3465,7440,44614426989,6,1⟩],
  [⟨19,187,3531,7440,46113615678,7,1⟩],
  [⟨19,187,3597,7440,47637545764,7,1⟩],
  [⟨20,187,3663,7440,49186128348,7,1⟩],
  [⟨20,187,3729,7440,50759272962,7,1⟩],
  [⟨20,187,3795,7440,52356887655,7,1⟩],
  [⟨21,187,3861,7440,53978879057,7,1⟩],
  [⟨21,187,3927,7440,55625152449,8,1⟩]]
theorem home50_ok : scanChunk retry94 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,187,3993,7440,57295611813,8,1⟩],
  [⟨22,187,4059,7440,58990159887,8,1⟩],
  [⟨22,187,4125,7440,60708698210,8,1⟩],
  [⟨22,187,4191,7440,62451127160,8,1⟩],
  [⟨23,187,4257,7440,64217345996,9,1⟩],
  [⟨23,187,4323,7440,66007252888,9,1⟩],
  [⟨23,187,4389,7440,67820744946,9,1⟩],
  [⟨24,187,4455,7440,69657718247,9,1⟩],
  [⟨24,187,4521,7440,71518067861,10,1⟩],
  [⟨24,187,4587,7440,73401687870,10,1⟩]]
theorem home60_ok : scanChunk retry94 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,187,4653,7440,75308471387,11,1⟩],
  [⟨25,187,4719,7440,77238310576,11,1⟩],
  [⟨25,187,4785,7440,79191096662,12,1⟩]]
theorem home70_ok : scanChunk retry94 false 76 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry94 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry94 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,93,0,0,0,0,0⟩],
  [⟨8,93,0,0,0,0,0⟩],
  [⟨9,93,0,0,0,0,0⟩],
  [⟨9,93,0,0,0,0,0⟩],
  [⟨9,93,1617,3680,6047981273,1,1⟩],
  [⟨10,93,1683,3680,6359891248,1,1⟩],
  [⟨10,93,1749,3680,6679410480,1,1⟩],
  [⟨10,93,1815,3680,7006588167,1,1⟩],
  [⟨11,93,1881,3680,7341463397,1,1⟩],
  [⟨11,93,1947,3680,7684065804,1,1⟩]]
theorem far20_ok : scanChunk retry94 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,93,2013,3680,8034416182,1,1⟩],
  [⟨12,93,2079,3680,8392527057,1,1⟩],
  [⟨12,93,2145,3680,8758403227,1,1⟩],
  [⟨12,93,2211,3680,9132042262,1,1⟩],
  [⟨13,93,2277,3680,9513434966,1,1⟩]]
theorem far30_ok : scanChunk retry94 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry94_scan : scans retry94 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry94_checked : retry94.Checked := by
  have h := retry94_scan
  let W := retry94
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry94_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end Pass94
end Aster71.Tests
end
