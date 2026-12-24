import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry101 : Trial := ⟨85,19,8,7,[]⟩
namespace Pass101
theorem retry101_projection : checkProjection retry101 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,44211261,1,1⟩,⟨7,89,240,3520,153788348,4,1⟩,⟨90,175,3560,6960,216233772,1,1⟩],
  [⟨2,84,99,3320,248021743,4,1⟩,⟨85,175,3360,6960,303116687,1,1⟩],
  [⟨2,175,165,6960,463697632,4,1⟩],
  [⟨2,175,231,6960,570114935,1,1⟩],
  [⟨3,175,297,6960,679300295,1,1⟩],
  [⟨3,175,363,6960,791831524,1,1⟩],
  [⟨3,175,429,6960,908233932,1,1⟩],
  [⟨4,175,495,6960,1028988529,1,1⟩],
  [⟨4,175,561,6960,1154535322,1,1⟩],
  [⟨4,175,627,6960,1285275188,1,1⟩]]
theorem home0_ok : scanChunk retry101 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,175,693,6960,1421571481,1,1⟩],
  [⟨5,175,759,6960,1563751769,1,1⟩],
  [⟨5,175,825,6960,1712109770,1,1⟩],
  [⟨6,175,891,6960,1866907505,1,1⟩],
  [⟨6,175,957,6960,2028377564,1,1⟩],
  [⟨6,175,1023,6960,2196725444,4,1⟩],
  [⟨7,175,1089,6960,2372131879,4,1⟩],
  [⟨7,175,1155,6960,2554755106,4,1⟩],
  [⟨7,175,1221,6960,2744733045,4,1⟩],
  [⟨8,175,1287,6960,2942185333,4,1⟩]]
theorem home10_ok : scanChunk retry101 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,175,1353,6960,3147215231,4,1⟩],
  [⟨8,175,1419,6960,3359911361,4,1⟩],
  [⟨9,175,1485,6960,3580349301,4,1⟩],
  [⟨9,175,1551,6960,3808593020,4,1⟩],
  [⟨9,175,1617,6960,4044696167,4,1⟩],
  [⟨10,175,1683,6960,4288703229,4,1⟩],
  [⟨10,175,1749,6960,4540650561,4,1⟩],
  [⟨10,175,1815,6960,4800567295,4,1⟩],
  [⟨11,175,1881,6960,5068476154,4,1⟩],
  [⟨11,175,1947,6960,5344394164,4,1⟩]]
theorem home20_ok : scanChunk retry101 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,175,2013,6960,5628333286,4,1⟩],
  [⟨12,175,2079,6960,5920300975,4,1⟩],
  [⟨12,175,2145,6960,6220300667,4,1⟩],
  [⟨12,175,2211,6960,6528332210,5,1⟩],
  [⟨13,175,2277,6960,6844392249,5,1⟩],
  [⟨13,175,2343,6960,7168474555,5,1⟩],
  [⟨13,175,2409,6960,7500570323,5,1⟩],
  [⟨14,175,2475,6960,7840668431,5,1⟩],
  [⟨14,175,2541,6960,8188755669,5,1⟩],
  [⟨14,175,2607,6960,8544816938,5,1⟩]]
theorem home30_ok : scanChunk retry101 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,175,2673,6960,8908835432,5,1⟩],
  [⟨15,175,2739,6960,9280792794,5,1⟩],
  [⟨15,175,2805,6960,9660669252,5,1⟩],
  [⟨16,175,2871,6960,10048443747,5,1⟩],
  [⟨16,175,2937,6960,10444094039,5,1⟩],
  [⟨16,175,3003,6960,10847596803,6,1⟩],
  [⟨17,175,3069,6960,11258927715,6,1⟩],
  [⟨17,175,3135,6960,11678061531,6,1⟩],
  [⟨17,175,3201,6960,12104972150,6,1⟩],
  [⟨18,175,3267,6960,12539632676,6,1⟩]]
theorem home40_ok : scanChunk retry101 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,175,3333,6960,12982015474,6,1⟩],
  [⟨18,175,3399,6960,13432092214,6,1⟩],
  [⟨19,175,3465,6960,13889833913,6,1⟩],
  [⟨19,175,3531,6960,14355210979,6,1⟩],
  [⟨19,175,3597,6960,14828193237,7,1⟩],
  [⟨20,175,3663,6960,15308749966,7,1⟩],
  [⟨20,175,3729,6960,15796849920,7,1⟩],
  [⟨20,175,3795,6960,16292461360,7,1⟩],
  [⟨21,175,3861,6960,16795552066,7,1⟩],
  [⟨21,175,3927,6960,17306089365,7,1⟩]]
theorem home50_ok : scanChunk retry101 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,175,3993,6960,17824040144,8,1⟩],
  [⟨22,175,4059,6960,18349370865,8,1⟩],
  [⟨22,175,4125,6960,18882047582,8,1⟩],
  [⟨22,175,4191,6960,19422035952,8,1⟩],
  [⟨23,175,4257,6960,19969301246,9,1⟩],
  [⟨23,175,4323,6960,20523808357,9,1⟩],
  [⟨23,175,4389,6960,21085521813,9,1⟩],
  [⟨24,175,4455,6960,21654405782,9,1⟩],
  [⟨24,175,4521,6960,22230424081,10,1⟩],
  [⟨24,175,4587,6960,22813540181,10,1⟩]]
theorem home60_ok : scanChunk retry101 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,175,4653,6960,23403717211,11,1⟩],
  [⟨25,175,4719,6960,24000917968,11,5⟩],
  [⟨25,175,4785,6960,24605104915,12,5⟩]]
theorem home70_ok : scanChunk retry101 false 76 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,87,0,0,0,0,0⟩],
  [⟨2,87,0,0,0,0,0⟩],
  [⟨2,87,0,0,0,0,0⟩],
  [⟨2,87,0,0,0,0,0⟩],
  [⟨3,87,0,0,0,0,0⟩],
  [⟨3,87,0,0,0,0,0⟩],
  [⟨3,87,0,0,0,0,0⟩],
  [⟨4,87,0,0,0,0,0⟩],
  [⟨4,87,0,0,0,0,0⟩],
  [⟨4,87,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry101 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,87,0,0,0,0,0⟩],
  [⟨5,87,0,0,0,0,0⟩],
  [⟨5,87,0,0,0,0,0⟩],
  [⟨6,87,0,0,0,0,0⟩],
  [⟨6,87,0,0,0,0,0⟩],
  [⟨6,87,0,0,0,0,0⟩],
  [⟨7,87,0,0,0,0,0⟩],
  [⟨7,87,0,0,0,0,0⟩],
  [⟨7,87,0,0,0,0,0⟩],
  [⟨8,87,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry101 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,87,0,0,0,0,0⟩],
  [⟨8,87,0,0,0,0,0⟩],
  [⟨9,87,0,0,0,0,0⟩],
  [⟨9,87,0,0,0,0,0⟩],
  [⟨9,87,1617,3440,1886169162,1,1⟩],
  [⟨10,87,1683,3440,1983219478,1,1⟩],
  [⟨10,87,1749,3440,2082606381,1,1⟩],
  [⟨10,87,1815,3440,2184342805,1,1⟩],
  [⟨11,87,1881,3440,2288438500,1,1⟩],
  [⟨11,87,1947,3440,2394900234,1,1⟩]]
theorem far20_ok : scanChunk retry101 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,87,2013,3440,2503731981,1,1⟩],
  [⟨12,87,2079,3440,2614935104,1,1⟩],
  [⟨12,87,2145,3440,2728508515,1,1⟩],
  [⟨12,87,2211,3440,2844448834,1,1⟩],
  [⟨13,87,2277,3440,2962750530,1,1⟩]]
theorem far30_ok : scanChunk retry101 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry101_scan : scans retry101 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry101_checked : retry101.Checked := by
  have h := retry101_scan
  let W := retry101
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry101_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass101
end Aster71.Tests
end
