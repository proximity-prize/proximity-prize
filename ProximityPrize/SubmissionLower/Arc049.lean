import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def afterThree : Trial := ⟨166,10,3,1,[20, 17, 14, 9, 3]⟩
namespace Pass49
theorem afterThree_projection : checkProjection afterThree = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨21,31,800,1200,125695417,1,1⟩,⟨32,184,1240,7320,309758831,4,1⟩],
  [⟨18,25,680,960,89347635,1,1⟩,⟨26,184,1000,7320,433528558,1,1⟩],
  [⟨15,64,560,2520,185364110,4,1⟩,⟨65,184,2560,7320,557952536,1,1⟩],
  [⟨10,11,360,400,93253883,1,1⟩,⟨12,157,440,6240,630655895,4,1⟩,⟨158,184,6280,7320,683703185,1,1⟩],
  [⟨4,11,297,400,131633310,4,1⟩,⟨12,184,440,7320,811271050,4,1⟩],
  [⟨3,135,363,5360,950805907,4,1⟩,⟨136,184,5400,7320,941076822,1,1⟩],
  [⟨3,184,429,7320,1272810197,4,1⟩],
  [⟨4,184,495,7320,1433353227,4,1⟩],
  [⟨4,184,561,7320,1597822680,4,1⟩],
  [⟨4,184,627,7320,1766590887,4,1⟩]]
theorem home0_ok : scanChunk afterThree false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,184,693,7320,1940007201,4,1⟩],
  [⟨5,184,759,7320,2118398625,4,1⟩],
  [⟨5,184,825,7320,2302070326,4,1⟩],
  [⟨6,184,891,7320,2491306183,4,1⟩],
  [⟨6,184,957,7320,2686369401,4,1⟩],
  [⟨6,184,1023,7320,2887503223,4,1⟩],
  [⟨7,184,1089,7320,3094931722,4,1⟩],
  [⟨7,184,1155,7320,3308860671,4,1⟩],
  [⟨7,184,1221,7320,3529478452,4,1⟩],
  [⟨8,184,1287,7320,3756957014,4,1⟩]]
theorem home10_ok : scanChunk afterThree false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,184,1353,7320,3991452831,4,1⟩],
  [⟨8,184,1419,7320,4233107877,4,1⟩],
  [⟨9,184,1485,7320,4482050573,4,1⟩],
  [⟨9,184,1551,7320,4738396720,4,1⟩],
  [⟨9,184,1617,7320,5002250399,4,1⟩],
  [⟨10,184,1683,7320,5273704830,4,1⟩],
  [⟨10,184,1749,7320,5552843187,4,1⟩],
  [⟨10,184,1815,7320,5839739374,4,1⟩],
  [⟨11,184,1881,7320,6134458749,4,1⟩],
  [⟨11,184,1947,7320,6437058799,4,1⟩]]
theorem home20_ok : scanChunk afterThree false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,184,2013,7320,6747589776,4,1⟩],
  [⟨12,184,2079,7320,7066095275,4,1⟩],
  [⟨12,184,2145,7320,7392612782,4,1⟩],
  [⟨12,184,2211,7320,7727174170,4,1⟩],
  [⟨13,184,2277,7320,8069806156,4,1⟩],
  [⟨13,184,2343,7320,8420530726,5,1⟩],
  [⟨13,184,2409,7320,8779365519,5,1⟩],
  [⟨14,184,2475,7320,9146324182,5,1⟩],
  [⟨14,184,2541,7320,9521416691,5,1⟩],
  [⟨14,184,2607,7320,9904649650,5,1⟩]]
theorem home30_ok : scanChunk afterThree false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,184,2673,7320,10296026559,5,1⟩],
  [⟨15,184,2739,7320,10695548058,5,1⟩],
  [⟨15,184,2805,7320,11103212153,5,1⟩],
  [⟨16,184,2871,7320,11519014423,5,1⟩],
  [⟨16,184,2937,7320,11942948199,5,1⟩],
  [⟨16,184,3003,7320,12375004742,5,1⟩],
  [⟨17,184,3069,7320,12815173390,5,1⟩],
  [⟨17,184,3135,7320,13263441705,5,1⟩],
  [⟨17,184,3201,7320,13719795598,6,1⟩],
  [⟨18,184,3267,7320,14184219444,6,1⟩]]
theorem home40_ok : scanChunk afterThree false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,184,3333,7320,14656696192,6,1⟩],
  [⟨18,184,3399,7320,15137207461,6,1⟩],
  [⟨19,184,3465,7320,15625733629,6,1⟩],
  [⟨19,184,3531,7320,16122253910,6,1⟩],
  [⟨19,184,3597,7320,16626746433,6,1⟩],
  [⟨20,184,3663,7320,17139188305,6,1⟩],
  [⟨20,184,3729,7320,17659555675,6,1⟩],
  [⟨20,184,3795,7320,18187823787,7,1⟩],
  [⟨21,184,3861,7320,18723967034,7,1⟩],
  [⟨21,184,3927,7320,19267959004,7,1⟩]]
theorem home50_ok : scanChunk afterThree false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,184,3993,7320,19819772523,7,1⟩],
  [⟨22,184,4059,7320,20379379690,7,1⟩],
  [⟨22,184,4125,7320,20946751921,7,1⟩],
  [⟨22,184,4191,7320,21521859973,8,1⟩],
  [⟨23,184,4257,7320,22104673980,8,1⟩],
  [⟨23,184,4323,7320,22695163476,8,1⟩],
  [⟨23,184,4389,7320,23293297425,8,1⟩],
  [⟨24,184,4455,7320,23899044238,9,1⟩],
  [⟨24,184,4521,7320,24512371799,9,1⟩],
  [⟨24,184,4587,7320,25133247484,9,1⟩]]
theorem home60_ok : scanChunk afterThree false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,184,4653,7320,25761638173,10,1⟩],
  [⟨25,184,4719,7320,26397510274,10,1⟩],
  [⟨25,184,4785,7320,27040829732,11,1⟩],
  [⟨26,184,4851,7320,27691562045,11,1⟩],
  [⟨26,184,4917,7320,28349672277,12,1⟩],
  [⟨26,178,4983,7080,28076342216,12,1⟩,⟨179,184,7120,7320,24471706025,1,1⟩],
  [⟨27,174,5049,6920,28081860112,13,1⟩,⟨175,184,6960,7320,25285836145,1,1⟩],
  [⟨27,161,5115,6400,26577104820,13,1⟩,⟨162,184,6440,7320,27064179049,1,1⟩]]
theorem home70_ok : scanChunk afterThree false 81 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk afterThree true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk afterThree true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,92,0,0,0,0,0⟩],
  [⟨8,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨10,92,0,0,0,0,0⟩],
  [⟨10,92,0,0,0,0,0⟩],
  [⟨10,92,0,0,0,0,0⟩],
  [⟨11,92,0,0,0,0,0⟩],
  [⟨11,92,0,0,0,0,0⟩]]
theorem far20_ok : scanChunk afterThree true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,92,0,0,0,0,0⟩],
  [⟨12,92,0,0,0,0,0⟩],
  [⟨12,92,0,0,0,0,0⟩],
  [⟨12,92,0,0,0,0,0⟩],
  [⟨13,92,2277,3640,3762454115,1,1⟩],
  [⟨13,92,2343,3640,3901788982,1,1⟩],
  [⟨13,92,2409,3640,4043419259,1,1⟩],
  [⟨14,92,2475,3640,4187345586,1,1⟩]]
theorem far30_ok : scanChunk afterThree true 41 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem afterThree_scan : scans afterThree home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem afterThree_checked : afterThree.Checked := by
  have h := afterThree_scan
  let W := afterThree
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound afterThree_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass49
end Aster71.Tests
end
