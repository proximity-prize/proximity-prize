import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastHigh : Trial := ⟨118,7,8,7,[1]⟩
namespace Pass52
theorem lastHigh_projection : checkProjection lastHigh = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨2,4,40,120,20971348,1,1⟩,⟨5,47,160,1840,74130816,4,1⟩,⟨48,187,1880,7440,263348091,1,1⟩],
  [⟨2,44,99,1720,210610393,4,1⟩,⟨45,187,1760,7440,368857327,1,1⟩],
  [⟨2,124,165,4920,457547853,4,1⟩,⟨125,187,4960,7440,475306645,1,1⟩],
  [⟨2,187,231,7440,691721877,4,1⟩],
  [⟨3,187,297,7440,822498996,4,1⟩],
  [⟨3,187,363,7440,956453020,1,1⟩],
  [⟨3,187,429,7440,1094103948,1,1⟩],
  [⟨4,187,495,7440,1235932755,1,1⟩],
  [⟨4,187,561,7440,1382385419,1,1⟩],
  [⟨4,187,627,7440,1533874742,1,1⟩]]
theorem home0_ok : scanChunk lastHigh false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,187,693,7440,1690781493,1,1⟩],
  [⟨5,187,759,7440,1853455440,1,1⟩],
  [⟨5,187,825,7440,2022216483,1,1⟩],
  [⟨6,187,891,7440,2197355942,1,1⟩],
  [⟨6,187,957,7440,2379138000,4,1⟩],
  [⟨6,187,1023,7440,2567801270,4,1⟩],
  [⟨7,187,1089,7440,2763560434,4,1⟩],
  [⟨7,187,1155,7440,2966607918,4,1⟩],
  [⟨7,187,1221,7440,3177115574,4,1⟩],
  [⟨8,187,1287,7440,3395236315,4,1⟩]]
theorem home10_ok : scanChunk lastHigh false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,187,1353,7440,3621105708,4,1⟩],
  [⟨8,187,1419,7440,3854843479,4,1⟩],
  [⟨9,187,1485,7440,4096554941,4,1⟩],
  [⟨9,187,1551,7440,4346332321,4,1⟩],
  [⟨9,187,1617,7440,4604255993,4,1⟩],
  [⟨10,187,1683,7440,4870395611,4,1⟩],
  [⟨10,187,1749,7440,5144811148,4,1⟩],
  [⟨10,187,1815,7440,5427553841,4,1⟩],
  [⟨11,187,1881,7440,5718667049,4,1⟩],
  [⟨11,187,1947,7440,6018187028,4,1⟩]]
theorem home20_ok : scanChunk lastHigh false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,187,2013,7440,6326143637,5,1⟩],
  [⟨12,187,2079,7440,6642560961,5,1⟩],
  [⟨12,187,2145,7440,6967457884,5,1⟩],
  [⟨12,187,2211,7440,7300848594,5,1⟩],
  [⟨13,187,2277,7440,7642743040,5,1⟩],
  [⟨13,187,2343,7440,7993147340,5,1⟩],
  [⟨13,187,2409,7440,8352064147,5,1⟩],
  [⟨14,187,2475,7440,8719492974,5,1⟩],
  [⟨14,187,2541,7440,9095430490,5,1⟩],
  [⟨14,186,2607,7400,9435478093,5,1⟩,⟨187,187,7440,7440,7995437217,1,1⟩]]
theorem home30_ok : scanChunk lastHigh false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,187,2673,7440,9872805567,5,1⟩],
  [⟨15,186,2739,7400,10225458518,5,1⟩,⟨187,187,7440,7440,8665404676,1,1⟩],
  [⟨15,184,2805,7320,10531006801,6,1⟩,⟨185,187,7360,7440,9011111359,1,1⟩],
  [⟨16,187,2871,7440,11102463265,6,1⟩],
  [⟨16,187,2937,7440,11529253259,6,1⟩],
  [⟨16,187,3003,7440,11964467761,6,1⟩],
  [⟨17,187,3069,7440,12408088103,6,1⟩],
  [⟨17,187,3135,7440,12860094346,6,1⟩],
  [⟨17,187,3201,7440,13320465373,6,1⟩],
  [⟨18,187,3267,7440,13789178981,6,1⟩]]
theorem home40_ok : scanChunk lastHigh false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,187,3333,7440,14266211956,7,1⟩],
  [⟨18,187,3399,7440,14751540146,7,1⟩],
  [⟨19,187,3465,7440,15245138525,7,1⟩],
  [⟨19,187,3531,7440,15746981248,7,1⟩],
  [⟨19,187,3597,7440,16257041702,7,1⟩],
  [⟨20,187,3663,7440,16775292556,7,1⟩],
  [⟨20,187,3729,7440,17301705801,8,1⟩],
  [⟨20,187,3795,7440,17836252789,8,1⟩],
  [⟨21,187,3861,7440,18378904263,8,1⟩],
  [⟨21,187,3927,7440,18929630396,8,1⟩]]
theorem home50_ok : scanChunk lastHigh false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,187,3993,7440,19488400810,9,1⟩],
  [⟨22,187,4059,7440,20055184609,9,1⟩],
  [⟨22,187,4125,7440,20629950396,9,1⟩],
  [⟨22,187,4191,7440,21212666300,10,1⟩],
  [⟨23,187,4257,7440,21803299987,10,1⟩],
  [⟨23,187,4323,7440,22401818684,11,1⟩],
  [⟨23,187,4389,7440,23008189192,11,1⟩],
  [⟨24,187,4455,7440,23622377898,12,1⟩],
  [⟨24,187,4521,7440,24244350790,13,1⟩],
  [⟨24,173,4587,6880,23011995289,13,1⟩,⟨174,187,6920,7440,20979093221,1,1⟩]]
theorem home60_ok : scanChunk lastHigh false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,168,4653,6680,22911860670,14,1⟩,⟨169,187,6720,7440,21516715848,1,1⟩],
  [⟨25,153,4719,6080,21372129757,14,1⟩,⟨154,187,6120,7440,22968415994,1,1⟩],
  [⟨25,137,4785,5440,19574758205,14,1⟩,⟨138,187,5480,7440,25051724927,1,1⟩]]
theorem home70_ok : scanChunk lastHigh false 76 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk lastHigh true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk lastHigh true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,93,0,0,0,0,0⟩],
  [⟨8,93,0,0,0,0,0⟩],
  [⟨9,93,0,0,0,0,0⟩],
  [⟨9,93,0,0,0,0,0⟩],
  [⟨9,93,0,0,0,0,0⟩],
  [⟨10,93,0,0,0,0,0⟩],
  [⟨10,93,0,0,0,0,0⟩],
  [⟨10,93,0,0,0,0,0⟩],
  [⟨11,93,1881,3680,2659003548,1,1⟩],
  [⟨11,93,1947,3680,2777825600,1,1⟩]]
theorem far20_ok : scanChunk lastHigh true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,93,2013,3680,2899108978,1,1⟩],
  [⟨12,93,2079,3680,3022862868,1,1⟩],
  [⟨12,93,2145,3680,3149093833,1,1⟩],
  [⟨12,93,2211,3680,3277805949,1,1⟩],
  [⟨13,93,2277,3680,3409000950,1,1⟩]]
theorem far30_ok : scanChunk lastHigh true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem lastHigh_scan : scans lastHigh home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem lastHigh_checked : lastHigh.Checked := by
  have h := lastHigh_scan
  let W := lastHigh
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound lastHigh_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass52
end Aster71.Tests
end
