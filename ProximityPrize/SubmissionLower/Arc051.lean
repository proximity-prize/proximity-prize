import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastLow : Trial := ⟨220,15,6,14,[9, 4]⟩
namespace PasslastLow
theorem projection_ok : checkProjection lastLow = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,182,4785,7240,250907632431,9,12⟩],
  [⟨26,182,4851,7240,256808447729,9,12⟩],
  [⟨26,182,4917,7240,262775383429,10,12⟩],
  [⟨26,182,4983,7240,268808132465,10,12⟩]]
theorem home72_ok : scanChunk lastLow false 79 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,182,4191,7240,200823892318,7,12⟩],
  [⟨23,182,4257,7240,206116647009,7,12⟩],
  [⟨23,182,4323,7240,211478050580,8,12⟩],
  [⟨23,182,4389,7240,216907845428,8,12⟩],
  [⟨24,182,4455,7240,222405767563,8,12⟩],
  [⟨24,182,4521,7240,227971546868,8,12⟩],
  [⟨24,182,4587,7240,233604907352,8,12⟩],
  [⟨25,182,4653,7240,239305567373,9,12⟩],
  [⟨25,182,4719,7240,245073239844,9,12⟩]]
theorem home63_ok : scanChunk lastLow false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,182,3597,7240,156317227444,6,12⟩],
  [⟨20,182,3663,7240,160981767347,6,12⟩],
  [⟨20,182,3729,7240,165716930755,6,12⟩],
  [⟨20,182,3795,7240,170522533833,6,12⟩],
  [⟨21,182,3861,7240,175398382717,6,12⟩],
  [⟨21,182,3927,7240,180344274060,6,12⟩],
  [⟨21,182,3993,7240,185359995536,7,12⟩],
  [⟨22,182,4059,7240,190445326304,7,12⟩],
  [⟨22,182,4125,7240,195600037436,7,12⟩]]
theorem home54_ok : scanChunk lastLow false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,182,3003,7240,117538938462,5,12⟩],
  [⟨17,182,3069,7240,121561586069,5,12⟩],
  [⟨17,182,3135,7240,125655944024,5,12⟩],
  [⟨17,182,3201,7240,129821952391,5,12⟩],
  [⟨18,182,3267,7240,134059533673,5,12⟩],
  [⟨18,182,3333,7240,138368593940,5,12⟩],
  [⟨18,182,3399,7240,142749023875,5,12⟩],
  [⟨19,182,3465,7240,147200699739,6,12⟩],
  [⟨19,182,3531,7240,151723484258,6,12⟩]]
theorem home45_ok : scanChunk lastLow false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,182,2409,7240,84561497756,5,10⟩],
  [⟨14,182,2475,7240,87939651035,5,10⟩],
  [⟨14,182,2541,7240,91389022933,5,10⟩],
  [⟨14,182,2607,7240,94909781097,5,11⟩],
  [⟨15,182,2673,7240,98502060088,5,11⟩],
  [⟨15,182,2739,7240,102165963695,5,11⟩],
  [⟨15,182,2805,7240,105901567076,5,12⟩],
  [⟨16,182,2871,7240,109708918732,5,12⟩],
  [⟨16,182,2937,7240,113588042344,5,12⟩]]
theorem home36_ok : scanChunk lastLow false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,182,1815,7240,57315368580,5,7⟩],
  [⟨11,182,1881,7240,60066950308,5,7⟩],
  [⟨11,182,1947,7240,62886274543,5,8⟩],
  [⟨11,182,2013,7240,65773943737,5,8⟩],
  [⟨12,182,2079,7240,68730497165,5,8⟩],
  [⟨12,182,2145,7240,71756415199,5,8⟩],
  [⟨12,182,2211,7240,74852123327,5,9⟩],
  [⟨13,182,2277,7240,78017995941,5,9⟩],
  [⟨13,182,2343,7240,81254359882,5,9⟩]]
theorem home27_ok : scanChunk lastLow false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,182,1221,7240,35462688748,5,5⟩],
  [⟨8,182,1287,7240,37644525931,5,5⟩],
  [⟨8,182,1353,7240,39885026722,5,5⟩],
  [⟨8,182,1419,7240,42185589501,5,6⟩],
  [⟨9,182,1485,7240,44547502127,5,6⟩],
  [⟨9,182,1551,7240,46971947648,5,6⟩],
  [⟨9,182,1617,7240,49460010009,5,6⟩],
  [⟨10,182,1683,7240,52012679690,5,6⟩],
  [⟨10,182,1749,7240,54630859227,5,7⟩]]
theorem home18_ok : scanChunk lastLow false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,182,627,7240,18173667440,5,5⟩],
  [⟨5,182,693,7240,19911313050,5,5⟩],
  [⟨5,182,759,7240,21689211898,5,5⟩],
  [⟨5,182,825,7240,23509978849,5,5⟩],
  [⟨6,182,891,7240,25376078459,5,5⟩],
  [⟨6,182,957,7240,27289827759,5,5⟩],
  [⟨6,182,1023,7240,29253399392,5,5⟩],
  [⟨7,182,1089,7240,31268825248,5,5⟩],
  [⟨7,182,1155,7240,33338000609,5,5⟩]]
theorem home9_ok : scanChunk lastLow false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨10,20,360,760,593567480,5,1⟩,⟨21,101,800,4000,2395242200,5,5⟩,⟨102,182,4040,7240,3221631510,5,5⟩],
  [⟨5,49,160,1920,1317814418,5,5⟩,⟨50,182,1960,7240,4506927984,5,5⟩],
  [⟨2,92,165,3640,2767878749,5,5⟩,⟨93,182,3680,7240,5796326462,5,5⟩],
  [⟨2,182,231,7240,4797175224,5,5⟩],
  [⟨3,182,297,7240,9986710210,5,5⟩],
  [⟨3,182,363,7240,11567869733,5,5⟩],
  [⟨3,182,429,7240,13173782175,5,5⟩],
  [⟨4,182,495,7240,14807907680,5,5⟩],
  [⟨4,182,561,7240,16473507144,5,5⟩]]
theorem home0_ok : scanChunk lastLow false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far36 : List (List Window) := [
  [⟨13,91,2409,3600,1,0,0⟩]]
theorem far36_ok : scanChunk lastLow true 40 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,91,1815,3600,1,0,0⟩],
  [⟨11,91,1881,3600,1,0,0⟩],
  [⟨11,91,1947,3600,1,0,0⟩],
  [⟨11,91,2013,3600,1,0,0⟩],
  [⟨12,91,2079,3600,1,0,0⟩],
  [⟨12,91,2145,3600,1,0,0⟩],
  [⟨12,91,2211,3600,1,0,0⟩],
  [⟨13,91,2277,3600,1,0,0⟩],
  [⟨13,91,2343,3600,1,0,0⟩]]
theorem far27_ok : scanChunk lastLow true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,91,1221,3600,1,0,0⟩],
  [⟨8,91,1287,3600,1,0,0⟩],
  [⟨8,91,1353,3600,1,0,0⟩],
  [⟨8,91,1419,3600,1,0,0⟩],
  [⟨9,91,1485,3600,1,0,0⟩],
  [⟨9,91,1551,3600,1,0,0⟩],
  [⟨9,91,1617,3600,1,0,0⟩],
  [⟨10,91,1683,3600,1,0,0⟩],
  [⟨10,91,1749,3600,1,0,0⟩]]
theorem far18_ok : scanChunk lastLow true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,91,627,3600,1,0,0⟩],
  [⟨5,91,693,3600,1,0,0⟩],
  [⟨5,91,759,3600,1,0,0⟩],
  [⟨5,91,825,3600,1,0,0⟩],
  [⟨6,91,891,3600,1,0,0⟩],
  [⟨6,91,957,3600,1,0,0⟩],
  [⟨6,91,1023,3600,1,0,0⟩],
  [⟨7,91,1089,3600,1,0,0⟩],
  [⟨7,91,1155,3600,1,0,0⟩]]
theorem far9_ok : scanChunk lastLow true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,91,33,3600,1,0,0⟩],
  [⟨2,91,99,3600,1,0,0⟩],
  [⟨2,91,165,3600,1,0,0⟩],
  [⟨2,91,231,3600,1,0,0⟩],
  [⟨3,91,297,3600,1,0,0⟩],
  [⟨3,91,363,3600,1,0,0⟩],
  [⟨3,91,429,3600,1,0,0⟩],
  [⟨4,91,495,3600,1,0,0⟩],
  [⟨4,91,561,3600,1,0,0⟩]]
theorem far0_ok : scanChunk lastLow true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++(far36++[])))))
theorem coverage : scans lastLow home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin far27_ok (scanJoin (M:=[]) far36_ok (by decide +kernel))))))⟩
theorem valid : lastLow.Checked := by
  have h := coverage
  let W := lastLow
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasslastLow

end Aster71.Tests
end
