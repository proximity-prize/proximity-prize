import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry90 : Trial := ⟨84,19,8,9,[]⟩
namespace Pass90
theorem retry90_projection : checkProjection retry90 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,43950439,1,1⟩,⟨7,87,240,3440,151136753,4,1⟩,⟨88,175,3480,6960,214960391,1,1⟩],
  [⟨2,83,99,3280,245076809,4,1⟩,⟨84,175,3320,6960,301343724,1,1⟩],
  [⟨2,175,165,6960,461014586,4,1⟩],
  [⟨2,175,231,6960,566864226,1,1⟩],
  [⟨3,175,297,6960,675497473,1,1⟩],
  [⟨3,175,363,6960,787494288,1,1⟩],
  [⟨3,175,429,6960,903381793,1,1⟩],
  [⟨4,175,495,6960,1023642400,1,1⟩],
  [⟨4,175,561,6960,1148717105,1,1⟩],
  [⟨4,175,627,6960,1279007370,1,1⟩]]
theorem home0_ok : scanChunk retry90 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,175,693,6960,1414876774,1,1⟩],
  [⟨5,175,759,6960,1556652788,1,1⟩],
  [⟨5,175,825,6960,1704628770,1,1⟩],
  [⟨6,175,891,6960,1859066161,1,1⟩],
  [⟨6,175,957,6960,2020196804,1,1⟩],
  [⟨6,175,1023,6960,2188225325,4,1⟩],
  [⟨7,175,1089,6960,2363331499,4,1⟩],
  [⟨7,175,1155,6960,2545672557,4,1⟩],
  [⟨7,175,1221,6960,2735385381,4,1⟩],
  [⟨8,175,1287,6960,2932588574,4,1⟩]]
theorem home10_ok : scanChunk retry90 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,175,1353,6960,3137384372,4,1⟩],
  [⟨8,175,1419,6960,3349860404,4,1⟩],
  [⟨9,175,1485,6960,3570091291,4,1⟩],
  [⟨9,175,1551,6960,3798140085,4,1⟩],
  [⟨9,175,1617,6960,4034059571,4,1⟩],
  [⟨10,175,1683,6960,4277893419,4,1⟩],
  [⟨10,175,1749,6960,4529677218,4,1⟩],
  [⟨10,175,1815,6960,4789439387,4,1⟩],
  [⟨11,175,1881,6960,5057201980,4,1⟩],
  [⟨11,175,1947,6960,5332981407,4,1⟩]]
theorem home20_ok : scanChunk retry90 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,175,2013,6960,5616789055,4,1⟩],
  [⟨12,175,2079,6960,5908631849,4,1⟩],
  [⟨12,175,2145,6960,6208512734,5,1⟩],
  [⟨12,175,2211,6960,6516431106,5,1⟩],
  [⟨13,175,2277,6960,6832383193,5,1⟩],
  [⟨13,175,2343,6960,7156362382,5,1⟩],
  [⟨13,175,2409,6960,7488359512,5,1⟩],
  [⟨14,175,2475,6960,7828363135,5,1⟩],
  [⟨14,175,2541,6960,8176359739,5,1⟩],
  [⟨14,175,2607,6960,8532333948,5,1⟩]]
theorem home30_ok : scanChunk retry90 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,175,2673,6960,8896268700,5,1⟩],
  [⟨15,175,2739,6960,9268145401,5,1⟩],
  [⟨15,175,2805,6960,9647944063,5,1⟩],
  [⟨16,175,2871,6960,10035643426,5,1⟩],
  [⟨16,175,2937,6960,10431221063,6,1⟩],
  [⟨16,175,3003,6960,10834653478,6,1⟩],
  [⟨17,175,3069,6960,11245916190,6,1⟩],
  [⟨17,175,3135,6960,11664983807,6,1⟩],
  [⟨17,175,3201,6960,12091830092,6,1⟩],
  [⟨18,175,3267,6960,12526428025,6,1⟩]]
theorem home40_ok : scanChunk retry90 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,175,3333,6960,12968749853,6,1⟩],
  [⟨18,175,3399,6960,13418767137,6,1⟩],
  [⟨19,175,3465,6960,13876450797,6,1⟩],
  [⟨19,175,3531,6960,14341771144,7,1⟩],
  [⟨19,175,3597,6960,14814697919,7,1⟩],
  [⟨20,175,3663,6960,15295200318,7,1⟩],
  [⟨20,175,3729,6960,15783247023,7,1⟩],
  [⟨20,175,3795,6960,16278806222,7,1⟩],
  [⟨21,175,3861,6960,16781845631,7,1⟩],
  [⟨21,175,3927,6960,17292332516,8,1⟩]]
theorem home50_ok : scanChunk retry90 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,175,3993,6960,17810233706,8,1⟩],
  [⟨22,175,4059,6960,18335515611,8,1⟩],
  [⟨22,175,4125,6960,18868144236,8,1⟩],
  [⟨22,175,4191,6960,19408085189,9,1⟩],
  [⟨23,175,4257,6960,19955303698,9,1⟩],
  [⟨23,175,4323,6960,20509764616,9,1⟩],
  [⟨23,175,4389,6960,21071432432,10,1⟩],
  [⟨24,175,4455,6960,21640271278,10,5⟩],
  [⟨24,175,4521,6960,22216244937,10,5⟩],
  [⟨24,175,4587,6960,22799316846,11,5⟩]]
theorem home60_ok : scanChunk retry90 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,175,4653,6960,23389450107,11,5⟩],
  [⟨25,175,4719,6960,23986607487,12,6⟩],
  [⟨25,175,4785,6960,24590751422,13,6⟩]]
theorem home70_ok : scanChunk retry90 false 76 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry90 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry90 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,87,0,0,0,0,0⟩],
  [⟨8,87,0,0,0,0,0⟩],
  [⟨9,87,0,0,0,0,0⟩],
  [⟨9,87,0,0,0,0,0⟩],
  [⟨9,87,1617,3440,1878774601,1,1⟩],
  [⟨10,87,1683,3440,1975634282,1,1⟩],
  [⟨10,87,1749,3440,2074836213,1,1⟩],
  [⟨10,87,1815,3440,2176393099,1,1⟩],
  [⟨11,87,1881,3440,2280314461,1,1⟩],
  [⟨11,87,1947,3440,2386606837,1,1⟩]]
theorem far20_ok : scanChunk retry90 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,87,2013,3440,2495273978,1,1⟩],
  [⟨12,87,2079,3440,2606317022,1,1⟩],
  [⟨12,87,2145,3440,2719734666,1,1⟩],
  [⟨12,87,2211,3440,2835523318,1,1⟩],
  [⟨13,87,2277,3440,2953677240,1,1⟩]]
theorem far30_ok : scanChunk retry90 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry90_scan : scans retry90 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry90_checked : retry90.Checked := by
  have h := retry90_scan
  let W := retry90
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry90_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass90
end Aster71.Tests
end
