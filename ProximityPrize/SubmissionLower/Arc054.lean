import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def afterNine : Trial := ⟨177,3,9,49,[3]⟩
namespace PassafterNine
theorem projection_ok : checkProjection afterNine = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,194,4785,7720,261471653018,11,12⟩]]
theorem home72_ok : scanChunk afterNine false 76 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,194,4191,7720,207965187316,8,12⟩],
  [⟨23,194,4257,7720,213612306711,9,12⟩],
  [⟨23,194,4323,7720,219334589948,9,12⟩],
  [⟨23,194,4389,7720,225131764486,9,12⟩],
  [⟨24,194,4455,7720,231003552718,9,12⟩],
  [⟨24,194,4521,7720,236949672176,10,12⟩],
  [⟨24,194,4587,7720,242969835724,10,12⟩],
  [⟨25,194,4653,7720,249063751726,10,12⟩],
  [⟨25,194,4719,7720,255231124212,10,12⟩]]
theorem home63_ok : scanChunk afterNine false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,194,3597,7720,160565618946,6,12⟩],
  [⟨20,194,3663,7720,165524964854,7,12⟩],
  [⟨20,194,3729,7720,170561654631,7,12⟩],
  [⟨20,194,3795,7720,175675474370,7,12⟩],
  [⟨21,194,3861,7720,180866202149,7,12⟩],
  [⟨21,194,3927,7720,186133608481,7,12⟩],
  [⟨21,194,3993,7720,191477456736,8,12⟩],
  [⟨22,194,4059,7720,196897503518,8,12⟩],
  [⟨22,194,4125,7720,202393499014,8,12⟩]]
theorem home54_ok : scanChunk afterNine false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,194,3003,7720,119442576350,5,12⟩],
  [⟨17,194,3069,7720,123697812669,5,12⟩],
  [⟨17,194,3135,7720,128031857265,5,12⟩],
  [⟨17,194,3201,7720,132444597515,6,12⟩],
  [⟨18,194,3267,7720,136935906157,6,12⟩],
  [⟨18,194,3333,7720,141505642319,6,12⟩],
  [⟨18,194,3399,7720,146153652464,6,12⟩],
  [⟨19,194,3465,7720,150879771247,6,12⟩],
  [⟨19,194,3531,7720,155683822300,6,12⟩]]
theorem home45_ok : scanChunk afterNine false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,194,2409,7720,84701489820,5,12⟩],
  [⟨14,194,2475,7720,88245458483,5,12⟩],
  [⟨14,194,2541,7720,91868361330,5,12⟩],
  [⟨14,194,2607,7720,95570284274,5,12⟩],
  [⟨15,194,2673,7720,99351283375,5,12⟩],
  [⟨15,194,2739,7720,103211387218,5,12⟩],
  [⟨15,194,2805,7720,107150599080,5,12⟩],
  [⟨16,194,2871,7720,111168898916,5,12⟩],
  [⟨16,194,2937,7720,115266245155,5,12⟩]]
theorem home36_ok : scanChunk afterNine false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,194,1815,7720,56325035349,5,8⟩],
  [⟨11,194,1881,7720,59168896655,5,9⟩],
  [⟨11,194,1947,7720,62089052963,5,9⟩],
  [⟨11,194,2013,7720,65086010684,5,9⟩],
  [⟨12,194,2079,7720,68160212103,5,10⟩],
  [⟨12,194,2145,7720,71312040592,5,10⟩],
  [⟨12,194,2211,7720,74541825426,5,10⟩],
  [⟨13,194,2277,7720,77849846213,5,11⟩],
  [⟨13,194,2343,7720,81236336963,5,11⟩]]
theorem home27_ok : scanChunk afterNine false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,194,1221,7720,34040241258,5,6⟩],
  [⟨8,194,1287,7720,36233958331,5,6⟩],
  [⟨8,194,1353,7720,38495451098,5,6⟩],
  [⟨8,194,1419,7720,40826109439,5,6⟩],
  [⟨9,194,1485,7720,43227192835,5,6⟩],
  [⟨9,194,1551,7720,45699839280,5,7⟩],
  [⟨9,194,1617,7720,48245073893,5,7⟩],
  [⟨10,194,1683,7720,50863817175,5,8⟩],
  [⟨10,194,1749,7720,53556892863,5,8⟩]]
theorem home18_ok : scanChunk afterNine false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,194,627,7720,17041132317,5,5⟩],
  [⟨5,194,693,7720,18713397777,5,5⟩],
  [⟨5,194,759,7720,20433588114,5,5⟩],
  [⟨5,194,825,7720,22204659382,5,5⟩],
  [⟨6,194,891,7720,24029363790,5,5⟩],
  [⟨6,194,957,7720,25910255486,5,5⟩],
  [⟨6,194,1023,7720,27849697221,5,5⟩],
  [⟨7,194,1089,7720,29849867841,5,5⟩],
  [⟨7,194,1155,7720,31912770480,5,5⟩]]
theorem home9_ok : scanChunk afterNine false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨4,9,120,320,347814801,1,1⟩,⟨10,102,360,4040,1223029586,5,5⟩,⟨103,194,4080,7720,2984206023,5,5⟩],
  [⟨2,50,99,1960,1418428112,5,5⟩,⟨51,194,2000,7720,4176442936,5,5⟩],
  [⟨2,98,165,3880,2565527252,5,5⟩,⟨99,194,3920,7720,5374915053,5,5⟩],
  [⟨2,194,231,7720,4460026620,5,5⟩],
  [⟨3,194,297,7720,5311571475,5,5⟩],
  [⟨3,194,363,7720,6188007894,5,5⟩],
  [⟨3,194,429,7720,12279161545,5,5⟩],
  [⟨4,194,495,7720,13827502599,5,5⟩],
  [⟨4,194,561,7720,15413626797,5,5⟩]]
theorem home0_ok : scanChunk afterNine false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far27 : List (List Window) := [
  [⟨10,97,1815,3840,1,0,0⟩],
  [⟨11,97,1881,3840,1,0,0⟩],
  [⟨11,97,1947,3840,1,0,0⟩],
  [⟨11,97,2013,3840,1,0,0⟩],
  [⟨12,97,2079,3840,1,0,0⟩],
  [⟨12,97,2145,3840,1,0,0⟩],
  [⟨12,97,2211,3840,1,0,0⟩],
  [⟨13,97,2277,3840,36362496015,5,6⟩]]
theorem far27_ok : scanChunk afterNine true 38 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,97,1221,3840,1,0,0⟩],
  [⟨8,97,1287,3840,1,0,0⟩],
  [⟨8,97,1353,3840,1,0,0⟩],
  [⟨8,97,1419,3840,1,0,0⟩],
  [⟨9,97,1485,3840,1,0,0⟩],
  [⟨9,97,1551,3840,1,0,0⟩],
  [⟨9,97,1617,3840,1,0,0⟩],
  [⟨10,97,1683,3840,1,0,0⟩],
  [⟨10,97,1749,3840,1,0,0⟩]]
theorem far18_ok : scanChunk afterNine true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,97,627,3840,1,0,0⟩],
  [⟨5,97,693,3840,1,0,0⟩],
  [⟨5,97,759,3840,1,0,0⟩],
  [⟨5,97,825,3840,1,0,0⟩],
  [⟨6,97,891,3840,1,0,0⟩],
  [⟨6,97,957,3840,1,0,0⟩],
  [⟨6,97,1023,3840,1,0,0⟩],
  [⟨7,97,1089,3840,1,0,0⟩],
  [⟨7,97,1155,3840,1,0,0⟩]]
theorem far9_ok : scanChunk afterNine true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,97,33,3840,1,0,0⟩],
  [⟨2,97,99,3840,1,0,0⟩],
  [⟨2,97,165,3840,1,0,0⟩],
  [⟨2,97,231,3840,1,0,0⟩],
  [⟨3,97,297,3840,1,0,0⟩],
  [⟨3,97,363,3840,1,0,0⟩],
  [⟨3,97,429,3840,1,0,0⟩],
  [⟨4,97,495,3840,1,0,0⟩],
  [⟨4,97,561,3840,1,0,0⟩]]
theorem far0_ok : scanChunk afterNine true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++[]))))
theorem coverage : scans afterNine home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin (M:=[]) far27_ok (by decide +kernel)))))⟩
theorem valid : afterNine.Checked := by
  have h := coverage
  let W := afterNine
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassafterNine

end Aster71.Tests
end
