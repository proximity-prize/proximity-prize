import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def afterFour : Trial := ⟨244,5,4,14,[25, 21, 17, 12, 5]⟩
namespace PassafterFour
theorem projection_ok : checkProjection afterFour = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,193,4785,7680,266395716441,9,12⟩],
  [⟨26,193,4851,7680,272652338544,9,12⟩],
  [⟨26,193,4917,7680,278979719134,9,12⟩],
  [⟨26,193,4983,7680,285377564264,10,12⟩],
  [⟨27,193,5049,7680,291845575325,10,1⟩],
  [⟨27,193,5115,7680,298383449196,10,1⟩],
  [⟨27,193,5181,7680,304990878377,10,1⟩]]
theorem home72_ok : scanChunk afterFour false 82 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,193,4191,7680,213316211603,7,12⟩],
  [⟨23,193,4257,7680,218923639890,7,12⟩],
  [⟨23,193,4323,7680,224604231068,7,12⟩],
  [⟨23,193,4389,7680,230357742174,8,12⟩],
  [⟨24,193,4455,7680,236183923570,8,12⟩],
  [⟨24,193,4521,7680,242082519248,8,12⟩],
  [⟨24,193,4587,7680,248053267104,8,12⟩],
  [⟨25,193,4653,7680,254095899188,8,12⟩],
  [⟨25,193,4719,7680,260210141947,9,12⟩]]
theorem home63_ok : scanChunk afterFour false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,193,3597,7680,166178011880,6,12⟩],
  [⟨20,193,3663,7680,171117323339,6,12⟩],
  [⟨20,193,3729,7680,176131621449,6,12⟩],
  [⟨20,193,3795,7680,181220741381,6,12⟩],
  [⟨21,193,3861,7680,186384507597,6,12⟩],
  [⟨21,193,3927,7680,191622734452,6,12⟩],
  [⟨21,193,3993,7680,196935226750,6,12⟩],
  [⟨22,193,4059,7680,202321780258,7,12⟩],
  [⟨22,193,4125,7680,207782182181,7,12⟩]]
theorem home54_ok : scanChunk afterFour false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,193,3003,7680,125119565693,5,12⟩],
  [⟨17,193,3069,7680,129378716158,5,12⟩],
  [⟨17,193,3135,7680,133713727476,5,12⟩],
  [⟨17,193,3201,7680,138124567960,5,12⟩],
  [⟨18,193,3267,7680,142611187003,5,12⟩],
  [⟨18,193,3333,7680,147173516304,5,12⟩],
  [⟨18,193,3399,7680,151811471002,5,12⟩],
  [⟨19,193,3465,7680,156524950722,5,12⟩],
  [⟨19,193,3531,7680,161313840540,6,12⟩]]
theorem home45_ok : scanChunk afterFour false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,193,2409,7680,90194906108,5,10⟩],
  [⟨14,193,2475,7680,93773754701,5,10⟩],
  [⟨14,193,2541,7680,97427639476,5,10⟩],
  [⟨14,193,2607,7680,101156773497,5,11⟩],
  [⟨15,193,2673,7680,104961334344,5,11⟩],
  [⟨15,193,2739,7680,108841466549,5,11⟩],
  [⟨15,193,2805,7680,112797283872,5,12⟩],
  [⟨16,193,2871,7680,116828871404,5,12⟩],
  [⟨16,193,2937,7680,120936287521,5,12⟩]]
theorem home36_ok : scanChunk afterFour false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,193,1815,7680,61305448140,5,7⟩],
  [⟨11,193,1881,7680,64225875641,5,7⟩],
  [⟨11,193,1947,7680,67217323686,5,8⟩],
  [⟨11,193,2013,7680,70280467874,5,8⟩],
  [⟨12,193,2079,7680,73415917049,5,8⟩],
  [⟨12,193,2145,7680,76624217670,5,8⟩],
  [⟨12,193,2211,7680,79905857962,5,9⟩],
  [⟨13,193,2277,7680,83261271827,5,9⟩],
  [⟨13,193,2343,7680,86690842521,5,9⟩]]
theorem home27_ok : scanChunk afterFour false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,193,1221,7680,38066732944,5,5⟩],
  [⟨8,193,1287,7680,40391828805,5,5⟩],
  [⟨8,193,1353,7680,42778037524,5,5⟩],
  [⟨8,193,1419,7680,45226864636,5,6⟩],
  [⟨9,193,1485,7680,47739701544,5,6⟩],
  [⟨9,193,1551,7680,50317831113,5,6⟩],
  [⟨9,193,1617,7680,52962433299,5,6⟩],
  [⟨10,193,1683,7680,55674590731,5,6⟩],
  [⟨10,193,1749,7680,58455294221,5,7⟩]]
theorem home18_ok : scanChunk afterFour false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,193,627,7680,19579394521,5,5⟩],
  [⟨5,193,693,7680,21443568722,5,5⟩],
  [⟨5,193,759,7680,23349355013,5,5⟩],
  [⟨5,193,825,7680,25299497355,5,5⟩],
  [⟨6,193,891,7680,27296588047,5,5⟩],
  [⟨6,193,957,7680,29343070279,5,5⟩],
  [⟨6,193,1023,7680,31441240985,5,5⟩],
  [⟨7,193,1089,7680,33593254175,5,5⟩],
  [⟨7,193,1155,7680,35801124776,5,5⟩]]
theorem home9_ok : scanChunk afterFour false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨26,67,1000,2640,1163424375,5,5⟩,⟨68,193,2680,7680,3503811525,5,5⟩],
  [⟨22,43,840,1680,1301228155,5,5⟩,⟨44,193,1720,7680,4900999243,5,5⟩],
  [⟨18,39,680,1520,1593623483,5,5⟩,⟨40,193,1560,7680,6302099999,5,5⟩],
  [⟨13,58,480,2280,2383051727,5,5⟩,⟨59,193,2320,7680,7713487444,5,5⟩],
  [⟨6,29,297,1120,2346333094,5,5⟩,⟨30,193,1160,7680,9139531024,5,5⟩],
  [⟨3,98,363,3880,5025776184,5,5⟩,⟨99,193,3920,7680,10583870803,5,5⟩],
  [⟨3,98,429,3880,10033602853,5,5⟩,⟨99,193,3920,7680,12049787809,5,5⟩],
  [⟨4,193,495,7680,15964131556,5,5⟩],
  [⟨4,193,561,7680,17753934161,5,5⟩]]
theorem home0_ok : scanChunk afterFour false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far36 : List (List Window) := [
  [⟨13,96,2409,3800,1,0,0⟩],
  [⟨14,96,2475,3800,1,0,0⟩]]
theorem far36_ok : scanChunk afterFour true 41 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,96,1815,3800,1,0,0⟩],
  [⟨11,96,1881,3800,1,0,0⟩],
  [⟨11,96,1947,3800,1,0,0⟩],
  [⟨11,96,2013,3800,1,0,0⟩],
  [⟨12,96,2079,3800,1,0,0⟩],
  [⟨12,96,2145,3800,1,0,0⟩],
  [⟨12,96,2211,3800,1,0,0⟩],
  [⟨13,96,2277,3800,1,0,0⟩],
  [⟨13,96,2343,3800,1,0,0⟩]]
theorem far27_ok : scanChunk afterFour true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,96,1221,3800,1,0,0⟩],
  [⟨8,96,1287,3800,1,0,0⟩],
  [⟨8,96,1353,3800,1,0,0⟩],
  [⟨8,96,1419,3800,1,0,0⟩],
  [⟨9,96,1485,3800,1,0,0⟩],
  [⟨9,96,1551,3800,1,0,0⟩],
  [⟨9,96,1617,3800,1,0,0⟩],
  [⟨10,96,1683,3800,1,0,0⟩],
  [⟨10,96,1749,3800,1,0,0⟩]]
theorem far18_ok : scanChunk afterFour true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,96,627,3800,1,0,0⟩],
  [⟨5,96,693,3800,1,0,0⟩],
  [⟨5,96,759,3800,1,0,0⟩],
  [⟨5,96,825,3800,1,0,0⟩],
  [⟨6,96,891,3800,1,0,0⟩],
  [⟨6,96,957,3800,1,0,0⟩],
  [⟨6,96,1023,3800,1,0,0⟩],
  [⟨7,96,1089,3800,1,0,0⟩],
  [⟨7,96,1155,3800,1,0,0⟩]]
theorem far9_ok : scanChunk afterFour true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,96,33,3800,1,0,0⟩],
  [⟨2,96,99,3800,1,0,0⟩],
  [⟨2,96,165,3800,1,0,0⟩],
  [⟨2,96,231,3800,1,0,0⟩],
  [⟨3,96,297,3800,1,0,0⟩],
  [⟨3,96,363,3800,1,0,0⟩],
  [⟨3,96,429,3800,1,0,0⟩],
  [⟨4,96,495,3800,1,0,0⟩],
  [⟨4,96,561,3800,1,0,0⟩]]
theorem far0_ok : scanChunk afterFour true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++(far36++[])))))
theorem coverage : scans afterFour home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin far27_ok (scanJoin (M:=[]) far36_ok (by decide +kernel))))))⟩
theorem valid : afterFour.Checked := by
  have h := coverage
  let W := afterFour
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassafterFour

end Aster71.Tests
end
