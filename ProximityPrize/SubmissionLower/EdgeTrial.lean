import ProximityPrize.SubmissionLower.Arc033
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def edgeTry : Trial := ⟨1300,22,10,140,[]⟩
namespace PassedgeTry
theorem projection_ok : checkProjection edgeTry = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨1,6,33,200,278612082,1,1⟩,⟨7,111,240,4400,1090251533,4,1⟩,⟨112,207,4440,8240,2680767673,1,1⟩],
  [⟨2,103,99,4080,1734182392,4,1⟩,⟨104,207,4120,8240,3754440018,1,1⟩],
  [⟨2,207,165,8240,3191887680,4,1⟩],
  [⟨2,207,231,8240,3934691529,4,4⟩],
  [⟨3,207,297,8240,4703426929,1,4⟩],
  [⟨3,207,363,8240,5503266475,1,4⟩],
  [⟨3,206,429,8200,6321599966,1,5⟩,⟨207,207,8240,8240,9389586568,1,1⟩],
  [⟨4,200,495,7960,7072325755,1,5⟩,⟨201,207,8000,8240,10606299884,1,1⟩]]
theorem home3_ok : scanChunk edgeTry false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,195,561,7760,7850287816,1,5⟩,⟨196,207,7800,8240,11862668522,1,1⟩],
  [⟨4,192,627,7640,8691806706,1,5⟩,⟨193,207,7680,8240,13162259016,1,1⟩],
  [⟨5,190,693,7560,9587370097,1,5⟩,⟨191,207,7600,8240,14508364238,1,1⟩],
  [⟨5,207,759,8240,18750918137,1,1⟩],
  [⟨5,207,825,8240,22379353153,1,1⟩],
  [⟨6,207,891,8240,24287710123,1,1⟩],
  [⟨6,207,957,8240,26264746927,1,1⟩],
  [⟨6,207,1023,8240,28313079283,1,1⟩]]
theorem home11_ok : scanChunk edgeTry false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,207,1089,8240,30435080958,1,1⟩],
  [⟨7,207,1155,8240,32632898777,4,1⟩],
  [⟨7,207,1221,8240,34908467920,4,1⟩],
  [⟨8,207,1287,8240,37263527175,4,1⟩],
  [⟨8,207,1353,8240,39699633898,4,1⟩],
  [⟨8,207,1419,8240,42218178486,4,1⟩],
  [⟨9,207,1485,8240,44820398204,4,1⟩],
  [⟨9,207,1551,8240,47507390273,4,1⟩]]
theorem home19_ok : scanChunk edgeTry false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,207,1617,8240,50280124138,4,1⟩],
  [⟨10,207,1683,8240,53139452901,4,1⟩],
  [⟨10,207,1749,8240,56086123902,4,1⟩],
  [⟨10,207,1815,8240,63068964828,4,1⟩],
  [⟨11,207,1881,8240,66352222382,4,1⟩],
  [⟨11,207,1947,8240,69727456667,4,1⟩],
  [⟨11,207,2013,8240,73195159171,4,1⟩],
  [⟨12,207,2079,8240,76755750870,4,1⟩]]
theorem home27_ok : scanChunk edgeTry false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,207,2145,8240,80409588590,4,1⟩],
  [⟨12,207,2211,8240,84156970783,4,1⟩],
  [⟨13,207,2277,8240,87998142792,4,1⟩],
  [⟨13,207,2343,8240,91933301618,4,1⟩],
  [⟨13,207,2409,8240,95962600244,4,1⟩],
  [⟨14,207,2475,8240,100086151549,4,1⟩],
  [⟨14,207,2541,8240,104304031850,4,1⟩],
  [⟨14,207,2607,8240,108616284106,5,1⟩]]
theorem home35_ok : scanChunk edgeTry false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,207,2673,8240,113022920813,5,1⟩],
  [⟨15,207,2739,8240,117523926619,5,1⟩],
  [⟨15,207,2805,8240,122119260688,5,1⟩],
  [⟨16,207,2871,8240,126808858838,5,1⟩],
  [⟨16,207,2937,8240,131592635472,5,1⟩],
  [⟨16,207,3003,8240,136470485319,5,1⟩],
  [⟨17,207,3069,8240,141442285016,5,1⟩],
  [⟨17,207,3135,8240,146507894532,5,1⟩]]
theorem home43_ok : scanChunk edgeTry false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,207,3201,8240,155236790047,5,1⟩],
  [⟨18,207,3267,8240,160591762971,5,1⟩],
  [⟨18,207,3333,8240,166041643795,5,1⟩],
  [⟨18,207,3399,8240,171586241378,5,1⟩],
  [⟨19,207,3465,8240,177225352589,5,1⟩],
  [⟨19,207,3531,8240,182958763134,5,1⟩],
  [⟨19,207,3597,8240,188786248315,5,1⟩],
  [⟨20,207,3663,8240,194707573716,6,1⟩]]
theorem home51_ok : scanChunk edgeTry false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,207,3729,8240,200722495826,6,1⟩],
  [⟨20,207,3795,8240,206830762612,6,1⟩],
  [⟨21,207,3861,8240,213032114031,6,1⟩],
  [⟨21,207,3927,8240,219326282505,6,1⟩],
  [⟨21,207,3993,8240,225712993351,6,1⟩],
  [⟨22,207,4059,8240,232191965169,6,1⟩],
  [⟨22,207,4125,8240,238762910203,6,1⟩],
  [⟨22,207,4191,8240,245425534667,6,1⟩]]
theorem home59_ok : scanChunk edgeTry false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,207,4257,8240,252179539040,6,1⟩],
  [⟨23,207,4323,8240,259024618342,6,1⟩],
  [⟨23,207,4389,8240,265960462378,7,1⟩],
  [⟨24,207,4455,8240,272986755971,7,1⟩],
  [⟨24,207,4521,8240,280103179164,7,1⟩],
  [⟨24,207,4587,8240,287309407415,7,1⟩],
  [⟨25,207,4653,8240,294605111769,7,1⟩],
  [⟨25,207,4719,8240,301989959018,7,1⟩]]
theorem home67_ok : scanChunk edgeTry false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,207,4785,8240,309463611844,7,1⟩],
  [⟨26,207,4851,8240,317025728959,8,1⟩],
  [⟨26,207,4917,8240,324675965219,8,1⟩],
  [⟨26,207,4983,8240,332413971743,8,1⟩],
  [⟨27,207,5049,8240,340239396012,8,1⟩],
  [⟨27,207,5115,8240,348151881964,8,1⟩],
  [⟨27,207,5181,8240,356151070076,9,1⟩],
  [⟨28,207,5247,8240,364236597451,9,1⟩]]
theorem home75_ok : scanChunk edgeTry false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,207,5313,8240,372408097881,9,1⟩],
  [⟨28,207,5379,8240,380665201918,9,1⟩],
  [⟨29,207,5445,8240,389663624633,9,1⟩],
  [⟨29,207,5511,8240,398103692120,10,1⟩],
  [⟨29,207,5577,8240,406628361368,10,1⟩],
  [⟨30,207,5643,8240,415237250027,10,1⟩]]
theorem home83_ok : scanChunk edgeTry false 89 83 home83 = true := by decide +kernel
def home : List (List Window) := (home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++[])))))))))))
def far3 : List (List Window) := [
  [⟨1,103,0,0,0,0,0⟩],
  [⟨2,103,0,0,0,0,0⟩],
  [⟨2,103,0,0,0,0,0⟩],
  [⟨2,103,0,0,0,0,0⟩],
  [⟨3,103,0,0,0,0,0⟩],
  [⟨3,103,0,0,0,0,0⟩],
  [⟨3,103,0,0,0,0,0⟩],
  [⟨4,103,0,0,0,0,0⟩]]
theorem far3_ok : scanChunk edgeTry true 11 3 far3 = true := by decide +kernel
def far11 : List (List Window) := [
  [⟨4,103,0,0,0,0,0⟩],
  [⟨4,103,0,0,0,0,0⟩],
  [⟨5,103,0,0,0,0,0⟩],
  [⟨5,103,0,0,0,0,0⟩],
  [⟨5,103,0,0,0,0,0⟩],
  [⟨6,103,0,0,0,0,0⟩],
  [⟨6,103,0,0,0,0,0⟩],
  [⟨6,103,0,0,0,0,0⟩]]
theorem far11_ok : scanChunk edgeTry true 19 11 far11 = true := by decide +kernel
def far19 : List (List Window) := [
  [⟨7,103,0,0,0,0,0⟩],
  [⟨7,103,0,0,0,0,0⟩],
  [⟨7,103,0,0,0,0,0⟩],
  [⟨8,103,0,0,0,0,0⟩],
  [⟨8,103,0,0,0,0,0⟩],
  [⟨8,103,0,0,0,0,0⟩],
  [⟨9,103,0,0,0,0,0⟩],
  [⟨9,103,0,0,0,0,0⟩]]
theorem far19_ok : scanChunk edgeTry true 27 19 far19 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨9,103,0,0,0,0,0⟩],
  [⟨10,103,0,0,0,0,0⟩],
  [⟨10,103,0,0,0,0,0⟩],
  [⟨10,103,0,0,0,0,0⟩],
  [⟨11,103,1881,4080,26550798898,1,1⟩],
  [⟨11,103,1947,4080,27743704690,1,1⟩],
  [⟨11,103,2013,4080,28961936984,1,1⟩],
  [⟨12,103,2079,4080,30205619794,1,1⟩]]
theorem far27_ok : scanChunk edgeTry true 35 27 far27 = true := by decide +kernel
def far35 : List (List Window) := [
  [⟨12,103,2145,4080,31474851243,1,1⟩],
  [⟨12,103,2211,4080,32769705053,1,1⟩],
  [⟨13,103,2277,4080,34090231938,1,1⟩],
  [⟨13,103,2343,4080,35436460940,1,1⟩],
  [⟨13,103,2409,4080,36808400664,1,1⟩],
  [⟨14,103,2475,4080,38206040453,1,1⟩],
  [⟨14,103,2541,4080,39629351482,1,1⟩],
  [⟨14,103,2607,4080,41078287780,1,1⟩]]
theorem far35_ok : scanChunk edgeTry true 43 35 far35 = true := by decide +kernel
def far43 : List (List Window) := [
  [⟨15,103,2673,4080,42552787189,1,1⟩],
  [⟨15,103,2739,4080,44052772252,1,1⟩]]
theorem far43_ok : scanChunk edgeTry true 45 43 far43 = true := by decide +kernel
def far : List (List Window) := (far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage : scans edgeTry home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin (M:=[]) home83_ok (by decide +kernel))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok (by decide +kernel)))))))⟩
theorem valid : edgeTry.Checked := by
  have h := coverage
  let W := edgeTry
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassedgeTry

end Aster71.Tests
end
