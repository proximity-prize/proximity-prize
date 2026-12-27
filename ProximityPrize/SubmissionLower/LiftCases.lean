import ProximityPrize.SubmissionLower.Arc033
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def liftSide : Trial := ⟨1317,15,11,109,[]⟩
namespace PassliftSide
theorem projection_ok : checkProjection liftSide = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨1,7,33,240,306289237,4,1⟩,⟨8,143,280,5680,1246795339,4,1⟩,⟨144,214,5720,8520,2743699718,1,1⟩],
  [⟨2,102,99,4040,1736829410,4,1⟩,⟨103,214,4080,8520,3842703053,1,1⟩],
  [⟨2,214,165,8520,3267544366,4,1⟩],
  [⟨2,214,231,8520,4028713374,4,1⟩],
  [⟨3,214,297,8520,4816947065,1,4⟩],
  [⟨3,214,363,8520,5637631235,1,4⟩],
  [⟨3,214,429,8520,6495611781,1,4⟩],
  [⟨4,213,495,8480,7375162646,1,5⟩,⟨214,214,8520,8520,10864844963,1,1⟩]]
theorem home3_ok : scanChunk liftSide false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,209,561,8320,8223568115,1,5⟩,⟨210,214,8360,8520,12154532119,1,1⟩],
  [⟨4,205,627,8160,9091857913,4,5⟩,⟨206,214,8200,8520,13489287265,1,1⟩],
  [⟨5,203,693,8080,10041332750,4,5⟩,⟨204,214,8120,8520,14872533870,1,1⟩],
  [⟨5,214,759,8520,19226534738,1,1⟩],
  [⟨5,214,825,8520,22949060256,1,1⟩],
  [⟨6,214,891,8520,24912305262,1,1⟩],
  [⟨6,214,957,8520,26947097593,1,1⟩],
  [⟨6,214,1023,8520,29056145884,4,1⟩]]
theorem home11_ok : scanChunk liftSide false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,214,1089,8520,31241905890,4,1⟩],
  [⟨7,214,1155,8520,33506596525,4,1⟩],
  [⟨7,214,1221,8520,35852216154,4,1⟩],
  [⟨8,214,1287,8520,38280558803,4,1⟩],
  [⟨8,214,1353,8520,40793230014,4,1⟩],
  [⟨8,214,1419,8520,43391662150,4,1⟩],
  [⟨9,214,1485,8520,46077128978,4,1⟩],
  [⟨9,214,1551,8520,48850759439,4,1⟩]]
theorem home19_ok : scanChunk liftSide false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,214,1617,8520,51713550538,4,1⟩],
  [⟨10,214,1683,8520,54666379321,4,1⟩],
  [⟨10,214,1749,8520,57710013938,4,1⟩],
  [⟨10,214,1815,8520,64892576838,4,1⟩],
  [⟨11,214,1881,8520,68284449132,4,1⟩],
  [⟨11,214,1947,8520,71771946630,4,1⟩],
  [⟨11,214,2013,8520,75355575339,4,1⟩],
  [⟨12,214,2079,8520,79035769036,4,1⟩]]
theorem home27_ok : scanChunk liftSide false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,214,2145,8520,82812895864,4,1⟩],
  [⟨12,214,2211,8520,86687264320,4,1⟩],
  [⟨13,214,2277,8520,90659128694,4,1⟩],
  [⟨13,214,2343,8520,94728693995,4,1⟩],
  [⟨13,214,2409,8520,98896120410,5,1⟩],
  [⟨14,214,2475,8520,103161527336,5,1⟩],
  [⟨14,214,2541,8520,107524997026,5,1⟩],
  [⟨14,214,2607,8520,111986577877,5,1⟩]]
theorem home35_ok : scanChunk liftSide false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,214,2673,8520,116546287403,5,1⟩],
  [⟨15,214,2739,8520,121204114922,5,1⟩],
  [⟨15,214,2805,8520,125960023970,5,1⟩],
  [⟨16,214,2871,8520,130813954494,5,1⟩],
  [⟨16,214,2937,8520,135765824820,5,1⟩],
  [⟨16,214,3003,8520,140815533440,5,1⟩],
  [⟨17,214,3069,8520,145962960619,5,1⟩],
  [⟨17,214,3135,8520,151207969852,5,1⟩]]
theorem home43_ok : scanChunk liftSide false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,214,3201,8520,160221144758,5,1⟩],
  [⟨18,214,3267,8520,165766512378,5,1⟩],
  [⟨18,214,3333,8520,171410639841,5,1⟩],
  [⟨18,214,3399,8520,177153339482,6,1⟩],
  [⟨19,214,3465,8520,182994411623,6,1⟩],
  [⟨19,214,3531,8520,188933645419,6,1⟩],
  [⟨19,214,3597,8520,194970819625,6,1⟩],
  [⟨20,214,3663,8520,201105703293,6,1⟩]]
theorem home51_ok : scanChunk liftSide false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,214,3729,8520,207338056409,6,1⟩],
  [⟨20,214,3795,8520,213667630466,6,1⟩],
  [⟨21,214,3861,8520,220094168987,6,1⟩],
  [⟨21,214,3927,8520,226617408010,6,1⟩],
  [⟨21,214,3993,8520,233237076514,6,1⟩],
  [⟨22,214,4059,8520,239952896825,6,1⟩],
  [⟨22,214,4125,8520,246764584968,7,1⟩],
  [⟨22,214,4191,8520,253671851006,7,1⟩]]
theorem home59_ok : scanChunk liftSide false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,214,4257,8520,260674399335,7,1⟩],
  [⟨23,214,4323,8520,267771928963,7,1⟩],
  [⟨23,214,4389,8520,274964133761,7,1⟩],
  [⟨24,214,4455,8520,282250702689,7,1⟩],
  [⟨24,214,4521,8520,289631320013,8,1⟩],
  [⟨24,214,4587,8520,297105665492,8,1⟩],
  [⟨25,214,4653,8520,304673414557,8,1⟩],
  [⟨25,214,4719,8520,312334238472,8,1⟩]]
theorem home67_ok : scanChunk liftSide false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,214,4785,8520,320087804477,8,1⟩],
  [⟨26,214,4851,8520,327933775933,8,1⟩],
  [⟨26,214,4917,8520,335871812434,9,1⟩],
  [⟨26,214,4983,8520,343901569930,9,1⟩],
  [⟨27,214,5049,8520,352022700827,9,1⟩],
  [⟨27,214,5115,8520,360234854080,10,1⟩],
  [⟨27,214,5181,8520,368537675285,10,1⟩],
  [⟨28,214,5247,8520,376930806754,10,1⟩]]
theorem home75_ok : scanChunk liftSide false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,214,5313,8520,385413887592,11,1⟩],
  [⟨28,214,5379,8520,393986553761,11,1⟩],
  [⟨29,214,5445,8520,403325760840,11,1⟩],
  [⟨29,214,5511,8520,412089852924,12,1⟩],
  [⟨29,214,5577,8520,420942551333,13,1⟩]]
theorem home83_ok : scanChunk liftSide false 88 83 home83 = true := by decide +kernel
def home : List (List Window) := (home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++[])))))))))))
def far3 : List (List Window) := [
  [⟨1,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨2,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨3,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩]]
theorem far3_ok : scanChunk liftSide true 11 3 far3 = true := by decide +kernel
def far11 : List (List Window) := [
  [⟨4,107,0,0,0,0,0⟩],
  [⟨4,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨5,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩],
  [⟨6,107,0,0,0,0,0⟩]]
theorem far11_ok : scanChunk liftSide true 19 11 far11 = true := by decide +kernel
def far19 : List (List Window) := [
  [⟨7,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨7,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨8,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩],
  [⟨9,107,0,0,0,0,0⟩]]
theorem far19_ok : scanChunk liftSide true 27 19 far19 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨9,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨10,107,0,0,0,0,0⟩],
  [⟨10,107,1815,4240,26158249471,1,1⟩],
  [⟨11,107,1881,4240,27368153860,1,1⟩],
  [⟨11,107,1947,4240,28604575844,1,1⟩],
  [⟨11,107,2013,4240,29867680915,1,1⟩],
  [⟨12,107,2079,4240,31157606147,1,1⟩]]
theorem far27_ok : scanChunk liftSide true 35 27 far27 = true := by decide +kernel
def far35 : List (List Window) := [
  [⟨12,107,2145,4240,32474461861,1,1⟩],
  [⟨12,107,2211,4240,33818333195,1,1⟩],
  [⟨13,107,2277,4240,35189281592,1,1⟩],
  [⟨13,107,2343,4240,36587346197,1,1⟩],
  [⟨13,107,2409,4240,38012545175,1,1⟩],
  [⟨14,107,2475,4240,39464876945,1,1⟩],
  [⟨14,107,2541,4240,40944321333,1,1⟩],
  [⟨14,107,2607,4240,42450840653,1,1⟩]]
theorem far35_ok : scanChunk liftSide true 43 35 far35 = true := by decide +kernel
def far43 : List (List Window) := [
  [⟨15,107,2673,4240,43984380714,1,1⟩]]
theorem far43_ok : scanChunk liftSide true 44 43 far43 = true := by decide +kernel
def far : List (List Window) := (far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage : scans liftSide home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin (M:=[]) home83_ok (by decide +kernel))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok (by decide +kernel)))))))⟩
theorem valid : liftSide.Checked := by
  have h := coverage
  let W := liftSide
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassliftSide

end Aster71.Tests
end
