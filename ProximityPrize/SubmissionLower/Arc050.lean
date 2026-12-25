import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def afterFour : Trial := ⟨247,5,4,14,[26, 23, 19, 14, 7]⟩
namespace PassafterFour
theorem projection_ok : checkProjection afterFour = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,192,4785,7640,267330889527,9,12⟩],
  [⟨26,192,4851,7640,273605518971,9,12⟩],
  [⟨26,192,4917,7640,279951208188,9,12⟩],
  [⟨26,192,4983,7640,286367666045,10,12⟩],
  [⟨27,192,5049,7640,292854596609,10,1⟩],
  [⟨27,192,5115,7640,299411699295,10,1⟩]]
theorem home72_ok : scanChunk afterFour false 81 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,192,4191,7640,214102340144,7,12⟩],
  [⟨23,192,4257,7640,219725215079,7,12⟩],
  [⟨23,192,4323,7640,225421522144,7,12⟩],
  [⟨23,192,4389,7640,231191022576,8,12⟩],
  [⟨24,192,4455,7640,237033470771,8,12⟩],
  [⟨24,192,4521,7640,242948614589,8,12⟩],
  [⟨24,192,4587,7640,248936195630,8,12⟩],
  [⟨25,192,4653,7640,254995949495,8,12⟩],
  [⟨25,192,4719,7640,261127606026,9,12⟩]]
theorem home63_ok : scanChunk afterFour false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,192,3597,7640,166836452771,6,12⟩],
  [⟨20,192,3663,7640,171789007230,6,12⟩],
  [⟨20,192,3729,7640,176816771309,6,12⟩],
  [⟨20,192,3795,7640,181919586138,6,12⟩],
  [⟨21,192,3861,7640,187097281918,6,12⟩],
  [⟨21,192,3927,7640,192349678532,6,12⟩],
  [⟨21,192,3993,7640,197676586106,6,12⟩],
  [⟨22,192,4059,7640,203077805529,7,12⟩],
  [⟨22,192,4125,7640,208553128935,7,12⟩]]
theorem home54_ok : scanChunk afterFour false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,192,3003,7640,125667753961,5,12⟩],
  [⟨17,192,3069,7640,129938447981,5,12⟩],
  [⟨17,192,3135,7640,134285161319,5,12⟩],
  [⟨17,192,3201,7640,138707870500,5,12⟩],
  [⟨18,192,3267,7640,143206532857,5,12⟩],
  [⟨18,192,3333,7640,147781087754,5,12⟩],
  [⟨18,192,3399,7640,152431457733,5,12⟩],
  [⟨19,192,3465,7640,157157549564,5,12⟩],
  [⟨19,192,3531,7640,161959255218,5,12⟩]]
theorem home45_ok : scanChunk afterFour false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,192,2409,7640,90644835643,5,10⟩],
  [⟨14,192,2475,7640,94234218847,5,10⟩],
  [⟨14,192,2541,7640,97898709735,5,10⟩],
  [⟨14,192,2607,7640,101638532201,5,11⟩],
  [⟨15,192,2673,7640,105453874367,5,11⟩],
  [⟨15,192,2739,7640,109344891019,5,11⟩],
  [⟨15,192,2805,7640,113311705876,5,12⟩],
  [⟨16,192,2871,7640,117354413690,5,12⟩],
  [⟨16,192,2937,7640,121473082205,5,12⟩]]
theorem home36_ok : scanChunk afterFour false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,192,1815,7640,61661874761,5,7⟩],
  [⟨11,192,1881,7640,64592719819,5,7⟩],
  [⟨11,192,1947,7640,67594549581,5,7⟩],
  [⟨11,192,2013,7640,70668052082,5,8⟩],
  [⟨12,192,2079,7640,73813848574,5,8⟩],
  [⟨12,192,2145,7640,77032497847,5,8⟩],
  [⟨12,192,2211,7640,80324500332,5,9⟩],
  [⟨13,192,2277,7640,83690301965,5,9⟩],
  [⟨13,192,2343,7640,87130297842,5,9⟩]]
theorem home27_ok : scanChunk afterFour false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,192,1221,7640,38325824113,5,5⟩],
  [⟨8,192,1287,7640,40662184092,5,5⟩],
  [⟨8,192,1353,7640,43059521998,5,5⟩],
  [⟨8,192,1419,7640,45519351895,5,6⟩],
  [⟨9,192,1485,7640,48043074645,5,6⟩],
  [⟨9,192,1551,7640,50631983360,5,6⟩],
  [⟨9,192,1617,7640,53287268882,5,6⟩],
  [⟨10,192,1683,7640,56010025241,5,6⟩],
  [⟨10,192,1749,7640,58801255047,5,7⟩]]
theorem home18_ok : scanChunk afterFour false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,192,627,7640,19730302347,5,5⟩],
  [⟨5,192,693,7640,21607103691,5,5⟩],
  [⟨5,192,759,7640,23525374412,5,5⟩],
  [⟨5,192,825,7640,25487851339,5,5⟩],
  [⟨6,192,891,7640,27497121947,5,5⟩],
  [⟨6,192,957,7640,29555626802,5,5⟩],
  [⟨6,192,1023,7640,31665662295,5,5⟩],
  [⟨7,192,1089,7640,33829383821,5,5⟩],
  [⟨7,192,1155,7640,36048809457,5,5⟩]]
theorem home9_ok : scanChunk afterFour false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨27,37,1040,1440,863734536,5,5⟩,⟨38,192,1480,7640,3506458776,5,5⟩],
  [⟨24,66,920,2600,1623119553,5,5⟩,⟨67,192,2640,7640,4904789886,5,5⟩],
  [⟨20,63,760,2480,2039287178,5,5⟩,⟨64,192,2520,7640,6306986378,5,5⟩],
  [⟨15,59,560,2320,2414299747,5,5⟩,⟨60,192,2360,7640,7719378430,5,5⟩],
  [⟨8,19,297,720,1922148659,5,5⟩,⟨20,192,760,7640,9146291975,5,5⟩],
  [⟨3,50,363,1960,3612541929,5,5⟩,⟨51,192,2000,7640,10591325131,5,5⟩],
  [⟨3,97,429,3840,10090510218,5,5⟩,⟨98,192,3880,7640,12057719177,5,5⟩],
  [⟨4,192,495,7640,16089397318,5,5⟩],
  [⟨4,192,561,7640,17892081629,5,5⟩]]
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
