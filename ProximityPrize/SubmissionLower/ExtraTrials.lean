import ProximityPrize.SubmissionLower.Arc033
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def tightTen : Trial := ⟨1490,18,10,75,[]⟩
namespace PasstightTen
theorem projection_ok : checkProjection tightTen = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨1,7,33,240,325784348,4,1⟩,⟨8,132,280,5240,1273623872,4,1⟩,⟨133,211,5280,8400,2897471091,1,1⟩],
  [⟨2,99,99,3920,1819121674,4,1⟩,⟨100,211,3960,8400,4056720931,1,1⟩],
  [⟨2,211,165,8400,3445070247,4,1⟩],
  [⟨2,211,231,8400,4242201757,4,1⟩],
  [⟨3,211,297,8400,5064352695,1,4⟩],
  [⟨3,211,363,8400,5916621124,1,4⟩],
  [⟨3,211,429,8400,6803621004,1,4⟩],
  [⟨4,211,495,8400,7729540131,1,4⟩]]
theorem home3_ok : scanChunk tightTen false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,211,561,8400,8698166093,1,5⟩],
  [⟨4,211,627,8400,16643760320,1,1⟩],
  [⟨5,211,693,8400,18321282222,1,1⟩],
  [⟨5,211,759,8400,20055917192,1,1⟩],
  [⟨5,211,825,8400,23924979869,1,1⟩],
  [⟨6,211,891,8400,25930169393,1,1⟩],
  [⟨6,211,957,8400,28002845645,1,1⟩],
  [⟨6,211,1023,8400,30145717657,1,1⟩]]
theorem home11_ok : scanChunk tightTen false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,211,1089,8400,32361263876,1,1⟩],
  [⟨7,211,1155,8400,34651744513,1,1⟩],
  [⟨7,211,1221,8400,37019214386,4,1⟩],
  [⟨8,211,1287,8400,39465535967,4,1⟩],
  [⟨8,211,1353,8400,41992392428,4,1⟩],
  [⟨8,211,1419,8400,44601300455,4,1⟩],
  [⟨9,211,1485,8400,47293622696,4,1⟩],
  [⟨9,211,1551,8400,50070579704,4,1⟩]]
theorem home19_ok : scanChunk tightTen false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,211,1617,8400,52933261310,4,1⟩],
  [⟨10,211,1683,8400,55882637344,4,1⟩],
  [⟨10,211,1749,8400,58919567694,4,1⟩],
  [⟨10,211,1815,8400,66271483826,4,1⟩],
  [⟨11,211,1881,8400,69653637634,4,1⟩],
  [⟨11,211,1947,8400,73128188544,4,1⟩],
  [⟨11,211,2013,8400,76695727414,4,1⟩],
  [⟨12,211,2079,8400,80356769855,4,1⟩]]
theorem home27_ok : scanChunk tightTen false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,211,2145,8400,84111762596,4,1⟩],
  [⟨12,211,2211,8400,87961089324,4,1⟩],
  [⟨13,211,2277,8400,91905076040,4,1⟩],
  [⟨13,211,2343,8400,95943995961,4,1⟩],
  [⟨13,211,2409,8400,100078073998,4,1⟩],
  [⟨14,211,2475,8400,104307490843,4,1⟩],
  [⟨14,211,2541,8400,108632386694,4,1⟩],
  [⟨14,211,2607,8400,113052864645,4,1⟩]]
theorem home35_ok : scanChunk tightTen false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,211,2673,8400,117568993774,4,1⟩],
  [⟨15,211,2739,8400,122180811951,4,1⟩],
  [⟨15,211,2805,8400,126888328393,5,1⟩],
  [⟨16,211,2871,8400,131691525980,5,1⟩],
  [⟨16,211,2937,8400,136590363370,5,1⟩],
  [⟨16,211,3003,8400,141584776915,5,1⟩],
  [⟨17,211,3069,8400,146674682401,5,1⟩],
  [⟨17,211,3135,8400,151859976636,5,1⟩]]
theorem home43_ok : scanChunk tightTen false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,211,3201,8400,160906504307,5,1⟩],
  [⟨18,211,3267,8400,166387607625,5,1⟩],
  [⟨18,211,3333,8400,171965300127,5,1⟩],
  [⟨18,211,3399,8400,177639421369,5,1⟩],
  [⟨19,211,3465,8400,183409797198,5,1⟩],
  [⟨19,211,3531,8400,189276240697,5,1⟩],
  [⟨19,211,3597,8400,195238553044,5,1⟩],
  [⟨20,211,3663,8400,201296524301,5,1⟩]]
theorem home51_ok : scanChunk tightTen false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,211,3729,8400,207449934135,5,1⟩],
  [⟨20,211,3795,8400,213698552471,5,1⟩],
  [⟨21,211,3861,8400,220042140093,5,1⟩],
  [⟨21,211,3927,8400,226480449190,6,1⟩],
  [⟨21,211,3993,8400,233013223863,6,1⟩],
  [⟨22,211,4059,8400,239640200576,6,1⟩],
  [⟨22,211,4125,8400,246361108584,6,1⟩],
  [⟨22,211,4191,8400,253175670312,6,1⟩]]
theorem home59_ok : scanChunk tightTen false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,211,4257,8400,260083601708,6,1⟩],
  [⟨23,211,4323,8400,267084612569,6,1⟩],
  [⟨23,211,4389,8400,274178406834,6,1⟩],
  [⟨24,211,4455,8400,281364682858,6,1⟩],
  [⟨24,211,4521,8400,288643133659,6,1⟩],
  [⟨24,211,4587,8400,296013447149,6,1⟩],
  [⟨25,211,4653,8400,303475306344,7,1⟩],
  [⟨25,211,4719,8400,311028389553,7,1⟩]]
theorem home67_ok : scanChunk tightTen false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,211,4785,8400,318672370563,7,1⟩],
  [⟨26,211,4851,8400,326406918795,7,1⟩],
  [⟨26,211,4917,8400,334231699457,7,1⟩],
  [⟨26,211,4983,8400,342146373680,7,1⟩],
  [⟨27,211,5049,8400,350150598646,7,1⟩],
  [⟨27,211,5115,8400,358244027706,8,1⟩],
  [⟨27,211,5181,8400,366426310481,8,1⟩],
  [⟨28,211,5247,8400,374697092968,8,1⟩]]
theorem home75_ok : scanChunk tightTen false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,211,5313,8400,383056017623,8,1⟩],
  [⟨28,211,5379,8400,391502723448,8,1⟩],
  [⟨29,211,5445,8400,400719072196,8,1⟩],
  [⟨29,211,5511,8400,409353447468,9,1⟩],
  [⟨29,211,5577,8400,418074629092,9,1⟩],
  [⟨30,211,5643,8400,426882242503,9,1⟩]]
theorem home83_ok : scanChunk tightTen false 89 83 home83 = true := by decide +kernel
def home : List (List Window) := (home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++[])))))))))))
def far3 : List (List Window) := [
  [⟨1,105,0,0,0,0,0⟩],
  [⟨2,105,0,0,0,0,0⟩],
  [⟨2,105,0,0,0,0,0⟩],
  [⟨2,105,0,0,0,0,0⟩],
  [⟨3,105,0,0,0,0,0⟩],
  [⟨3,105,0,0,0,0,0⟩],
  [⟨3,105,0,0,0,0,0⟩],
  [⟨4,105,0,0,0,0,0⟩]]
theorem far3_ok : scanChunk tightTen true 11 3 far3 = true := by decide +kernel
def far11 : List (List Window) := [
  [⟨4,105,0,0,0,0,0⟩],
  [⟨4,105,0,0,0,0,0⟩],
  [⟨5,105,0,0,0,0,0⟩],
  [⟨5,105,0,0,0,0,0⟩],
  [⟨5,105,0,0,0,0,0⟩],
  [⟨6,105,0,0,0,0,0⟩],
  [⟨6,105,0,0,0,0,0⟩],
  [⟨6,105,0,0,0,0,0⟩]]
theorem far11_ok : scanChunk tightTen true 19 11 far11 = true := by decide +kernel
def far19 : List (List Window) := [
  [⟨7,105,0,0,0,0,0⟩],
  [⟨7,105,0,0,0,0,0⟩],
  [⟨7,105,0,0,0,0,0⟩],
  [⟨8,105,0,0,0,0,0⟩],
  [⟨8,105,0,0,0,0,0⟩],
  [⟨8,105,0,0,0,0,0⟩],
  [⟨9,105,0,0,0,0,0⟩],
  [⟨9,105,0,0,0,0,0⟩]]
theorem far19_ok : scanChunk tightTen true 27 19 far19 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨9,105,0,0,0,0,0⟩],
  [⟨10,105,0,0,0,0,0⟩],
  [⟨10,105,0,0,0,0,0⟩],
  [⟨10,105,0,0,0,0,0⟩],
  [⟨11,105,0,0,0,0,0⟩],
  [⟨11,105,1947,4160,29388793721,1,1⟩],
  [⟨11,105,2013,4160,30655394345,1,1⟩],
  [⟨12,105,2079,4160,31947457422,1,1⟩]]
theorem far27_ok : scanChunk tightTen true 35 27 far27 = true := by decide +kernel
def far35 : List (List Window) := [
  [⟨12,105,2145,4160,33265110906,1,1⟩],
  [⟨12,105,2211,4160,34608457942,1,1⟩],
  [⟨13,105,2277,4160,35977578193,1,1⟩],
  [⟨13,105,2343,4160,37372529095,1,1⟩],
  [⟨13,105,2409,4160,38793347051,1,1⟩],
  [⟨14,105,2475,4160,40240048565,1,1⟩],
  [⟨14,105,2541,4160,41712631301,1,1⟩],
  [⟨14,105,2607,4160,43211075091,1,1⟩]]
theorem far35_ok : scanChunk tightTen true 43 35 far35 = true := by decide +kernel
def far43 : List (List Window) := [
  [⟨15,105,2673,4160,44735342878,1,1⟩],
  [⟨15,105,2739,4160,46285381600,1,1⟩]]
theorem far43_ok : scanChunk tightTen true 45 43 far43 = true := by decide +kernel
def far : List (List Window) := (far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage : scans tightTen home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin (M:=[]) home83_ok (by decide +kernel))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok (by decide +kernel)))))))⟩
theorem valid : tightTen.Checked := by
  have h := coverage
  let W := tightTen
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasstightTen


def tightTop : Trial := ⟨1130,11,12,75,[]⟩
namespace PasstightTop
theorem projection_ok : checkProjection tightTop = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨1,10,33,360,345764937,4,1⟩,⟨11,218,400,8680,1428312537,4,1⟩],
  [⟨2,117,99,4640,1725321157,4,1⟩,⟨118,218,4680,8680,3594918065,1,1⟩],
  [⟨2,218,165,8680,3062588394,4,1⟩],
  [⟨2,218,231,8680,3782934587,4,4⟩],
  [⟨3,218,297,8680,4533125210,1,4⟩],
  [⟨3,218,363,8680,5318915337,1,4⟩],
  [⟨3,217,429,8640,6129212606,1,5⟩,⟨218,218,8680,8680,9054084614,1,1⟩],
  [⟨4,212,495,8440,6902192742,1,5⟩,⟨213,218,8480,8680,10248771779,1,1⟩]]
theorem home3_ok : scanChunk tightTop false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,208,561,8280,7714081803,4,5⟩,⟨209,218,8320,8680,11488599948,1,1⟩],
  [⟨4,218,627,8680,15064705255,1,1⟩],
  [⟨5,218,693,8680,16646301299,1,1⟩],
  [⟨5,218,759,8680,18293721983,1,1⟩],
  [⟨5,218,825,8680,21853244657,1,1⟩],
  [⟨6,218,891,8680,23774637245,4,1⟩],
  [⟨6,218,957,8680,25772821727,4,1⟩],
  [⟨6,218,1023,8680,27850471929,4,1⟩]]
theorem home11_ok : scanChunk tightTop false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,218,1089,8680,30009982097,4,1⟩],
  [⟨7,218,1155,8680,32253488390,4,1⟩],
  [⟨7,218,1221,8680,34582890076,4,1⟩],
  [⟨8,218,1287,8680,36999870066,4,1⟩],
  [⟨8,218,1353,8680,39505914503,4,1⟩],
  [⟨8,218,1419,8680,42102331214,4,1⟩],
  [⟨9,218,1485,8680,44790266921,4,1⟩],
  [⟨9,218,1551,8680,47570723140,4,1⟩]]
theorem home19_ok : scanChunk tightTop false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,218,1617,8680,50444570769,4,1⟩],
  [⟨10,218,1683,8680,53412563394,4,1⟩],
  [⟨10,218,1749,8680,56475349356,4,1⟩],
  [⟨10,218,1815,8680,63481926953,4,1⟩],
  [⟨11,218,1881,8680,66897648448,4,1⟩],
  [⟨11,218,1947,8680,70412947398,4,1⟩],
  [⟨11,218,2013,8680,74028223601,4,1⟩],
  [⟨12,218,2079,8680,77743809718,4,1⟩]]
theorem home27_ok : scanChunk tightTop false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,218,2145,8680,81559977959,5,1⟩],
  [⟨12,218,2211,8680,85476946073,5,1⟩],
  [⟨13,218,2277,8680,89494882722,5,1⟩],
  [⟨13,218,2343,8680,93613912286,5,1⟩],
  [⟨13,218,2409,8680,97834119174,5,1⟩],
  [⟨14,218,2475,8680,102155551667,5,1⟩],
  [⟨14,218,2541,8680,106578225367,5,1⟩],
  [⟨14,218,2607,8680,111102126275,5,1⟩]]
theorem home35_ok : scanChunk tightTop false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,218,2673,8680,115727213546,5,1⟩],
  [⟨15,218,2739,8680,120453421952,5,1⟩],
  [⟨15,215,2805,8560,123743489887,5,1⟩,⟨216,218,8600,8680,106259606188,1,1⟩],
  [⟨16,218,2871,8680,130208832357,5,1⟩],
  [⟨16,216,2937,8600,134118744463,5,1⟩,⟨217,218,8640,8680,114704975022,1,1⟩],
  [⟨16,214,3003,8520,138031702506,6,1⟩,⟨215,218,8560,8680,119055782030,1,1⟩],
  [⟨17,218,3069,8680,145597550706,6,1⟩],
  [⟨17,218,3135,8680,150928001567,6,1⟩]]
theorem home43_ok : scanChunk tightTop false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,218,3201,8680,159931241130,6,1⟩],
  [⟨18,218,3267,8680,165568174063,6,1⟩],
  [⟨18,218,3333,8680,171306594833,6,1⟩],
  [⟨18,218,3399,8680,177146286913,6,1⟩],
  [⟨19,218,3465,8680,183087023708,6,1⟩],
  [⟨19,218,3531,8680,189128569284,6,1⟩],
  [⟨19,218,3597,8680,195270679008,7,1⟩],
  [⟨20,218,3663,8680,201513100139,7,1⟩]]
theorem home51_ok : scanChunk tightTop false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,218,3729,8680,207855572356,7,1⟩],
  [⟨20,218,3795,8680,214297828240,7,1⟩],
  [⟨21,218,3861,8680,220839593704,7,1⟩],
  [⟨21,218,3927,8680,227480588393,7,1⟩],
  [⟨21,218,3993,8680,234220526033,7,1⟩],
  [⟨22,218,4059,8680,241059114763,8,1⟩],
  [⟨22,218,4125,8680,247996057424,8,1⟩],
  [⟨22,218,4191,8680,255031051827,8,1⟩]]
theorem home59_ok : scanChunk tightTop false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,218,4257,8680,262163790997,8,1⟩],
  [⟨23,218,4323,8680,269393963394,8,1⟩],
  [⟨23,218,4389,8680,276721253113,9,1⟩],
  [⟨24,218,4455,8680,284145340069,9,1⟩],
  [⟨24,218,4521,8680,291665900159,9,1⟩],
  [⟨24,218,4587,8680,299282605420,9,1⟩],
  [⟨25,218,4653,8680,306995124165,10,1⟩],
  [⟨25,218,4719,8680,314803121107,10,1⟩]]
theorem home67_ok : scanChunk tightTop false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,218,4785,8680,322706257477,11,1⟩],
  [⟨26,218,4851,8680,330704191126,11,1⟩],
  [⟨26,218,4917,8680,338796576626,11,1⟩],
  [⟨26,218,4983,8680,346983065349,12,1⟩],
  [⟨27,218,5049,8680,355263305556,13,1⟩],
  [⟨27,218,5115,8680,363636942461,13,5⟩],
  [⟨27,218,5181,8680,372103618302,14,5⟩],
  [⟨28,216,5247,8600,377121393526,15,5⟩,⟨217,218,8640,8680,322867841029,5,5⟩]]
theorem home75_ok : scanChunk tightTop false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,198,5313,7880,353003086452,15,1⟩,⟨199,218,7920,8680,330205948053,1,5⟩],
  [⟨28,180,5379,7160,327336253957,16,1⟩,⟨181,218,7200,8680,344057605456,1,5⟩],
  [⟨29,174,5445,6920,323535799735,16,1⟩,⟨175,218,6960,8680,360490495425,1,5⟩],
  [⟨29,152,5511,6040,287335402839,17,1⟩,⟨153,218,6080,8680,396539251095,6,5⟩]]
theorem home83_ok : scanChunk tightTop false 87 83 home83 = true := by decide +kernel
def home : List (List Window) := (home3++(home11++(home19++(home27++(home35++(home43++(home51++(home59++(home67++(home75++(home83++[])))))))))))
def far3 : List (List Window) := [
  [⟨1,109,0,0,0,0,0⟩],
  [⟨2,109,0,0,0,0,0⟩],
  [⟨2,109,0,0,0,0,0⟩],
  [⟨2,109,0,0,0,0,0⟩],
  [⟨3,109,0,0,0,0,0⟩],
  [⟨3,109,0,0,0,0,0⟩],
  [⟨3,109,0,0,0,0,0⟩],
  [⟨4,109,0,0,0,0,0⟩]]
theorem far3_ok : scanChunk tightTop true 11 3 far3 = true := by decide +kernel
def far11 : List (List Window) := [
  [⟨4,109,0,0,0,0,0⟩],
  [⟨4,109,0,0,0,0,0⟩],
  [⟨5,109,0,0,0,0,0⟩],
  [⟨5,109,0,0,0,0,0⟩],
  [⟨5,109,0,0,0,0,0⟩],
  [⟨6,109,0,0,0,0,0⟩],
  [⟨6,109,0,0,0,0,0⟩],
  [⟨6,109,0,0,0,0,0⟩]]
theorem far11_ok : scanChunk tightTop true 19 11 far11 = true := by decide +kernel
def far19 : List (List Window) := [
  [⟨7,109,0,0,0,0,0⟩],
  [⟨7,109,0,0,0,0,0⟩],
  [⟨7,109,0,0,0,0,0⟩],
  [⟨8,109,0,0,0,0,0⟩],
  [⟨8,109,0,0,0,0,0⟩],
  [⟨8,109,0,0,0,0,0⟩],
  [⟨9,109,0,0,0,0,0⟩],
  [⟨9,109,0,0,0,0,0⟩]]
theorem far19_ok : scanChunk tightTop true 27 19 far19 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨9,109,0,0,0,0,0⟩],
  [⟨10,109,1683,4320,22906052507,1,1⟩],
  [⟨10,109,1749,4320,24052207505,4,1⟩],
  [⟨10,109,1815,4320,25226047931,4,1⟩],
  [⟨11,109,1881,4320,26427776545,4,1⟩],
  [⟨11,109,1947,4320,27657563201,4,1⟩],
  [⟨11,109,2013,4320,28915546989,4,1⟩],
  [⟨12,109,2079,4320,30201838244,4,1⟩]]
theorem far27_ok : scanChunk tightTop true 35 27 far27 = true := by decide +kernel
def far35 : List (List Window) := [
  [⟨12,109,2145,4320,31516520437,4,1⟩],
  [⟨12,109,2211,4320,32859651948,4,1⟩],
  [⟨13,109,2277,4320,34231267718,1,1⟩],
  [⟨13,109,2343,4320,35631380788,1,1⟩],
  [⟨13,109,2409,4320,37059983733,1,1⟩],
  [⟨14,109,2475,4320,38517049992,1,1⟩],
  [⟨14,109,2541,4320,40002535094,1,1⟩],
  [⟨14,109,2607,4320,41516377798,1,1⟩]]
theorem far35_ok : scanChunk tightTop true 43 35 far35 = true := by decide +kernel
def far43 : List (List Window) := [
  [⟨15,109,2673,4320,43058501145,1,1⟩]]
theorem far43_ok : scanChunk tightTop true 44 43 far43 = true := by decide +kernel
def far : List (List Window) := (far3++(far11++(far19++(far27++(far35++(far43++[]))))))
theorem coverage : scans tightTop home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home3_ok (scanJoin home11_ok (scanJoin home19_ok (scanJoin home27_ok (scanJoin home35_ok (scanJoin home43_ok (scanJoin home51_ok (scanJoin home59_ok (scanJoin home67_ok (scanJoin home75_ok (scanJoin (M:=[]) home83_ok (by decide +kernel))))))))))))⟩,(scanJoin far3_ok (scanJoin far11_ok (scanJoin far19_ok (scanJoin far27_ok (scanJoin far35_ok (scanJoin (M:=[]) far43_ok (by decide +kernel)))))))⟩
theorem valid : tightTop.Checked := by
  have h := coverage
  let W := tightTop
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasstightTop

end Aster71.Tests
end
