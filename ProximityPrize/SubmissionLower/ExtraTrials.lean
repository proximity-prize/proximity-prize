import ProximityPrize.SubmissionLower.Arc033
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def tightTen : Trial := ⟨1490,18,10,75,[]⟩
namespace PasstightTen
theorem projection_ok : checkProjection tightTen = true := by decide +kernel
def home3 : List (List Window) := [
  [⟨1,7,33,240,325784348,1,1⟩,⟨8,132,280,5240,1273623872,4,1⟩,⟨133,211,5280,8400,2895580979,1,1⟩],
  [⟨2,99,99,3920,1819121674,4,1⟩,⟨100,211,3960,8400,4054080724,1,1⟩],
  [⟨2,211,165,8400,3445070247,4,1⟩],
  [⟨2,211,231,8400,4242201757,4,1⟩],
  [⟨3,211,297,8400,5064352695,1,4⟩],
  [⟨3,211,363,8400,5916621124,1,4⟩],
  [⟨3,211,429,8400,6803621004,1,4⟩],
  [⟨4,211,495,8400,7729540131,1,4⟩]]
theorem home3_ok : scanChunk tightTen false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,211,561,8400,8698166093,1,5⟩],
  [⟨4,211,627,8400,16633579230,1,1⟩],
  [⟨5,211,693,8400,18310206576,1,1⟩],
  [⟨5,211,759,8400,20043941947,1,1⟩],
  [⟨5,211,825,8400,23916803613,1,1⟩],
  [⟨6,211,891,8400,25921416194,1,1⟩],
  [⟨6,211,957,8400,27993511089,1,1⟩],
  [⟨6,211,1023,8400,30135796736,1,1⟩]]
theorem home11_ok : scanChunk tightTen false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,211,1089,8400,32350750978,1,1⟩],
  [⟨7,211,1155,8400,34640633421,1,1⟩],
  [⟨7,211,1221,8400,37007498278,4,1⟩],
  [⟨8,211,1287,8400,39453207429,4,1⟩],
  [⟨8,211,1353,8400,41979443463,4,1⟩],
  [⟨8,211,1419,8400,44587722501,4,1⟩],
  [⟨9,211,1485,8400,47279406646,4,1⟩],
  [⟨9,211,1551,8400,50055715927,4,1⟩]]
theorem home19_ok : scanChunk tightTen false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,211,1617,8400,52917739676,4,1⟩],
  [⟨10,211,1683,8400,55866447248,4,1⟩],
  [⟨10,211,1749,8400,58902698079,4,1⟩],
  [⟨10,211,1815,8400,66253032703,4,1⟩],
  [⟨11,211,1881,8400,69634458570,4,1⟩],
  [⟨11,211,1947,8400,73108269657,4,1⟩],
  [⟨11,211,2013,8400,76675056458,4,1⟩],
  [⟨12,211,2079,8400,80335334243,4,1⟩]]
theorem home27_ok : scanChunk tightTen false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,211,2145,8400,84089549423,4,1⟩],
  [⟨12,211,2211,8400,87938085384,4,1⟩],
  [⟨13,211,2277,8400,91881267852,4,1⟩],
  [⟨13,211,2343,8400,95919369787,4,1⟩],
  [⟨13,211,2409,8400,100052615862,4,1⟩],
  [⟨14,211,2475,8400,104281186552,4,1⟩],
  [⟨14,211,2541,8400,108605221849,4,1⟩],
  [⟨14,211,2607,8400,113024824664,4,1⟩]]
theorem home35_ok : scanChunk tightTen false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,211,2673,8400,117540063903,4,1⟩],
  [⟨15,211,2739,8400,122150977281,4,1⟩],
  [⟨15,211,2805,8400,126857573871,5,1⟩],
  [⟨16,211,2871,8400,131659836425,5,1⟩],
  [⟨16,211,2937,8400,136557723485,5,1⟩],
  [⟨16,211,3003,8400,141551171295,5,1⟩],
  [⟨17,211,3069,8400,146640095546,5,1⟩],
  [⟨17,211,3135,8400,151824392960,5,1⟩]]
theorem home43_ok : scanChunk tightTen false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,211,3201,8400,160859456820,5,1⟩],
  [⟨18,211,3267,8400,166339248093,5,1⟩],
  [⟨18,211,3333,8400,171915608612,5,1⟩],
  [⟨18,211,3399,8400,177588377860,5,1⟩],
  [⟨19,211,3465,8400,183357381624,5,1⟩],
  [⟨19,211,3531,8400,189222432932,5,1⟩],
  [⟨19,211,3597,8400,195183332918,5,1⟩],
  [⟨20,211,3663,8400,201239871607,5,1⟩]]
theorem home51_ok : scanChunk tightTen false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,211,3729,8400,207391828634,5,1⟩],
  [⟨20,211,3795,8400,213638973902,5,1⟩],
  [⟨21,211,3861,8400,219981068177,5,1⟩],
  [⟨21,211,3927,8400,226417863638,6,1⟩],
  [⟨21,211,3993,8400,232949104380,6,1⟩],
  [⟨22,211,4059,8400,239574526868,6,1⟩],
  [⟨22,211,4125,8400,246293860360,6,1⟩],
  [⟨22,211,4191,8400,253106827292,6,1⟩]]
theorem home59_ok : scanChunk tightTen false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,211,4257,8400,260013143625,6,1⟩],
  [⟨23,211,4323,8400,267012519175,6,1⟩],
  [⟨23,211,4389,8400,274104657903,6,1⟩],
  [⟨24,211,4455,8400,281289258189,6,1⟩],
  [⟨24,211,4521,8400,288566013080,6,1⟩],
  [⟨24,211,4587,8400,295934610522,6,1⟩],
  [⟨25,211,4653,8400,303394733565,7,1⟩],
  [⟨25,211,4719,8400,310946060558,7,1⟩]]
theorem home67_ok : scanChunk tightTen false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,211,4785,8400,318588265329,7,1⟩],
  [⟨26,211,4851,8400,326321017342,7,1⟩],
  [⟨26,211,4917,8400,334143981853,7,1⟩],
  [⟨26,211,4983,8400,342056820041,7,1⟩],
  [⟨27,211,5049,8400,350059189142,7,1⟩],
  [⟨27,211,5115,8400,358150742557,7,1⟩],
  [⟨27,211,5181,8400,366331129966,8,1⟩],
  [⟨28,211,5247,8400,374599997420,8,1⟩]]
theorem home75_ok : scanChunk tightTen false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,211,5313,8400,382956987437,8,1⟩],
  [⟨28,211,5379,8400,391401739080,8,1⟩],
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
  [⟨2,117,99,4640,1725321157,4,1⟩,⟨118,218,4680,8680,3592580892,1,1⟩],
  [⟨2,218,165,8680,3062588394,4,1⟩],
  [⟨2,218,231,8680,3782934587,4,4⟩],
  [⟨3,218,297,8680,4533125210,1,4⟩],
  [⟨3,218,363,8680,5318915337,1,4⟩],
  [⟨3,217,429,8640,6129212606,1,5⟩,⟨218,218,8680,8680,9048436790,1,1⟩],
  [⟨4,212,495,8440,6902192742,1,5⟩,⟨213,218,8480,8680,10242457728,1,1⟩]]
theorem home3_ok : scanChunk tightTop false 11 3 home3 = true := by decide +kernel
def home11 : List (List Window) := [
  [⟨4,208,561,8280,7714081803,4,5⟩,⟨209,218,8320,8680,11481616564,1,1⟩],
  [⟨4,218,627,8680,15055677939,1,1⟩],
  [⟨5,218,693,8680,16636474245,1,1⟩],
  [⟨5,218,759,8680,18283088097,1,1⟩],
  [⟨5,218,825,8680,21845981945,1,1⟩],
  [⟨6,218,891,8680,23766854556,4,1⟩],
  [⟨6,218,957,8680,25764512987,4,1⟩],
  [⟨6,218,1023,8680,27841630316,4,1⟩]]
theorem home11_ok : scanChunk tightTop false 19 11 home11 = true := by decide +kernel
def home19 : List (List Window) := [
  [⟨7,218,1089,8680,30000600049,4,1⟩],
  [⟨7,218,1155,8680,32243557621,4,1⟩],
  [⟨7,218,1221,8680,34572401600,4,1⟩],
  [⟨8,218,1287,8680,36988814224,4,1⟩],
  [⟨8,218,1353,8680,39494280994,4,1⟩],
  [⟨8,218,1419,8680,42090109132,4,1⟩],
  [⟨9,218,1485,8680,44777444786,4,1⟩],
  [⟨9,218,1551,8680,47557288938,4,1⟩]]
theorem home19_ok : scanChunk tightTop false 27 19 home19 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨9,218,1617,8680,50430511988,4,1⟩],
  [⟨10,218,1683,8680,53397867059,4,1⟩],
  [⟨10,218,1749,8680,56460002063,4,1⟩],
  [⟨10,218,1815,8680,63465149651,4,1⟩],
  [⟨11,218,1881,8680,66880171717,4,1⟩],
  [⟨11,218,1947,8680,70394757047,4,1⟩],
  [⟨11,218,2013,8680,74009305111,4,1⟩],
  [⟨12,218,2079,8680,77724148272,4,1⟩]]
theorem home27_ok : scanChunk tightTop false 35 27 home27 = true := by decide +kernel
def home35 : List (List Window) := [
  [⟨12,218,2145,8680,81539558467,5,1⟩],
  [⟨12,218,2211,8680,85455753194,5,1⟩],
  [⟨13,218,2277,8680,89472900889,5,1⟩],
  [⟨13,218,2343,8680,93591125725,5,1⟩],
  [⟨13,218,2409,8680,97810511924,5,1⟩],
  [⟨14,218,2475,8680,102131107599,5,1⟩],
  [⟨14,218,2541,8680,106552928199,5,1⟩],
  [⟨14,218,2607,8680,111075959590,5,1⟩]]
theorem home35_ok : scanChunk tightTop false 43 35 home35 = true := by decide +kernel
def home43 : List (List Window) := [
  [⟨15,218,2673,8680,115700160804,5,1⟩],
  [⟨15,218,2739,8680,120425466505,5,1⟩],
  [⟨15,215,2805,8560,123714901647,5,1⟩,⟨216,218,8600,8680,106235115296,1,1⟩],
  [⟨16,218,2871,8680,130179021181,5,1⟩],
  [⟨16,216,2937,8600,134088187741,5,1⟩,⟨217,218,8640,8680,114678881541,1,1⟩],
  [⟨16,214,3003,8520,138000400502,6,1⟩,⟨215,218,8560,8680,119028865695,1,1⟩],
  [⟨17,218,3069,8680,145564829025,6,1⟩],
  [⟨17,218,3135,8680,150894275642,6,1⟩]]
theorem home43_ok : scanChunk tightTop false 51 43 home43 = true := by decide +kernel
def home51 : List (List Window) := [
  [⟨17,218,3201,8680,159886645685,6,1⟩],
  [⟨18,218,3267,8680,165522255096,6,1⟩],
  [⟨18,218,3333,8680,171259330614,6,1⟩],
  [⟨18,218,3399,8680,177097655681,6,1⟩],
  [⟨19,218,3465,8680,183037003682,6,1⟩],
  [⟨19,218,3531,8680,189077138666,6,1⟩],
  [⟨19,218,3597,8680,195217815990,7,1⟩],
  [⟨20,218,3663,8680,201458782913,7,1⟩]]
theorem home51_ok : scanChunk tightTop false 59 51 home51 = true := by decide +kernel
def home59 : List (List Window) := [
  [⟨20,218,3729,8680,207799779115,7,1⟩],
  [⟨20,218,3795,8680,214240537184,7,1⟩],
  [⟨21,218,3861,8680,220780783049,7,1⟩],
  [⟨21,218,3927,8680,227420236368,7,1⟩],
  [⟨21,218,3993,8680,234158610893,7,1⟩],
  [⟨22,218,4059,8680,240995614785,8,1⟩],
  [⟨22,218,4125,8680,247930950915,8,1⟩],
  [⟨22,218,4191,8680,254964317127,8,1⟩]]
theorem home59_ok : scanChunk tightTop false 67 59 home59 = true := by decide +kernel
def home67 : List (List Window) := [
  [⟨23,218,4257,8680,262095406483,8,1⟩],
  [⟨23,218,4323,8680,269323907480,8,1⟩],
  [⟨23,218,4389,8680,276649504257,9,1⟩],
  [⟨24,218,4455,8680,284071876770,9,1⟩],
  [⟨24,218,4521,8680,291590700967,9,1⟩],
  [⟨24,218,4587,8680,299205648933,9,1⟩],
  [⟨25,218,4653,8680,306916389031,10,1⟩],
  [⟨25,218,4719,8680,314722586030,10,1⟩]]
theorem home67_ok : scanChunk tightTop false 75 67 home67 = true := by decide +kernel
def home75 : List (List Window) := [
  [⟨25,218,4785,8680,322623901215,11,1⟩],
  [⟨26,218,4851,8680,330619992498,11,1⟩],
  [⟨26,218,4917,8680,338710514506,11,1⟩],
  [⟨26,218,4983,8680,346895118678,12,1⟩],
  [⟨27,218,5049,8680,355173453333,13,1⟩],
  [⟨27,218,5115,8680,363545163753,13,5⟩],
  [⟨27,218,5181,8680,372009892241,14,5⟩],
  [⟨28,216,5247,8600,377026498239,15,5⟩,⟨217,218,8640,8680,322786675833,5,5⟩]]
theorem home75_ok : scanChunk tightTop false 83 75 home75 = true := by decide +kernel
def home83 : List (List Window) := [
  [⟨28,198,5313,7880,352913587853,15,1⟩,⟨199,218,7920,8680,330123095938,1,5⟩],
  [⟨28,180,5379,7160,327252485732,16,1⟩,⟨181,218,7200,8680,343971437129,1,5⟩],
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
