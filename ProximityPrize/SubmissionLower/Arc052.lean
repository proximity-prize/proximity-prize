import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def lastHigh : Trial := ⟨183,7,9,29,[]⟩
namespace PasslastHigh
theorem projection_ok : checkProjection lastHigh = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,191,4785,7600,256417900911,10,12⟩],
  [⟨26,191,4851,7600,262573856257,11,12⟩]]
theorem home72_ok : scanChunk lastHigh false 77 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,191,4191,7600,204220806483,8,12⟩],
  [⟨23,191,4257,7600,209731967498,8,12⟩],
  [⟨23,191,4323,7600,215315914746,9,12⟩],
  [⟨23,191,4389,7600,220972374072,9,12⟩],
  [⟨24,191,4455,7600,226701066118,9,12⟩],
  [⟨24,191,4521,7600,232501706535,9,12⟩],
  [⟨24,191,4587,7600,238374006183,10,12⟩],
  [⟨25,191,4653,7600,244317671309,10,12⟩],
  [⟨25,191,4719,7600,250332403715,10,12⟩]]
theorem home63_ok : scanChunk lastHigh false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,191,3597,7600,157938055965,6,12⟩],
  [⟨20,191,3663,7600,162782797189,6,12⟩],
  [⟨20,191,3729,7600,167702511281,7,12⟩],
  [⟨20,191,3795,7600,172696984440,7,12⟩],
  [⟨21,191,3861,7600,177765994608,7,12⟩],
  [⟨21,191,3927,7600,182909311939,7,12⟩],
  [⟨21,191,3993,7600,188126699231,7,12⟩],
  [⟨22,191,4059,7600,193417912314,8,12⟩],
  [⟨22,191,4125,7600,198782700415,8,12⟩]]
theorem home54_ok : scanChunk lastHigh false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,191,3003,7600,117739606599,5,12⟩],
  [⟨17,191,3069,7600,121901628459,5,12⟩],
  [⟨17,191,3135,7600,126140073528,5,12⟩],
  [⟨17,191,3201,7600,130454832089,5,12⟩],
  [⟨18,191,3267,7600,134845779417,6,12⟩],
  [⟨18,191,3333,7600,139312776821,6,12⟩],
  [⟨18,191,3399,7600,143855672603,6,12⟩],
  [⟨19,191,3465,7600,148474302933,6,12⟩],
  [⟨19,191,3531,7600,153168492644,6,12⟩]]
theorem home45_ok : scanChunk lastHigh false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,191,2409,7600,83729446167,5,11⟩],
  [⟨14,191,2475,7600,87201862581,5,12⟩],
  [⟨14,191,2541,7600,90750783905,5,12⟩],
  [⟨14,191,2607,7600,94376302572,5,12⟩],
  [⟨15,191,2673,7600,98078480784,5,12⟩],
  [⟨15,191,2739,7600,101857352864,5,12⟩],
  [⟨15,191,2805,7600,105712927423,5,12⟩],
  [⟨16,191,2871,7600,109645189327,5,12⟩],
  [⟨16,191,2937,7600,113654101506,5,12⟩]]
theorem home36_ok : scanChunk lastHigh false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,191,1815,7600,55886438243,5,8⟩],
  [⟨11,191,1881,7600,58680942562,5,8⟩],
  [⟨11,191,1947,7600,61549246069,5,9⟩],
  [⟨11,191,2013,7600,64491862042,5,9⟩],
  [⟨12,191,2079,7600,67509240109,5,9⟩],
  [⟨12,191,2145,7600,70601771280,5,10⟩],
  [⟨12,191,2211,7600,73769792593,5,10⟩],
  [⟨13,191,2277,7600,77013591416,5,10⟩],
  [⟨13,191,2343,7600,80333409408,5,11⟩]]
theorem home27_ok : scanChunk lastHigh false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,191,1221,7600,33933030260,5,5⟩],
  [⟨8,191,1287,7600,36099929500,5,6⟩],
  [⟨8,191,1353,7600,38332122887,5,6⟩],
  [⟨8,191,1419,7600,40630986347,5,6⟩],
  [⟨9,191,1485,7600,42997769879,5,6⟩],
  [⟨9,191,1551,7600,45433605780,5,7⟩],
  [⟨9,191,1617,7600,47939516630,5,7⟩],
  [⟨10,191,1683,7600,50516422994,5,7⟩],
  [⟨10,191,1749,7600,53165150783,5,8⟩]]
theorem home18_ok : scanChunk lastHigh false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,191,627,7600,17069190407,5,5⟩],
  [⟨5,191,693,7600,18735193101,5,5⟩],
  [⟨5,191,759,7600,20447105480,5,5⟩],
  [⟨5,191,825,7600,22207790792,5,5⟩],
  [⟨6,191,891,7600,24019920660,5,5⟩],
  [⟨6,191,957,7600,25885980119,5,5⟩],
  [⟨6,191,1023,7600,27808273429,5,5⟩],
  [⟨7,191,1089,7600,29788930663,5,5⟩],
  [⟨7,191,1155,7600,31829914954,5,5⟩]]
theorem home9_ok : scanChunk lastHigh false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,3,33,80,215705528,1,1⟩,⟨4,27,120,1040,633667346,5,1⟩,⟨28,191,1080,7600,3018901475,5,5⟩],
  [⟨2,49,99,1920,1419888917,5,5⟩,⟨50,191,1960,7600,4224520783,5,5⟩],
  [⟨2,191,165,7600,3640568097,5,5⟩],
  [⟨2,191,231,7600,4472625937,5,5⟩],
  [⟨3,191,297,7600,9313572494,5,5⟩],
  [⟨3,191,363,7600,10800044788,5,5⟩],
  [⟨3,191,429,7600,12315039356,5,5⟩],
  [⟨4,191,495,7600,13862476383,5,5⟩],
  [⟨4,191,561,7600,15446038089,5,5⟩]]
theorem home0_ok : scanChunk lastHigh false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far27 : List (List Window) := [
  [⟨10,95,1815,3760,1,0,0⟩],
  [⟨11,95,1881,3760,1,0,0⟩],
  [⟨11,95,1947,3760,1,0,0⟩],
  [⟨11,95,2013,3760,1,0,0⟩],
  [⟨12,95,2079,3760,1,0,0⟩],
  [⟨12,95,2145,3760,1,0,0⟩],
  [⟨12,95,2211,3760,1,0,0⟩],
  [⟨13,95,2277,3760,1,0,0⟩],
  [⟨13,95,2343,3760,37314524670,5,6⟩]]
theorem far27_ok : scanChunk lastHigh true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,95,1221,3760,1,0,0⟩],
  [⟨8,95,1287,3760,1,0,0⟩],
  [⟨8,95,1353,3760,1,0,0⟩],
  [⟨8,95,1419,3760,1,0,0⟩],
  [⟨9,95,1485,3760,1,0,0⟩],
  [⟨9,95,1551,3760,1,0,0⟩],
  [⟨9,95,1617,3760,1,0,0⟩],
  [⟨10,95,1683,3760,1,0,0⟩],
  [⟨10,95,1749,3760,1,0,0⟩]]
theorem far18_ok : scanChunk lastHigh true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,95,627,3760,1,0,0⟩],
  [⟨5,95,693,3760,1,0,0⟩],
  [⟨5,95,759,3760,1,0,0⟩],
  [⟨5,95,825,3760,1,0,0⟩],
  [⟨6,95,891,3760,1,0,0⟩],
  [⟨6,95,957,3760,1,0,0⟩],
  [⟨6,95,1023,3760,1,0,0⟩],
  [⟨7,95,1089,3760,1,0,0⟩],
  [⟨7,95,1155,3760,1,0,0⟩]]
theorem far9_ok : scanChunk lastHigh true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,95,33,3760,1,0,0⟩],
  [⟨2,95,99,3760,1,0,0⟩],
  [⟨2,95,165,3760,1,0,0⟩],
  [⟨2,95,231,3760,1,0,0⟩],
  [⟨3,95,297,3760,1,0,0⟩],
  [⟨3,95,363,3760,1,0,0⟩],
  [⟨3,95,429,3760,1,0,0⟩],
  [⟨4,95,495,3760,1,0,0⟩],
  [⟨4,95,561,3760,1,0,0⟩]]
theorem far0_ok : scanChunk lastHigh true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++[]))))
theorem coverage : scans lastHigh home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin (M:=[]) far27_ok (by decide +kernel)))))⟩
theorem valid : lastHigh.Checked := by
  have h := coverage
  let W := lastHigh
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasslastHigh
def lastMiddle : Trial := ⟨188,10,8,21,[]⟩
namespace PasslastMiddle
theorem projection_ok : checkProjection lastMiddle = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,188,4785,7480,253094929072,10,12⟩],
  [⟨26,188,4851,7480,259145396605,11,12⟩],
  [⟨26,188,4917,7480,265264456206,11,12⟩]]
theorem home72_ok : scanChunk lastMiddle false 78 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,188,4191,7480,201777244052,8,12⟩],
  [⟨23,188,4257,7480,207196917313,8,12⟩],
  [⟨23,188,4323,7480,212687819153,8,12⟩],
  [⟨23,188,4389,7480,218249676355,9,12⟩],
  [⟨24,188,4455,7480,223882210308,9,12⟩],
  [⟨24,188,4521,7480,229585137232,9,12⟩],
  [⟨24,188,4587,7480,235358168382,9,12⟩],
  [⟨25,188,4653,7480,241201010233,10,12⟩],
  [⟨25,188,4719,7480,247113364656,10,12⟩]]
theorem home63_ok : scanChunk lastMiddle false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,188,3597,7480,156247531025,6,12⟩],
  [⟨20,188,3663,7480,161014880586,6,12⟩],
  [⟨20,188,3729,7480,165855627087,6,12⟩],
  [⟨20,188,3795,7480,170769559747,7,12⟩],
  [⟨21,188,3861,7480,175756459260,7,12⟩],
  [⟨21,188,3927,7480,180816098268,7,12⟩],
  [⟨21,188,3993,7480,185948241807,7,12⟩],
  [⟨22,188,4059,7480,191152647704,8,12⟩],
  [⟨22,188,4125,7480,196429066954,8,12⟩]]
theorem home54_ok : scanChunk lastMiddle false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,188,3003,7480,116674040784,5,12⟩],
  [⟨17,188,3069,7480,120773041265,5,12⟩],
  [⟨17,188,3135,7480,124946847573,5,12⟩],
  [⟨17,188,3201,7480,129195356011,5,12⟩],
  [⟨18,188,3267,7480,133518447489,6,12⟩],
  [⟨18,188,3333,7480,137915988586,6,12⟩],
  [⟨18,188,3399,7480,142387832514,6,12⟩],
  [⟨19,188,3465,7480,146933820007,6,12⟩],
  [⟨19,188,3531,7480,151553780130,6,12⟩]]
theorem home45_ok : scanChunk lastMiddle false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,188,2409,7480,83157099512,5,11⟩],
  [⟨14,188,2475,7480,86581388028,5,11⟩],
  [⟨14,188,2541,7480,90080491803,5,12⟩],
  [⟨14,188,2607,7480,93654512897,5,12⟩],
  [⟨15,188,2673,7480,97303522758,5,12⟩],
  [⟨15,188,2739,7480,101027564564,5,12⟩],
  [⟨15,188,2805,7480,104826655375,5,12⟩],
  [⟨16,188,2871,7480,108700788096,5,12⟩],
  [⟨16,188,2937,7480,112649933281,5,12⟩]]
theorem home36_ok : scanChunk lastMiddle false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,188,1815,7480,55669487831,5,8⟩],
  [⟨11,188,1881,7480,58431543897,5,8⟩],
  [⟨11,188,1947,7480,61265614340,5,8⟩],
  [⟨11,188,2013,7480,64172222701,5,9⟩],
  [⟨12,188,2079,7480,67151829252,5,9⟩],
  [⟨12,188,2145,7480,70204835859,5,9⟩],
  [⟨12,188,2211,7480,73331590490,5,10⟩],
  [⟨13,188,2277,7480,76532391407,5,10⟩],
  [⟨13,188,2343,7480,79807491031,5,11⟩]]
theorem home27_ok : scanChunk lastMiddle false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,188,1221,7480,33926607819,5,5⟩],
  [⟨8,188,1287,7480,36077394390,5,6⟩],
  [⟨8,188,1353,7480,38291660126,5,6⟩],
  [⟨8,188,1419,7480,40570774182,5,6⟩],
  [⟨9,188,1485,7480,42915983436,5,6⟩],
  [⟨9,188,1551,7480,45328420157,5,6⟩],
  [⟨9,188,1617,7480,47809109489,5,7⟩],
  [⟨10,188,1683,7480,50358976695,5,7⟩],
  [⟨10,188,1749,7480,52978854121,5,7⟩]]
theorem home18_ok : scanChunk lastMiddle false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,188,627,7480,17129870216,5,5⟩],
  [⟨5,188,693,7480,18794862656,5,5⟩],
  [⟨5,188,759,7480,20504284638,5,5⟩],
  [⟨5,188,825,7480,22260929594,5,5⟩],
  [⟨6,188,891,7480,24067408979,5,5⟩],
  [⟨6,188,957,7480,25926156756,5,5⟩],
  [⟨6,188,1023,7480,27839434566,5,5⟩],
  [⟨7,188,1089,7480,29809337621,5,5⟩],
  [⟨7,188,1155,7480,31837801225,5,5⟩]]
theorem home9_ok : scanChunk lastMiddle false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,2,33,40,160949510,1,1⟩,⟨3,14,80,520,455709390,5,1⟩,⟨15,188,560,7480,1718432823,5,5⟩],
  [⟨2,48,99,1880,1424160542,5,5⟩,⟨49,188,1920,7480,4247594130,5,5⟩],
  [⟨2,188,165,7480,3659486502,5,5⟩],
  [⟨2,188,231,7480,4494677360,5,5⟩],
  [⟨3,188,297,7480,9360261570,5,5⟩],
  [⟨3,188,363,7480,10851718358,5,5⟩],
  [⟨3,188,429,7480,12370720170,5,5⟩],
  [⟨4,188,495,7480,13921066303,5,5⟩],
  [⟨4,188,561,7480,15506327924,5,5⟩]]
theorem home0_ok : scanChunk lastMiddle false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far27 : List (List Window) := [
  [⟨10,94,1815,3720,1,0,0⟩],
  [⟨11,94,1881,3720,1,0,0⟩],
  [⟨11,94,1947,3720,1,0,0⟩],
  [⟨11,94,2013,3720,1,0,0⟩],
  [⟨12,94,2079,3720,1,0,0⟩],
  [⟨12,94,2145,3720,1,0,0⟩],
  [⟨12,94,2211,3720,1,0,0⟩],
  [⟨13,94,2277,3720,1,0,0⟩],
  [⟨13,94,2343,3720,1,0,0⟩]]
theorem far27_ok : scanChunk lastMiddle true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,94,1221,3720,1,0,0⟩],
  [⟨8,94,1287,3720,1,0,0⟩],
  [⟨8,94,1353,3720,1,0,0⟩],
  [⟨8,94,1419,3720,1,0,0⟩],
  [⟨9,94,1485,3720,1,0,0⟩],
  [⟨9,94,1551,3720,1,0,0⟩],
  [⟨9,94,1617,3720,1,0,0⟩],
  [⟨10,94,1683,3720,1,0,0⟩],
  [⟨10,94,1749,3720,1,0,0⟩]]
theorem far18_ok : scanChunk lastMiddle true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,94,627,3720,1,0,0⟩],
  [⟨5,94,693,3720,1,0,0⟩],
  [⟨5,94,759,3720,1,0,0⟩],
  [⟨5,94,825,3720,1,0,0⟩],
  [⟨6,94,891,3720,1,0,0⟩],
  [⟨6,94,957,3720,1,0,0⟩],
  [⟨6,94,1023,3720,1,0,0⟩],
  [⟨7,94,1089,3720,1,0,0⟩],
  [⟨7,94,1155,3720,1,0,0⟩]]
theorem far9_ok : scanChunk lastMiddle true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,94,33,3720,1,0,0⟩],
  [⟨2,94,99,3720,1,0,0⟩],
  [⟨2,94,165,3720,1,0,0⟩],
  [⟨2,94,231,3720,1,0,0⟩],
  [⟨3,94,297,3720,1,0,0⟩],
  [⟨3,94,363,3720,1,0,0⟩],
  [⟨3,94,429,3720,1,0,0⟩],
  [⟨4,94,495,3720,1,0,0⟩],
  [⟨4,94,561,3720,1,0,0⟩]]
theorem far0_ok : scanChunk lastMiddle true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++[]))))
theorem coverage : scans lastMiddle home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin (M:=[]) far27_ok (by decide +kernel)))))⟩
theorem valid : lastMiddle.Checked := by
  have h := coverage
  let W := lastMiddle
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PasslastMiddle

end Aster71.Tests
end
