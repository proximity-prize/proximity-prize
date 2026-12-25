import ProximityPrize.SubmissionLower.Arc034
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def liftSeven : Trial := ⟨181,23,7,71,[]⟩
namespace PassliftSeven
theorem projection_ok : checkProjection liftSeven = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,175,4785,6960,235189708178,10,12⟩],
  [⟨26,175,4851,6960,240769561469,11,12⟩],
  [⟨26,175,4917,6960,246411407003,11,12⟩],
  [⟨26,175,4983,6960,252114917586,11,12⟩]]
theorem home72_ok : scanChunk liftSeven false 79 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,175,4191,6960,187812469931,8,12⟩],
  [⟨23,175,4257,6960,192820410946,8,12⟩],
  [⟨23,175,4323,6960,197893082205,8,12⟩],
  [⟨23,175,4389,6960,203030199769,9,12⟩],
  [⟨24,175,4455,6960,208231474190,9,12⟩],
  [⟨24,175,4521,6960,213496610725,9,12⟩],
  [⟨24,175,4587,6960,218825309528,10,12⟩],
  [⟨25,175,4653,6960,224217265828,10,12⟩],
  [⟨25,175,4719,6960,229672170092,10,12⟩]]
theorem home63_ok : scanChunk liftSeven false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,175,3597,6960,145697650992,6,12⟩],
  [⟨20,175,3663,6960,150111283172,6,12⟩],
  [⟨20,175,3729,6960,154591907587,7,12⟩],
  [⟨20,175,3795,6960,159139303098,7,12⟩],
  [⟨21,175,3861,6960,163753240074,7,12⟩],
  [⟨21,175,3927,6960,168433480850,7,12⟩],
  [⟨21,175,3993,6960,173179780147,7,12⟩],
  [⟨22,175,4059,6960,177991885448,8,12⟩],
  [⟨22,175,4125,6960,182869537361,8,12⟩]]
theorem home54_ok : scanChunk liftSeven false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,175,3003,6960,109021172894,5,12⟩],
  [⟨17,175,3069,6960,112823610329,5,12⟩],
  [⟨17,175,3135,6960,116694549254,5,12⟩],
  [⟨17,175,3201,6960,120633873676,5,12⟩],
  [⟨18,175,3267,6960,124641452619,6,12⟩],
  [⟨18,175,3333,6960,128717141119,6,12⟩],
  [⟨18,175,3399,6960,132860781140,6,12⟩],
  [⟨19,175,3465,6960,137072202413,6,12⟩],
  [⟨19,175,3531,6960,141351223198,6,12⟩]]
theorem home45_ok : scanChunk liftSeven false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,175,2409,6960,77891934904,5,11⟩],
  [⟨14,175,2475,6960,81075738838,5,11⟩],
  [⟨14,175,2541,6960,84328196731,5,11⟩],
  [⟨14,175,2607,6960,87649390520,5,12⟩],
  [⟨15,175,2673,6960,91039372914,5,12⟩],
  [⟨15,175,2739,6960,94498169568,5,12⟩],
  [⟨15,175,2805,6960,98025781096,5,12⟩],
  [⟨16,175,2871,6960,101622184902,5,12⟩],
  [⟨16,175,2937,6960,105287336866,5,12⟩]]
theorem home36_ok : scanChunk liftSeven false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,175,1815,6960,52295702226,5,8⟩],
  [⟨11,175,1881,6960,54871483852,5,8⟩],
  [⟨11,175,1947,6960,57513399614,5,8⟩],
  [⟨11,175,2013,6960,60221929356,5,8⟩],
  [⟨12,175,2079,6960,62997493621,5,9⟩],
  [⟨12,175,2145,6960,65840458088,5,9⟩],
  [⟨12,175,2211,6960,68751137713,5,10⟩],
  [⟨13,175,2277,6960,71729800564,5,10⟩],
  [⟨13,175,2343,6960,74776671389,5,10⟩]]
theorem home27_ok : scanChunk liftSeven false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,175,1221,6960,31974524564,5,5⟩],
  [⟨8,175,1287,6960,33989074173,5,6⟩],
  [⟨8,175,1353,6960,36061885538,5,6⟩],
  [⟨8,175,1419,6960,38194222169,5,6⟩],
  [⟨9,175,1485,6960,40387235079,5,6⟩],
  [⟨9,175,1551,6960,42641969615,5,6⟩],
  [⟨9,175,1617,6960,44959372166,5,7⟩],
  [⟨10,175,1683,6960,47340296661,5,7⟩],
  [⟨10,175,1749,6960,49785510837,5,7⟩]]
theorem home18_ok : scanChunk liftSeven false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,175,627,6960,16192513377,5,5⟩],
  [⟨5,175,693,6960,17761434349,5,5⟩],
  [⟨5,175,759,6960,19371098365,5,5⟩],
  [⟨5,175,825,6960,21024067817,5,5⟩],
  [⟨6,175,891,6960,22722739879,5,5⟩],
  [⟨6,175,957,6960,24469350476,5,5⟩],
  [⟨6,175,1023,6960,26265978833,5,5⟩],
  [⟨7,175,1089,6960,28114552642,5,5⟩],
  [⟨7,175,1155,6960,30016853792,5,5⟩]]
theorem home9_ok : scanChunk liftSeven false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,330549655,5,1⟩,⟨7,91,240,3600,1169903295,5,5⟩,⟨92,175,3640,6960,2873192021,5,5⟩],
  [⟨2,88,99,3480,1898715041,5,5⟩,⟨89,175,3520,6960,4020361982,5,5⟩],
  [⟨2,175,165,6960,3463128774,5,5⟩],
  [⟨2,175,231,6960,4252755725,5,5⟩],
  [⟨3,175,297,6960,5059697962,5,5⟩],
  [⟨3,175,363,6960,5887681604,5,5⟩],
  [⟨3,175,429,6960,6740103735,5,5⟩],
  [⟨4,175,495,6960,7620096165,5,5⟩],
  [⟨4,175,561,6960,14661604230,5,5⟩]]
theorem home0_ok : scanChunk liftSeven false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far36 : List (List Window) := [
  [⟨13,87,2409,3440,1,0,0⟩]]
theorem far36_ok : scanChunk liftSeven true 40 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,87,1815,3440,1,0,0⟩],
  [⟨11,87,1881,3440,1,0,0⟩],
  [⟨11,87,1947,3440,1,0,0⟩],
  [⟨11,87,2013,3440,1,0,0⟩],
  [⟨12,87,2079,3440,1,0,0⟩],
  [⟨12,87,2145,3440,1,0,0⟩],
  [⟨12,87,2211,3440,1,0,0⟩],
  [⟨13,87,2277,3440,1,0,0⟩],
  [⟨13,87,2343,3440,1,0,0⟩]]
theorem far27_ok : scanChunk liftSeven true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,87,1221,3440,1,0,0⟩],
  [⟨8,87,1287,3440,1,0,0⟩],
  [⟨8,87,1353,3440,1,0,0⟩],
  [⟨8,87,1419,3440,1,0,0⟩],
  [⟨9,87,1485,3440,1,0,0⟩],
  [⟨9,87,1551,3440,1,0,0⟩],
  [⟨9,87,1617,3440,1,0,0⟩],
  [⟨10,87,1683,3440,1,0,0⟩],
  [⟨10,87,1749,3440,1,0,0⟩]]
theorem far18_ok : scanChunk liftSeven true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,87,627,3440,1,0,0⟩],
  [⟨5,87,693,3440,1,0,0⟩],
  [⟨5,87,759,3440,1,0,0⟩],
  [⟨5,87,825,3440,1,0,0⟩],
  [⟨6,87,891,3440,1,0,0⟩],
  [⟨6,87,957,3440,1,0,0⟩],
  [⟨6,87,1023,3440,1,0,0⟩],
  [⟨7,87,1089,3440,1,0,0⟩],
  [⟨7,87,1155,3440,1,0,0⟩]]
theorem far9_ok : scanChunk liftSeven true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,87,33,3440,1,0,0⟩],
  [⟨2,87,99,3440,1,0,0⟩],
  [⟨2,87,165,3440,1,0,0⟩],
  [⟨2,87,231,3440,1,0,0⟩],
  [⟨3,87,297,3440,1,0,0⟩],
  [⟨3,87,363,3440,1,0,0⟩],
  [⟨3,87,429,3440,1,0,0⟩],
  [⟨4,87,495,3440,1,0,0⟩],
  [⟨4,87,561,3440,1,0,0⟩]]
theorem far0_ok : scanChunk liftSeven true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++(far36++[])))))
theorem coverage : scans liftSeven home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin far27_ok (scanJoin (M:=[]) far36_ok (by decide +kernel))))))⟩
theorem valid : liftSeven.Checked := by
  have h := coverage
  let W := liftSeven
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassliftSeven
def liftTen : Trial := ⟨187,13,10,83,[]⟩
namespace PassliftTen
theorem projection_ok : checkProjection liftTen = true := by decide +kernel
def home72 : List (List Window) := [
  [⟨25,185,4785,7360,249038846918,10,12⟩]]
theorem home72_ok : scanChunk liftTen false 76 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,185,4191,7360,198627214643,8,12⟩],
  [⟨23,185,4257,7360,203952243032,8,12⟩],
  [⟨23,185,4323,7360,209346997972,8,12⟩],
  [⟨23,185,4389,7360,214811204211,9,12⟩],
  [⟨24,185,4455,7360,220344581069,9,12⟩],
  [⟨24,185,4521,7360,225946842651,9,12⟩],
  [⟨24,185,4587,7360,231617698057,9,12⟩],
  [⟨25,185,4653,7360,237356851567,10,12⟩],
  [⟨25,185,4719,7360,243164002809,10,12⟩]]
theorem home63_ok : scanChunk liftTen false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,185,3597,7360,153882033131,6,12⟩],
  [⟨20,185,3663,7360,158568169940,6,12⟩],
  [⟨20,185,3729,7360,163326218572,6,12⟩],
  [⟨20,185,3795,7360,168155966458,7,12⟩],
  [⟨21,185,3861,7360,173057192489,7,12⟩],
  [⟨21,185,3927,7360,178029667486,7,12⟩],
  [⟨21,185,3993,7360,183073154638,7,12⟩],
  [⟨22,185,4059,7360,188187409907,8,12⟩],
  [⟨22,185,4125,7360,193372182385,8,12⟩]]
theorem home54_ok : scanChunk liftTen false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,185,3003,7360,114972921767,5,12⟩],
  [⟨17,185,3069,7360,119003994867,5,12⟩],
  [⟨17,185,3135,7360,123108405041,5,12⟩],
  [⟨17,185,3201,7360,127286046657,5,12⟩],
  [⟨18,185,3267,7360,131536798742,6,12⟩],
  [⟨18,185,3333,7360,135860526032,6,12⟩],
  [⟨18,185,3399,7360,140257079928,6,12⟩],
  [⟨19,185,3465,7360,144726299371,6,12⟩],
  [⟨19,185,3531,7360,149268011649,6,12⟩]]
theorem home45_ok : scanChunk liftTen false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,185,2409,7360,82001598276,5,11⟩],
  [⟨14,185,2475,7360,85371074450,5,11⟩],
  [⟨14,185,2541,7360,88813919739,5,12⟩],
  [⟨14,185,2607,7360,92330232944,5,12⟩],
  [⟨15,185,2673,7360,95920082512,5,12⟩],
  [⟨15,185,2739,7360,99583508841,5,12⟩],
  [⟨15,185,2805,7360,103320526399,5,12⟩],
  [⟨16,185,2871,7360,107131125662,5,12⟩],
  [⟨16,185,2937,7360,111015274892,5,12⟩]]
theorem home36_ok : scanChunk liftTen false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,185,1815,7360,54942947801,5,8⟩],
  [⟨11,185,1881,7360,57662993132,5,8⟩],
  [⟨11,185,1947,7360,60453656269,5,8⟩],
  [⟨11,185,2013,7360,63315452593,5,9⟩],
  [⟨12,185,2079,7360,66248835088,5,9⟩],
  [⟨12,185,2145,7360,69254199091,5,9⟩],
  [⟨12,185,2211,7360,72331886723,5,10⟩],
  [⟨13,185,2277,7360,75482190982,5,10⟩],
  [⟨13,185,2343,7360,78705359546,5,10⟩]]
theorem home27_ok : scanChunk liftTen false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,185,1221,7360,33517265132,5,5⟩],
  [⟨8,185,1287,7360,35638032375,5,6⟩],
  [⟨8,185,1353,7360,37821018051,5,6⟩],
  [⟨8,185,1419,7360,40067568563,5,6⟩],
  [⟨9,185,1485,7360,42378910432,5,6⟩],
  [⟨9,185,1551,7360,44756157729,5,6⟩],
  [⟨9,185,1617,7360,47200319360,5,7⟩],
  [⟨10,185,1683,7360,49712306104,5,7⟩],
  [⟨10,185,1749,7360,52292937398,5,7⟩]]
theorem home18_ok : scanChunk liftTen false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,185,627,7360,16939214707,5,5⟩],
  [⟨5,185,693,7360,18583997403,5,5⟩],
  [⟨5,185,759,7360,20272300684,5,5⟩],
  [⟨5,185,825,7360,22006863105,5,5⟩],
  [⟨6,185,891,7360,23790245654,5,5⟩],
  [⟨6,185,957,7360,25624836064,5,5⟩],
  [⟨6,185,1023,7360,27512853806,5,5⟩],
  [⟨7,185,1089,7360,29456355761,5,5⟩],
  [⟨7,185,1155,7360,31457242509,5,5⟩]]
theorem home9_ok : scanChunk liftTen false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,335983486,5,1⟩,⟨7,96,240,3800,1221666230,5,5⟩,⟨97,185,3840,7360,3003118651,5,5⟩],
  [⟨2,93,99,3680,1984420406,5,5⟩,⟨94,185,3720,7360,4202150239,5,5⟩],
  [⟨2,185,165,7360,3620122739,5,5⟩],
  [⟨2,185,231,7360,4446063084,5,5⟩],
  [⟨3,185,297,7360,5290500577,5,5⟩],
  [⟨3,185,363,7360,6157413604,5,5⟩],
  [⟨3,185,429,7360,7050430600,5,5⟩],
  [⟨4,185,495,7360,7972896088,5,5⟩],
  [⟨4,185,561,7360,15335032590,5,5⟩]]
theorem home0_ok : scanChunk liftTen false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
def far27 : List (List Window) := [
  [⟨10,92,1815,3640,1,0,0⟩],
  [⟨11,92,1881,3640,1,0,0⟩],
  [⟨11,92,1947,3640,1,0,0⟩],
  [⟨11,92,2013,3640,1,0,0⟩],
  [⟨12,92,2079,3640,1,0,0⟩],
  [⟨12,92,2145,3640,1,0,0⟩],
  [⟨12,92,2211,3640,1,0,0⟩],
  [⟨13,92,2277,3640,1,0,0⟩]]
theorem far27_ok : scanChunk liftTen true 38 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,92,1221,3640,1,0,0⟩],
  [⟨8,92,1287,3640,1,0,0⟩],
  [⟨8,92,1353,3640,1,0,0⟩],
  [⟨8,92,1419,3640,1,0,0⟩],
  [⟨9,92,1485,3640,1,0,0⟩],
  [⟨9,92,1551,3640,1,0,0⟩],
  [⟨9,92,1617,3640,1,0,0⟩],
  [⟨10,92,1683,3640,1,0,0⟩],
  [⟨10,92,1749,3640,1,0,0⟩]]
theorem far18_ok : scanChunk liftTen true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,92,627,3640,1,0,0⟩],
  [⟨5,92,693,3640,1,0,0⟩],
  [⟨5,92,759,3640,1,0,0⟩],
  [⟨5,92,825,3640,1,0,0⟩],
  [⟨6,92,891,3640,1,0,0⟩],
  [⟨6,92,957,3640,1,0,0⟩],
  [⟨6,92,1023,3640,1,0,0⟩],
  [⟨7,92,1089,3640,1,0,0⟩],
  [⟨7,92,1155,3640,1,0,0⟩]]
theorem far9_ok : scanChunk liftTen true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,92,33,3640,1,0,0⟩],
  [⟨2,92,99,3640,1,0,0⟩],
  [⟨2,92,165,3640,1,0,0⟩],
  [⟨2,92,231,3640,1,0,0⟩],
  [⟨3,92,297,3640,1,0,0⟩],
  [⟨3,92,363,3640,1,0,0⟩],
  [⟨3,92,429,3640,1,0,0⟩],
  [⟨4,92,495,3640,1,0,0⟩],
  [⟨4,92,561,3640,1,0,0⟩]]
theorem far0_ok : scanChunk liftTen true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++[]))))
theorem coverage : scans liftTen home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin (M:=[]) far27_ok (by decide +kernel)))))⟩
theorem valid : liftTen.Checked := by
  have h := coverage
  let W := liftTen
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassliftTen

end Aster71.Tests
end
