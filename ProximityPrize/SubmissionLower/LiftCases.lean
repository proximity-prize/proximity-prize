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
  [⟨25,174,4785,6920,235594881178,10,12⟩],
  [⟨26,174,4851,6920,241186954556,11,12⟩],
  [⟨26,174,4917,6920,246841275227,11,12⟩]]
theorem home72_ok : scanChunk liftSeven false 78 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [⟨22,174,4191,6920,188118920783,8,12⟩],
  [⟨23,174,4257,6920,193136849207,8,12⟩],
  [⟨23,174,4323,6920,198219749109,8,12⟩],
  [⟨23,174,4389,6920,203367338506,9,12⟩],
  [⟨24,174,4455,6920,208579329803,9,12⟩],
  [⟨24,174,4521,6920,213855430001,9,12⟩],
  [⟨24,174,4587,6920,219195340892,10,12⟩],
  [⟨25,174,4653,6920,224598759239,10,12⟩],
  [⟨25,174,4719,6920,230065376941,10,12⟩]]
theorem home63_ok : scanChunk liftSeven false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,174,3597,6920,145924694580,6,12⟩],
  [⟨20,174,3663,6920,150346248913,6,12⟩],
  [⟨20,174,3729,6920,154835014230,7,12⟩],
  [⟨20,174,3795,6920,159390772331,7,12⟩],
  [⟨21,174,3861,6920,164013296415,7,12⟩],
  [⟨21,174,3927,6920,168702351533,7,12⟩],
  [⟨21,174,3993,6920,173457695009,7,12⟩],
  [⟨22,174,4059,6920,178279076826,8,12⟩],
  [⟨22,174,4125,6920,183166239976,8,12⟩]]
theorem home54_ok : scanChunk liftSeven false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,174,3003,6920,109186218958,5,12⟩],
  [⟨17,174,3069,6920,112994761088,5,12⟩],
  [⟨17,174,3135,6920,116871991790,5,12⟩],
  [⟨17,174,3201,6920,120817799065,5,12⟩],
  [⟨18,174,3267,6920,124832055808,6,12⟩],
  [⟨18,174,3333,6920,128914620808,6,12⟩],
  [⟨18,174,3399,6920,133065339663,6,12⟩],
  [⟨19,174,3465,6920,137284045616,6,12⟩],
  [⟨19,174,3531,6920,141570560329,6,12⟩]]
theorem home45_ok : scanChunk liftSeven false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,174,2409,6920,78009738356,5,11⟩],
  [⟨14,174,2475,6920,81198163005,5,11⟩],
  [⟨14,174,2541,6920,84455387288,5,11⟩],
  [⟨14,174,2607,6920,87781498224,5,12⟩],
  [⟨15,174,2673,6920,91176553484,5,12⟩],
  [⟨15,174,2739,6920,94640583572,5,12⟩],
  [⟨15,174,2805,6920,98173593824,5,12⟩],
  [⟨16,174,2871,6920,101775566247,5,12⟩],
  [⟨16,174,2937,6920,105446461204,5,12⟩]]
theorem home36_ok : scanChunk liftSeven false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,174,1815,6920,52377583766,5,8⟩],
  [⟨11,174,1881,6920,54956920686,5,8⟩],
  [⟨11,174,1947,6920,57602487290,5,8⟩],
  [⟨11,174,2013,6920,60314769273,5,8⟩],
  [⟨12,174,2079,6920,63094192987,5,9⟩],
  [⟨12,174,2145,6920,65941129867,5,9⟩],
  [⟨12,174,2211,6920,68855900550,5,10⟩],
  [⟨13,174,2277,6920,71838778710,5,10⟩],
  [⟨13,174,2343,6920,74889994602,5,10⟩]]
theorem home27_ok : scanChunk liftSeven false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,174,1221,6920,32027753216,5,5⟩],
  [⟨8,174,1287,6920,34045255912,5,6⟩],
  [⟨8,174,1353,6920,36121065768,5,6⟩],
  [⟨8,174,1419,6920,38256451210,5,6⟩],
  [⟨9,174,1485,6920,40452568430,5,6⟩],
  [⟨9,174,1551,6920,42710468179,5,6⟩],
  [⟨9,174,1617,6920,45031102415,5,7⟩],
  [⟨10,174,1683,6920,47415330766,5,7⟩],
  [⟨10,174,1749,6920,49863926757,5,7⟩]]
theorem home18_ok : scanChunk liftSeven false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,174,627,6920,16220607355,5,5⟩],
  [⟨5,174,693,6920,17792219384,5,5⟩],
  [⟨5,174,759,6920,19404597905,5,5⟩],
  [⟨5,174,825,6920,21060304998,5,5⟩],
  [⟨6,174,891,6920,22761738353,5,5⟩],
  [⟨6,174,957,6920,24511135189,5,5⟩],
  [⟨6,174,1023,6920,26310576740,5,5⟩],
  [⟨7,174,1089,6920,28161993357,5,5⟩],
  [⟨7,174,1155,6920,30067170170,5,5⟩]]
theorem home9_ok : scanChunk liftSeven false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,3,33,80,216012035,1,1⟩,⟨4,25,120,960,604494720,5,5⟩,⟨26,174,1000,6920,1618508525,5,5⟩],
  [⟨2,88,99,3480,1908762647,5,5⟩,⟨89,174,3520,6920,3997978648,5,5⟩],
  [⟨2,174,165,6920,3471248065,5,5⟩],
  [⟨2,174,231,6920,4262758588,5,5⟩],
  [⟨3,174,297,6920,5071596361,5,5⟩],
  [⟨3,174,363,6920,5901482648,5,5⟩],
  [⟨3,174,429,6920,6755810594,5,5⟩],
  [⟨4,174,495,6920,13188590888,5,5⟩],
  [⟨4,174,561,6920,14687031789,5,5⟩]]
theorem home0_ok : scanChunk liftSeven false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++[])))))))))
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
def far : List (List Window) := (far0++(far9++(far18++(far27++[]))))
theorem coverage : scans liftSeven home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin (M:=[]) home72_ok (by decide +kernel))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin (M:=[]) far27_ok (by decide +kernel)))))⟩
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
def home63 : List (List Window) := [
  [⟨22,184,4191,7320,198990856792,8,12⟩],
  [⟨23,184,4257,7320,204327683081,8,12⟩],
  [⟨23,184,4323,7320,209734512839,8,12⟩],
  [⟨23,184,4389,7320,215211073128,9,12⟩],
  [⟨24,184,4455,7320,220757085478,9,12⟩],
  [⟨24,184,4521,7320,226372266110,9,12⟩],
  [⟨24,184,4587,7320,232056326139,9,12⟩],
  [⟨25,184,4653,7320,237808971759,10,12⟩],
  [⟨25,184,4719,7320,243629904420,10,12⟩]]
theorem home63_ok : scanChunk liftTen false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [⟨19,184,3597,7320,154151523838,6,12⟩],
  [⟨20,184,3663,7320,158847087106,6,12⟩],
  [⟨20,184,3729,7320,163614813704,6,12⟩],
  [⟨20,184,3795,7320,168454494308,7,12⟩],
  [⟨21,184,3861,7320,173365910943,7,12⟩],
  [⟨21,184,3927,7320,178348837460,7,12⟩],
  [⟨21,184,3993,7320,183403039973,7,12⟩],
  [⟨22,184,4059,7320,188528277263,8,12⟩],
  [⟨22,184,4125,7320,193724301142,8,12⟩]]
theorem home54_ok : scanChunk liftTen false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [⟨16,184,3003,7320,115168302616,5,12⟩],
  [⟨17,184,3069,7320,119206702788,5,12⟩],
  [⟨17,184,3135,7320,123318657340,5,12⟩],
  [⟨17,184,3201,7320,127504064900,5,12⟩],
  [⟨18,184,3267,7320,131762808639,6,12⟩],
  [⟨18,184,3333,7320,136094757318,6,12⟩],
  [⟨18,184,3399,7320,140499766250,6,12⟩],
  [⟨19,184,3465,7320,144977678172,6,12⟩],
  [⟨19,184,3531,7320,149528324054,6,12⟩]]
theorem home45_ok : scanChunk liftTen false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [⟨13,184,2409,7320,82140051096,5,11⟩],
  [⟨14,184,2475,7320,85515110383,5,11⟩],
  [⟨14,184,2541,7320,88963712264,5,12⟩],
  [⟨14,184,2607,7320,92485960900,5,12⟩],
  [⟨15,184,2673,7320,96081929974,5,12⟩],
  [⟨15,184,2739,7320,99751665000,5,12⟩],
  [⟨15,184,2805,7320,103495185437,5,12⟩],
  [⟨16,184,2871,7320,107312486631,5,12⟩],
  [⟨16,184,2937,7320,111203541591,5,12⟩]]
theorem home36_ok : scanChunk liftTen false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [⟨10,184,1815,7320,55038019120,5,8⟩],
  [⟨11,184,1881,7320,57762345645,5,8⟩],
  [⟨11,184,1947,7320,60557410438,5,8⟩],
  [⟨11,184,2013,7320,63423735109,5,9⟩],
  [⟨12,184,2079,7320,66361778806,5,9⟩],
  [⟨12,184,2145,7320,69371942967,5,9⟩],
  [⟨12,184,2211,7320,72454575721,5,10⟩],
  [⟨13,184,2277,7320,75609975986,5,10⟩],
  [⟨13,184,2343,7320,78838397255,5,10⟩]]
theorem home27_ok : scanChunk liftTen false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [⟨7,184,1221,7320,33578198006,5,5⟩],
  [⟨8,184,1287,7320,35702440941,5,6⟩],
  [⟨8,184,1353,7320,37888968078,5,6⟩],
  [⟨8,184,1419,7320,40139131372,5,6⟩],
  [⟨9,184,1485,7320,42454163123,5,6⟩],
  [⟨9,184,1551,7320,44835183368,5,6⟩],
  [⟨9,184,1617,7320,47283207111,5,7⟩],
  [⟨10,184,1683,7320,49799151330,5,7⟩],
  [⟨10,184,1749,7320,52383841718,5,7⟩]]
theorem home18_ok : scanChunk liftTen false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [⟨4,184,627,7320,16971099903,5,5⟩],
  [⟨5,184,693,7320,18618948652,5,5⟩],
  [⟨5,184,759,7320,20310354135,5,5⟩],
  [⟨5,184,825,7320,22048055622,5,5⟩],
  [⟨6,184,891,7320,23834615603,5,5⟩],
  [⟨6,184,957,7320,25672424045,5,5⟩],
  [⟨6,184,1023,7320,27563703324,5,5⟩],
  [⟨7,184,1089,7320,29510513830,5,5⟩],
  [⟨7,184,1155,7320,31514760191,5,5⟩]]
theorem home9_ok : scanChunk liftTen false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,337970743,5,1⟩,⟨7,95,240,3760,1212778068,5,5⟩,⟨96,184,3800,7320,2986755365,5,5⟩],
  [⟨2,93,99,3680,1994908642,5,5⟩,⟨94,184,3720,7320,4179395918,5,5⟩],
  [⟨2,184,165,7320,3629162979,5,5⟩],
  [⟨2,184,231,7320,4457195724,5,5⟩],
  [⟨3,184,297,7320,5303742501,5,5⟩],
  [⟨3,184,363,7320,6172778143,5,5⟩],
  [⟨3,184,429,7320,7067928381,5,5⟩],
  [⟨4,184,495,7320,7992536122,5,5⟩],
  [⟨4,184,561,7320,15363888003,5,5⟩]]
theorem home0_ok : scanChunk liftTen false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++[]))))))))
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
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin (M:=[]) home63_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin (M:=[]) far27_ok (by decide +kernel)))))⟩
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
