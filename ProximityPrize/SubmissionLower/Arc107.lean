import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry107 : Trial := ⟨87,17,9,7,[]⟩
namespace Pass107
theorem retry107_projection : checkProjection retry107 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,7,33,240,48848654,4,1⟩,⟨8,117,280,4640,178610468,4,1⟩,⟨118,177,4680,7040,220012849,1,1⟩],
  [⟨2,90,99,3560,259810732,4,1⟩,⟨91,177,3600,7040,308399294,1,1⟩],
  [⟨2,177,165,7040,471746158,4,1⟩],
  [⟨2,177,231,7040,579958838,1,1⟩],
  [⟨3,177,297,7040,690955228,1,1⟩],
  [⟨3,177,363,7040,805317872,1,1⟩],
  [⟨3,177,429,7040,923576591,1,1⟩],
  [⟨4,177,495,7040,1046216836,1,1⟩],
  [⟨4,177,561,7040,1173683029,1,1⟩],
  [⟨4,177,627,7040,1306380434,1,1⟩]]
theorem home0_ok : scanChunk retry107 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,177,693,7040,1444676744,1,1⟩],
  [⟨5,177,759,7040,1588903779,1,1⟩],
  [⟨5,177,825,7040,1739359404,1,1⟩],
  [⟨6,177,891,7040,1896309642,1,1⟩],
  [⟨6,177,957,7040,2059990919,1,1⟩],
  [⟨6,177,1023,7040,2230612385,1,1⟩],
  [⟨7,177,1089,7040,2408358226,4,1⟩],
  [⟨7,177,1155,7040,2593389931,4,1⟩],
  [⟨7,177,1221,7040,2785848457,4,1⟩],
  [⟨8,177,1287,7040,2985856275,4,1⟩]]
theorem home10_ok : scanChunk retry107 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,177,1353,7040,3193519272,4,1⟩],
  [⟨8,177,1419,7040,3408928505,4,1⟩],
  [⟨9,177,1485,7040,3632161796,4,1⟩],
  [⟨9,177,1551,7040,3863285181,4,1⟩],
  [⟨9,177,1617,7040,4102354212,4,1⟩],
  [⟨10,177,1683,7040,4349415124,4,1⟩],
  [⟨10,177,1749,7040,4604505872,4,1⟩],
  [⟨10,177,1815,7040,4867657063,4,1⟩],
  [⟨11,177,1881,7040,5138892767,4,1⟩],
  [⟨11,177,1947,7040,5418231251,4,1⟩]]
theorem home20_ok : scanChunk retry107 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,177,2013,7040,5705685614,4,1⟩],
  [⟨12,177,2079,7040,6001264354,4,1⟩],
  [⟨12,177,2145,7040,6304971870,4,1⟩],
  [⟨12,177,2211,7040,6616808897,5,1⟩],
  [⟨13,177,2277,7040,6936772895,5,1⟩],
  [⟨13,177,2343,7040,7264858391,5,1⟩],
  [⟨13,177,2409,7040,7601057279,5,1⟩],
  [⟨14,177,2475,7040,7945359085,5,1⟩],
  [⟨14,177,2541,7040,8297751201,5,1⟩],
  [⟨14,177,2607,7040,8658219090,5,1⟩]]
theorem home30_ok : scanChunk retry107 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,177,2673,7040,9026746472,5,1⟩],
  [⟨15,177,2739,7040,9403315478,5,1⟩],
  [⟨15,177,2805,7040,9787906801,5,1⟩],
  [⟨16,177,2871,7040,10180499814,5,1⟩],
  [⟨16,177,2937,7040,10581072688,5,1⟩],
  [⟨16,177,3003,7040,10989602487,6,1⟩],
  [⟨17,177,3069,7040,11406065258,6,1⟩],
  [⟨17,177,3135,7040,11830436107,6,1⟩],
  [⟨17,177,3201,7040,12262689270,6,1⟩],
  [⟨18,177,3267,7040,12702798176,6,1⟩]]
theorem home40_ok : scanChunk retry107 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,177,3333,7040,13150735499,6,1⟩],
  [⟨18,177,3399,7040,13606473209,6,1⟩],
  [⟨19,177,3465,7040,14069982615,6,1⟩],
  [⟨19,177,3531,7040,14541234405,6,1⟩],
  [⟨19,177,3597,7040,15020198680,7,1⟩],
  [⟨20,177,3663,7040,15506844986,7,1⟩],
  [⟨20,177,3729,7040,16001142341,7,1⟩],
  [⟨20,177,3795,7040,16503059262,7,1⟩],
  [⟨21,177,3861,7040,17012563784,7,1⟩],
  [⟨21,177,3927,7040,17529623483,7,1⟩]]
theorem home50_ok : scanChunk retry107 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,177,3993,7040,18054205494,8,1⟩],
  [⟨22,177,4059,7040,18586276524,8,1⟩],
  [⟨22,177,4125,7040,19125802871,8,1⟩],
  [⟨22,177,4191,7040,19672750433,8,1⟩],
  [⟨23,177,4257,7040,20227084722,8,1⟩],
  [⟨23,177,4323,7040,20788770873,9,1⟩],
  [⟨23,177,4389,7040,21357773655,9,1⟩],
  [⟨24,177,4455,7040,21934057477,9,1⟩],
  [⟨24,177,4521,7040,22517586397,10,1⟩],
  [⟨24,177,4587,7040,23108324129,10,1⟩]]
theorem home60_ok : scanChunk retry107 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,177,4653,7040,23706234046,10,1⟩],
  [⟨25,177,4719,7040,24311279189,11,1⟩]]
theorem home70_ok : scanChunk retry107 false 75 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,88,0,0,0,0,0⟩],
  [⟨2,88,0,0,0,0,0⟩],
  [⟨2,88,0,0,0,0,0⟩],
  [⟨2,88,0,0,0,0,0⟩],
  [⟨3,88,0,0,0,0,0⟩],
  [⟨3,88,0,0,0,0,0⟩],
  [⟨3,88,0,0,0,0,0⟩],
  [⟨4,88,0,0,0,0,0⟩],
  [⟨4,88,0,0,0,0,0⟩],
  [⟨4,88,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry107 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,88,0,0,0,0,0⟩],
  [⟨5,88,0,0,0,0,0⟩],
  [⟨5,88,0,0,0,0,0⟩],
  [⟨6,88,0,0,0,0,0⟩],
  [⟨6,88,0,0,0,0,0⟩],
  [⟨6,88,0,0,0,0,0⟩],
  [⟨7,88,0,0,0,0,0⟩],
  [⟨7,88,0,0,0,0,0⟩],
  [⟨7,88,0,0,0,0,0⟩],
  [⟨8,88,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry107 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,88,0,0,0,0,0⟩],
  [⟨8,88,0,0,0,0,0⟩],
  [⟨9,88,0,0,0,0,0⟩],
  [⟨9,88,0,0,0,0,0⟩],
  [⟨9,88,0,0,0,0,0⟩],
  [⟨10,88,1683,3480,2013978186,1,1⟩],
  [⟨10,88,1749,3480,2114752089,1,1⟩],
  [⟨10,88,1815,3480,2217904129,1,1⟩],
  [⟨11,88,1881,3480,2323444840,1,1⟩],
  [⟨11,88,1947,3480,2431381744,1,1⟩]]
theorem far20_ok : scanChunk retry107 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,88,2013,3480,2541719542,1,1⟩],
  [⟨12,88,2079,3480,2654460298,1,1⟩],
  [⟨12,88,2145,3480,2769603597,1,1⟩],
  [⟨12,88,2211,3480,2887146710,1,1⟩],
  [⟨13,88,2277,3480,3007084733,1,1⟩]]
theorem far30_ok : scanChunk retry107 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry107_scan : scans retry107 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry107_checked : retry107.Checked := by
  have h := retry107_scan
  let W := retry107
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry107_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass107
end Aster71.Tests
end
