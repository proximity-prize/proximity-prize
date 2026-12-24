import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry98 : Trial := ⟨99,13,8,7,[]⟩
namespace Pass98
theorem retry98_projection : checkProjection retry98 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,4,33,120,37404541,1,1⟩,⟨5,43,160,1680,114763895,4,1⟩,⟨44,181,1720,7200,237323606,1,1⟩],
  [⟨2,64,99,2520,233239559,4,1⟩,⟨65,181,2560,7200,332546700,1,1⟩],
  [⟨2,166,165,6600,486496580,4,1⟩,⟨167,181,6640,7200,428795677,1,1⟩],
  [⟨2,181,231,7200,624574159,4,1⟩],
  [⟨3,181,297,7200,743447129,1,1⟩],
  [⟨3,181,363,7200,865601254,1,1⟩],
  [⟨3,181,429,7200,991561928,1,1⟩],
  [⟨4,181,495,7200,1121812718,1,1⟩],
  [⟨4,181,561,7200,1256798936,1,1⟩],
  [⟨4,181,627,7200,1396929431,1,1⟩]]
theorem home0_ok : scanChunk retry98 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,181,693,7200,1542577935,1,1⟩],
  [⟨5,181,759,7200,1694084426,1,1⟩],
  [⟨5,181,825,7200,1851756667,1,1⟩],
  [⟨6,181,891,7200,2015871932,1,1⟩],
  [⟨6,181,957,7200,2186678882,1,1⟩],
  [⟨6,181,1023,7200,2364399545,4,1⟩],
  [⟨7,181,1089,7200,2549231334,4,1⟩],
  [⟨7,181,1155,7200,2741349053,4,1⟩],
  [⟨7,181,1221,7200,2940906859,4,1⟩],
  [⟨8,181,1287,7200,3148040143,4,1⟩]]
theorem home10_ok : scanChunk retry98 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,181,1353,7200,3362867301,4,1⟩],
  [⟨8,181,1419,7200,3585491396,4,1⟩],
  [⟨9,181,1485,7200,3816001694,4,1⟩],
  [⟨9,181,1551,7200,4054475065,4,1⟩],
  [⟨9,181,1617,7200,4300977275,4,1⟩],
  [⟨10,181,1683,7200,4555564141,4,1⟩],
  [⟨10,181,1749,7200,4818282582,4,1⟩],
  [⟨10,181,1815,7200,5089171560,4,1⟩],
  [⟨11,181,1881,7200,5368262923,4,1⟩],
  [⟨11,181,1947,7200,5655582158,4,1⟩]]
theorem home20_ok : scanChunk retry98 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,181,2013,7200,5951149063,4,1⟩],
  [⟨12,181,2079,7200,6254978341,5,1⟩],
  [⟨12,181,2145,7200,6567080134,5,1⟩],
  [⟨12,181,2211,7200,6887460495,5,1⟩],
  [⟨13,181,2277,7200,7216121800,5,1⟩],
  [⟨13,181,2343,7200,7553063129,5,1⟩],
  [⟨13,181,2409,7200,7898280585,5,1⟩],
  [⟨14,181,2475,7200,8251767594,5,1⟩],
  [⟨14,181,2541,7200,8613515158,5,1⟩],
  [⟨14,181,2607,7200,8983512090,5,1⟩]]
theorem home30_ok : scanChunk retry98 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,181,2673,7200,9361745212,5,1⟩],
  [⟨15,181,2739,7200,9748199544,5,1⟩],
  [⟨15,181,2805,7200,10142858457,5,1⟩],
  [⟨16,181,2871,7200,10545703822,6,1⟩],
  [⟨16,181,2937,7200,10956716136,6,1⟩],
  [⟨16,181,3003,7200,11375874634,6,1⟩],
  [⟨17,181,3069,7200,11803157392,6,1⟩],
  [⟨17,181,3135,7200,12238541418,6,1⟩],
  [⟨17,181,3201,7200,12682002729,6,1⟩],
  [⟨18,181,3267,7200,13133516428,6,1⟩]]
theorem home40_ok : scanChunk retry98 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,181,3333,7200,13593056764,6,1⟩],
  [⟨18,181,3399,7200,14060597193,7,1⟩],
  [⟨19,181,3465,7200,14536110428,7,1⟩],
  [⟨19,181,3531,7200,15019568484,7,1⟩],
  [⟨19,181,3597,7200,15510942723,7,1⟩],
  [⟨20,181,3663,7200,16010203887,7,1⟩],
  [⟨20,181,3729,7200,16517322137,7,1⟩],
  [⟨20,181,3795,7200,17032267076,8,1⟩],
  [⟨21,181,3861,7200,17555007784,8,1⟩],
  [⟨21,181,3927,7200,18085512833,8,1⟩]]
theorem home50_ok : scanChunk retry98 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,181,3993,7200,18623750320,8,1⟩],
  [⟨22,181,4059,7200,19169687876,9,1⟩],
  [⟨22,181,4125,7200,19723292690,9,1⟩],
  [⟨22,181,4191,7200,20284531525,9,1⟩],
  [⟨23,181,4257,7200,20853370728,10,1⟩],
  [⟨23,181,4323,7200,21429776248,10,1⟩],
  [⟨23,181,4389,7200,22013713645,11,1⟩],
  [⟨24,181,4455,7200,22605148101,11,1⟩],
  [⟨24,181,4521,7200,23204044428,12,1⟩],
  [⟨24,181,4587,7200,23810367080,12,1⟩]]
theorem home60_ok : scanChunk retry98 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,181,4653,7200,24424080157,13,1⟩],
  [⟨25,181,4719,7200,25045147414,14,1⟩],
  [⟨25,181,4785,7200,25673532265,16,1⟩]]
theorem home70_ok : scanChunk retry98 false 76 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨2,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨3,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩],
  [⟨4,90,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry98 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,90,0,0,0,0,0⟩],
  [⟨5,90,0,0,0,0,0⟩],
  [⟨5,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨6,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨7,90,0,0,0,0,0⟩],
  [⟨8,90,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry98 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,90,0,0,0,0,0⟩],
  [⟨8,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨9,90,0,0,0,0,0⟩],
  [⟨10,90,0,0,0,0,0⟩],
  [⟨10,90,1749,3560,2239353881,1,1⟩],
  [⟨10,90,1815,3560,2346762419,1,1⟩],
  [⟨11,90,1881,3560,2456578173,1,1⟩],
  [⟨11,90,1947,3560,2568811774,1,1⟩]]
theorem far20_ok : scanChunk retry98 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,90,2013,3560,2683470976,1,1⟩],
  [⟨12,90,2079,3560,2800560819,1,1⟩],
  [⟨12,90,2145,3560,2920083799,1,1⟩],
  [⟨12,90,2211,3560,3042040015,1,1⟩],
  [⟨13,90,2277,3560,3166427312,1,1⟩]]
theorem far30_ok : scanChunk retry98 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry98_scan : scans retry98 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry98_checked : retry98.Checked := by
  have h := retry98_scan
  let W := retry98
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry98_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass98
end Aster71.Tests
end
