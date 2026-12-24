import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def nine : Trial := ⟨94,11,9,10,[]⟩
namespace Pass54
theorem nine_projection : checkProjection nine = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,5,33,160,41773308,1,1⟩,⟨6,66,200,2600,139024390,4,1⟩,⟨67,183,2640,7280,232545081,1,1⟩],
  [⟨2,70,99,2760,237822881,4,1⟩,⟨71,183,2800,7280,325911406,1,1⟩],
  [⟨2,175,165,6960,487180568,4,1⟩,⟨176,183,7000,7280,420366444,1,1⟩],
  [⟨2,183,231,7280,612546078,4,1⟩],
  [⟨3,183,297,7280,729498047,1,1⟩],
  [⟨3,183,363,7280,849862496,1,1⟩],
  [⟨3,183,429,7280,974181138,1,1⟩],
  [⟨4,183,495,7280,1102951410,1,1⟩],
  [⟨4,183,561,7280,1236629967,1,1⟩],
  [⟨4,183,627,7280,1375634545,1,1⟩]]
theorem home0_ok : scanChunk nine false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,183,693,7280,1520345456,1,1⟩],
  [⟨5,183,759,7280,1671107169,1,1⟩],
  [⟨5,183,825,7280,1828230101,1,1⟩],
  [⟨6,183,891,7280,1991992604,1,1⟩],
  [⟨6,183,957,7280,2162643102,4,1⟩],
  [⟨6,183,1023,7280,2340402319,4,1⟩],
  [⟨7,183,1089,7280,2525465520,4,1⟩],
  [⟨7,183,1155,7280,2718004720,4,1⟩],
  [⟨7,183,1221,7280,2918170826,4,1⟩],
  [⟨8,183,1287,7280,3126095655,4,1⟩]]
theorem home10_ok : scanChunk nine false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,183,1353,7280,3341893840,4,1⟩],
  [⟨8,183,1419,7280,3565664584,4,1⟩],
  [⟨9,183,1485,7280,3797493276,4,1⟩],
  [⟨9,183,1551,7280,4037452964,4,1⟩],
  [⟨9,183,1617,7280,4285605677,4,1⟩],
  [⟨10,183,1683,7280,4542003628,4,1⟩],
  [⟨10,183,1749,7280,4806690285,4,1⟩],
  [⟨10,183,1815,7280,5079701325,4,1⟩],
  [⟨11,183,1881,7280,5361065488,4,1⟩],
  [⟨11,183,1947,7280,5650805337,5,1⟩]]
theorem home20_ok : scanChunk nine false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,183,2013,7280,5948937924,5,1⟩],
  [⟨12,183,2079,7280,6255475388,5,1⟩],
  [⟨12,183,2145,7280,6570425477,5,1⟩],
  [⟨12,183,2211,7280,6893792017,5,1⟩],
  [⟨13,183,2277,7280,7225575322,5,1⟩],
  [⟨13,183,2343,7280,7565772553,5,1⟩],
  [⟨13,183,2409,7280,7914378042,5,1⟩],
  [⟨14,183,2475,7280,8271383578,5,1⟩],
  [⟨14,183,2541,7280,8636778649,5,1⟩],
  [⟨14,183,2607,7280,9010550672,5,1⟩]]
theorem home30_ok : scanChunk nine false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,183,2673,7280,9392685186,5,1⟩],
  [⟨15,183,2739,7280,9783166025,6,1⟩],
  [⟨15,183,2805,7280,10181975473,6,1⟩],
  [⟨16,183,2871,7280,10589094400,6,1⟩],
  [⟨16,183,2937,7280,11004502382,6,1⟩],
  [⟨16,183,3003,7280,11428177813,6,1⟩],
  [⟨17,183,3069,7280,11860097995,6,1⟩],
  [⟨17,183,3135,7280,12300239227,6,1⟩],
  [⟨17,183,3201,7280,12748576881,7,1⟩],
  [⟨18,183,3267,7280,13205085467,7,1⟩]]
theorem home40_ok : scanChunk nine false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,183,3333,7280,13669738695,7,1⟩],
  [⟨18,183,3399,7280,14142509530,7,1⟩],
  [⟨19,183,3465,7280,14623370238,7,1⟩],
  [⟨19,183,3531,7280,15112292430,7,1⟩],
  [⟨19,183,3597,7280,15609247103,8,1⟩],
  [⟨20,183,3663,7280,16114204670,8,1⟩],
  [⟨20,183,3729,7280,16627134995,8,1⟩],
  [⟨20,183,3795,7280,17148007418,8,1⟩],
  [⟨21,183,3861,7280,17676790782,9,1⟩],
  [⟨21,183,3927,7280,18213453455,9,1⟩]]
theorem home50_ok : scanChunk nine false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,183,3993,7280,18757963348,9,1⟩],
  [⟨22,183,4059,7280,19310287938,10,1⟩],
  [⟨22,183,4125,7280,19870394278,10,1⟩],
  [⟨22,183,4191,7280,20438249016,11,1⟩],
  [⟨23,183,4257,7280,21013818408,11,1⟩],
  [⟨23,183,4323,7280,21597068327,12,1⟩],
  [⟨23,183,4389,7280,22187964277,13,1⟩],
  [⟨24,183,4455,7280,22786471398,13,1⟩],
  [⟨24,183,4521,7280,23392554481,14,1⟩],
  [⟨24,176,4587,7000,23074294858,16,1⟩,⟨177,183,7040,7280,20247099702,1,1⟩]]
theorem home60_ok : scanChunk nine false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,167,4653,6640,22435864699,16,1⟩,⟨168,183,6680,7280,20770966541,1,1⟩],
  [⟨25,146,4719,5800,20042330617,17,1⟩,⟨147,183,5840,7280,22702906121,1,6⟩]]
theorem home70_ok : scanChunk nine false 75 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,91,0,0,0,0,0⟩],
  [⟨2,91,0,0,0,0,0⟩],
  [⟨2,91,0,0,0,0,0⟩],
  [⟨2,91,0,0,0,0,0⟩],
  [⟨3,91,0,0,0,0,0⟩],
  [⟨3,91,0,0,0,0,0⟩],
  [⟨3,91,0,0,0,0,0⟩],
  [⟨4,91,0,0,0,0,0⟩],
  [⟨4,91,0,0,0,0,0⟩],
  [⟨4,91,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk nine true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,91,0,0,0,0,0⟩],
  [⟨5,91,0,0,0,0,0⟩],
  [⟨5,91,0,0,0,0,0⟩],
  [⟨6,91,0,0,0,0,0⟩],
  [⟨6,91,0,0,0,0,0⟩],
  [⟨6,91,0,0,0,0,0⟩],
  [⟨7,91,0,0,0,0,0⟩],
  [⟨7,91,0,0,0,0,0⟩],
  [⟨7,91,0,0,0,0,0⟩],
  [⟨8,91,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk nine true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,91,0,0,0,0,0⟩],
  [⟨8,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨9,91,0,0,0,0,0⟩],
  [⟨10,91,1683,3600,2113463956,1,1⟩],
  [⟨10,91,1749,3600,2218576734,1,1⟩],
  [⟨10,91,1815,3600,2326148036,1,1⟩],
  [⟨11,91,1881,3600,2436190922,1,1⟩],
  [⟨11,91,1947,3600,2548715357,1,1⟩]]
theorem far20_ok : scanChunk nine true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,91,2013,3600,2663728398,1,1⟩],
  [⟨12,91,2079,3600,2781234382,1,1⟩],
  [⟨12,91,2145,3600,2901235091,1,1⟩],
  [⟨12,91,2211,3600,3023729912,1,1⟩],
  [⟨13,91,2277,3600,3148715984,1,1⟩]]
theorem far30_ok : scanChunk nine true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem nine_scan : scans nine home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem nine_checked : nine.Checked := by
  have h := nine_scan
  let W := nine
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound nine_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass54
end Aster71.Tests
end
