import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry106 : Trial := ⟨90,15,9,7,[]⟩
namespace Pass106
theorem retry106_projection : checkProjection retry106 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,6,33,200,45492949,1,1⟩,⟨7,95,240,3760,163542226,4,1⟩,⟨96,179,3800,7120,225035967,1,1⟩],
  [⟨2,84,99,3320,255183325,4,1⟩,⟨85,179,3360,7120,315414218,1,1⟩],
  [⟨2,179,165,7120,482416786,4,1⟩],
  [⟨2,179,231,7120,592980563,1,1⟩],
  [⟨3,179,297,7120,706329110,1,1⟩],
  [⟨3,179,363,7120,823047659,1,1⟩],
  [⟨3,179,429,7120,943668799,1,1⟩],
  [⟨4,179,495,7120,1068681041,1,1⟩],
  [⟨4,179,561,7120,1198532230,1,1⟩],
  [⟨4,179,627,7120,1333631391,1,1⟩]]
theorem home0_ok : scanChunk retry106 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,179,693,7120,1474350266,1,1⟩],
  [⟨5,179,759,7120,1621024947,1,1⟩],
  [⟨5,179,825,7120,1773957714,1,1⟩],
  [⟨6,179,891,7120,1933419072,1,1⟩],
  [⟨6,179,957,7120,2099649937,1,1⟩],
  [⟨6,179,1023,7120,2272863883,4,1⟩],
  [⟨7,179,1089,7120,2453249419,4,1⟩],
  [⟨7,179,1155,7120,2640972206,4,1⟩],
  [⟨7,179,1221,7120,2836177195,4,1⟩],
  [⟨8,179,1287,7120,3038990659,4,1⟩]]
theorem home10_ok : scanChunk retry106 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,179,1353,7120,3249522074,4,1⟩],
  [⟨8,179,1419,7120,3467865870,4,1⟩],
  [⟨9,179,1485,7120,3694103025,4,1⟩],
  [⟨9,179,1551,7120,3928302517,4,1⟩],
  [⟨9,179,1617,7120,4170522631,4,1⟩],
  [⟨10,179,1683,7120,4420812138,4,1⟩],
  [⟨10,179,1749,7120,4679211338,4,1⟩],
  [⟨10,179,1815,7120,4945753003,4,1⟩],
  [⟨11,179,1881,7120,5220463205,4,1⟩],
  [⟨11,179,1947,7120,5503362053,4,1⟩]]
theorem home20_ok : scanChunk retry106 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,179,2013,7120,5794464346,4,1⟩],
  [⟨12,179,2079,7120,6093780150,4,1⟩],
  [⟨12,179,2145,7120,6401315308,5,1⟩],
  [⟨12,179,2211,7120,6717071888,5,1⟩],
  [⟨13,179,2277,7120,7041048581,5,1⟩],
  [⟨13,179,2343,7120,7373241050,5,1⟩],
  [⟨13,179,2409,7120,7713642239,5,1⟩],
  [⟨14,179,2475,7120,8062242648,5,1⟩],
  [⟨14,179,2541,7120,8419030572,5,1⟩],
  [⟨14,179,2607,7120,8783992312,5,1⟩]]
theorem home30_ok : scanChunk retry106 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,179,2673,7120,9157112365,5,1⟩],
  [⟨15,179,2739,7120,9538373593,5,1⟩],
  [⟨15,179,2805,7120,9927757364,5,1⟩],
  [⟨16,179,2871,7120,10325243688,5,1⟩],
  [⟨16,179,2937,7120,10730811331,6,1⟩],
  [⟨16,179,3003,7120,11144437916,6,1⟩],
  [⟨17,179,3069,7120,11566100018,6,1⟩],
  [⟨17,179,3135,7120,11995773242,6,1⟩],
  [⟨17,179,3201,7120,12433432295,6,1⟩],
  [⟨18,179,3267,7120,12879051053,6,1⟩]]
theorem home40_ok : scanChunk retry106 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,179,3333,7120,13332602618,6,1⟩],
  [⟨18,179,3399,7120,13794059365,6,1⟩],
  [⟨19,179,3465,7120,14263392994,6,1⟩],
  [⟨19,179,3531,7120,14740574566,7,1⟩],
  [⟨19,179,3597,7120,15225574542,7,1⟩],
  [⟨20,179,3663,7120,15718362814,7,1⟩],
  [⟨20,179,3729,7120,16218908736,7,1⟩],
  [⟨20,179,3795,7120,16727181151,7,1⟩],
  [⟨21,179,3861,7120,17243148409,7,1⟩],
  [⟨21,179,3927,7120,17766778396,8,1⟩]]
theorem home50_ok : scanChunk retry106 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,179,3993,7120,18298038548,8,1⟩],
  [⟨22,179,4059,7120,18836895868,8,1⟩],
  [⟨22,179,4125,7120,19383316943,8,1⟩],
  [⟨22,179,4191,7120,19937267957,9,1⟩],
  [⟨23,179,4257,7120,20498714703,9,1⟩],
  [⟨23,179,4323,7120,21067622596,9,1⟩],
  [⟨23,179,4389,7120,21643956678,10,1⟩],
  [⟨24,179,4455,7120,22227681633,10,1⟩],
  [⟨24,179,4521,7120,22818761789,10,1⟩],
  [⟨24,179,4587,7120,23417161131,11,1⟩]]
theorem home60_ok : scanChunk retry106 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,179,4653,7120,24022843301,11,1⟩],
  [⟨25,179,4719,7120,24635771610,12,1⟩]]
theorem home70_ok : scanChunk retry106 false 75 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,89,0,0,0,0,0⟩],
  [⟨2,89,0,0,0,0,0⟩],
  [⟨2,89,0,0,0,0,0⟩],
  [⟨2,89,0,0,0,0,0⟩],
  [⟨3,89,0,0,0,0,0⟩],
  [⟨3,89,0,0,0,0,0⟩],
  [⟨3,89,0,0,0,0,0⟩],
  [⟨4,89,0,0,0,0,0⟩],
  [⟨4,89,0,0,0,0,0⟩],
  [⟨4,89,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry106 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,89,0,0,0,0,0⟩],
  [⟨5,89,0,0,0,0,0⟩],
  [⟨5,89,0,0,0,0,0⟩],
  [⟨6,89,0,0,0,0,0⟩],
  [⟨6,89,0,0,0,0,0⟩],
  [⟨6,89,0,0,0,0,0⟩],
  [⟨7,89,0,0,0,0,0⟩],
  [⟨7,89,0,0,0,0,0⟩],
  [⟨7,89,0,0,0,0,0⟩],
  [⟨8,89,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry106 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,89,0,0,0,0,0⟩],
  [⟨8,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨9,89,0,0,0,0,0⟩],
  [⟨10,89,1683,3520,2052190383,1,1⟩],
  [⟨10,89,1749,3520,2154534529,1,1⟩],
  [⟨10,89,1815,3520,2259280043,1,1⟩],
  [⟨11,89,1881,3520,2366438454,1,1⟩],
  [⟨11,89,1947,3520,2476018252,1,1⟩]]
theorem far20_ok : scanChunk retry106 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,89,2013,3520,2588025074,1,1⟩],
  [⟨12,89,2079,3520,2702461889,1,1⟩],
  [⟨12,89,2145,3520,2819329163,1,1⟩],
  [⟨12,89,2211,3520,2938625015,1,1⟩],
  [⟨13,89,2277,3520,3060345359,1,1⟩]]
theorem far30_ok : scanChunk retry106 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry106_scan : scans retry106 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry106_checked : retry106.Checked := by
  have h := retry106_scan
  let W := retry106
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry106_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass106
end Aster71.Tests
end
