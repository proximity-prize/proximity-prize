import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry100 : Trial := ⟨90,17,8,7,[]⟩
namespace Pass100
theorem retry100_projection : checkProjection retry100 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,5,33,160,40874885,1,1⟩,⟨6,67,200,2640,137076247,4,1⟩,⟨68,177,2680,7040,223767269,1,1⟩],
  [⟨2,77,99,3040,244208161,4,1⟩,⟨78,177,3080,7040,313627229,1,1⟩],
  [⟨2,177,165,7040,479659037,4,1⟩],
  [⟨2,177,231,7040,589548149,1,1⟩],
  [⟨3,177,297,7040,702176515,1,1⟩],
  [⟨3,177,363,7040,818120478,1,1⟩],
  [⟨3,177,429,7040,937904581,1,1⟩],
  [⟨4,177,495,7040,1062010128,1,1⟩],
  [⟨4,177,561,7040,1190878570,1,1⟩],
  [⟨4,177,627,7040,1324913327,1,1⟩]]
theorem home0_ok : scanChunk retry100 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,177,693,7040,1464481286,1,1⟩],
  [⟨5,177,759,7040,1609914375,1,1⟩],
  [⟨5,177,825,7040,1761511344,1,1⟩],
  [⟨6,177,891,7040,1919539733,1,1⟩],
  [⟨6,177,957,7040,2084237993,1,1⟩],
  [⟨6,177,1023,7040,2255817670,4,1⟩],
  [⟨7,177,1089,7040,2434465618,4,1⟩],
  [⟨7,177,1155,7040,2620346159,4,1⟩],
  [⟨7,177,1221,7040,2813603177,4,1⟩],
  [⟨8,177,1287,7040,3014362096,4,1⟩]]
theorem home10_ok : scanChunk retry100 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,177,1353,7040,3222731731,4,1⟩],
  [⟨8,177,1419,7040,3438806000,4,1⟩],
  [⟨9,177,1485,7040,3662665491,4,1⟩],
  [⟨9,177,1551,7040,3894378892,4,1⟩],
  [⟨9,177,1617,7040,4134004276,4,1⟩],
  [⟨10,177,1683,7040,4381590262,4,1⟩],
  [⟨10,177,1749,7040,4637177047,4,1⟩],
  [⟨10,177,1815,7040,4900797339,4,1⟩],
  [⟨11,177,1881,7040,5172477170,4,1⟩],
  [⟨11,177,1947,7040,5452236632,4,1⟩]]
theorem home20_ok : scanChunk retry100 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,177,2013,7040,5740090520,4,1⟩],
  [⟨12,177,2079,7040,6036048908,4,1⟩],
  [⟨12,177,2145,7040,6340117650,5,1⟩],
  [⟨12,177,2211,7040,6652298828,5,1⟩],
  [⟨13,177,2277,7040,6972591148,5,1⟩],
  [⟨13,177,2343,7040,7300990288,5,1⟩],
  [⟨13,177,2409,7040,7637489202,5,1⟩],
  [⟨14,177,2475,7040,7982078398,5,1⟩],
  [⟨14,177,2541,7040,8334746170,5,1⟩],
  [⟨14,177,2607,7040,8695478819,5,1⟩]]
theorem home30_ok : scanChunk retry100 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,177,2673,7040,9064260832,5,1⟩],
  [⟨15,177,2739,7040,9441075054,5,1⟩],
  [⟨15,177,2805,7040,9825902834,5,1⟩],
  [⟨16,177,2871,7040,10218724153,5,1⟩],
  [⟨16,177,2937,7040,10619517742,6,1⟩],
  [⟨16,177,3003,7040,11028261184,6,1⟩],
  [⟨17,177,3069,7040,11444931007,6,1⟩],
  [⟨17,177,3135,7040,11869502762,6,1⟩],
  [⟨17,177,3201,7040,12301951097,6,1⟩],
  [⟨18,177,3267,7040,12742249822,6,1⟩]]
theorem home40_ok : scanChunk retry100 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,177,3333,7040,13190371966,6,1⟩],
  [⟨18,177,3399,7040,13646289827,6,1⟩],
  [⟨19,177,3465,7040,14109975021,6,1⟩],
  [⟨19,177,3531,7040,14581398520,7,1⟩],
  [⟨19,177,3597,7040,15060530689,7,1⟩],
  [⟨20,177,3663,7040,15547341320,7,1⟩],
  [⟨20,177,3729,7040,16041799660,7,1⟩],
  [⟨20,177,3795,7040,16543874440,7,1⟩],
  [⟨21,177,3861,7040,17053533896,7,1⟩],
  [⟨21,177,3927,7040,17570745788,8,1⟩]]
theorem home50_ok : scanChunk retry100 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,177,3993,7040,18095477427,8,1⟩],
  [⟨22,177,4059,7040,18627695683,8,1⟩],
  [⟨22,177,4125,7040,19167367005,8,1⟩],
  [⟨22,177,4191,7040,19714457435,9,1⟩],
  [⟨23,177,4257,7040,20268932620,9,1⟩],
  [⟨23,177,4323,7040,20830757819,9,1⟩],
  [⟨23,177,4389,7040,21399897919,10,1⟩],
  [⟨24,177,4455,7040,21976317441,10,1⟩],
  [⟨24,177,4521,7040,22559980546,10,1⟩],
  [⟨24,177,4587,7040,23150851047,11,1⟩]]
theorem home60_ok : scanChunk retry100 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,177,4653,7040,23748892409,11,1⟩],
  [⟨25,177,4719,7040,24354067762,12,1⟩],
  [⟨25,177,4785,7040,24966339898,13,1⟩]]
theorem home70_ok : scanChunk retry100 false 76 73 home70 = true := by decide +kernel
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
theorem far0_ok : scanChunk retry100 true 13 3 far0 = true := by decide +kernel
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
theorem far10_ok : scanChunk retry100 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,88,0,0,0,0,0⟩],
  [⟨8,88,0,0,0,0,0⟩],
  [⟨9,88,0,0,0,0,0⟩],
  [⟨9,88,0,0,0,0,0⟩],
  [⟨9,88,0,0,0,0,0⟩],
  [⟨10,88,1683,3480,2036464781,1,1⟩],
  [⟨10,88,1749,3480,2137792447,1,1⟩],
  [⟨10,88,1815,3480,2241482223,1,1⟩],
  [⟨11,88,1881,3480,2347545295,1,1⟩],
  [⟨11,88,1947,3480,2455989837,1,1⟩]]
theorem far20_ok : scanChunk retry100 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,88,2013,3480,2566821196,1,1⟩],
  [⟨12,88,2079,3480,2680042072,1,1⟩],
  [⟨12,88,2145,3480,2795652679,1,1⟩],
  [⟨12,88,2211,3480,2913650898,1,1⟩],
  [⟨13,88,2277,3480,3034032422,1,1⟩]]
theorem far30_ok : scanChunk retry100 true 38 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry100_scan : scans retry100 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry100_checked : retry100.Checked := by
  have h := retry100_scan
  let W := retry100
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry100_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end Pass100
end Aster71.Tests
end
