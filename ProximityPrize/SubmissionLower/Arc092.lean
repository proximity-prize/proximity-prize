import ProximityPrize.SubmissionLower.Arc048
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def retry92 : Trial := ⟨90,17,9,11,[]⟩
namespace Pass92
theorem retry92_projection : checkProjection retry92 = true := by decide +kernel
def home0 : List (List Window) := [
  [⟨1,7,33,240,148698791,4,1⟩,⟨8,115,280,4560,538940310,4,1⟩,⟨116,184,4600,7320,682853900,1,1⟩],
  [⟨2,89,99,3520,786375785,4,1⟩,⟨90,184,3560,7320,957175905,1,1⟩],
  [⟨2,184,165,7320,1464302534,4,1⟩],
  [⟨2,184,231,7320,1800261885,1,1⟩],
  [⟨3,184,297,7320,2144921793,1,1⟩],
  [⟨3,184,363,7320,2500104581,1,1⟩],
  [⟨3,184,429,7320,2867468065,1,1⟩],
  [⟨4,184,495,7320,3248531348,1,1⟩],
  [⟨4,184,561,7320,3644685136,1,1⟩],
  [⟨4,184,627,7320,4057197522,1,1⟩]]
theorem home0_ok : scanChunk retry92 false 13 3 home0 = true := by decide +kernel
def home10 : List (List Window) := [
  [⟨5,184,693,7320,4487218940,1,1⟩],
  [⟨5,184,759,7320,4935787507,1,1⟩],
  [⟨5,184,825,7320,5403835043,1,1⟩],
  [⟨6,184,891,7320,5892193732,1,1⟩],
  [⟨6,184,957,7320,6401603200,1,1⟩],
  [⟨6,184,1023,7320,6932717802,4,1⟩],
  [⟨7,184,1089,7320,7486113911,4,1⟩],
  [⟨7,184,1155,7320,8062297030,4,1⟩],
  [⟨7,184,1221,7320,8661708603,4,1⟩],
  [⟨8,184,1287,7320,9284732434,4,1⟩]]
theorem home10_ok : scanChunk retry92 false 23 13 home10 = true := by decide +kernel
def home20 : List (List Window) := [
  [⟨8,184,1353,7320,9931700654,4,1⟩],
  [⟨8,184,1419,7320,10602899210,4,1⟩],
  [⟨9,184,1485,7320,11298572871,4,1⟩],
  [⟨9,184,1551,7320,12018929755,4,1⟩],
  [⟨9,184,1617,7320,12764145405,4,1⟩],
  [⟨10,184,1683,7320,13534366431,4,1⟩],
  [⟨10,184,1749,7320,14329713760,4,1⟩],
  [⟨10,184,1815,7320,15150285523,4,1⟩],
  [⟨11,184,1881,7320,15996159613,4,1⟩],
  [⟨11,184,1947,7320,16867395946,4,1⟩]]
theorem home20_ok : scanChunk retry92 false 33 23 home20 = true := by decide +kernel
def home30 : List (List Window) := [
  [⟨11,184,2013,7320,17764038456,4,1⟩],
  [⟨12,184,2079,7320,18686116860,4,1⟩],
  [⟨12,184,2145,7320,19633648208,4,1⟩],
  [⟨12,184,2211,7320,20606638249,5,1⟩],
  [⟨13,184,2277,7320,21605082636,5,1⟩],
  [⟨13,184,2343,7320,22628967989,5,1⟩],
  [⟨13,184,2409,7320,23678272824,5,1⟩],
  [⟨14,184,2475,7320,24752968380,5,1⟩],
  [⟨14,184,2541,7320,25853019342,5,1⟩],
  [⟨14,184,2607,7320,26978384485,5,1⟩]]
theorem home30_ok : scanChunk retry92 false 43 33 home30 = true := by decide +kernel
def home40 : List (List Window) := [
  [⟨15,184,2673,7320,28129017234,5,1⟩],
  [⟨15,184,2739,7320,29304866168,5,1⟩],
  [⟨15,184,2805,7320,30505875456,5,1⟩],
  [⟨16,184,2871,7320,31731985254,5,1⟩],
  [⟨16,184,2937,7320,32983132047,5,1⟩],
  [⟨16,184,3003,7320,34259248958,6,1⟩],
  [⟨17,184,3069,7320,35560266015,6,1⟩],
  [⟨17,184,3135,7320,36886110402,6,1⟩],
  [⟨17,184,3201,7320,38236706666,6,1⟩],
  [⟨18,184,3267,7320,39611976913,6,1⟩]]
theorem home40_ok : scanChunk retry92 false 53 43 home40 = true := by decide +kernel
def home50 : List (List Window) := [
  [⟨18,184,3333,7320,41011840976,6,1⟩],
  [⟨18,184,3399,7320,42436216567,6,1⟩],
  [⟨19,184,3465,7320,43885019416,6,1⟩],
  [⟨19,184,3531,7320,45358163389,6,1⟩],
  [⟨19,184,3597,7320,46855560597,7,1⟩],
  [⟨20,184,3663,7320,48377121492,7,1⟩],
  [⟨20,184,3729,7320,49922754958,7,1⟩],
  [⟨20,184,3795,7320,51492368381,7,1⟩],
  [⟨21,184,3861,7320,53085867728,7,1⟩],
  [⟨21,184,3927,7320,54703157601,7,1⟩]]
theorem home50_ok : scanChunk retry92 false 63 53 home50 = true := by decide +kernel
def home60 : List (List Window) := [
  [⟨21,184,3993,7320,56344141297,8,1⟩],
  [⟨22,184,4059,7320,58008720860,8,1⟩],
  [⟨22,184,4125,7320,59696797123,8,1⟩],
  [⟨22,184,4191,7320,61408269746,8,1⟩],
  [⟨23,184,4257,7320,63143037261,8,1⟩],
  [⟨23,184,4323,7320,64900997096,9,1⟩],
  [⟨23,184,4389,7320,66682045608,9,1⟩],
  [⟨24,184,4455,7320,68486078107,9,1⟩],
  [⟨24,184,4521,7320,70312988885,9,1⟩],
  [⟨24,184,4587,7320,72162671229,10,1⟩]]
theorem home60_ok : scanChunk retry92 false 73 63 home60 = true := by decide +kernel
def home70 : List (List Window) := [
  [⟨25,184,4653,7320,74035017446,10,1⟩],
  [⟨25,184,4719,7320,75929918876,10,1⟩],
  [⟨25,184,4785,7320,77847265908,11,1⟩],
  [⟨26,184,4851,7320,79786947996,11,1⟩]]
theorem home70_ok : scanChunk retry92 false 77 73 home70 = true := by decide +kernel
def home : List (List Window) := (home0++(home10++(home20++(home30++(home40++(home50++(home60++(home70++[]))))))))
def far0 : List (List Window) := [
  [⟨1,92,0,0,0,0,0⟩],
  [⟨2,92,0,0,0,0,0⟩],
  [⟨2,92,0,0,0,0,0⟩],
  [⟨2,92,0,0,0,0,0⟩],
  [⟨3,92,0,0,0,0,0⟩],
  [⟨3,92,0,0,0,0,0⟩],
  [⟨3,92,0,0,0,0,0⟩],
  [⟨4,92,0,0,0,0,0⟩],
  [⟨4,92,0,0,0,0,0⟩],
  [⟨4,92,0,0,0,0,0⟩]]
theorem far0_ok : scanChunk retry92 true 13 3 far0 = true := by decide +kernel
def far10 : List (List Window) := [
  [⟨5,92,0,0,0,0,0⟩],
  [⟨5,92,0,0,0,0,0⟩],
  [⟨5,92,0,0,0,0,0⟩],
  [⟨6,92,0,0,0,0,0⟩],
  [⟨6,92,0,0,0,0,0⟩],
  [⟨6,92,0,0,0,0,0⟩],
  [⟨7,92,0,0,0,0,0⟩],
  [⟨7,92,0,0,0,0,0⟩],
  [⟨7,92,0,0,0,0,0⟩],
  [⟨8,92,0,0,0,0,0⟩]]
theorem far10_ok : scanChunk retry92 true 23 13 far10 = true := by decide +kernel
def far20 : List (List Window) := [
  [⟨8,92,0,0,0,0,0⟩],
  [⟨8,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,0,0,0,0,0⟩],
  [⟨9,92,1617,3640,5981954486,1,1⟩],
  [⟨10,92,1683,3640,6290362335,1,1⟩],
  [⟨10,92,1749,3640,6606279410,1,1⟩],
  [⟨10,92,1815,3640,6929753170,1,1⟩],
  [⟨11,92,1881,3640,7260821064,1,1⟩],
  [⟨11,92,1947,3640,7599511169,1,1⟩]]
theorem far20_ok : scanChunk retry92 true 33 23 far20 = true := by decide +kernel
def far30 : List (List Window) := [
  [⟨11,92,2013,3640,7945842804,1,1⟩],
  [⟨12,92,2079,3640,8299827091,1,1⟩],
  [⟨12,92,2145,3640,8661467493,1,1⟩],
  [⟨12,92,2211,3640,9030760304,1,1⟩],
  [⟨13,92,2277,3640,9407695105,1,1⟩],
  [⟨13,92,2343,3640,9792255195,1,1⟩]]
theorem far30_ok : scanChunk retry92 true 39 33 far30 = true := by decide +kernel
def far : List (List Window) := (far0++(far10++(far20++(far30++[]))))
theorem retry92_scan : scans retry92 home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home10_ok (scanJoin home20_ok (scanJoin home30_ok (scanJoin home40_ok (scanJoin home50_ok (scanJoin home60_ok (scanJoin (M:=[]) home70_ok (by decide +kernel)))))))))⟩,(scanJoin far0_ok (scanJoin far10_ok (scanJoin far20_ok (scanJoin (M:=[]) far30_ok (by decide +kernel)))))⟩

theorem retry92_checked : retry92.Checked := by
  have h := retry92_scan
  let W := retry92
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound retry92_projection hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)
end Pass92
end Aster71.Tests
end
