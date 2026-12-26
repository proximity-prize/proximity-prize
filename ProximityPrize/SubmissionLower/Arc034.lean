import ProximityPrize.SubmissionLower.Arc033
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def focusOnly : Trial := ⟨2240,0,0,0,[209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209, 209]⟩
namespace PassfocusOnly
theorem projection_ok : checkProjection focusOnly = true := by decide +kernel
def home81 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home81_ok : scanChunk focusOnly false 91 84 home81 = true := by decide +kernel
def home72 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home72_ok : scanChunk focusOnly false 84 75 home72 = true := by decide +kernel
def home63 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home63_ok : scanChunk focusOnly false 75 66 home63 = true := by decide +kernel
def home54 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home54_ok : scanChunk focusOnly false 66 57 home54 = true := by decide +kernel
def home45 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home45_ok : scanChunk focusOnly false 57 48 home45 = true := by decide +kernel
def home36 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home36_ok : scanChunk focusOnly false 48 39 home36 = true := by decide +kernel
def home27 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home27_ok : scanChunk focusOnly false 39 30 home27 = true := by decide +kernel
def home18 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home18_ok : scanChunk focusOnly false 30 21 home18 = true := by decide +kernel
def home9 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home9_ok : scanChunk focusOnly false 21 12 home9 = true := by decide +kernel
def home0 : List (List Window) := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]
theorem home0_ok : scanChunk focusOnly false 12 3 home0 = true := by decide +kernel
def home : List (List Window) := (home0++(home9++(home18++(home27++(home36++(home45++(home54++(home63++(home72++(home81++[]))))))))))
def far36 : List (List Window) := [
  [⟨13,104,2409,4120,1,0,0⟩],
  [⟨14,59,2475,2475,1,0,0⟩,⟨60,104,2475,4120,45371739799,1,1⟩],
  [⟨14,59,2541,2541,1,0,0⟩,⟨60,104,2541,4120,46922383842,1,1⟩],
  [⟨14,59,2607,2607,1,0,0⟩,⟨60,104,2607,4120,48496747430,1,1⟩],
  [⟨15,59,2673,2673,1,0,0⟩,⟨60,104,2673,4120,50094854274,1,1⟩],
  [⟨15,59,2739,2739,1,0,0⟩,⟨60,104,2739,4120,51716711436,1,1⟩],
  [⟨15,59,2805,2805,1,0,0⟩,⟨60,104,2805,4120,53362310000,1,1⟩]]
theorem far36_ok : scanChunk focusOnly true 46 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,104,1815,4120,1,0,0⟩],
  [⟨11,104,1881,4120,1,0,0⟩],
  [⟨11,104,1947,4120,1,0,0⟩],
  [⟨11,104,2013,4120,1,0,0⟩],
  [⟨12,104,2079,4120,1,0,0⟩],
  [⟨12,104,2145,4120,1,0,0⟩],
  [⟨12,104,2211,4120,1,0,0⟩],
  [⟨13,104,2277,4120,1,0,0⟩],
  [⟨13,104,2343,4120,1,0,0⟩]]
theorem far27_ok : scanChunk focusOnly true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,104,1221,4120,1,0,0⟩],
  [⟨8,104,1287,4120,1,0,0⟩],
  [⟨8,104,1353,4120,1,0,0⟩],
  [⟨8,104,1419,4120,1,0,0⟩],
  [⟨9,104,1485,4120,1,0,0⟩],
  [⟨9,104,1551,4120,1,0,0⟩],
  [⟨9,104,1617,4120,1,0,0⟩],
  [⟨10,104,1683,4120,1,0,0⟩],
  [⟨10,104,1749,4120,1,0,0⟩]]
theorem far18_ok : scanChunk focusOnly true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,104,627,4120,1,0,0⟩],
  [⟨5,104,693,4120,1,0,0⟩],
  [⟨5,104,759,4120,1,0,0⟩],
  [⟨5,104,825,4120,1,0,0⟩],
  [⟨6,104,891,4120,1,0,0⟩],
  [⟨6,104,957,4120,1,0,0⟩],
  [⟨6,104,1023,4120,1,0,0⟩],
  [⟨7,104,1089,4120,1,0,0⟩],
  [⟨7,104,1155,4120,1,0,0⟩]]
theorem far9_ok : scanChunk focusOnly true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,104,33,4120,1,0,0⟩],
  [⟨2,104,99,4120,1,0,0⟩],
  [⟨2,104,165,4120,1,0,0⟩],
  [⟨2,104,231,4120,1,0,0⟩],
  [⟨3,104,297,4120,1,0,0⟩],
  [⟨3,104,363,4120,1,0,0⟩],
  [⟨3,104,429,4120,1,0,0⟩],
  [⟨4,104,495,4120,1,0,0⟩],
  [⟨4,104,561,4120,1,0,0⟩]]
theorem far0_ok : scanChunk focusOnly true 12 3 far0 = true := by decide +kernel
def far : List (List Window) := (far0++(far9++(far18++(far27++(far36++[])))))
theorem coverage : scans focusOnly home far = true := by
  rw [scans,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨by decide +kernel,(scanJoin home0_ok (scanJoin home9_ok (scanJoin home18_ok (scanJoin home27_ok (scanJoin home36_ok (scanJoin home45_ok (scanJoin home54_ok (scanJoin home63_ok (scanJoin home72_ok (scanJoin (M:=[]) home81_ok (by decide +kernel)))))))))))⟩,(scanJoin far0_ok (scanJoin far9_ok (scanJoin far18_ok (scanJoin far27_ok (scanJoin (M:=[]) far36_ok (by decide +kernel))))))⟩
theorem valid : focusOnly.Checked := by
  have h := coverage
  let W := focusOnly
  simp only [scans,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,fun _ hu hv => projection_sound projection_ok hu hv,?_,?_⟩
  · rintro b u ⟨hu,he,hb,ht⟩ hl
    exact scan_ok h.1.2 hu hu ht (b:=b)
      (by simp [lowerI];omega) (by simp [upperI];omega)
  intro b u hu he hb ht
  exact scan_ok h.2 hu hu ht (b:=b)
    (by simp [lowerI];omega) (by simp [upperI];omega)

end PassfocusOnly

def broad : Trial := ⟨2240,0,0,0,[45, 41, 39, 36, 34, 31, 28, 23, 17, 11]⟩

end Aster71.Tests
end
