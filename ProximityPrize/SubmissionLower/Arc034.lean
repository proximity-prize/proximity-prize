import ProximityPrize.SubmissionLower.Arc033
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def focusOnly : Trial := ⟨224,0,0,0,[197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197, 197]⟩
namespace PassfocusOnly
theorem projection_ok : checkProjection focusOnly = true := by decide +kernel
def home81 : List (List Window) := [
  []]
theorem home81_ok : scanChunk focusOnly false 85 84 home81 = true := by decide +kernel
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
  [⟨13,98,2409,3880,1,0,0⟩],
  [⟨14,98,2475,3880,1,0,0⟩],
  [⟨14,98,2541,3880,1,0,0⟩],
  [⟨14,56,2607,2607,1,0,0⟩,⟨57,98,2607,3880,47027076915,1,1⟩]]
theorem far36_ok : scanChunk focusOnly true 43 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,98,1815,3880,1,0,0⟩],
  [⟨11,98,1881,3880,1,0,0⟩],
  [⟨11,98,1947,3880,1,0,0⟩],
  [⟨11,98,2013,3880,1,0,0⟩],
  [⟨12,98,2079,3880,1,0,0⟩],
  [⟨12,98,2145,3880,1,0,0⟩],
  [⟨12,98,2211,3880,1,0,0⟩],
  [⟨13,98,2277,3880,1,0,0⟩],
  [⟨13,98,2343,3880,1,0,0⟩]]
theorem far27_ok : scanChunk focusOnly true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,98,1221,3880,1,0,0⟩],
  [⟨8,98,1287,3880,1,0,0⟩],
  [⟨8,98,1353,3880,1,0,0⟩],
  [⟨8,98,1419,3880,1,0,0⟩],
  [⟨9,98,1485,3880,1,0,0⟩],
  [⟨9,98,1551,3880,1,0,0⟩],
  [⟨9,98,1617,3880,1,0,0⟩],
  [⟨10,98,1683,3880,1,0,0⟩],
  [⟨10,98,1749,3880,1,0,0⟩]]
theorem far18_ok : scanChunk focusOnly true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,98,627,3880,1,0,0⟩],
  [⟨5,98,693,3880,1,0,0⟩],
  [⟨5,98,759,3880,1,0,0⟩],
  [⟨5,98,825,3880,1,0,0⟩],
  [⟨6,98,891,3880,1,0,0⟩],
  [⟨6,98,957,3880,1,0,0⟩],
  [⟨6,98,1023,3880,1,0,0⟩],
  [⟨7,98,1089,3880,1,0,0⟩],
  [⟨7,98,1155,3880,1,0,0⟩]]
theorem far9_ok : scanChunk focusOnly true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,98,33,3880,1,0,0⟩],
  [⟨2,98,99,3880,1,0,0⟩],
  [⟨2,98,165,3880,1,0,0⟩],
  [⟨2,98,231,3880,1,0,0⟩],
  [⟨3,98,297,3880,1,0,0⟩],
  [⟨3,98,363,3880,1,0,0⟩],
  [⟨3,98,429,3880,1,0,0⟩],
  [⟨4,98,495,3880,1,0,0⟩],
  [⟨4,98,561,3880,1,0,0⟩]]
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

def broad : Trial := ⟨224,0,0,0,[43, 39, 36, 34, 32, 29, 25, 20, 13, 5]⟩

end Aster71.Tests
end
