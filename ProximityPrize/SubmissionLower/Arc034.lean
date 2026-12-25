import ProximityPrize.SubmissionLower.Arc033
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset
def focusOnly : Trial := ⟨224,0,0,0,[198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198, 198]⟩
namespace PassfocusOnly
theorem projection_ok : checkProjection focusOnly = true := by decide +kernel
def home81 : List (List Window) := [
  [],
  []]
theorem home81_ok : scanChunk focusOnly false 86 84 home81 = true := by decide +kernel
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
  [⟨13,99,2409,3920,1,0,0⟩],
  [⟨14,99,2475,3920,1,0,0⟩],
  [⟨14,56,2541,2541,1,0,0⟩,⟨57,99,2541,3920,45493008018,1,1⟩],
  [⟨14,56,2607,2607,1,0,0⟩,⟨57,99,2607,3920,47003219659,1,1⟩]]
theorem far36_ok : scanChunk focusOnly true 43 39 far36 = true := by decide +kernel
def far27 : List (List Window) := [
  [⟨10,99,1815,3920,1,0,0⟩],
  [⟨11,99,1881,3920,1,0,0⟩],
  [⟨11,99,1947,3920,1,0,0⟩],
  [⟨11,99,2013,3920,1,0,0⟩],
  [⟨12,99,2079,3920,1,0,0⟩],
  [⟨12,99,2145,3920,1,0,0⟩],
  [⟨12,99,2211,3920,1,0,0⟩],
  [⟨13,99,2277,3920,1,0,0⟩],
  [⟨13,99,2343,3920,1,0,0⟩]]
theorem far27_ok : scanChunk focusOnly true 39 30 far27 = true := by decide +kernel
def far18 : List (List Window) := [
  [⟨7,99,1221,3920,1,0,0⟩],
  [⟨8,99,1287,3920,1,0,0⟩],
  [⟨8,99,1353,3920,1,0,0⟩],
  [⟨8,99,1419,3920,1,0,0⟩],
  [⟨9,99,1485,3920,1,0,0⟩],
  [⟨9,99,1551,3920,1,0,0⟩],
  [⟨9,99,1617,3920,1,0,0⟩],
  [⟨10,99,1683,3920,1,0,0⟩],
  [⟨10,99,1749,3920,1,0,0⟩]]
theorem far18_ok : scanChunk focusOnly true 30 21 far18 = true := by decide +kernel
def far9 : List (List Window) := [
  [⟨4,99,627,3920,1,0,0⟩],
  [⟨5,99,693,3920,1,0,0⟩],
  [⟨5,99,759,3920,1,0,0⟩],
  [⟨5,99,825,3920,1,0,0⟩],
  [⟨6,99,891,3920,1,0,0⟩],
  [⟨6,99,957,3920,1,0,0⟩],
  [⟨6,99,1023,3920,1,0,0⟩],
  [⟨7,99,1089,3920,1,0,0⟩],
  [⟨7,99,1155,3920,1,0,0⟩]]
theorem far9_ok : scanChunk focusOnly true 21 12 far9 = true := by decide +kernel
def far0 : List (List Window) := [
  [⟨1,99,33,3920,1,0,0⟩],
  [⟨2,99,99,3920,1,0,0⟩],
  [⟨2,99,165,3920,1,0,0⟩],
  [⟨2,99,231,3920,1,0,0⟩],
  [⟨3,99,297,3920,1,0,0⟩],
  [⟨3,99,363,3920,1,0,0⟩],
  [⟨3,99,429,3920,1,0,0⟩],
  [⟨4,99,495,3920,1,0,0⟩],
  [⟨4,99,561,3920,1,0,0⟩]]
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
