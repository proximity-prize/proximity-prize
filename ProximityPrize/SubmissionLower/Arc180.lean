import ProximityPrize.SubmissionLower.Arc178
set_option Elab.async true
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 13000000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset

def bay : Trial := ⟨285,0,0,0,[]⟩
def bay68 : List Window := [⟨23,175,4323,6960,23162030975,1,1⟩,⟨176,194,7000,7720,21432436550,1,1⟩]
theorem run68 : coverI bay false 68 194 23 bay68 = true := by decide +kernel
def bay69 : List Window := [⟨23,174,4389,6920,23613941541,1,1⟩,⟨175,194,6960,7720,21973041057,1,1⟩]
theorem run69 : coverI bay false 69 194 23 bay69 = true := by decide +kernel
def bay70 : List Window := [⟨24,178,4455,7080,24693306852,1,1⟩,⟨179,194,7120,7720,22520428479,1,1⟩]
theorem run70 : coverI bay false 70 194 24 bay70 = true := by decide +kernel
def bay71 : List Window := [⟨24,177,4521,7040,25162856594,1,1⟩,⟨178,194,7080,7720,23074577252,1,1⟩]
theorem run71 : coverI bay false 71 194 24 bay71 = true := by decide +kernel
def bay72 : List Window := [⟨24,175,4587,6960,25499235323,1,1⟩,⟨176,194,7000,7720,23635465165,1,1⟩]
theorem run72 : coverI bay false 72 194 24 bay72 = true := by decide +kernel
def bay73 : List Window := [⟨25,178,4653,7080,26510722547,1,1⟩,⟨179,194,7120,7720,24203069378,1,1⟩]
theorem run73 : coverI bay false 73 194 25 bay73 = true := by decide +kernel
def bay74 : List Window := [⟨25,175,4719,6960,26709342614,1,1⟩,⟨176,194,7000,7720,24777366456,1,1⟩]
theorem run74 : coverI bay false 74 194 25 bay74 = true := by decide +kernel
def bay75 : List Window := [⟨25,172,4785,6840,26891766194,1,1⟩,⟨173,194,6880,7720,25358332389,1,1⟩]
theorem run75 : coverI bay false 75 194 25 bay75 = true := by decide +kernel
def bay76 : List Window := [⟨26,174,4851,6920,27798584830,1,1⟩,⟨175,194,6960,7720,25945942617,1,1⟩]
theorem run76 : coverI bay false 76 194 26 bay76 = true := by decide +kernel
def bay77 : List Window := [⟨26,170,4917,6760,27814699853,1,1⟩,⟨171,194,6800,7720,26758365505,1,1⟩]
theorem run77 : coverI bay false 77 194 26 bay77 = true := by decide +kernel
def bay78 : List Window := [⟨26,166,4983,6600,27805209655,1,1⟩,⟨167,194,6640,7720,27877085700,1,1⟩]
theorem run78 : coverI bay false 78 194 26 bay78 = true := by decide +kernel
def bay79 : List Window := [⟨27,167,5049,6640,28571079196,1,1⟩,⟨168,194,6680,7720,28603051975,1,1⟩]
theorem run79 : coverI bay false 79 194 27 bay79 = true := by decide +kernel
def bay80 : List Window := [⟨27,162,5115,6440,28364493073,1,1⟩,⟨163,194,6480,7720,29877016297,1,1⟩]
theorem run80 : coverI bay false 80 194 27 bay80 = true := by decide +kernel
def bay81 : List Window := [⟨27,157,5181,6240,28122003713,1,1⟩,⟨158,194,6280,7720,31212384717,1,1⟩]
theorem run81 : coverI bay false 81 194 27 bay81 = true := by decide +kernel
def bay82 : List Window := [⟨28,156,5247,6200,28534565303,1,1⟩,⟨157,194,6240,7720,32192696816,1,1⟩]
theorem run82 : coverI bay false 82 194 28 bay82 = true := by decide +kernel
def bay83 : List Window := [⟨28,150,5313,5960,28057539210,1,1⟩,⟨151,194,6000,7720,33742757077,1,1⟩]
theorem run83 : coverI bay false 83 194 28 bay83 = true := by decide +kernel

theorem bay_allowed {b u : ℕ} (h : 68≤u) (h₁ : u≤83) (h₂ : u≤3*b) (h₃ : b≤194) :
    allowed bay false u b := by
  interval_cases u
  · exact covered run68 (by decide) (by omega) h₃
  · exact covered run69 (by decide) (by omega) h₃
  · exact covered run70 (by decide) (by omega) h₃
  · exact covered run71 (by decide) (by omega) h₃
  · exact covered run72 (by decide) (by omega) h₃
  · exact covered run73 (by decide) (by omega) h₃
  · exact covered run74 (by decide) (by omega) h₃
  · exact covered run75 (by decide) (by omega) h₃
  · exact covered run76 (by decide) (by omega) h₃
  · exact covered run77 (by decide) (by omega) h₃
  · exact covered run78 (by decide) (by omega) h₃
  · exact covered run79 (by decide) (by omega) h₃
  · exact covered run80 (by decide) (by omega) h₃
  · exact covered run81 (by decide) (by omega) h₃
  · exact covered run82 (by decide) (by omega) h₃
  · exact covered run83 (by decide) (by omega) h₃
end Aster71.Tests
end
