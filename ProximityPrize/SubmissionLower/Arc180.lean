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

def bay : Trial := ⟨241,0,0,0,[]⟩
def bay68 : List Window := [⟨23,147,4323,5840,19295736179,1,1⟩,⟨148,187,5880,7440,20602099063,1,1⟩]
theorem run68 : coverI bay false 68 187 23 bay68 = true := by decide +kernel
def bay69 : List Window := [⟨23,145,4389,5760,19523632448,1,1⟩,⟨146,187,5800,7440,21434976438,1,1⟩]
theorem run69 : coverI bay false 69 187 23 bay69 = true := by decide +kernel
def bay70 : List Window := [⟨24,146,4455,5800,20118929611,1,1⟩,⟨147,187,5840,7440,22063868247,1,1⟩]
theorem run70 : coverI bay false 70 187 24 bay70 = true := by decide +kernel
def bay71 : List Window := [⟨24,143,4521,5680,20210446739,1,1⟩,⟨144,187,5720,7440,23017581455,1,1⟩]
theorem run71 : coverI bay false 71 187 24 bay71 = true := by decide +kernel
def bay72 : List Window := [⟨24,139,4587,5520,20152224172,1,1⟩,⟨140,187,5560,7440,24094209612,1,1⟩]
theorem run72 : coverI bay false 72 187 24 bay72 = true := by decide +kernel
def bay73 : List Window := [⟨25,140,4653,5560,20751858485,1,1⟩,⟨141,187,5600,7440,24767105336,1,1⟩]
theorem run73 : coverI bay false 73 187 25 bay73 = true := by decide +kernel
def bay74 : List Window := [⟨25,135,4719,5360,20521600529,1,1⟩,⟨136,187,5400,7440,26008918484,1,1⟩]
theorem run74 : coverI bay false 74 187 25 bay74 = true := by decide +kernel
def bay75 : List Window := [⟨25,130,4785,5160,20257384959,1,1⟩,⟨131,187,5200,7440,27321335111,1,1⟩]
theorem run75 : coverI bay false 75 187 25 bay75 = true := by decide +kernel
def bay76 : List Window := [⟨26,129,4851,5120,20551193262,1,1⟩,⟨130,187,5160,7440,28261897781,1,1⟩]
theorem run76 : coverI bay false 76 187 26 bay76 = true := by decide +kernel
def bay77 : List Window := [⟨26,123,4917,4917,20163064757,1,1⟩,⟨124,187,4920,7440,29813152758,1,1⟩]
theorem run77 : coverI bay false 77 187 26 bay77 = true := by decide +kernel

theorem bay_allowed {b u : ℕ} (h : 68≤u) (h₁ : u≤77) (h₂ : u≤3*b) (h₃ : b≤187) :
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
end Aster71.Tests
end
