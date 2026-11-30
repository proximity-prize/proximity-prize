import ProximityPrize.SubmissionBinaryLower.BetaKernelLevelOneRootBoxExterior16UniformPart3
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxExterior16UniformAt20 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-4) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-4) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt21 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-3) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-3) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((25:ℤ) ≤ a ∧ (23:ℤ) ≤ H) ∨ ((27:ℤ) ≤ a ∧ (21:ℤ) ≤ H) ∨ ((29:ℤ) ≤ a ∧ (19:ℤ) ≤ H) ∨ ((31:ℤ) ≤ a ∧ (17:ℤ) ≤ H) ∨ ((33:ℤ) ≤ a ∧ (15:ℤ) ≤ H) ∨ ((35:ℤ) ≤ a ∧ (13:ℤ) ≤ H) ∨ ((37:ℤ) ≤ a ∧ (11:ℤ) ≤ H) ∨ ((39:ℤ) ≤ a ∧ (9:ℤ) ≤ H) ∨ ((41:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((43:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((45:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((47:ℤ) ≤ a ∧ (1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨⟨25,23,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨27,21,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨29,19,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨31,17,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨33,15,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨35,13,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨37,11,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨39,9,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨41,7,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨43,5,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨45,3,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨47,1,-3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

theorem rootBoxExterior16UniformAt22 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-2) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-2) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((22:ℤ) ≤ a ∧ (20:ℤ) ≤ H) ∨ ((24:ℤ) ≤ a ∧ (18:ℤ) ≤ H) ∨ ((26:ℤ) ≤ a ∧ (16:ℤ) ≤ H) ∨ ((28:ℤ) ≤ a ∧ (14:ℤ) ≤ H) ∨ ((30:ℤ) ≤ a ∧ (12:ℤ) ≤ H) ∨ ((32:ℤ) ≤ a ∧ (10:ℤ) ≤ H) ∨ ((34:ℤ) ≤ a ∧ (8:ℤ) ≤ H) ∨ ((36:ℤ) ≤ a ∧ (6:ℤ) ≤ H) ∨ ((38:ℤ) ≤ a ∧ (4:ℤ) ≤ H) ∨ ((40:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((42:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨⟨22,20,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨24,18,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨26,16,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨28,14,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨30,12,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨32,10,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨34,8,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨36,6,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨38,4,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨40,2,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨42,0,-2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

theorem rootBoxExterior16UniformAt23 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-1) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-1) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((19:ℤ) ≤ a ∧ (19:ℤ) ≤ H) ∨ ((21:ℤ) ≤ a ∧ (17:ℤ) ≤ H) ∨ ((23:ℤ) ≤ a ∧ (15:ℤ) ≤ H) ∨ ((25:ℤ) ≤ a ∧ (13:ℤ) ≤ H) ∨ ((27:ℤ) ≤ a ∧ (11:ℤ) ≤ H) ∨ ((29:ℤ) ≤ a ∧ (9:ℤ) ≤ H) ∨ ((31:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((33:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((35:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((37:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((42:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨⟨19,19,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨21,17,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨23,15,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨25,13,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨27,11,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨29,9,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨31,7,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨33,5,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨35,3,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨37,1,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨42,0,-1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

theorem rootBoxExterior16UniformAt24 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (0) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (0) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((16:ℤ) ≤ a ∧ (16:ℤ) ≤ H) ∨ ((18:ℤ) ≤ a ∧ (14:ℤ) ≤ H) ∨ ((20:ℤ) ≤ a ∧ (12:ℤ) ≤ H) ∨ ((22:ℤ) ≤ a ∧ (10:ℤ) ≤ H) ∨ ((24:ℤ) ≤ a ∧ (8:ℤ) ≤ H) ∨ ((26:ℤ) ≤ a ∧ (6:ℤ) ≤ H) ∨ ((28:ℤ) ≤ a ∧ (4:ℤ) ≤ H) ∨ ((30:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((32:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h | h
  · exact ⟨⟨16,16,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨18,14,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨20,12,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨22,10,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨24,8,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨26,6,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨28,4,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨30,2,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨32,0,0⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
