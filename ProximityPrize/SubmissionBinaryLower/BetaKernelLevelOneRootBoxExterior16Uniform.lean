import ProximityPrize.SubmissionBinaryLower.BetaKernelLevelOneRootBoxExterior16UniformPart4
set_option Elab.async false

-- merged module BetaKernelLevelOneRootBoxExterior16UniformPart5
section Merged_BetaKernelLevelOneRootBoxExterior16UniformPart5
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxExterior16UniformAt25 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (1) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (1) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((14:ℤ) ≤ a ∧ (18:ℤ) ≤ H) ∨ ((15:ℤ) ≤ a ∧ (13:ℤ) ≤ H) ∨ ((17:ℤ) ≤ a ∧ (11:ℤ) ≤ H) ∨ ((19:ℤ) ≤ a ∧ (9:ℤ) ≤ H) ∨ ((21:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((23:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((25:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((27:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((32:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    by_cases h15 : a < 15
    · left; constructor <;> omega
    right
    by_cases h17 : a < 17
    · left; constructor <;> omega
    right
    by_cases h19 : a < 19
    · left; constructor <;> omega
    right
    by_cases h21 : a < 21
    · left; constructor <;> omega
    right
    by_cases h23 : a < 23
    · left; constructor <;> omega
    right
    by_cases h25 : a < 25
    · left; constructor <;> omega
    right
    by_cases h27 : a < 27
    · left; constructor <;> omega
    right
    by_cases h32 : a < 32
    · left; constructor <;> omega
    right
    constructor <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h | h
  · exact ⟨⟨14,18,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨15,13,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨17,11,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨19,9,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨21,7,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨23,5,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨25,3,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨27,1,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨32,0,1⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

theorem rootBoxExterior16UniformAt26 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (2) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (2) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((12:ℤ) ≤ a ∧ (10:ℤ) ≤ H) ∨ ((14:ℤ) ≤ a ∧ (8:ℤ) ≤ H) ∨ ((16:ℤ) ≤ a ∧ (6:ℤ) ≤ H) ∨ ((18:ℤ) ≤ a ∧ (4:ℤ) ≤ H) ∨ ((20:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((22:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    by_cases h14 : a < 14
    · left; constructor <;> omega
    right
    by_cases h16 : a < 16
    · left; constructor <;> omega
    right
    by_cases h18 : a < 18
    · left; constructor <;> omega
    right
    by_cases h20 : a < 20
    · left; constructor <;> omega
    right
    by_cases h22 : a < 22
    · left; constructor <;> omega
    right
    constructor <;> omega
  rcases arithmetic with h | h | h | h | h | h
  · exact ⟨⟨12,10,2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨14,8,2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨16,6,2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨18,4,2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨20,2,2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨22,0,2⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

theorem rootBoxExterior16UniformAt27 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (3) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (3) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((9:ℤ) ≤ a ∧ (9:ℤ) ≤ H) ∨ ((11:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((13:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((15:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((17:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((22:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    by_cases h11 : a < 11
    · left; constructor <;> omega
    right
    by_cases h13 : a < 13
    · left; constructor <;> omega
    right
    by_cases h15 : a < 15
    · left; constructor <;> omega
    right
    by_cases h17 : a < 17
    · left; constructor <;> omega
    right
    by_cases h22 : a < 22
    · left; constructor <;> omega
    right
    constructor <;> omega
  rcases arithmetic with h | h | h | h | h | h
  · exact ⟨⟨9,9,3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨11,7,3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨13,5,3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨15,3,3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨17,1,3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨22,0,3⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

theorem rootBoxExterior16UniformAt28 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (4) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (4) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((6:ℤ) ≤ a ∧ (6:ℤ) ≤ H) ∨ ((8:ℤ) ≤ a ∧ (4:ℤ) ≤ H) ∨ ((10:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((12:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    by_cases h8 : a < 8
    · left; constructor <;> omega
    right
    by_cases h10 : a < 10
    · left; constructor <;> omega
    right
    by_cases h12 : a < 12
    · left; constructor <;> omega
    right
    constructor <;> omega
  rcases arithmetic with h | h | h | h
  · exact ⟨⟨6,6,4⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨8,4,4⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨10,2,4⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨12,0,4⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

theorem rootBoxExterior16UniformAt29 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (5) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (5) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((4:ℤ) ≤ a ∧ (8:ℤ) ≤ H) ∨ ((5:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((7:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((12:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    by_cases h5 : a < 5
    · left; constructor <;> omega
    right
    by_cases h7 : a < 7
    · left; constructor <;> omega
    right
    by_cases h12 : a < 12
    · left; constructor <;> omega
    right
    constructor <;> omega
  rcases arithmetic with h | h | h | h
  · exact ⟨⟨4,8,5⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨5,3,5⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨7,1,5⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨12,0,5⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior16UniformPart5

-- merged module BetaKernelLevelOneRootBoxExterior16UniformPart6
section Merged_BetaKernelLevelOneRootBoxExterior16UniformPart6
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxExterior16UniformAt30 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (6) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (6) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((2:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    constructor <;> omega
  exact ⟨⟨2,0,6⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxExterior16UniformAt31 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (7) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (7) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((0:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((1:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((2:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    by_cases h1 : a < 1
    · left; constructor <;> omega
    right
    by_cases h2 : a < 2
    · left; constructor <;> omega
    right
    constructor <;> omega
  rcases arithmetic with h | h | h
  · exact ⟨⟨0,2,7⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨1,1,7⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨2,0,7⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,h.1,h.2⟩

theorem rootBoxExterior16UniformAt32 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (8) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (8) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((0:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    constructor <;> omega
  exact ⟨⟨0,0,8⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxExterior16UniformAt33 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (9) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (9) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((0:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    constructor <;> omega
  exact ⟨⟨0,0,9⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxExterior16UniformAt34 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (10) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (10) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((0:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    constructor <;> omega
  exact ⟨⟨0,0,10⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,arithmetic.1,arithmetic.2⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior16UniformPart6

-- merged module BetaKernelLevelOneRootBoxExterior16UniformPart7
section Merged_BetaKernelLevelOneRootBoxExterior16UniformPart7
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxExterior16UniformAt35 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (11) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (11) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((0:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    constructor <;> omega
  exact ⟨⟨0,0,11⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxExterior16UniformAt36 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (12) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (12) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : ((0:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    constructor <;> omega
  exact ⟨⟨0,0,12⟩,by simp [rootBoxPaletteExterior16Uniform],rfl,arithmetic.1,arithmetic.2⟩
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior16UniformPart7

-- merged module BetaKernelLevelOneRootBoxExterior16Uniform
section Merged_BetaKernelLevelOneRootBoxExterior16Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false
theorem rootBoxDominatesExterior16Uniform (a H ρ m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H ρ c := by
  have upper := rows.upper
  have box := rows.box
  have middle := rows.middle
  have det := rows.determinant
  have low : -24 ≤ ρ := by omega
  interval_cases ρ
  · exact rootBoxExterior16UniformAt0 a H m θ rows
  · exact rootBoxExterior16UniformAt1 a H m θ rows
  · exact rootBoxExterior16UniformAt2 a H m θ rows
  · exact rootBoxExterior16UniformAt3 a H m θ rows
  · exact rootBoxExterior16UniformAt4 a H m θ rows
  · exact rootBoxExterior16UniformAt5 a H m θ rows
  · exact rootBoxExterior16UniformAt6 a H m θ rows
  · exact rootBoxExterior16UniformAt7 a H m θ rows
  · exact rootBoxExterior16UniformAt8 a H m θ rows
  · exact rootBoxExterior16UniformAt9 a H m θ rows
  · exact rootBoxExterior16UniformAt10 a H m θ rows
  · exact rootBoxExterior16UniformAt11 a H m θ rows
  · exact rootBoxExterior16UniformAt12 a H m θ rows
  · exact rootBoxExterior16UniformAt13 a H m θ rows
  · exact rootBoxExterior16UniformAt14 a H m θ rows
  · exact rootBoxExterior16UniformAt15 a H m θ rows
  · exact rootBoxExterior16UniformAt16 a H m θ rows
  · exact rootBoxExterior16UniformAt17 a H m θ rows
  · exact rootBoxExterior16UniformAt18 a H m θ rows
  · exact rootBoxExterior16UniformAt19 a H m θ rows
  · exact rootBoxExterior16UniformAt20 a H m θ rows
  · exact rootBoxExterior16UniformAt21 a H m θ rows
  · exact rootBoxExterior16UniformAt22 a H m θ rows
  · exact rootBoxExterior16UniformAt23 a H m θ rows
  · exact rootBoxExterior16UniformAt24 a H m θ rows
  · exact rootBoxExterior16UniformAt25 a H m θ rows
  · exact rootBoxExterior16UniformAt26 a H m θ rows
  · exact rootBoxExterior16UniformAt27 a H m θ rows
  · exact rootBoxExterior16UniformAt28 a H m θ rows
  · exact rootBoxExterior16UniformAt29 a H m θ rows
  · exact rootBoxExterior16UniformAt30 a H m θ rows
  · exact rootBoxExterior16UniformAt31 a H m θ rows
  · exact rootBoxExterior16UniformAt32 a H m θ rows
  · exact rootBoxExterior16UniformAt33 a H m θ rows
  · exact rootBoxExterior16UniformAt34 a H m θ rows
  · exact rootBoxExterior16UniformAt35 a H m θ rows
  · exact rootBoxExterior16UniformAt36 a H m θ rows
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior16Uniform
