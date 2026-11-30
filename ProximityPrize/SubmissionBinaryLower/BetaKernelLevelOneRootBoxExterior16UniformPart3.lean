import ProximityPrize.SubmissionBinaryLower.BetaKernelLevelOneRootBoxB16UniformPart4
set_option Elab.async false

-- merged module BetaKernelLevelOneRootBoxB16UniformPart5
section Merged_BetaKernelLevelOneRootBoxB16UniformPart5
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxB16UniformAt25 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (0) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (0) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(0:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(0:ℤ)-8*16))≤(a+4+4*(0:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(0:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((15:ℤ) ≤ a ∧ (14:ℤ) ≤ H) ∨ ((17:ℤ) ≤ a ∧ (12:ℤ) ≤ H) ∨ ((19:ℤ) ≤ a ∧ (10:ℤ) ≤ H) ∨ ((21:ℤ) ≤ a ∧ (8:ℤ) ≤ H) ∨ ((23:ℤ) ≤ a ∧ (6:ℤ) ≤ H) ∨ ((25:ℤ) ≤ a ∧ (4:ℤ) ≤ H) ∨ ((27:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((29:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h
  · exact ⟨⟨15,14,0⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨17,12,0⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨19,10,0⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨21,8,0⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨23,6,0⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨25,4,0⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨27,2,0⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨29,0,0⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt26 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (1) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (1) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(1:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(1:ℤ)-8*16))≤(a+4+4*(1:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(1:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((12:ℤ) ≤ a ∧ (11:ℤ) ≤ H) ∨ ((14:ℤ) ≤ a ∧ (9:ℤ) ≤ H) ∨ ((16:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((18:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((20:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((22:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((24:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h
  · exact ⟨⟨12,11,1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨14,9,1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨16,7,1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨18,5,1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨20,3,1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨22,1,1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨24,-1,1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt27 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (2) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (2) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(2:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(2:ℤ)-8*16))≤(a+4+4*(2:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(2:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((11:ℤ) ≤ a ∧ (8:ℤ) ≤ H) ∨ ((13:ℤ) ≤ a ∧ (6:ℤ) ≤ H) ∨ ((15:ℤ) ≤ a ∧ (4:ℤ) ≤ H) ∨ ((17:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((19:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h
  · exact ⟨⟨11,8,2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨13,6,2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨15,4,2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨17,2,2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨19,0,2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt28 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (3) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (3) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(3:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(3:ℤ)-8*16))≤(a+4+4*(3:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(3:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((8:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((10:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((12:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((14:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h
  · exact ⟨⟨8,5,3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨10,3,3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨12,1,3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨14,-1,3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt29 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (4) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (4) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(4:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(4:ℤ)-8*16))≤(a+4+4*(4:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(4:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((5:ℤ) ≤ a ∧ (4:ℤ) ≤ H) ∨ ((7:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((9:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h
  · exact ⟨⟨5,4,4⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨7,2,4⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨9,0,4⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB16UniformPart5

-- merged module BetaKernelLevelOneRootBoxB16UniformPart6
section Merged_BetaKernelLevelOneRootBoxB16UniformPart6
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxB16UniformAt30 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (5) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (5) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(5:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(5:ℤ)-8*16))≤(a+4+4*(5:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(5:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((2:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((4:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h
  · exact ⟨⟨2,1,5⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨4,-1,5⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt31 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (6) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (6) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(6:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(6:ℤ)-8*16))≤(a+4+4*(6:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(6:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((1:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  exact ⟨⟨1,0,6⟩,by simp [rootBoxPaletteB16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxB16UniformAt32 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (7) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (7) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(7:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(7:ℤ)-8*16))≤(a+4+4*(7:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(7:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((0:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  exact ⟨⟨0,-1,7⟩,by simp [rootBoxPaletteB16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxB16UniformAt33 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (8) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (8) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(8:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(8:ℤ)-8*16))≤(a+4+4*(8:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(8:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((1:ℤ) ≤ a ∧ (0:ℤ) ≤ H) ∨ ((48:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h
  · exact ⟨⟨1,0,8⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨48,-1,8⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt34 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (9) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (9) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(9:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(9:ℤ)-8*16))≤(a+4+4*(9:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(9:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((0:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  exact ⟨⟨0,-1,9⟩,by simp [rootBoxPaletteB16Uniform],rfl,arithmetic.1,arithmetic.2⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB16UniformPart6

-- merged module BetaKernelLevelOneRootBoxB16UniformPart7
section Merged_BetaKernelLevelOneRootBoxB16UniformPart7
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxB16UniformAt35 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (10) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (10) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(10:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(10:ℤ)-8*16))≤(a+4+4*(10:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(10:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((1:ℤ) ≤ a ∧ (0:ℤ) ≤ H) ∨ ((44:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h
  · exact ⟨⟨1,0,10⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨44,-1,10⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt36 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (11) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (11) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(11:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(11:ℤ)-8*16))≤(a+4+4*(11:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(11:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((0:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  exact ⟨⟨0,-1,11⟩,by simp [rootBoxPaletteB16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxB16UniformAt37 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (12) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (12) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(12:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(12:ℤ)-8*16))≤(a+4+4*(12:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(12:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((1:ℤ) ≤ a ∧ (0:ℤ) ≤ H) ∨ ((40:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h
  · exact ⟨⟨1,0,12⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨40,-1,12⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB16UniformPart7

-- merged module BetaKernelLevelOneRootBoxB16Uniform
section Merged_BetaKernelLevelOneRootBoxB16Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false
theorem rootBoxDominatesB16Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H ρ c := by
  have upper := rows.upper
  have box := rows.box
  have middle := rows.middle
  have det := rows.determinant
  simp only [NodePole.hFloor, NodePole.gapFloor] at middle det
  have low : -25 ≤ ρ := by omega
  interval_cases ρ
  · exact rootBoxB16UniformAt0 a H m θ rows
  · exact rootBoxB16UniformAt1 a H m θ rows
  · exact rootBoxB16UniformAt2 a H m θ rows
  · exact rootBoxB16UniformAt3 a H m θ rows
  · exact rootBoxB16UniformAt4 a H m θ rows
  · exact rootBoxB16UniformAt5 a H m θ rows
  · exact rootBoxB16UniformAt6 a H m θ rows
  · exact rootBoxB16UniformAt7 a H m θ rows
  · exact rootBoxB16UniformAt8 a H m θ rows
  · exact rootBoxB16UniformAt9 a H m θ rows
  · exact rootBoxB16UniformAt10 a H m θ rows
  · exact rootBoxB16UniformAt11 a H m θ rows
  · exact rootBoxB16UniformAt12 a H m θ rows
  · exact rootBoxB16UniformAt13 a H m θ rows
  · exact rootBoxB16UniformAt14 a H m θ rows
  · exact rootBoxB16UniformAt15 a H m θ rows
  · exact rootBoxB16UniformAt16 a H m θ rows
  · exact rootBoxB16UniformAt17 a H m θ rows
  · exact rootBoxB16UniformAt18 a H m θ rows
  · exact rootBoxB16UniformAt19 a H m θ rows
  · exact rootBoxB16UniformAt20 a H m θ rows
  · exact rootBoxB16UniformAt21 a H m θ rows
  · exact rootBoxB16UniformAt22 a H m θ rows
  · exact rootBoxB16UniformAt23 a H m θ rows
  · exact rootBoxB16UniformAt24 a H m θ rows
  · exact rootBoxB16UniformAt25 a H m θ rows
  · exact rootBoxB16UniformAt26 a H m θ rows
  · exact rootBoxB16UniformAt27 a H m θ rows
  · exact rootBoxB16UniformAt28 a H m θ rows
  · exact rootBoxB16UniformAt29 a H m θ rows
  · exact rootBoxB16UniformAt30 a H m θ rows
  · exact rootBoxB16UniformAt31 a H m θ rows
  · exact rootBoxB16UniformAt32 a H m θ rows
  · exact rootBoxB16UniformAt33 a H m θ rows
  · exact rootBoxB16UniformAt34 a H m θ rows
  · exact rootBoxB16UniformAt35 a H m θ rows
  · exact rootBoxB16UniformAt36 a H m θ rows
  · exact rootBoxB16UniformAt37 a H m θ rows
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB16Uniform

-- merged module BetaKernelLevelOneRootBoxExterior16UniformPart0
section Merged_BetaKernelLevelOneRootBoxExterior16UniformPart0
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false
def rootBoxPaletteExterior16Uniform : List LevelOneRootColumn := [⟨25,23,-3⟩,⟨27,21,-3⟩,⟨29,19,-3⟩,⟨31,17,-3⟩,⟨33,15,-3⟩,⟨35,13,-3⟩,⟨37,11,-3⟩,⟨39,9,-3⟩,⟨41,7,-3⟩,⟨43,5,-3⟩,⟨45,3,-3⟩,⟨47,1,-3⟩,⟨22,20,-2⟩,⟨24,18,-2⟩,⟨26,16,-2⟩,⟨28,14,-2⟩,⟨30,12,-2⟩,⟨32,10,-2⟩,⟨34,8,-2⟩,⟨36,6,-2⟩,⟨38,4,-2⟩,⟨40,2,-2⟩,⟨42,0,-2⟩,⟨19,19,-1⟩,⟨21,17,-1⟩,⟨23,15,-1⟩,⟨25,13,-1⟩,⟨27,11,-1⟩,⟨29,9,-1⟩,⟨31,7,-1⟩,⟨33,5,-1⟩,⟨35,3,-1⟩,⟨37,1,-1⟩,⟨42,0,-1⟩,⟨16,16,0⟩,⟨18,14,0⟩,⟨20,12,0⟩,⟨22,10,0⟩,⟨24,8,0⟩,⟨26,6,0⟩,⟨28,4,0⟩,⟨30,2,0⟩,⟨32,0,0⟩,⟨14,18,1⟩,⟨15,13,1⟩,⟨17,11,1⟩,⟨19,9,1⟩,⟨21,7,1⟩,⟨23,5,1⟩,⟨25,3,1⟩,⟨27,1,1⟩,⟨32,0,1⟩,⟨12,10,2⟩,⟨14,8,2⟩,⟨16,6,2⟩,⟨18,4,2⟩,⟨20,2,2⟩,⟨22,0,2⟩,⟨9,9,3⟩,⟨11,7,3⟩,⟨13,5,3⟩,⟨15,3,3⟩,⟨17,1,3⟩,⟨22,0,3⟩,⟨6,6,4⟩,⟨8,4,4⟩,⟨10,2,4⟩,⟨12,0,4⟩,⟨4,8,5⟩,⟨5,3,5⟩,⟨7,1,5⟩,⟨12,0,5⟩,⟨2,0,6⟩,⟨0,2,7⟩,⟨1,1,7⟩,⟨2,0,7⟩,⟨0,0,8⟩,⟨0,0,9⟩,⟨0,0,10⟩,⟨0,0,11⟩,⟨0,0,12⟩]

theorem rootBoxExterior16UniformAt0 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-24) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-24) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt1 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-23) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-23) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt2 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-22) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-22) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt3 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-21) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-21) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt4 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-20) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-20) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior16UniformPart0

-- merged module BetaKernelLevelOneRootBoxExterior16UniformPart1
section Merged_BetaKernelLevelOneRootBoxExterior16UniformPart1
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxExterior16UniformAt5 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-19) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-19) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt6 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-18) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-18) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt7 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-17) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-17) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt8 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-16) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-16) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt9 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-15) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-15) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior16UniformPart1

-- merged module BetaKernelLevelOneRootBoxExterior16UniformPart2
section Merged_BetaKernelLevelOneRootBoxExterior16UniformPart2
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxExterior16UniformAt10 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-14) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-14) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt11 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-13) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-13) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt12 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-12) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-12) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt13 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-11) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-11) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt14 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-10) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-10) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior16UniformPart2

-- merged module BetaKernelLevelOneRootBoxExterior16UniformPart3
section Merged_BetaKernelLevelOneRootBoxExterior16UniformPart3
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxExterior16UniformAt15 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-9) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-9) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt16 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-8) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-8) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt17 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-7) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-7) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt18 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-6) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-6) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxExterior16UniformAt19 (a H m θ : ℤ) (rows : PositiveExteriorRootBox 48 12 16 a H (-5) m θ) :
    ∃ c ∈ rootBoxPaletteExterior16Uniform, dominatesRoot a H (-5) c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have aHi : a ≤ 48 := by omega
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior16UniformPart3
