import ProximityPrize.SubmissionBinaryLower.BetaKernelLevelOneRootBoxT16UniformPart4
set_option Elab.async false

-- merged module BetaKernelLevelOneRootBoxT16UniformPart5
section Merged_BetaKernelLevelOneRootBoxT16UniformPart5
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxT16UniformAt25 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (0) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (0) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  · exact ⟨⟨15,14,0⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨17,12,0⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨19,10,0⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨21,8,0⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨23,6,0⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨25,4,0⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨27,2,0⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨29,0,0⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩

theorem rootBoxT16UniformAt26 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (1) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (1) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  have arithmetic : ((14:ℤ) ≤ a ∧ (11:ℤ) ≤ H) ∨ ((16:ℤ) ≤ a ∧ (9:ℤ) ≤ H) ∨ ((18:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((20:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((22:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((24:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((26:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h
  · exact ⟨⟨14,11,1⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨16,9,1⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨18,7,1⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨20,5,1⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨22,3,1⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨24,1,1⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨26,-1,1⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩

theorem rootBoxT16UniformAt27 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (2) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (2) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  · exact ⟨⟨11,8,2⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨13,6,2⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨15,4,2⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨17,2,2⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨19,0,2⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩

theorem rootBoxT16UniformAt28 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (3) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (3) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  have arithmetic : ((8:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((10:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((12:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((14:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((16:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h
  · exact ⟨⟨8,7,3⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨10,5,3⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨12,3,3⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨14,1,3⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨16,-1,3⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩

theorem rootBoxT16UniformAt29 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (4) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (4) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  · exact ⟨⟨5,4,4⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨7,2,4⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨9,0,4⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxT16UniformPart5

-- merged module BetaKernelLevelOneRootBoxT16UniformPart6
section Merged_BetaKernelLevelOneRootBoxT16UniformPart6
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxT16UniformAt30 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (5) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (5) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  have arithmetic : ((4:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((6:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h
  · exact ⟨⟨4,1,5⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨6,-1,5⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩

theorem rootBoxT16UniformAt31 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (6) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (6) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  exact ⟨⟨1,0,6⟩,by simp [rootBoxPaletteT16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxT16UniformAt32 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (7) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (7) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  exact ⟨⟨0,-1,7⟩,by simp [rootBoxPaletteT16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxT16UniformAt33 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (8) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (8) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  · exact ⟨⟨1,0,8⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨48,-1,8⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩

theorem rootBoxT16UniformAt34 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (9) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (9) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  exact ⟨⟨0,-1,9⟩,by simp [rootBoxPaletteT16Uniform],rfl,arithmetic.1,arithmetic.2⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxT16UniformPart6

-- merged module BetaKernelLevelOneRootBoxT16UniformPart7
section Merged_BetaKernelLevelOneRootBoxT16UniformPart7
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxT16UniformAt35 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (10) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (10) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  · exact ⟨⟨1,0,10⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨44,-1,10⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩

theorem rootBoxT16UniformAt36 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (11) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (11) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  exact ⟨⟨0,-1,11⟩,by simp [rootBoxPaletteT16Uniform],rfl,arithmetic.1,arithmetic.2⟩

theorem rootBoxT16UniformAt37 (a H m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H (12) m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H (12) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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
  · exact ⟨⟨1,0,12⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨40,-1,12⟩,by simp [rootBoxPaletteT16Uniform],rfl,h.1,h.2⟩
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxT16UniformPart7

-- merged module BetaKernelLevelOneRootBoxT16Uniform
section Merged_BetaKernelLevelOneRootBoxT16Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false
theorem rootBoxDominatesT16Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .T 48 12 16 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteT16Uniform, dominatesRoot a H ρ c := by
  have upper := rows.upper
  have box := rows.box
  have middle := rows.middle
  have det := rows.determinant
  simp only [NodePole.hFloor, NodePole.gapFloor] at middle det
  have low : -25 ≤ ρ := by omega
  interval_cases ρ
  · exact rootBoxT16UniformAt0 a H m θ rows
  · exact rootBoxT16UniformAt1 a H m θ rows
  · exact rootBoxT16UniformAt2 a H m θ rows
  · exact rootBoxT16UniformAt3 a H m θ rows
  · exact rootBoxT16UniformAt4 a H m θ rows
  · exact rootBoxT16UniformAt5 a H m θ rows
  · exact rootBoxT16UniformAt6 a H m θ rows
  · exact rootBoxT16UniformAt7 a H m θ rows
  · exact rootBoxT16UniformAt8 a H m θ rows
  · exact rootBoxT16UniformAt9 a H m θ rows
  · exact rootBoxT16UniformAt10 a H m θ rows
  · exact rootBoxT16UniformAt11 a H m θ rows
  · exact rootBoxT16UniformAt12 a H m θ rows
  · exact rootBoxT16UniformAt13 a H m θ rows
  · exact rootBoxT16UniformAt14 a H m θ rows
  · exact rootBoxT16UniformAt15 a H m θ rows
  · exact rootBoxT16UniformAt16 a H m θ rows
  · exact rootBoxT16UniformAt17 a H m θ rows
  · exact rootBoxT16UniformAt18 a H m θ rows
  · exact rootBoxT16UniformAt19 a H m θ rows
  · exact rootBoxT16UniformAt20 a H m θ rows
  · exact rootBoxT16UniformAt21 a H m θ rows
  · exact rootBoxT16UniformAt22 a H m θ rows
  · exact rootBoxT16UniformAt23 a H m θ rows
  · exact rootBoxT16UniformAt24 a H m θ rows
  · exact rootBoxT16UniformAt25 a H m θ rows
  · exact rootBoxT16UniformAt26 a H m θ rows
  · exact rootBoxT16UniformAt27 a H m θ rows
  · exact rootBoxT16UniformAt28 a H m θ rows
  · exact rootBoxT16UniformAt29 a H m θ rows
  · exact rootBoxT16UniformAt30 a H m θ rows
  · exact rootBoxT16UniformAt31 a H m θ rows
  · exact rootBoxT16UniformAt32 a H m θ rows
  · exact rootBoxT16UniformAt33 a H m θ rows
  · exact rootBoxT16UniformAt34 a H m θ rows
  · exact rootBoxT16UniformAt35 a H m θ rows
  · exact rootBoxT16UniformAt36 a H m θ rows
  · exact rootBoxT16UniformAt37 a H m θ rows
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxT16Uniform

-- merged module BetaKernelLevelOneRootBoxB16UniformPart0
section Merged_BetaKernelLevelOneRootBoxB16UniformPart0
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false
def rootBoxPaletteB16Uniform : List LevelOneRootColumn := [⟨22,21,-3⟩,⟨24,19,-3⟩,⟨26,17,-3⟩,⟨28,15,-3⟩,⟨30,13,-3⟩,⟨32,11,-3⟩,⟨34,9,-3⟩,⟨36,7,-3⟩,⟨38,5,-3⟩,⟨40,3,-3⟩,⟨42,1,-3⟩,⟨44,-1,-3⟩,⟨21,18,-2⟩,⟨23,16,-2⟩,⟨25,14,-2⟩,⟨27,12,-2⟩,⟨29,10,-2⟩,⟨31,8,-2⟩,⟨33,6,-2⟩,⟨35,4,-2⟩,⟨37,2,-2⟩,⟨39,0,-2⟩,⟨18,15,-1⟩,⟨20,13,-1⟩,⟨22,11,-1⟩,⟨24,9,-1⟩,⟨26,7,-1⟩,⟨28,5,-1⟩,⟨30,3,-1⟩,⟨32,1,-1⟩,⟨34,-1,-1⟩,⟨15,14,0⟩,⟨17,12,0⟩,⟨19,10,0⟩,⟨21,8,0⟩,⟨23,6,0⟩,⟨25,4,0⟩,⟨27,2,0⟩,⟨29,0,0⟩,⟨12,11,1⟩,⟨14,9,1⟩,⟨16,7,1⟩,⟨18,5,1⟩,⟨20,3,1⟩,⟨22,1,1⟩,⟨24,-1,1⟩,⟨11,8,2⟩,⟨13,6,2⟩,⟨15,4,2⟩,⟨17,2,2⟩,⟨19,0,2⟩,⟨8,5,3⟩,⟨10,3,3⟩,⟨12,1,3⟩,⟨14,-1,3⟩,⟨5,4,4⟩,⟨7,2,4⟩,⟨9,0,4⟩,⟨2,1,5⟩,⟨4,-1,5⟩,⟨1,0,6⟩,⟨0,-1,7⟩,⟨1,0,8⟩,⟨48,-1,8⟩,⟨0,-1,9⟩,⟨1,0,10⟩,⟨44,-1,10⟩,⟨0,-1,11⟩,⟨1,0,12⟩,⟨40,-1,12⟩]

theorem rootBoxB16UniformAt0 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-25) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-25) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-25:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-25:ℤ)-8*16))≤(a+4+4*(-25:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-25:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt1 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-24) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-24) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-24:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-24:ℤ)-8*16))≤(a+4+4*(-24:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-24:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt2 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-23) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-23) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-23:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-23:ℤ)-8*16))≤(a+4+4*(-23:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-23:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt3 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-22) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-22) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-22:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-22:ℤ)-8*16))≤(a+4+4*(-22:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-22:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt4 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-21) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-21) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-21:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-21:ℤ)-8*16))≤(a+4+4*(-21:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-21:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB16UniformPart0

-- merged module BetaKernelLevelOneRootBoxB16UniformPart1
section Merged_BetaKernelLevelOneRootBoxB16UniformPart1
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxB16UniformAt5 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-20) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-20) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-20:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-20:ℤ)-8*16))≤(a+4+4*(-20:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-20:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt6 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-19) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-19) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-19:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-19:ℤ)-8*16))≤(a+4+4*(-19:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-19:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt7 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-18) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-18) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-18:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-18:ℤ)-8*16))≤(a+4+4*(-18:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-18:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt8 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-17) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-17) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-17:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-17:ℤ)-8*16))≤(a+4+4*(-17:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-17:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt9 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-16) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-16) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-16:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-16:ℤ)-8*16))≤(a+4+4*(-16:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-16:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB16UniformPart1

-- merged module BetaKernelLevelOneRootBoxB16UniformPart2
section Merged_BetaKernelLevelOneRootBoxB16UniformPart2
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxB16UniformAt10 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-15) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-15) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-15:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-15:ℤ)-8*16))≤(a+4+4*(-15:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-15:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt11 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-14) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-14) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-14:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-14:ℤ)-8*16))≤(a+4+4*(-14:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-14:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt12 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-13) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-13) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-13:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-13:ℤ)-8*16))≤(a+4+4*(-13:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-13:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt13 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-12) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-12) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-12:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-12:ℤ)-8*16))≤(a+4+4*(-12:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-12:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt14 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-11) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-11) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-11:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-11:ℤ)-8*16))≤(a+4+4*(-11:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-11:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB16UniformPart2

-- merged module BetaKernelLevelOneRootBoxB16UniformPart3
section Merged_BetaKernelLevelOneRootBoxB16UniformPart3
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxB16UniformAt15 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-10) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-10) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-10:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-10:ℤ)-8*16))≤(a+4+4*(-10:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-10:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt16 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-9) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-9) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-9:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-9:ℤ)-8*16))≤(a+4+4*(-9:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-9:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt17 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-8) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-8) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-8:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-8:ℤ)-8*16))≤(a+4+4*(-8:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-8:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt18 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-7) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-7) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-7:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-7:ℤ)-8*16))≤(a+4+4*(-7:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-7:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

theorem rootBoxB16UniformAt19 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-6) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-6) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-6:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-6:ℤ)-8*16))≤(a+4+4*(-6:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-6:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : False := by
    first | omega | interval_cases a <;> omega
  exact arithmetic.elim

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB16UniformPart3
