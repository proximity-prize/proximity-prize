import ProximityPrize.SubmissionBinaryLower.BetaKernelLevelOneRootBoxB16UniformPart3
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxB16UniformAt20 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-5) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-5) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-5:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-5:ℤ)-8*16))≤(a+4+4*(-5:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-5:ℤ)-8*16) := by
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

theorem rootBoxB16UniformAt21 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-4) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-4) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-4:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-4:ℤ)-8*16))≤(a+4+4*(-4:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-4:ℤ)-8*16) := by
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

theorem rootBoxB16UniformAt22 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-3) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-3) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-3:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-3:ℤ)-8*16))≤(a+4+4*(-3:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-3:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((22:ℤ) ≤ a ∧ (21:ℤ) ≤ H) ∨ ((24:ℤ) ≤ a ∧ (19:ℤ) ≤ H) ∨ ((26:ℤ) ≤ a ∧ (17:ℤ) ≤ H) ∨ ((28:ℤ) ≤ a ∧ (15:ℤ) ≤ H) ∨ ((30:ℤ) ≤ a ∧ (13:ℤ) ≤ H) ∨ ((32:ℤ) ≤ a ∧ (11:ℤ) ≤ H) ∨ ((34:ℤ) ≤ a ∧ (9:ℤ) ≤ H) ∨ ((36:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((38:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((40:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((42:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((44:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨⟨22,21,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨24,19,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨26,17,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨28,15,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨30,13,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨32,11,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨34,9,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨36,7,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨38,5,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨40,3,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨42,1,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨44,-1,-3⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt23 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-2) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-2) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-2:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-2:ℤ)-8*16))≤(a+4+4*(-2:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-2:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((21:ℤ) ≤ a ∧ (18:ℤ) ≤ H) ∨ ((23:ℤ) ≤ a ∧ (16:ℤ) ≤ H) ∨ ((25:ℤ) ≤ a ∧ (14:ℤ) ≤ H) ∨ ((27:ℤ) ≤ a ∧ (12:ℤ) ≤ H) ∨ ((29:ℤ) ≤ a ∧ (10:ℤ) ≤ H) ∨ ((31:ℤ) ≤ a ∧ (8:ℤ) ≤ H) ∨ ((33:ℤ) ≤ a ∧ (6:ℤ) ≤ H) ∨ ((35:ℤ) ≤ a ∧ (4:ℤ) ≤ H) ∨ ((37:ℤ) ≤ a ∧ (2:ℤ) ≤ H) ∨ ((39:ℤ) ≤ a ∧ (0:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h | h | h
  · exact ⟨⟨21,18,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨23,16,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨25,14,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨27,12,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨29,10,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨31,8,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨33,6,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨35,4,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨37,2,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨39,0,-2⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

theorem rootBoxB16UniformAt24 (a H m θ : ℤ) (rows : LevelOneNodeBox .B 48 12 16 a H (-1) m θ) :
    ∃ c ∈ rootBoxPaletteB16Uniform, dominatesRoot a H (-1) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
  have nm : 0≤m := m0 rfl
  have negative : (a+4+4*(-1:ℤ)-8*16)<0 := by omega
  have minBelow : min (a-4*m) (min (1+H-2*m) (a+4+4*(-1:ℤ)-8*16))≤(a+4+4*(-1:ℤ)-8*16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have tie : NodePole.tieMin (a-4*m) (1+H-2*m) (a+4+4*(-1:ℤ)-8*16) := by
    rcases minimum with h | ⟨h,_⟩
    · exact h
    · omega
  clear minimum
  unfold NodePole.tieMin at tie
  have non : 0≤m := by omega
  have p := plane non
  have arithmetic : ((18:ℤ) ≤ a ∧ (15:ℤ) ≤ H) ∨ ((20:ℤ) ≤ a ∧ (13:ℤ) ≤ H) ∨ ((22:ℤ) ≤ a ∧ (11:ℤ) ≤ H) ∨ ((24:ℤ) ≤ a ∧ (9:ℤ) ≤ H) ∨ ((26:ℤ) ≤ a ∧ (7:ℤ) ≤ H) ∨ ((28:ℤ) ≤ a ∧ (5:ℤ) ≤ H) ∨ ((30:ℤ) ≤ a ∧ (3:ℤ) ≤ H) ∨ ((32:ℤ) ≤ a ∧ (1:ℤ) ≤ H) ∨ ((34:ℤ) ≤ a ∧ (-1:ℤ) ≤ H) := by
    first | omega | interval_cases a <;> omega
  rcases arithmetic with h | h | h | h | h | h | h | h | h
  · exact ⟨⟨18,15,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨20,13,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨22,11,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨24,9,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨26,7,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨28,5,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨30,3,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨32,1,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩
  · exact ⟨⟨34,-1,-1⟩,by simp [rootBoxPaletteB16Uniform],rfl,h.1,h.2⟩

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
