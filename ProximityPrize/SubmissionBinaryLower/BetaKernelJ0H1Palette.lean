import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveRootSets
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open B6407NativePlace

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteH1Uniform : List LevelOneRootColumn :=
  [⟨15, 0, -4⟩, ⟨13, 2, -3⟩, ⟨14, 1, -3⟩, ⟨15, 0, -3⟩, ⟨6, 7, -2⟩, ⟨7, 6, -2⟩, ⟨8, 5, -2⟩, ⟨9, 4, -2⟩, ⟨10, 1, -2⟩, ⟨11, 0, -2⟩, ⟨4, 5, -1⟩, ⟨5, 4, -1⟩, ⟨6, 3, -1⟩, ⟨7, 0, -1⟩, ⟨1, 2, 0⟩, ⟨3, 0, 0⟩, ⟨0, 1, 1⟩, ⟨3, 0, 1⟩, ⟨0, 1, 2⟩, ⟨1, 0, 2⟩, ⟨0, 1, 3⟩, ⟨1, 0, 3⟩, ⟨0, 1, 4⟩, ⟨1, 0, 4⟩]

def rootBoxPaletteT1Uniform : List LevelOneRootColumn :=
  [⟨16, -1, -5⟩, ⟨14, 1, -4⟩, ⟨15, 0, -4⟩, ⟨16, -1, -4⟩, ⟨8, 7, -3⟩, ⟨9, 6, -3⟩, ⟨10, 5, -3⟩, ⟨11, 0, -3⟩, ⟨12, -1, -3⟩, ⟨5, 4, -2⟩, ⟨6, 3, -2⟩, ⟨7, 2, -2⟩, ⟨8, -1, -2⟩, ⟨3, 2, -1⟩, ⟨4, 1, -1⟩, ⟨7, 0, -1⟩, ⟨8, -1, -1⟩, ⟨1, 0, 0⟩, ⟨4, -1, 0⟩, ⟨0, -1, 1⟩, ⟨0, -1, 2⟩, ⟨0, -1, 3⟩, ⟨0, -1, 4⟩]

def rootBoxPaletteB1Uniform : List LevelOneRootColumn :=
  [⟨16, -1, -5⟩, ⟨14, 1, -4⟩, ⟨15, 0, -4⟩, ⟨16, -1, -4⟩, ⟨7, 6, -3⟩, ⟨8, 5, -3⟩, ⟨9, 4, -3⟩, ⟨10, 3, -3⟩, ⟨11, 0, -3⟩, ⟨12, -1, -3⟩, ⟨5, 4, -2⟩, ⟨6, 3, -2⟩, ⟨7, 2, -2⟩, ⟨8, -1, -2⟩, ⟨2, 1, -1⟩, ⟨4, -1, -1⟩, ⟨1, 0, 0⟩, ⟨4, -1, 0⟩, ⟨0, -1, 1⟩, ⟨0, -1, 2⟩, ⟨0, -1, 3⟩, ⟨0, -1, 4⟩]

def rootBoxPaletteExterior1Uniform : List LevelOneRootColumn :=
  [⟨16, 0, -4⟩, ⟨9, 9, -3⟩, ⟨10, 8, -3⟩, ⟨11, 7, -3⟩, ⟨12, 0, -3⟩, ⟨6, 6, -2⟩, ⟨7, 5, -2⟩, ⟨8, 4, -2⟩, ⟨10, 2, -2⟩, ⟨11, 1, -2⟩, ⟨12, 0, -2⟩, ⟨4, 4, -1⟩, ⟨5, 3, -1⟩, ⟨7, 1, -1⟩, ⟨8, 0, -1⟩, ⟨2, 0, 0⟩, ⟨0, 2, 1⟩, ⟨1, 1, 1⟩, ⟨2, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩]

theorem rootBoxDominatesH1Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .H 18 4 1 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteH1Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -10 ≤ ρ := by omega
  have aHi : a ≤ 19 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteH1Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0 ≤ m
    · have p := plane non
      first | omega | (interval_cases a <;> omega)
    · have p := signedPlane (by omega)
      first | omega | (interval_cases a <;> omega)

theorem rootBoxDominatesT1Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .T 18 4 1 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteT1Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -10 ≤ ρ := by omega
  have aHi : a ≤ 19 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteT1Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0 ≤ m
    · have p := plane non
      first | omega | (interval_cases a <;> omega)
    · have p := signedPlane (by omega)
      first | omega | (interval_cases a <;> omega)

theorem rootBoxDominatesB1Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .B 18 4 1 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteB1Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -10 ≤ ρ := by omega
  have aHi : a ≤ 19 := by omega
  have nm : 0 ≤ m := m0 rfl
  interval_cases ρ
  all_goals simp [rootBoxPaletteB1Uniform,dominatesRoot] at ⊢
  all_goals
    have p := plane nm
    first | omega | (interval_cases a <;> omega)

theorem rootBoxDominatesExterior1Uniform (a H ρ m θ : ℤ) (rows : PositiveExteriorRootBox 18 4 1 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteExterior1Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have low : -9 ≤ ρ := by omega
  have aHi : a ≤ 18 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteExterior1Uniform,dominatesRoot] at ⊢
  all_goals first | omega | (interval_cases a <;> omega)

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
