import ProximityPrize.SubmissionBinaryLower.BetaKernelJ0NodeTotals
set_option Elab.async false

-- merged module BetaKernelLevelOneNodeBoxes
section Merged_BetaKernelLevelOneNodeBoxes
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

open B6407NativePlace

set_option maxRecDepth 5000

/-- The local integer constraints for the bounded original numerator-root
columns. The pole parameter m remains signed and unbounded here. -/
structure LevelOneNodeBox (kind : NodePole.Kind) (width poleCap τ a H ρ m θ : ℤ) : Prop where
  leading : 0≤a
  middle : NodePole.hFloor kind≤H
  box : a+H≤width
  upper : ρ≤poleCap
  determinant : NodePole.gapFloor kind≤a+2*ρ
  wronskian : 2*θ=a+H-1+8*τ
  plane : 0≤m → m≤2*(a+2*ρ)+2-(NodePole.orders kind).1
  signedPlane : m<0 → m+(NodePole.orders kind).1≤2*(a+2*ρ+1) ∨ θ-m≤a+2*ρ+1
  middleWronskian : 5*m+(NodePole.orders kind).2.2≤2*θ
  leadingParity : (a-m)%2=1 → 0≤a-m-1
  middleParity : (1+H-m)%2=1 → NodePole.secondOrderFloor kind≤H-m
  minimum :
    let A := a-4*m
    let B := 1+H-2*m
    let C := a+4+4*ρ-8*τ
    let u := min A (min B C)
    NodePole.tieMin A B C ∨
      ((NodePole.orders kind).1≤u ∧ ((u-m)%2=0 ∨ (NodePole.orders kind).2.1≤u-m-1))
  zeroPlane : kind=NodePole.Kind.B → 0≤m

private theorem kind_orders (k : ℕ) :
    (NodePole.orders (nodeKind k)).1=betaContactConstant k ∧
    (NodePole.orders (nodeKind k)).2.1=(betaDerivativeConstant k:ℤ) ∧
    (NodePole.orders (nodeKind k)).2.2=betaWronskianConstant k := by
  rcases k with _ | (_ | _) <;> exact ⟨rfl,rfl,rfl⟩

private theorem minimum_split (A B C : ℤ) :
    NodePole.tieMin A B C ∨ betaUniqueMinimum (min A (min B C)) A B C := by
  unfold NodePole.tieMin betaUniqueMinimum
  by_cases a : A≤min B C
  · rw [min_eq_left a]
    have b := le_min_iff.mp a
    by_cases x : A=B
    · exact Or.inl (Or.inl ⟨x,b.2⟩)
    by_cases y : A=C
    · exact Or.inl (Or.inr (Or.inl ⟨y,b.1⟩))
    exact Or.inr (Or.inl ⟨rfl,by omega,by omega⟩)
  · rw [min_eq_right (by omega : min B C≤A)]
    by_cases b : B≤C
    · rw [min_eq_left b]
      by_cases e : B=C
      · exact Or.inl (Or.inr (Or.inr ⟨e,by omega⟩))
      exact Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega⟩))
    · rw [min_eq_right (by omega : C≤B)]
      exact Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))

theorem levelOneNodeBox_of_native {k : ℕ} {a H ρ τ y θ γ m width poleCap : ℤ}
    (row : BetaNodeOrders k a H ρ τ y θ γ m) (positive : 0<τ)
    (aH : a+H≤width) (rHi : ρ≤poleCap) (m0 : k=0 → 0≤m) :
    LevelOneNodeBox (nodeKind k) width poleCap τ a H ρ m θ := by
  have kinds := kind_orders k
  have det := row.determinant_order
  have nh := row.middle_lower
  refine ⟨row.leading_nonnegative,?_,aH,rHi,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rcases k with _ | (_ | k)
    · exact nh
    · exact nh
    · exact row.middle_high (by omega)
  · rcases k with _ | (_ | k)
    · have e := row.determinant_low
      change (-1:ℤ)≤a+2*ρ
      omega
    · have e := row.determinant_regular_high (by decide)
      change 0≤a+2*ρ
      omega
    · have e := row.determinant_regular_high (by omega)
      change 0≤a+2*ρ
      omega
  · have e := row.wronskian_order
    rw [row.source_order,if_pos positive] at e
    exact e
  · intro non
    rw [kinds.1]
    have e := row.plane_pole non
    omega
  · intro neg
    rw [kinds.1]
    have e := row.signed_plane_contact
    rcases min_le_iff.mp e with a | b
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rw [kinds.2.2]
    exact row.middle_wronskian_contact
  · intro odd
    by_contra! lt
    have e := row.leading_parity (by omega)
    omega
  · intro odd
    rcases k with _ | (_ | k)
    · have notNeg : ¬1+H-m<0 := fun h => by have e := row.middle_parity h; omega
      change 0≤H-m
      omega
    · have notNeg : ¬1+H-m<0 := fun h => by have e := row.middle_parity h; omega
      change 0≤H-m
      omega
    · exact row.middle_high_odd_contact (by omega) odd
  · dsimp only
    rcases minimum_split (a-4*m) (1+H-2*m) (a+4+4*ρ-8*τ) with tie | mn
    · exact Or.inl tie
    · have y1 : y=1 := by rw [row.source_order,if_pos positive]
      have e := row.unique_minimum_contact _ (by
        rw [y1]
        convert mn using 1 <;> ring)
      rw [kinds.1,kinds.2.1]
      refine Or.inr ⟨e.1,?_⟩
      by_cases parity : (min (a-4*m) (min (1+H-2*m) (a+4+4*ρ-8*τ))-m)%2=0
      · exact Or.inl parity
      · exact Or.inr (e.2 (by omega))
  · intro isB
    apply m0
    rcases k with _ | (_ | _)
    · rfl
    · cases isB
    · cases isB


structure PositiveExteriorRootBox (width poleCap τ a H ρ m θ : ℤ) : Prop where
  leading : 0≤a
  middle : 0≤H
  box : a+H≤width
  upper : ρ≤poleCap
  determinant : 0≤a+2*ρ
  wronskian : 2*θ=a+H+8*τ
  pole_nonnegative : 0≤m
  plane : m≤2*(a+2*ρ)
  middleWronskian : 5*m≤2*θ
  leadingParity : a<m → (a-m)%2=0
  middleParity : H<m → (H-m)%2=0
  minimum : 2*τ-ρ≤m ∨ 8*τ+H-a-4*ρ≤2*m ∨ 8*τ≤a+4*ρ

theorem positiveExteriorRootBox_of_native {a H ρ τ y θ γ m width poleCap : ℤ}
    (row : BetaExteriorOrders a H ρ τ y θ γ m) (positive : 0<τ)
    (aH : a+H≤width) (rHi : ρ≤poleCap) :
    PositiveExteriorRootBox width poleCap τ a H ρ m θ := by
  have src := row.source_unit_at_denominator_root positive
  have det := row.determinant_order
  have wr := row.wronskian_order
  have pl := row.plane_pole
  have alt := row.minimum_alternative
  rw [src,sub_zero] at wr
  rw [src,sub_zero,add_zero] at alt
  exact ⟨row.leading_nonnegative,row.middle_nonnegative,aH,rHi,
    det ▸ row.determinant_regular,wr,row.pole_nonnegative,det ▸ pl,row.middle_wronskian_contact,
    row.leading_parity,row.middle_parity,alt⟩


end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneNodeBoxes

-- merged module BetaKernelLevelOneRootBoxH2Uniform
section Merged_BetaKernelLevelOneRootBoxH2Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

structure LevelOneRootColumn where
  leading : ℤ
  middle : ℤ
  order : ℤ

def dominatesRoot (a H ρ : ℤ) (c : LevelOneRootColumn) : Prop :=
  c.order = ρ ∧ c.leading ≤ a ∧ c.middle ≤ H

def rootBoxPaletteH2Uniform : List LevelOneRootColumn := [⟨19,0,-4⟩,⟨15,0,-3⟩,⟨7,8,-2⟩,⟨8,7,-2⟩,⟨9,6,-2⟩,⟨11,4,-2⟩,⟨13,2,-2⟩,⟨14,1,-2⟩,⟨15,0,-2⟩,⟨5,6,-1⟩,⟨6,5,-1⟩,⟨8,3,-1⟩,⟨10,1,-1⟩,⟨11,0,-1⟩,⟨3,2,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨7,0,1⟩,⟨1,0,2⟩,⟨0,1,3⟩,⟨3,0,3⟩,⟨0,1,4⟩,⟨1,0,4⟩,⟨0,1,5⟩,⟨1,0,5⟩]
theorem rootBoxDominatesH2Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .H 20 5 2 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteH2Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -11 ≤ ρ := by omega
  have aHi : a≤21 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteH2Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxH2Uniform

-- merged module BetaKernelLevelOneRootBoxT2Uniform
section Merged_BetaKernelLevelOneRootBoxT2Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteT2Uniform : List LevelOneRootColumn := [⟨20,-1,-5⟩,⟨18,1,-4⟩,⟨19,0,-4⟩,⟨20,-1,-4⟩,⟨9,8,-3⟩,⟨10,7,-3⟩,⟨11,6,-3⟩,⟨12,5,-3⟩,⟨14,3,-3⟩,⟨15,0,-3⟩,⟨16,-1,-3⟩,⟨6,5,-2⟩,⟨7,4,-2⟩,⟨9,2,-2⟩,⟨11,0,-2⟩,⟨12,-1,-2⟩,⟨4,3,-1⟩,⟨6,1,-1⟩,⟨8,-1,-1⟩,⟨1,0,0⟩,⟨8,-1,0⟩,⟨0,-1,1⟩,⟨1,0,2⟩,⟨4,-1,2⟩,⟨0,-1,3⟩,⟨0,-1,4⟩,⟨0,-1,5⟩]
theorem rootBoxDominatesT2Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .T 20 5 2 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteT2Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -11 ≤ ρ := by omega
  have aHi : a≤21 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteT2Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxT2Uniform

-- merged module BetaKernelLevelOneRootBoxB2Uniform
section Merged_BetaKernelLevelOneRootBoxB2Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteB2Uniform : List LevelOneRootColumn := [⟨20,-1,-5⟩,⟨16,-1,-4⟩,⟨8,7,-3⟩,⟨9,6,-3⟩,⟨10,5,-3⟩,⟨12,3,-3⟩,⟨14,1,-3⟩,⟨15,0,-3⟩,⟨16,-1,-3⟩,⟨6,5,-2⟩,⟨7,4,-2⟩,⟨9,2,-2⟩,⟨11,0,-2⟩,⟨12,-1,-2⟩,⟨4,1,-1⟩,⟨6,-1,-1⟩,⟨1,0,0⟩,⟨8,-1,0⟩,⟨0,-1,1⟩,⟨1,0,2⟩,⟨4,-1,2⟩,⟨0,-1,3⟩,⟨0,-1,4⟩,⟨0,-1,5⟩]
theorem rootBoxDominatesB2Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .B 20 5 2 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteB2Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -11 ≤ ρ := by omega
  have aHi : a≤21 := by omega
  have nm : 0≤m := m0 rfl
  interval_cases ρ
  all_goals simp [rootBoxPaletteB2Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB2Uniform

-- merged module BetaKernelLevelOneRootBoxExterior2Uniform
section Merged_BetaKernelLevelOneRootBoxExterior2Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteExterior2Uniform : List LevelOneRootColumn := [⟨19,1,-4⟩,⟨20,0,-4⟩,⟨10,10,-3⟩,⟨11,9,-3⟩,⟨12,8,-3⟩,⟨13,7,-3⟩,⟨15,5,-3⟩,⟨16,0,-3⟩,⟨7,7,-2⟩,⟨8,6,-2⟩,⟨10,4,-2⟩,⟨12,2,-2⟩,⟨14,0,-2⟩,⟨5,5,-1⟩,⟨7,3,-1⟩,⟨9,1,-1⟩,⟨12,0,-1⟩,⟨2,4,0⟩,⟨4,0,0⟩,⟨0,4,1⟩,⟨1,1,1⟩,⟨4,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,0,4⟩,⟨0,0,5⟩,⟨2,2,0⟩]
theorem rootBoxDominatesExterior2Uniform (a H ρ m θ : ℤ) (rows : PositiveExteriorRootBox 20 5 2 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteExterior2Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have low : -10 ≤ ρ := by omega
  have aHi : a≤20 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteExterior2Uniform,dominatesRoot] at ⊢
  all_goals first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior2Uniform

-- merged module BetaKernelLevelOneRootBoxH4Uniform
section Merged_BetaKernelLevelOneRootBoxH4Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteH4Uniform : List LevelOneRootColumn := [⟨23,0,-3⟩,⟨9,10,-2⟩,⟨11,8,-2⟩,⟨13,6,-2⟩,⟨15,4,-2⟩,⟨17,2,-2⟩,⟨19,0,-2⟩,⟨8,7,-1⟩,⟨10,5,-1⟩,⟨12,3,-1⟩,⟨14,1,-1⟩,⟨19,0,-1⟩,⟨5,4,0⟩,⟨7,2,0⟩,⟨9,0,0⟩,⟨2,3,1⟩,⟨4,1,1⟩,⟨15,0,1⟩,⟨1,0,2⟩,⟨0,1,3⟩,⟨11,0,3⟩,⟨1,0,4⟩,⟨0,1,5⟩,⟨7,0,5⟩,⟨1,0,6⟩]
theorem rootBoxDominatesH4Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .H 24 6 4 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteH4Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -13 ≤ ρ := by omega
  have aHi : a≤25 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteH4Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxH4Uniform

-- merged module BetaKernelLevelOneRootBoxT4Uniform
section Merged_BetaKernelLevelOneRootBoxT4Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteT4Uniform : List LevelOneRootColumn := [⟨24,-1,-4⟩,⟨11,10,-3⟩,⟨12,9,-3⟩,⟨14,7,-3⟩,⟨16,5,-3⟩,⟨18,3,-3⟩,⟨20,1,-3⟩,⟨23,0,-3⟩,⟨24,-1,-3⟩,⟨9,6,-2⟩,⟨11,4,-2⟩,⟨13,2,-2⟩,⟨15,0,-2⟩,⟨20,-1,-2⟩,⟨6,5,-1⟩,⟨8,3,-1⟩,⟨10,1,-1⟩,⟨12,-1,-1⟩,⟨3,2,0⟩,⟨5,0,0⟩,⟨16,-1,0⟩,⟨2,-1,1⟩,⟨1,0,2⟩,⟨12,-1,2⟩,⟨0,-1,3⟩,⟨1,0,4⟩,⟨8,-1,4⟩,⟨0,-1,5⟩,⟨1,0,6⟩,⟨4,-1,6⟩]
theorem rootBoxDominatesT4Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .T 24 6 4 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteT4Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -13 ≤ ρ := by omega
  have aHi : a≤25 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteT4Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxT4Uniform

-- merged module BetaKernelLevelOneRootBoxB4Uniform
section Merged_BetaKernelLevelOneRootBoxB4Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteB4Uniform : List LevelOneRootColumn := [⟨24,-1,-4⟩,⟨10,9,-3⟩,⟨12,7,-3⟩,⟨14,5,-3⟩,⟨16,3,-3⟩,⟨18,1,-3⟩,⟨20,-1,-3⟩,⟨9,6,-2⟩,⟨11,4,-2⟩,⟨13,2,-2⟩,⟨15,0,-2⟩,⟨20,-1,-2⟩,⟨6,3,-1⟩,⟨8,1,-1⟩,⟨10,-1,-1⟩,⟨3,2,0⟩,⟨5,0,0⟩,⟨16,-1,0⟩,⟨0,-1,1⟩,⟨1,0,2⟩,⟨12,-1,2⟩,⟨0,-1,3⟩,⟨1,0,4⟩,⟨8,-1,4⟩,⟨0,-1,5⟩,⟨1,0,6⟩,⟨4,-1,6⟩]
theorem rootBoxDominatesB4Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .B 24 6 4 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteB4Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -13 ≤ ρ := by omega
  have aHi : a≤25 := by omega
  have nm : 0≤m := m0 rfl
  interval_cases ρ
  all_goals simp [rootBoxPaletteB4Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB4Uniform

-- merged module BetaKernelLevelOneRootBoxExterior4Uniform
section Merged_BetaKernelLevelOneRootBoxExterior4Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteExterior4Uniform : List LevelOneRootColumn := [⟨12,12,-3⟩,⟨13,11,-3⟩,⟨15,9,-3⟩,⟨17,7,-3⟩,⟨19,5,-3⟩,⟨21,3,-3⟩,⟨23,1,-3⟩,⟨24,0,-3⟩,⟨10,8,-2⟩,⟨12,6,-2⟩,⟨14,4,-2⟩,⟨16,2,-2⟩,⟨18,0,-2⟩,⟨7,7,-1⟩,⟨9,5,-1⟩,⟨11,3,-1⟩,⟨13,1,-1⟩,⟨18,0,-1⟩,⟨4,4,0⟩,⟨6,2,0⟩,⟨8,0,0⟩,⟨2,6,1⟩,⟨3,1,1⟩,⟨8,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,0,4⟩,⟨0,0,5⟩,⟨0,0,6⟩]
theorem rootBoxDominatesExterior4Uniform (a H ρ m θ : ℤ) (rows : PositiveExteriorRootBox 24 6 4 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteExterior4Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have low : -12 ≤ ρ := by omega
  have aHi : a≤24 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteExterior4Uniform,dominatesRoot] at ⊢
  all_goals first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior4Uniform

-- merged module BetaKernelLevelOneRootBoxH8Uniform
section Merged_BetaKernelLevelOneRootBoxH8Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteH8Uniform : List LevelOneRootColumn := [⟨13,14,-2⟩,⟨15,12,-2⟩,⟨17,10,-2⟩,⟨19,8,-2⟩,⟨21,6,-2⟩,⟨23,4,-2⟩,⟨25,2,-2⟩,⟨27,0,-2⟩,⟨12,11,-1⟩,⟨14,9,-1⟩,⟨16,7,-1⟩,⟨18,5,-1⟩,⟨20,3,-1⟩,⟨22,1,-1⟩,⟨9,8,0⟩,⟨11,6,0⟩,⟨13,4,0⟩,⟨15,2,0⟩,⟨17,0,0⟩,⟨6,7,1⟩,⟨8,5,1⟩,⟨10,3,1⟩,⟨12,1,1⟩,⟨31,0,1⟩,⟨3,4,2⟩,⟨5,2,2⟩,⟨7,0,2⟩,⟨2,1,3⟩,⟨27,0,3⟩,⟨1,0,4⟩,⟨0,1,5⟩,⟨23,0,5⟩,⟨1,0,6⟩,⟨0,1,7⟩,⟨19,0,7⟩,⟨1,0,8⟩]
theorem rootBoxDominatesH8Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .H 32 8 8 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteH8Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -17 ≤ ρ := by omega
  have aHi : a≤33 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteH8Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxH8Uniform

-- merged module BetaKernelLevelOneRootBoxT8Uniform
section Merged_BetaKernelLevelOneRootBoxT8Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteT8Uniform : List LevelOneRootColumn := [⟨16,13,-3⟩,⟨18,11,-3⟩,⟨20,9,-3⟩,⟨22,7,-3⟩,⟨24,5,-3⟩,⟨26,3,-3⟩,⟨28,1,-3⟩,⟨30,-1,-3⟩,⟨13,10,-2⟩,⟨15,8,-2⟩,⟨17,6,-2⟩,⟨19,4,-2⟩,⟨21,2,-2⟩,⟨23,0,-2⟩,⟨10,9,-1⟩,⟨12,7,-1⟩,⟨14,5,-1⟩,⟨16,3,-1⟩,⟨18,1,-1⟩,⟨20,-1,-1⟩,⟨7,6,0⟩,⟨9,4,0⟩,⟨11,2,0⟩,⟨13,0,0⟩,⟨32,-1,0⟩,⟨6,3,1⟩,⟨8,1,1⟩,⟨10,-1,1⟩,⟨3,0,2⟩,⟨28,-1,2⟩,⟨0,-1,3⟩,⟨1,0,4⟩,⟨24,-1,4⟩,⟨0,-1,5⟩,⟨1,0,6⟩,⟨20,-1,6⟩,⟨0,-1,7⟩,⟨1,0,8⟩,⟨16,-1,8⟩]
theorem rootBoxDominatesT8Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .T 32 8 8 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteT8Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -17 ≤ ρ := by omega
  have aHi : a≤33 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteT8Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxT8Uniform

-- merged module BetaKernelLevelOneRootBoxB8Uniform
section Merged_BetaKernelLevelOneRootBoxB8Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteB8Uniform : List LevelOneRootColumn := [⟨14,13,-3⟩,⟨16,11,-3⟩,⟨18,9,-3⟩,⟨20,7,-3⟩,⟨22,5,-3⟩,⟨24,3,-3⟩,⟨26,1,-3⟩,⟨28,-1,-3⟩,⟨13,10,-2⟩,⟨15,8,-2⟩,⟨17,6,-2⟩,⟨19,4,-2⟩,⟨21,2,-2⟩,⟨23,0,-2⟩,⟨10,7,-1⟩,⟨12,5,-1⟩,⟨14,3,-1⟩,⟨16,1,-1⟩,⟨18,-1,-1⟩,⟨7,6,0⟩,⟨9,4,0⟩,⟨11,2,0⟩,⟨13,0,0⟩,⟨32,-1,0⟩,⟨4,3,1⟩,⟨6,1,1⟩,⟨8,-1,1⟩,⟨3,0,2⟩,⟨28,-1,2⟩,⟨0,-1,3⟩,⟨1,0,4⟩,⟨24,-1,4⟩,⟨0,-1,5⟩,⟨1,0,6⟩,⟨20,-1,6⟩,⟨0,-1,7⟩,⟨1,0,8⟩,⟨16,-1,8⟩]
theorem rootBoxDominatesB8Uniform (a H ρ m θ : ℤ) (rows : LevelOneNodeBox .B 32 8 8 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteB8Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have lo : -17 ≤ ρ := by omega
  have aHi : a≤33 := by omega
  have nm : 0≤m := m0 rfl
  interval_cases ρ
  all_goals simp [rootBoxPaletteB8Uniform,dominatesRoot] at ⊢
  all_goals
    by_cases non : 0≤m
    · have p := plane non
      first | omega | interval_cases a <;> omega
    · have p := signedPlane (by omega)
      first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxB8Uniform

-- merged module BetaKernelLevelOneRootBoxExterior8Uniform
section Merged_BetaKernelLevelOneRootBoxExterior8Uniform
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

def rootBoxPaletteExterior8Uniform : List LevelOneRootColumn := [⟨17,15,-3⟩,⟨19,13,-3⟩,⟨21,11,-3⟩,⟨23,9,-3⟩,⟨25,7,-3⟩,⟨27,5,-3⟩,⟨29,3,-3⟩,⟨31,1,-3⟩,⟨14,12,-2⟩,⟨16,10,-2⟩,⟨18,8,-2⟩,⟨20,6,-2⟩,⟨22,4,-2⟩,⟨24,2,-2⟩,⟨26,0,-2⟩,⟨11,11,-1⟩,⟨13,9,-1⟩,⟨15,7,-1⟩,⟨17,5,-1⟩,⟨19,3,-1⟩,⟨21,1,-1⟩,⟨26,0,-1⟩,⟨8,8,0⟩,⟨10,6,0⟩,⟨12,4,0⟩,⟨14,2,0⟩,⟨16,0,0⟩,⟨6,10,1⟩,⟨7,5,1⟩,⟨9,3,1⟩,⟨11,1,1⟩,⟨16,0,1⟩,⟨4,2,2⟩,⟨6,0,2⟩,⟨1,1,3⟩,⟨6,0,3⟩,⟨0,0,4⟩,⟨0,0,5⟩,⟨0,0,6⟩,⟨0,0,7⟩,⟨0,0,8⟩]
theorem rootBoxDominatesExterior8Uniform (a H ρ m θ : ℤ) (rows : PositiveExteriorRootBox 32 8 8 a H ρ m θ) :
    ∃ c ∈ rootBoxPaletteExterior8Uniform, dominatesRoot a H ρ c := by
  obtain ⟨a0,H0,box,upper,det,wr,m0,plane,wrPlane,aOdd,bOdd,minimum⟩ := rows
  have low : -16 ≤ ρ := by omega
  have aHi : a≤32 := by omega
  interval_cases ρ
  all_goals simp [rootBoxPaletteExterior8Uniform,dominatesRoot] at ⊢
  all_goals first | omega | interval_cases a <;> omega
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes

end Merged_BetaKernelLevelOneRootBoxExterior8Uniform

-- merged module BetaKernelLevelOneRootBoxH16UniformPart0
section Merged_BetaKernelLevelOneRootBoxH16UniformPart0
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false
def rootBoxPaletteH16Uniform : List LevelOneRootColumn := [⟨21,22,-2⟩,⟨23,20,-2⟩,⟨25,18,-2⟩,⟨27,16,-2⟩,⟨29,14,-2⟩,⟨31,12,-2⟩,⟨33,10,-2⟩,⟨35,8,-2⟩,⟨37,6,-2⟩,⟨39,4,-2⟩,⟨41,2,-2⟩,⟨43,0,-2⟩,⟨20,19,-1⟩,⟨22,17,-1⟩,⟨24,15,-1⟩,⟨26,13,-1⟩,⟨28,11,-1⟩,⟨30,9,-1⟩,⟨32,7,-1⟩,⟨34,5,-1⟩,⟨36,3,-1⟩,⟨38,1,-1⟩,⟨17,16,0⟩,⟨19,14,0⟩,⟨21,12,0⟩,⟨23,10,0⟩,⟨25,8,0⟩,⟨27,6,0⟩,⟨29,4,0⟩,⟨31,2,0⟩,⟨33,0,0⟩,⟨14,15,1⟩,⟨16,13,1⟩,⟨18,11,1⟩,⟨20,9,1⟩,⟨22,7,1⟩,⟨24,5,1⟩,⟨26,3,1⟩,⟨28,1,1⟩,⟨11,12,2⟩,⟨13,10,2⟩,⟨15,8,2⟩,⟨17,6,2⟩,⟨19,4,2⟩,⟨21,2,2⟩,⟨23,0,2⟩,⟨10,9,3⟩,⟨12,7,3⟩,⟨14,5,3⟩,⟨16,3,3⟩,⟨18,1,3⟩,⟨7,6,4⟩,⟨9,4,4⟩,⟨11,2,4⟩,⟨13,0,4⟩,⟨4,5,5⟩,⟨6,3,5⟩,⟨8,1,5⟩,⟨1,2,6⟩,⟨3,0,6⟩,⟨0,1,7⟩,⟨1,0,8⟩,⟨0,1,9⟩,⟨47,0,9⟩,⟨1,0,10⟩,⟨0,1,11⟩,⟨43,0,11⟩,⟨1,0,12⟩]

theorem rootBoxH16UniformAt0 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-25) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-25) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt1 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-24) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-24) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt2 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-23) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-23) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt3 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-22) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-22) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt4 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-21) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-21) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

end Merged_BetaKernelLevelOneRootBoxH16UniformPart0

-- merged module BetaKernelLevelOneRootBoxH16UniformPart1
section Merged_BetaKernelLevelOneRootBoxH16UniformPart1
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxH16UniformAt5 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-20) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-20) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt6 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-19) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-19) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt7 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-18) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-18) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt8 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-17) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-17) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt9 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-16) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-16) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

end Merged_BetaKernelLevelOneRootBoxH16UniformPart1

-- merged module BetaKernelLevelOneRootBoxH16UniformPart2
section Merged_BetaKernelLevelOneRootBoxH16UniformPart2
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxH16UniformAt10 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-15) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-15) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt11 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-14) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-14) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt12 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-13) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-13) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt13 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-12) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-12) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt14 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-11) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-11) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

end Merged_BetaKernelLevelOneRootBoxH16UniformPart2

-- merged module BetaKernelLevelOneRootBoxH16UniformPart3
section Merged_BetaKernelLevelOneRootBoxH16UniformPart3
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open B6407NativePlace
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000

set_option Elab.async false

theorem rootBoxH16UniformAt15 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-10) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-10) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt16 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-9) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-9) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt17 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-8) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-8) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt18 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-7) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-7) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

theorem rootBoxH16UniformAt19 (a H m θ : ℤ) (rows : LevelOneNodeBox .H 48 12 16 a H (-6) m θ) :
    ∃ c ∈ rootBoxPaletteH16Uniform, dominatesRoot a H (-6) c := by
  obtain ⟨a0,H0,box,upper,det,wr,plane,signedPlane,wrPlane,aOdd,bOdd,minimum,m0⟩ := rows
  simp only [NodePole.hFloor,NodePole.gapFloor,NodePole.orders,NodePole.secondOrderFloor,NodePole.tieMin] at H0 det plane signedPlane wrPlane bOdd minimum
  have aHi : a ≤ 49 := by omega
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

end Merged_BetaKernelLevelOneRootBoxH16UniformPart3
