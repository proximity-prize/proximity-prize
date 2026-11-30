import ProximityPrize.SubmissionBinaryLower.BetaKernelPureNative
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableLift
set_option Elab.async false

-- merged module BetaKernelPureNativeTable
section Merged_BetaKernelPureNativeTable
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureSquare
open B6407IntFarkas B6407Table4Common B6407Table4K
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

attribute [local irreducible] pointB
def tableSlot (i : Fin 49) : ℕ := 14 + i.val
theorem tableSlot_injective : Function.Injective tableSlot := by
  intro i j h
  apply Fin.ext
  unfold tableSlot at h
  omega
theorem tableSlot_nonzero (i : Fin 49) : tableSlot i ≠ 0 := by
  unfold tableSlot
  omega
noncomputable def withTableB {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (x : ℕ → ℚ) : ℕ → ℚ := overlay tableSlot (pointB S K) x
theorem withTableB_coord {D : KerD45Data} (S : KerD45Syzygy D) (K : KerD45KData S) (x : ℕ → ℚ) (i : Fin 49) :
    withTableB S K x (tableSlot i) = pointB S K i :=
  overlay_slot tableSlot tableSlot_injective tableSlot_nonzero (pointB S K) x i

def realizedIndex (row : Fin 9) : ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8] row

private theorem check0 : checkLift tableSlot bRow0 (sourceRow BetaKernel.pureSquare.rows 0) 8388608 1 = true := by decide +kernel
private theorem check1 : checkLift tableSlot bRow2 (sourceRow BetaKernel.pureSquare.rows 1) 8388608 1 = true := by decide +kernel
private theorem check2 : checkLift tableSlot bRow9 (sourceRow BetaKernel.pureSquare.rows 2) 8388608 1 = true := by decide +kernel
private theorem check3 : checkLift tableSlot bRow13 (sourceRow BetaKernel.pureSquare.rows 3) 8388608 1 = true := by decide +kernel
private theorem check4 : checkLift tableSlot bRow22 (sourceRow BetaKernel.pureSquare.rows 4) 8388608 1 = true := by decide +kernel
private theorem check5 : checkLift tableSlot (nonnegRow (3 : Fin 49)) (sourceRow BetaKernel.pureSquare.rows 5) 1 1 = true := by decide +kernel
private theorem check6 : checkLift tableSlot (nonnegRow (5 : Fin 49)) (sourceRow BetaKernel.pureSquare.rows 6) 1 1 = true := by decide +kernel
private theorem check7 : checkLift tableSlot (nonnegRow (11 : Fin 49)) (sourceRow BetaKernel.pureSquare.rows 7) 1 1 = true := by decide +kernel
private theorem check8 : checkLift tableSlot (nonnegRow (28 : Fin 49)) (sourceRow BetaKernel.pureSquare.rows 8) 1 1 = true := by decide +kernel

theorem realizedB (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (nn : ∀ i, 0 ≤ y i) (sat : ∀ row ∈ bRows, RowSatLe y row) (row : Fin 9) :
    BetaKernel.pureSquare.Holds (overlay tableSlot y x) (realizedIndex row) := by
  have slot := overlay_slot tableSlot tableSlot_injective tableSlot_nonzero y x
  have zero := overlay_zero tableSlot y x
  fin_cases row
  · change (sourceRow BetaKernel.pureSquare.rows 0).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow0 _ 8388608 1 check0 y _ zero slot (sat bRow0 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureSquare.rows 1).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow2 _ 8388608 1 check1 y _ zero slot (sat bRow2 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureSquare.rows 2).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow9 _ 8388608 1 check2 y _ zero slot (sat bRow9 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureSquare.rows 3).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow13 _ 8388608 1 check3 y _ zero slot (sat bRow13 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureSquare.rows 4).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow22 _ 8388608 1 check4 y _ zero slot (sat bRow22 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureSquare.rows 5).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (3 : Fin 49)) _ 1 1 check5 y _ zero slot (nonnegRow_sat _ 3 (nn 3))
  · change (sourceRow BetaKernel.pureSquare.rows 6).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (5 : Fin 49)) _ 1 1 check6 y _ zero slot (nonnegRow_sat _ 5 (nn 5))
  · change (sourceRow BetaKernel.pureSquare.rows 7).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (11 : Fin 49)) _ 1 1 check7 y _ zero slot (nonnegRow_sat _ 11 (nn 11))
  · change (sourceRow BetaKernel.pureSquare.rows 8).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (28 : Fin 49)) _ 1 1 check8 y _ zero slot (nonnegRow_sat _ 28 (nn 28))


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureSquare

end Merged_BetaKernelPureNativeTable

-- merged module BetaKernelPureNativeRows
section Merged_BetaKernelPureNativeRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureSquare
open PureSquareRowTable
set_option maxRecDepth 9200

def Predicate9 (x : ℕ → ℚ) : Prop := ((x 3) = ((2097152 : ℚ) * (x 14)))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.pureSquare.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]

def Predicate10 (x : ℕ → ℚ) : Prop := ((x 4) = ((2097152 : ℚ) * (x 15)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.pureSquare.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]

def Predicate11 (x : ℕ → ℚ) : Prop := ((x 1) = ((1048575 : ℚ) * (x 62)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.pureSquare.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]

def Predicate12 (x : ℕ → ℚ) : Prop := ((((x 1) + ((2097152 : ℚ) * (x 19))) - ((2097152 : ℚ) * ((x 20) + ((3 : ℚ) * (x 21)) + ((5 : ℚ) * (x 22)))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.pureSquare.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]

def Predicate13 (x : ℕ → ℚ) : Prop := ((x 2) ≤ ((2097152 : ℚ) * (x 25)))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.pureSquare.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]

def Predicate14 (x : ℕ → ℚ) : Prop := (((15 : ℚ) * (x 2)) ≤ (((9 : ℚ) * (x 1)) + (-26214370 : ℚ) + ((5 : ℚ) * ((x 1) - (5242874 : ℚ))) + ((10 : ℚ) * ((x 6) + (x 5) + (x 3) + (x 4))) + ((5 : ℚ) * ((((x 1) + ((2097152 : ℚ) * (x 19))) - ((2097152 : ℚ) * ((x 20) + ((3 : ℚ) * (x 21)) + ((5 : ℚ) * (x 22)))) - (1048574 : ℚ)) - ((2097152 : ℚ) * (x 19)))) + ((2097152 : ℚ) * ((-((4 : ℚ) * (x 14))) + (-((4 : ℚ) * (x 15))) + (-((16 : ℚ) * (x 16))) + (-((34 : ℚ) * (x 17))) + ((3 : ℚ) * (x 32)) + ((5 : ℚ) * (x 33)) + ((5 : ℚ) * (x 34)))) + ((4 : ℚ) * (x 3))))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.pureSquare.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]

def Predicate15 (x : ℕ → ℚ) : Prop := ((x 3) ≥ (0 : ℚ))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.pureSquare.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]

def Predicate16 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.pureSquare.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]

def Predicate17 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.pureSquare.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]

def Predicate18 (x : ℕ → ℚ) : Prop := ((x 7) = ((x 3) + (x 4)))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.pureSquare.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]

def Predicate19 (x : ℕ → ℚ) : Prop := ((x 8) = ((x 1) - (5242874 : ℚ)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.pureSquare.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]

def Predicate20 (x : ℕ → ℚ) : Prop := ((((3 : ℚ) * (x 8)) + ((4 : ℚ) * (x 7))) < (1048576 : ℚ))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.pureSquare.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]

def Predicate21 (x : ℕ → ℚ) : Prop := ((((6 : ℚ) * (x 3)) + ((3 : ℚ) * ((x 4) - (x 9)))) ≤ (20999 : ℚ))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.pureSquare.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]

def Predicate22 (x : ℕ → ℚ) : Prop := (((x 9) + ((2 : ℚ) * (x 6)) + ((6 : ℚ) * (x 5))) ≤ (59999 : ℚ))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.pureSquare.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]

def Predicate23 (x : ℕ → ℚ) : Prop := ((x 10) = ((2097152 : ℚ) * (x 25)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.pureSquare.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]

def Predicate24 (x : ℕ → ℚ) : Prop := ((x 11) = ((2097152 : ℚ) * ((x 26) - (1 : ℚ))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.pureSquare.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]

def Predicate25 (x : ℕ → ℚ) : Prop := ((x 12) = ((2097152 : ℚ) * ((((5 : ℚ) / (2 : ℚ)) * (x 23)) + ((-2 : ℚ) * (x 31)) + (x 24) + (x 30))))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.pureSquare.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]

def Predicate26 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 12)) = ((x 10) + (x 11)))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.pureSquare.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]

def Predicate27 (x : ℕ → ℚ) : Prop := ((x 13) = (((2097152 : ℚ) * ((x 30) + (x 27) + ((x 23) / (2 : ℚ)))) - (2097152 : ℚ)))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.pureSquare.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]

def Predicate28 (x : ℕ → ℚ) : Prop := (((3 : ℚ) * (x 10)) ≤ (((10 : ℚ) * (x 13)) + ((9 : ℚ) * (x 7)) + ((4 : ℚ) * (x 3)) + ((-27 : ℚ) * (x 5))))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.pureSquare.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]

def Predicate29 (x : ℕ → ℚ) : Prop := (((1201747786 : ℚ) + ((-(3354 : ℚ)) * (x 3)) + ((-(3354 : ℚ)) * (x 4)) + ((-(3354 : ℚ)) * (x 6)) + ((184 : ℚ) * (x 9)) + ((-(4953 : ℚ)) * (x 2))) < (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.pureSquare.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]

def Predicate30 (x : ℕ → ℚ) : Prop := (((1201747787 : ℚ) + ((-(1 : ℚ)) * (x 8)) + ((-(3354 : ℚ)) * (x 3)) + ((-(3354 : ℚ)) * (x 4)) + ((-(3354 : ℚ)) * (x 6)) + ((184 : ℚ) * (x 9)) + ((-(4952 : ℚ)) * (x 2))) < (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.pureSquare.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]

def Predicate31 (x : ℕ → ℚ) : Prop := (((-(343726864050 : ℚ)) + ((1363823 : ℚ) * (x 8)) + ((3062315 : ℚ) * (x 3)) + ((1531030 : ℚ) * (x 4)) + ((-(1548125 : ℚ)) * (x 5)) + ((19 : ℚ) * (x 6)) + ((1644 : ℚ) * (x 9)) + ((-(169801 : ℚ)) * (x 2))) ≤ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.pureSquare.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
  linarith only [h]

def PriceFailure (x : ℕ → ℚ) : Prop := Predicate29 x ∨ Predicate30 x ∨ Predicate31 x

theorem native_table_complete : ∀ i : Fin 9, i.val ∈ Set.range realizedIndex := by
  intro i
  fin_cases i <;> change ∃ j : Fin 9, realizedIndex j = _ <;> decide +kernel

theorem exclude_of_failure (x : ℕ → ℚ) (hx : x 0=1)
    (common : ∀ i, i<29 → BetaKernel.pureSquare.Holds x i) (failure : PriceFailure x) : False := by
  rcases failure with fail | fail | fail
  · apply BetaKernel.pureSquare.case0.infeasible x hx
    intro i active
    simp [BetaKernel.pureSquare.active0] at active
    rcases active with hi | rfl
    · exact common i hi
    · exact predicate29 x hx fail
  · apply BetaKernel.pureSquare.case1.infeasible x hx
    intro i active
    simp [BetaKernel.pureSquare.active1] at active
    rcases active with hi | rfl
    · exact common i hi
    · exact predicate30 x hx fail
  · apply BetaKernel.pureSquare.case2.infeasible x hx
    intro i active
    simp [BetaKernel.pureSquare.active2] at active
    rcases active with hi | rfl
    · exact common i hi
    · exact predicate31 x hx fail
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureSquare

end Merged_BetaKernelPureNativeRows
