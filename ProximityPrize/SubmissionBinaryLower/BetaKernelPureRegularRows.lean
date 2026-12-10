import ProximityPrize.SubmissionBinaryLower.BetaKernelPureRegular
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableLift
set_option Elab.async false

-- merged module BetaKernelPureRegularTable
section Merged_BetaKernelPureRegularTable
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureRegular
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

private theorem check0 : checkLift tableSlot bRow0 (sourceRow BetaKernel.pureRegular.rows 0) 8388608 1 = true := by decide +kernel
private theorem check1 : checkLift tableSlot bRow2 (sourceRow BetaKernel.pureRegular.rows 1) 8388608 1 = true := by decide +kernel
private theorem check2 : checkLift tableSlot bRow9 (sourceRow BetaKernel.pureRegular.rows 2) 8388608 1 = true := by decide +kernel
private theorem check3 : checkLift tableSlot bRow13 (sourceRow BetaKernel.pureRegular.rows 3) 8388608 1 = true := by decide +kernel
private theorem check4 : checkLift tableSlot bRow22 (sourceRow BetaKernel.pureRegular.rows 4) 8388608 1 = true := by decide +kernel
private theorem check5 : checkLift tableSlot (nonnegRow (3 : Fin 49)) (sourceRow BetaKernel.pureRegular.rows 5) 1 1 = true := by decide +kernel
private theorem check6 : checkLift tableSlot (nonnegRow (5 : Fin 49)) (sourceRow BetaKernel.pureRegular.rows 6) 1 1 = true := by decide +kernel
private theorem check7 : checkLift tableSlot (nonnegRow (11 : Fin 49)) (sourceRow BetaKernel.pureRegular.rows 7) 1 1 = true := by decide +kernel
private theorem check8 : checkLift tableSlot (nonnegRow (28 : Fin 49)) (sourceRow BetaKernel.pureRegular.rows 8) 1 1 = true := by decide +kernel

theorem realizedB (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (nn : ∀ i, 0 ≤ y i) (sat : ∀ row ∈ bRows, RowSatLe y row) (row : Fin 9) :
    BetaKernel.pureRegular.Holds (overlay tableSlot y x) (realizedIndex row) := by
  have slot := overlay_slot tableSlot tableSlot_injective tableSlot_nonzero y x
  have zero := overlay_zero tableSlot y x
  fin_cases row
  · change (sourceRow BetaKernel.pureRegular.rows 0).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow0 _ 8388608 1 check0 y _ zero slot (sat bRow0 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureRegular.rows 1).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow2 _ 8388608 1 check1 y _ zero slot (sat bRow2 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureRegular.rows 2).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow9 _ 8388608 1 check2 y _ zero slot (sat bRow9 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureRegular.rows 3).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow13 _ 8388608 1 check3 y _ zero slot (sat bRow13 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureRegular.rows 4).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow22 _ 8388608 1 check4 y _ zero slot (sat bRow22 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureRegular.rows 5).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (3 : Fin 49)) _ 1 1 check5 y _ zero slot (nonnegRow_sat _ 3 (nn 3))
  · change (sourceRow BetaKernel.pureRegular.rows 6).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (5 : Fin 49)) _ 1 1 check6 y _ zero slot (nonnegRow_sat _ 5 (nn 5))
  · change (sourceRow BetaKernel.pureRegular.rows 7).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (11 : Fin 49)) _ 1 1 check7 y _ zero slot (nonnegRow_sat _ 11 (nn 11))
  · change (sourceRow BetaKernel.pureRegular.rows 8).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (28 : Fin 49)) _ 1 1 check8 y _ zero slot (nonnegRow_sat _ 28 (nn 28))


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureRegular

end Merged_BetaKernelPureRegularTable

-- merged module BetaKernelPureRegularRows
section Merged_BetaKernelPureRegularRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureRegular
open PureRegularRowTable
set_option maxRecDepth 8500
set_option maxHeartbeats 10000000

def Predicate0 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 14)) + ((-(1 : ℚ)) * (x 15)) + ((-(1 : ℚ)) * (x 16)) + ((-(1 : ℚ)) * (x 17))) ≤ (-(1 : ℚ)))

def Predicate1 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 14)) + ((-(1 : ℚ)) * (x 15)) + ((-(1 : ℚ)) * (x 16)) + ((-(1 : ℚ)) * (x 17)) + ((1 : ℚ) * (x 32)) + ((1 : ℚ) * (x 33)) + ((1 : ℚ) * (x 34)) + ((1 : ℚ) * (x 42))) ≤ (0 : ℚ))

def Predicate2 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 16)) + ((1 : ℚ) * (x 33))) ≤ (0 : ℚ))

def Predicate3 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 17)) + ((1 : ℚ) * (x 34))) ≤ (0 : ℚ))

def Predicate4 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(2097152 : ℚ)) * (x 24)) + ((-(1048576 : ℚ)) * (x 25)) + ((1048576 : ℚ) * (x 26)) + ((10485760 : ℚ) * (x 27)) + ((8388608 : ℚ) * (x 30)) + ((4194304 : ℚ) * (x 31)) + ((-(4194304 : ℚ)) * (x 62))) ≤ (-(10485745 : ℚ)))

def Predicate5 (x : ℕ → ℚ) : Prop := ((x 17) ≥ (0 : ℚ))

def Predicate6 (x : ℕ → ℚ) : Prop := ((x 19) ≥ (0 : ℚ))

def Predicate7 (x : ℕ → ℚ) : Prop := ((x 25) ≥ (0 : ℚ))

def Predicate8 (x : ℕ → ℚ) : Prop := ((x 42) ≥ (0 : ℚ))

def Predicate9 (x : ℕ → ℚ) : Prop := ((x 3) = ((2097152 : ℚ) * (x 14)))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.pureRegular.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]

def Predicate10 (x : ℕ → ℚ) : Prop := ((x 4) = ((2097152 : ℚ) * (x 15)))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.pureRegular.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]

def Predicate11 (x : ℕ → ℚ) : Prop := ((x 1) = ((1048575 : ℚ) * (x 62)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.pureRegular.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]

def Predicate12 (x : ℕ → ℚ) : Prop := ((((x 1) + ((2097152 : ℚ) * (x 19))) - ((2097152 : ℚ) * ((x 20) + ((3 : ℚ) * (x 21)) + ((5 : ℚ) * (x 22)))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.pureRegular.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]

def Predicate13 (x : ℕ → ℚ) : Prop := ((x 2) ≤ ((2097152 : ℚ) * (x 25)))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.pureRegular.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]

def Predicate14 (x : ℕ → ℚ) : Prop := (((15 : ℚ) * (x 2)) ≤ (((9 : ℚ) * (x 1)) + (-26214370 : ℚ) + ((5 : ℚ) * ((x 1) - (5242874 : ℚ))) + ((10 : ℚ) * ((x 6) + (x 5) + (x 3) + (x 4))) + ((5 : ℚ) * ((((x 1) + ((2097152 : ℚ) * (x 19))) - ((2097152 : ℚ) * ((x 20) + ((3 : ℚ) * (x 21)) + ((5 : ℚ) * (x 22)))) - (1048574 : ℚ)) - ((2097152 : ℚ) * (x 19)))) + ((2097152 : ℚ) * ((-((4 : ℚ) * (x 14))) + (-((4 : ℚ) * (x 15))) + (-((16 : ℚ) * (x 16))) + (-((34 : ℚ) * (x 17))) + ((3 : ℚ) * (x 32)) + ((5 : ℚ) * (x 33)) + ((5 : ℚ) * (x 34)))) + ((4 : ℚ) * (x 3))))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.pureRegular.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]

def Predicate15 (x : ℕ → ℚ) : Prop := ((x 1) ≥ (5242874 : ℚ))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.pureRegular.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]

def Predicate16 (x : ℕ → ℚ) : Prop := ((x 2) ≤ ((x 1) - (5242874 : ℚ)))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.pureRegular.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]

def Predicate17 (x : ℕ → ℚ) : Prop := ((x 3) ≥ (0 : ℚ))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.pureRegular.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]

def Predicate18 (x : ℕ → ℚ) : Prop := ((x 5) ≥ (0 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.pureRegular.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]

def Predicate19 (x : ℕ → ℚ) : Prop := ((x 6) ≥ (0 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.pureRegular.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]

def Predicate20 (x : ℕ → ℚ) : Prop := (((x 6) + ((3 : ℚ) * (x 5))) ≤ (40659 : ℚ))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.pureRegular.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]

def Predicate21 (x : ℕ → ℚ) : Prop := ((x 7) = ((x 3) + (x 4)))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.pureRegular.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]

def Predicate22 (x : ℕ → ℚ) : Prop := ((x 8) = ((x 1) - (5242874 : ℚ)))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.pureRegular.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]

def Predicate23 (x : ℕ → ℚ) : Prop := ((((3 : ℚ) * (x 8)) + ((4 : ℚ) * (x 7))) < (1048576 : ℚ))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.pureRegular.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]

def Predicate24 (x : ℕ → ℚ) : Prop := ((x 9) = (0 : ℚ))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.pureRegular.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]

def Predicate25 (x : ℕ → ℚ) : Prop := ((x 10) = ((2097152 : ℚ) * (x 25)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.pureRegular.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]

def Predicate26 (x : ℕ → ℚ) : Prop := ((x 11) = ((2097152 : ℚ) * ((x 26) - (1 : ℚ))))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.pureRegular.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]

def Predicate27 (x : ℕ → ℚ) : Prop := ((x 12) = ((2097152 : ℚ) * ((((5 : ℚ) / (2 : ℚ)) * (x 23)) + ((-2 : ℚ) * (x 31)) + (x 24) + (x 30))))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.pureRegular.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]

def Predicate28 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 12)) = ((x 10) + (x 11)))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.pureRegular.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]

def Predicate29 (x : ℕ → ℚ) : Prop := ((x 13) = (((2097152 : ℚ) * ((x 30) + (x 27) + ((x 23) / (2 : ℚ)))) - (2097152 : ℚ)))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.pureRegular.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]

def Predicate30 (x : ℕ → ℚ) : Prop := (((3 : ℚ) * (x 10)) ≤ (((10 : ℚ) * (x 13)) + ((9 : ℚ) * (x 7)) + ((4 : ℚ) * (x 3)) + ((-27 : ℚ) * (x 5))))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.pureRegular.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]

def Predicate31 (x : ℕ → ℚ) : Prop := ((210927319 : ℚ) + ((-(160 : ℚ)) * (x 3)) + ((-(160 : ℚ)) * (x 4)) + ((1940 : ℚ) * (x 5)) + ((-(160 : ℚ)) * (x 6)) < (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.pureRegular.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
  linarith only [h]

def Predicate32 (x : ℕ → ℚ) : Prop := ((1170598149 : ℚ) + ((-(3500 : ℚ)) * (x 3)) + ((-(3500 : ℚ)) * (x 4)) + ((-(3500 : ℚ)) * (x 6)) + ((184 : ℚ) * (x 9)) + ((-(4850 : ℚ)) * (x 2)) < (0 : ℚ))
theorem predicate32 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate32 x) :
    BetaKernel.pureRegular.Holds x 32 := by
  change r32.Holds x
  norm_num [r32,Row.Holds,Form.eval,hx]
  unfold Predicate32 at h
  linarith only [h]

def Predicate33 (x : ℕ → ℚ) : Prop := ((1170598150 : ℚ) + ((-(1 : ℚ)) * (x 8)) + ((-(3500 : ℚ)) * (x 3)) + ((-(3500 : ℚ)) * (x 4)) + ((-(3500 : ℚ)) * (x 6)) + ((184 : ℚ) * (x 9)) + ((-(4849 : ℚ)) * (x 2)) < (0 : ℚ))
theorem predicate33 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate33 x) :
    BetaKernel.pureRegular.Holds x 33 := by
  change r33.Holds x
  norm_num [r33,Row.Holds,Form.eval,hx]
  unfold Predicate33 at h
  linarith only [h]

def Predicate34 (x : ℕ → ℚ) : Prop := ((-(343890054421 : ℚ)) + ((1369897 : ℚ) * (x 8)) + ((3028826 : ℚ) * (x 3)) + ((1514289 : ℚ) * (x 4)) + ((-(1509084 : ℚ)) * (x 5)) + ((20 : ℚ) * (x 6)) + ((3045 : ℚ) * (x 9)) + ((-(162912 : ℚ)) * (x 2)) ≤ (0 : ℚ))
theorem predicate34 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate34 x) :
    BetaKernel.pureRegular.Holds x 34 := by
  change r34.Holds x
  norm_num [r34,Row.Holds,Form.eval,hx]
  unfold Predicate34 at h
  linarith only [h]

def Predicate35 (x : ℕ → ℚ) : Prop := ((216170194 : ℚ) + ((-(1 : ℚ)) * (x 1)) + ((-(160 : ℚ)) * (x 3)) + ((-(160 : ℚ)) * (x 4)) + ((1940 : ℚ) * (x 5)) + ((-(160 : ℚ)) * (x 6)) < (0 : ℚ))
theorem predicate35 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate35 x) :
    BetaKernel.pureRegular.Holds x 35 := by
  change r35.Holds x
  norm_num [r35,Row.Holds,Form.eval,hx]
  unfold Predicate35 at h
  linarith only [h]

def Predicate36 (x : ℕ → ℚ) : Prop := ((-(23883137167532067343652 : ℚ)) + ((4330922814895838 : ℚ) * (x 1)) + ((11926129281111996 : ℚ) * (x 3)) + ((5962028001004356 : ℚ) * (x 4)) + ((-(3794857713416986 : ℚ)) * (x 5)) + ((4708424560 : ℚ) * (x 6)) ≤ (0 : ℚ))
theorem predicate36 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate36 x) :
    BetaKernel.pureRegular.Holds x 36 := by
  change r36.Holds x
  norm_num [r36,Row.Holds,Form.eval,hx]
  unfold Predicate36 at h
  linarith only [h]

def Predicate37 (x : ℕ → ℚ) : Prop := ((-(23883103459339244295738 : ℚ)) + ((4330922377470696 : ℚ) * (x 1)) + ((11926132470788754 : ℚ) * (x 3)) + ((5962031793057234 : ℚ) * (x 4)) + ((-(3794681763687052 : ℚ)) * (x 5)) + ((9102643680 : ℚ) * (x 6)) ≤ (0 : ℚ))
theorem predicate37 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate37 x) :
    BetaKernel.pureRegular.Holds x 37 := by
  change r37.Holds x
  norm_num [r37,Row.Holds,Form.eval,hx]
  unfold Predicate37 at h
  linarith only [h]

def Predicate38 (x : ℕ → ℚ) : Prop := ((-(47766274311180953965270 : ℚ)) + ((8661845625460734 : ℚ) * (x 1)) + ((23852258550297830 : ℚ) * (x 3)) + ((11924055996046670 : ℚ) * (x 4)) + ((-(7589715423039108 : ℚ)) * (x 5)) + ((9416849120 : ℚ) * (x 6)) ≤ (0 : ℚ))
theorem predicate38 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate38 x) :
    BetaKernel.pureRegular.Holds x 38 := by
  change r38.Holds x
  norm_num [r38,Row.Holds,Form.eval,hx]
  unfold Predicate38 at h
  linarith only [h]

def Predicate39 (x : ℕ → ℚ) : Prop := ((-(47766206894795307869442 : ℚ)) + ((8661844750610450 : ℚ) * (x 1)) + ((23852264929651346 : ℚ) * (x 3)) + ((11924063580152426 : ℚ) * (x 4)) + ((-(7589363523579240 : ℚ)) * (x 5)) + ((18205287360 : ℚ) * (x 6)) ≤ (0 : ℚ))
theorem predicate39 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate39 x) :
    BetaKernel.pureRegular.Holds x 39 := by
  change r39.Holds x
  norm_num [r39,Row.Holds,Form.eval,hx]
  unfold Predicate39 at h
  linarith only [h]

def TotalFailure (x : ℕ → ℚ) : Prop := Predicate31 x ∨ Predicate35 x ∨ Predicate36 x ∨ Predicate37 x ∨ Predicate38 x ∨ Predicate39 x
def ShearFailure (x : ℕ → ℚ) : Prop := Predicate32 x ∨ Predicate33 x ∨ Predicate34 x

theorem exclude_of_failures (x : ℕ → ℚ) (hx : x 0=1)
    (common : ∀ i, i<31 → BetaKernel.pureRegular.Holds x i)
    (total : TotalFailure x) (shear : ShearFailure x) : False := by
  rcases total with A | A | A | A | A | A <;>
    rcases shear with B | B | B
  · apply BetaKernel.pureRegular.case0_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active0_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate31 x hx A | exact predicate32 x hx B
    · first | exact predicate31 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureRegular.case0_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active0_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate31 x hx A | exact predicate33 x hx B
    · first | exact predicate31 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureRegular.case0_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active0_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate31 x hx A | exact predicate34 x hx B
    · first | exact predicate31 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureRegular.case1_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active1_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate32 x hx B
    · first | exact predicate35 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureRegular.case1_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active1_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate33 x hx B
    · first | exact predicate35 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureRegular.case1_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active1_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate34 x hx B
    · first | exact predicate35 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureRegular.case2_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active2_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate32 x hx B
    · first | exact predicate36 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureRegular.case2_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active2_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate33 x hx B
    · first | exact predicate36 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureRegular.case2_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active2_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate34 x hx B
    · first | exact predicate36 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureRegular.case3_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active3_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate32 x hx B
    · first | exact predicate37 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureRegular.case3_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active3_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate33 x hx B
    · first | exact predicate37 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureRegular.case3_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active3_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate34 x hx B
    · first | exact predicate37 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureRegular.case4_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active4_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate32 x hx B
    · first | exact predicate38 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureRegular.case4_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active4_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate33 x hx B
    · first | exact predicate38 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureRegular.case4_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active4_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate34 x hx B
    · first | exact predicate38 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureRegular.case5_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active5_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate32 x hx B
    · first | exact predicate39 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureRegular.case5_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active5_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate33 x hx B
    · first | exact predicate39 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureRegular.case5_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureRegular.active5_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate34 x hx B
    · first | exact predicate39 x hx A | exact predicate34 x hx B
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureRegular

end Merged_BetaKernelPureRegularRows
