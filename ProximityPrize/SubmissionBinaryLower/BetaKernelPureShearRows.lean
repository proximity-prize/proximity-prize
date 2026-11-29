import ProximityPrize.SubmissionBinaryLower.BetaKernelPureShear
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableLift
set_option Elab.async false

-- merged module BetaKernelPureShearTable
section Merged_BetaKernelPureShearTable
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureShear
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

def realizedIndex (row : Fin 11) : ℕ := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] row

private theorem check0 : checkLift tableSlot bRow10 (sourceRow BetaKernel.pureShear.rows 0) 8388608 1 = true := by decide +kernel
private theorem check1 : checkLift tableSlot bRow14 (sourceRow BetaKernel.pureShear.rows 1) 8388608 1 = true := by decide +kernel
private theorem check2 : checkLift tableSlot bRow22 (sourceRow BetaKernel.pureShear.rows 2) 8388608 1 = true := by decide +kernel
private theorem check3 : checkLift tableSlot bRow47 (sourceRow BetaKernel.pureShear.rows 3) 8388608 1 = true := by decide +kernel
private theorem check4 : checkLift tableSlot bRow57 (sourceRow BetaKernel.pureShear.rows 4) 8388608 1 = true := by decide +kernel
private theorem check5 : checkLift tableSlot bRow80 (sourceRow BetaKernel.pureShear.rows 5) 8388608 1 = true := by decide +kernel
private theorem check6 : checkLift tableSlot (nonnegRow (0 : Fin 49)) (sourceRow BetaKernel.pureShear.rows 6) 1 1 = true := by decide +kernel
private theorem check7 : checkLift tableSlot (nonnegRow (1 : Fin 49)) (sourceRow BetaKernel.pureShear.rows 7) 1 1 = true := by decide +kernel
private theorem check8 : checkLift tableSlot (nonnegRow (3 : Fin 49)) (sourceRow BetaKernel.pureShear.rows 8) 1 1 = true := by decide +kernel
private theorem check9 : checkLift tableSlot (nonnegRow (5 : Fin 49)) (sourceRow BetaKernel.pureShear.rows 9) 1 1 = true := by decide +kernel
private theorem check10 : checkLift tableSlot (nonnegRow (11 : Fin 49)) (sourceRow BetaKernel.pureShear.rows 10) 1 1 = true := by decide +kernel

theorem realizedB (y : Fin 49 → ℚ) (x : ℕ → ℚ)
    (nn : ∀ i, 0 ≤ y i) (sat : ∀ row ∈ bRows, RowSatLe y row) (row : Fin 11) :
    BetaKernel.pureShear.Holds (overlay tableSlot y x) (realizedIndex row) := by
  have slot := overlay_slot tableSlot tableSlot_injective tableSlot_nonzero y x
  have zero := overlay_zero tableSlot y x
  fin_cases row
  · change (sourceRow BetaKernel.pureShear.rows 0).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow10 _ 8388608 1 check0 y _ zero slot (sat bRow10 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureShear.rows 1).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow14 _ 8388608 1 check1 y _ zero slot (sat bRow14 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureShear.rows 2).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow22 _ 8388608 1 check2 y _ zero slot (sat bRow22 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureShear.rows 3).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow47 _ 8388608 1 check3 y _ zero slot (sat bRow47 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureShear.rows 4).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow57 _ 8388608 1 check4 y _ zero slot (sat bRow57 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureShear.rows 5).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot bRow80 _ 8388608 1 check5 y _ zero slot (sat bRow80 (by simp [bRows]))
  · change (sourceRow BetaKernel.pureShear.rows 6).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (0 : Fin 49)) _ 1 1 check6 y _ zero slot (nonnegRow_sat _ 0 (nn 0))
  · change (sourceRow BetaKernel.pureShear.rows 7).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (1 : Fin 49)) _ 1 1 check7 y _ zero slot (nonnegRow_sat _ 1 (nn 1))
  · change (sourceRow BetaKernel.pureShear.rows 8).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (3 : Fin 49)) _ 1 1 check8 y _ zero slot (nonnegRow_sat _ 3 (nn 3))
  · change (sourceRow BetaKernel.pureShear.rows 9).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (5 : Fin 49)) _ 1 1 check9 y _ zero slot (nonnegRow_sat _ 5 (nn 5))
  · change (sourceRow BetaKernel.pureShear.rows 10).Holds (overlay tableSlot y x)
    exact checkLift_sound tableSlot (nonnegRow (11 : Fin 49)) _ 1 1 check10 y _ zero slot (nonnegRow_sat _ 11 (nn 11))


end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureShear

end Merged_BetaKernelPureShearTable

-- merged module BetaKernelPureShearRows
section Merged_BetaKernelPureShearRows
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureShear
open PureShearRowTable
set_option maxRecDepth 8500
set_option maxHeartbeats 10000000

def Predicate0 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 16)) + ((1 : ℚ) * (x 21))) ≤ (0 : ℚ))

def Predicate1 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 17)) + ((1 : ℚ) * (x 22))) ≤ (0 : ℚ))

def Predicate2 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(2097152 : ℚ)) * (x 24)) + ((-(1048576 : ℚ)) * (x 25)) + ((1048576 : ℚ) * (x 26)) + ((10485760 : ℚ) * (x 27)) + ((8388608 : ℚ) * (x 30)) + ((4194304 : ℚ) * (x 31)) + ((-(4194304 : ℚ)) * (x 62))) ≤ (-(10485745 : ℚ)))

def Predicate3 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1048575 : ℚ)) * (x 62))) ≤ (-(5242874 : ℚ)))

def Predicate4 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((1048576 : ℚ) * (x 25)) + ((-(524288 : ℚ)) * (x 62))) ≤ (-(2621425 : ℚ)))

def Predicate5 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((1 : ℚ) * (x 14)) + ((1 : ℚ) * (x 15)) + ((1 : ℚ) * (x 16)) + ((1 : ℚ) * (x 17))) ≤ (1 : ℚ))

def Predicate6 (x : ℕ → ℚ) : Prop := ((x 14) ≥ (0 : ℚ))

def Predicate7 (x : ℕ → ℚ) : Prop := ((x 15) ≥ (0 : ℚ))

def Predicate8 (x : ℕ → ℚ) : Prop := ((x 17) ≥ (0 : ℚ))

def Predicate9 (x : ℕ → ℚ) : Prop := ((x 19) ≥ (0 : ℚ))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.pureShear.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]

def Predicate10 (x : ℕ → ℚ) : Prop := ((x 25) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.pureShear.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]

def Predicate11 (x : ℕ → ℚ) : Prop := ((x 3) = ((2097152 : ℚ) * (x 14)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.pureShear.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]

def Predicate12 (x : ℕ → ℚ) : Prop := ((x 4) = ((2097152 : ℚ) * (x 15)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.pureShear.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]

def Predicate13 (x : ℕ → ℚ) : Prop := ((x 5) = ((2097152 : ℚ) * (x 17)))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.pureShear.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]

def Predicate14 (x : ℕ → ℚ) : Prop := ((x 1) = ((1048575 : ℚ) * (x 62)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.pureShear.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]

def Predicate15 (x : ℕ → ℚ) : Prop := (((2097152 : ℚ) * ((x 19) + (x 20) + (x 21) + (x 22))) ≤ (1482999 : ℚ))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.pureShear.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]

def Predicate16 (x : ℕ → ℚ) : Prop := ((((x 1) + ((2097152 : ℚ) * (x 19))) - ((2097152 : ℚ) * ((x 20) + ((3 : ℚ) * (x 21)) + ((5 : ℚ) * (x 22)))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.pureShear.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]

def Predicate17 (x : ℕ → ℚ) : Prop := ((x 2) ≤ ((2097152 : ℚ) * (x 25)))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.pureShear.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]

def Predicate18 (x : ℕ → ℚ) : Prop := (((x 6) + ((3 : ℚ) * (x 5))) ≤ (29999 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.pureShear.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]

def Predicate19 (x : ℕ → ℚ) : Prop := ((x 7) = ((x 3) + (x 4)))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.pureShear.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]

def Predicate20 (x : ℕ → ℚ) : Prop := ((x 10) = ((2097152 : ℚ) * (x 25)))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.pureShear.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]

def Predicate21 (x : ℕ → ℚ) : Prop := ((x 11) = ((2097152 : ℚ) * ((x 26) - (1 : ℚ))))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.pureShear.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]

def Predicate22 (x : ℕ → ℚ) : Prop := ((x 12) = ((2097152 : ℚ) * ((((5 : ℚ) / (2 : ℚ)) * (x 23)) + ((-2 : ℚ) * (x 31)) + (x 24) + (x 30))))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.pureShear.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]

def Predicate23 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 12)) = ((x 10) + (x 11)))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.pureShear.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]

def Predicate24 (x : ℕ → ℚ) : Prop := ((x 13) = (((2097152 : ℚ) * ((x 30) + (x 27) + ((x 23) / (2 : ℚ)))) - (2097152 : ℚ)))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.pureShear.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]

def Predicate25 (x : ℕ → ℚ) : Prop := (((3 : ℚ) * (x 10)) ≤ (((10 : ℚ) * (x 13)) + ((9 : ℚ) * (x 7)) + ((4 : ℚ) * (x 3)) + ((-27 : ℚ) * (x 5))))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.pureShear.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]

def Predicate26 (x : ℕ → ℚ) : Prop := (((356161991 : ℚ) + ((-(214 : ℚ)) * (x 3)) + ((-(214 : ℚ)) * (x 4)) + ((938 : ℚ) * (x 5)) + ((-(214 : ℚ)) * (x 6))) < (0 : ℚ))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.pureShear.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]

def Predicate27 (x : ℕ → ℚ) : Prop := (((9317573 : ℚ) + ((-(48 : ℚ)) * (x 2)) + ((-(34 : ℚ)) * (x 3)) + ((-(34 : ℚ)) * (x 4)) + ((-(34 : ℚ)) * (x 6))) < (0 : ℚ))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.pureShear.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]

def Predicate28 (x : ℕ → ℚ) : Prop := (((14560448 : ℚ) + ((-(1 : ℚ)) * (x 1)) + ((-(47 : ℚ)) * (x 2)) + ((-(34 : ℚ)) * (x 3)) + ((-(34 : ℚ)) * (x 4)) + ((-(34 : ℚ)) * (x 6))) < (0 : ℚ))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.pureShear.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]

def Predicate29 (x : ℕ → ℚ) : Prop := (((-(64979922606607717634 : ℚ)) + ((11814256769040 : ℚ) * (x 1)) + ((-(2031953317040 : ℚ)) * (x 2)) + ((23208718976470 : ℚ) * (x 3)) + ((11436794360352 : ℚ) * (x 4)) + ((-(11941253091604 : ℚ)) * (x 5)) + ((-(3526751208 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.pureShear.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]

def Predicate30 (x : ℕ → ℚ) : Prop := (((-(64979930554708414540 : ℚ)) + ((11814256092542 : ℚ) * (x 1)) + ((-(2031955122112 : ℚ)) * (x 2)) + ((23208721740840 : ℚ) * (x 3)) + ((11436797798796 : ℚ) * (x 4)) + ((-(11941238778288 : ℚ)) * (x 5)) + ((-(3522657678 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.pureShear.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]

def Predicate31 (x : ℕ → ℚ) : Prop := (((-(64979926016488799060 : ℚ)) + ((11814254287470 : ℚ) * (x 1)) + ((-(2031951395616 : ℚ)) * (x 2)) + ((23208725696808 : ℚ) * (x 3)) + ((11436801754764 : ℚ) * (x 4)) + ((-(11941238778288 : ℚ)) * (x 5)) + ((-(3518701710 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.pureShear.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
  linarith only [h]

def Predicate32 (x : ℕ → ℚ) : Prop := (((-(129959845176375580308 : ℚ)) + ((23628513531382 : ℚ) * (x 1)) + ((-(4063906632928 : ℚ)) * (x 2)) + ((46417437939782 : ℚ) * (x 3)) + ((22873588714220 : ℚ) * (x 4)) + ((-(23882506176438 : ℚ)) * (x 5)) + ((-(7053502414 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate32 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate32 x) :
    BetaKernel.pureShear.Holds x 32 := by
  change r32.Holds x
  norm_num [r32,Row.Holds,Form.eval,hx]
  unfold Predicate32 at h
  linarith only [h]

def Predicate33 (x : ℕ → ℚ) : Prop := (((-(129959861072576974120 : ℚ)) + ((23628512178386 : ℚ) * (x 1)) + ((-(4063910243072 : ℚ)) * (x 2)) + ((46417443468522 : ℚ) * (x 3)) + ((22873595591108 : ℚ) * (x 4)) + ((-(23882477549806 : ℚ)) * (x 5)) + ((-(7045315354 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate33 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate33 x) :
    BetaKernel.pureShear.Holds x 33 := by
  change r33.Holds x
  norm_num [r33,Row.Holds,Form.eval,hx]
  unfold Predicate33 at h
  linarith only [h]

def Predicate34 (x : ℕ → ℚ) : Prop := (((-(129959851996137743160 : ℚ)) + ((23628508568242 : ℚ) * (x 1)) + ((-(4063902790080 : ℚ)) * (x 2)) + ((46417451380458 : ℚ) * (x 3)) + ((22873603503044 : ℚ) * (x 4)) + ((-(23882477549806 : ℚ)) * (x 5)) + ((-(7037403418 : ℚ)) * (x 6))) ≤ (0 : ℚ))
theorem predicate34 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate34 x) :
    BetaKernel.pureShear.Holds x 34 := by
  change r34.Holds x
  norm_num [r34,Row.Holds,Form.eval,hx]
  unfold Predicate34 at h
  linarith only [h]

def Predicate35 (x : ℕ → ℚ) : Prop := (((361404866 : ℚ) + ((-(1 : ℚ)) * (x 1)) + ((-(214 : ℚ)) * (x 3)) + ((-(214 : ℚ)) * (x 4)) + ((938 : ℚ) * (x 5)) + ((-(214 : ℚ)) * (x 6))) < (0 : ℚ))
theorem predicate35 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate35 x) :
    BetaKernel.pureShear.Holds x 35 := by
  change r35.Holds x
  norm_num [r35,Row.Holds,Form.eval,hx]
  unfold Predicate35 at h
  linarith only [h]

def Predicate36 (x : ℕ → ℚ) : Prop := (((-(978644384432373122594 : ℚ)) + ((177531383717975 : ℚ) * (x 1)) + ((487866514646810 : ℚ) * (x 3)) + ((243873668698644 : ℚ) * (x 4)) + ((-(167009307299242 : ℚ)) * (x 5)) + ((3114141268 : ℚ) * (x 6))) ≤ (0 : ℚ))
theorem predicate36 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate36 x) :
    BetaKernel.pureShear.Holds x 36 := by
  change r36.Holds x
  norm_num [r36,Row.Holds,Form.eval,hx]
  unfold Predicate36 at h
  linarith only [h]

def Predicate37 (x : ℕ → ℚ) : Prop := (((-(978634120250724338544 : ℚ)) + ((177531154110332 : ℚ) * (x 1)) + ((487869227714668 : ℚ) * (x 3)) + ((243876697327468 : ℚ) * (x 4)) + ((-(166948913217032 : ℚ)) * (x 5)) + ((6458172892 : ℚ) * (x 6))) ≤ (0 : ℚ))
theorem predicate37 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate37 x) :
    BetaKernel.pureShear.Holds x 37 := by
  change r37.Holds x
  norm_num [r37,Row.Holds,Form.eval,hx]
  unfold Predicate37 at h
  linarith only [h]

def Predicate38 (x : ℕ → ℚ) : Prop := (((-(1957288756333226740818 : ℚ)) + ((355062765162607 : ℚ) * (x 1)) + ((975733023046454 : ℚ) * (x 3)) + ((487747334274488 : ℚ) * (x 4)) + ((-(334018612459906 : ℚ)) * (x 5)) + ((6228282536 : ℚ) * (x 6))) ≤ (0 : ℚ))
theorem predicate38 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate38 x) :
    BetaKernel.pureShear.Holds x 38 := by
  change r38.Holds x
  norm_num [r38,Row.Holds,Form.eval,hx]
  unfold Predicate38 at h
  linarith only [h]

def Predicate39 (x : ℕ → ℚ) : Prop := (((-(1957268227969929172718 : ℚ)) + ((355062305947321 : ℚ) * (x 1)) + ((975738449182170 : ℚ) * (x 3)) + ((487753391532136 : ℚ) * (x 4)) + ((-(333897824295486 : ℚ)) * (x 5)) + ((12916345784 : ℚ) * (x 6))) ≤ (0 : ℚ))
theorem predicate39 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate39 x) :
    BetaKernel.pureShear.Holds x 39 := by
  change r39.Holds x
  norm_num [r39,Row.Holds,Form.eval,hx]
  unfold Predicate39 at h
  linarith only [h]

def TotalFailure (x : ℕ → ℚ) : Prop := Predicate26 x ∨ Predicate35 x ∨ Predicate36 x ∨ Predicate37 x ∨ Predicate38 x ∨ Predicate39 x
def ShearFailure (x : ℕ → ℚ) : Prop := Predicate27 x ∨ Predicate28 x ∨ Predicate29 x ∨ Predicate30 x ∨ Predicate31 x ∨ Predicate32 x ∨ Predicate33 x ∨ Predicate34 x

theorem exclude_of_failures (x : ℕ → ℚ) (hx : x 0=1)
    (common : ∀ i, i<26 → BetaKernel.pureShear.Holds x i)
    (total : TotalFailure x) (shear : ShearFailure x) : False := by
  rcases total with A | A | A | A | A | A <;>
    rcases shear with B | B | B | B | B | B | B | B
  · apply BetaKernel.pureShear.case0_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active0_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate26 x hx A | exact predicate27 x hx B
    · first | exact predicate26 x hx A | exact predicate27 x hx B
  · apply BetaKernel.pureShear.case0_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active0_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate26 x hx A | exact predicate28 x hx B
    · first | exact predicate26 x hx A | exact predicate28 x hx B
  · apply BetaKernel.pureShear.case0_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active0_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate26 x hx A | exact predicate29 x hx B
    · first | exact predicate26 x hx A | exact predicate29 x hx B
  · apply BetaKernel.pureShear.case0_3.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active0_3] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate26 x hx A | exact predicate30 x hx B
    · first | exact predicate26 x hx A | exact predicate30 x hx B
  · apply BetaKernel.pureShear.case0_4.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active0_4] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate26 x hx A | exact predicate31 x hx B
    · first | exact predicate26 x hx A | exact predicate31 x hx B
  · apply BetaKernel.pureShear.case0_5.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active0_5] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate26 x hx A | exact predicate32 x hx B
    · first | exact predicate26 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureShear.case0_6.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active0_6] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate26 x hx A | exact predicate33 x hx B
    · first | exact predicate26 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureShear.case0_7.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active0_7] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate26 x hx A | exact predicate34 x hx B
    · first | exact predicate26 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureShear.case1_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active1_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate27 x hx B
    · first | exact predicate35 x hx A | exact predicate27 x hx B
  · apply BetaKernel.pureShear.case1_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active1_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate28 x hx B
    · first | exact predicate35 x hx A | exact predicate28 x hx B
  · apply BetaKernel.pureShear.case1_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active1_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate29 x hx B
    · first | exact predicate35 x hx A | exact predicate29 x hx B
  · apply BetaKernel.pureShear.case1_3.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active1_3] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate30 x hx B
    · first | exact predicate35 x hx A | exact predicate30 x hx B
  · apply BetaKernel.pureShear.case1_4.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active1_4] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate31 x hx B
    · first | exact predicate35 x hx A | exact predicate31 x hx B
  · apply BetaKernel.pureShear.case1_5.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active1_5] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate32 x hx B
    · first | exact predicate35 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureShear.case1_6.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active1_6] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate33 x hx B
    · first | exact predicate35 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureShear.case1_7.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active1_7] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate35 x hx A | exact predicate34 x hx B
    · first | exact predicate35 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureShear.case2_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active2_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate27 x hx B
    · first | exact predicate36 x hx A | exact predicate27 x hx B
  · apply BetaKernel.pureShear.case2_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active2_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate28 x hx B
    · first | exact predicate36 x hx A | exact predicate28 x hx B
  · apply BetaKernel.pureShear.case2_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active2_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate29 x hx B
    · first | exact predicate36 x hx A | exact predicate29 x hx B
  · apply BetaKernel.pureShear.case2_3.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active2_3] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate30 x hx B
    · first | exact predicate36 x hx A | exact predicate30 x hx B
  · apply BetaKernel.pureShear.case2_4.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active2_4] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate31 x hx B
    · first | exact predicate36 x hx A | exact predicate31 x hx B
  · apply BetaKernel.pureShear.case2_5.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active2_5] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate32 x hx B
    · first | exact predicate36 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureShear.case2_6.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active2_6] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate33 x hx B
    · first | exact predicate36 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureShear.case2_7.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active2_7] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate36 x hx A | exact predicate34 x hx B
    · first | exact predicate36 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureShear.case3_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active3_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate27 x hx B
    · first | exact predicate37 x hx A | exact predicate27 x hx B
  · apply BetaKernel.pureShear.case3_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active3_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate28 x hx B
    · first | exact predicate37 x hx A | exact predicate28 x hx B
  · apply BetaKernel.pureShear.case3_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active3_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate29 x hx B
    · first | exact predicate37 x hx A | exact predicate29 x hx B
  · apply BetaKernel.pureShear.case3_3.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active3_3] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate30 x hx B
    · first | exact predicate37 x hx A | exact predicate30 x hx B
  · apply BetaKernel.pureShear.case3_4.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active3_4] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate31 x hx B
    · first | exact predicate37 x hx A | exact predicate31 x hx B
  · apply BetaKernel.pureShear.case3_5.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active3_5] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate32 x hx B
    · first | exact predicate37 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureShear.case3_6.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active3_6] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate33 x hx B
    · first | exact predicate37 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureShear.case3_7.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active3_7] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate37 x hx A | exact predicate34 x hx B
    · first | exact predicate37 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureShear.case4_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active4_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate27 x hx B
    · first | exact predicate38 x hx A | exact predicate27 x hx B
  · apply BetaKernel.pureShear.case4_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active4_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate28 x hx B
    · first | exact predicate38 x hx A | exact predicate28 x hx B
  · apply BetaKernel.pureShear.case4_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active4_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate29 x hx B
    · first | exact predicate38 x hx A | exact predicate29 x hx B
  · apply BetaKernel.pureShear.case4_3.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active4_3] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate30 x hx B
    · first | exact predicate38 x hx A | exact predicate30 x hx B
  · apply BetaKernel.pureShear.case4_4.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active4_4] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate31 x hx B
    · first | exact predicate38 x hx A | exact predicate31 x hx B
  · apply BetaKernel.pureShear.case4_5.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active4_5] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate32 x hx B
    · first | exact predicate38 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureShear.case4_6.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active4_6] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate33 x hx B
    · first | exact predicate38 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureShear.case4_7.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active4_7] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate38 x hx A | exact predicate34 x hx B
    · first | exact predicate38 x hx A | exact predicate34 x hx B
  · apply BetaKernel.pureShear.case5_0.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active5_0] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate27 x hx B
    · first | exact predicate39 x hx A | exact predicate27 x hx B
  · apply BetaKernel.pureShear.case5_1.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active5_1] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate28 x hx B
    · first | exact predicate39 x hx A | exact predicate28 x hx B
  · apply BetaKernel.pureShear.case5_2.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active5_2] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate29 x hx B
    · first | exact predicate39 x hx A | exact predicate29 x hx B
  · apply BetaKernel.pureShear.case5_3.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active5_3] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate30 x hx B
    · first | exact predicate39 x hx A | exact predicate30 x hx B
  · apply BetaKernel.pureShear.case5_4.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active5_4] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate31 x hx B
    · first | exact predicate39 x hx A | exact predicate31 x hx B
  · apply BetaKernel.pureShear.case5_5.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active5_5] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate32 x hx B
    · first | exact predicate39 x hx A | exact predicate32 x hx B
  · apply BetaKernel.pureShear.case5_6.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active5_6] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate33 x hx B
    · first | exact predicate39 x hx A | exact predicate33 x hx B
  · apply BetaKernel.pureShear.case5_7.infeasible x hx
    intro i active
    simp [BetaKernel.pureShear.active5_7] at active
    rcases active with hi | rfl | rfl
    · exact common i hi
    · first | exact predicate39 x hx A | exact predicate34 x hx B
    · first | exact predicate39 x hx A | exact predicate34 x hx B
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.pureShear

end Merged_BetaKernelPureShearRows
