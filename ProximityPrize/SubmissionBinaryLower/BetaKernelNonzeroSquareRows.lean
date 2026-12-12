import ProximityPrize.SubmissionBinaryLower.BetaKernelNonzeroSquare
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableEndpoints
import ProximityPrize.SubmissionBinaryLower.BetaKernelTableLift
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.nonzeroSquare
open B6401Params B6407IntFarkas B6407Table4Common B6407Table4NonK
open NonzeroSquareRowTable
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
set_option Elab.async false
attribute [local irreducible] pointA

def tableSlot (i : Fin 23) : ℕ := 18 + i.val
theorem tableSlot_injective : Function.Injective tableSlot := by
  intro i j h
  apply Fin.ext
  unfold tableSlot at h
  omega
theorem tableSlot_nonzero (i : Fin 23) : tableSlot i ≠ 0 := by
  unfold tableSlot
  omega
noncomputable def withTable {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ) : ℕ → ℚ :=
  overlay tableSlot (pointA S) x
theorem table_coordinate {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ) (i : Fin 23) :
    withTable S x (tableSlot i)=pointA S i :=
  overlay_slot tableSlot tableSlot_injective tableSlot_nonzero _ _ i
theorem scalar_coordinate {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (i : ℕ) (nz : i≠0) (h : i<18) : withTable S x i=x i := by
  have hs : ¬∃ j, tableSlot j=i := by
    rintro ⟨j,e⟩
    unfold tableSlot at e
    omega
  simp only [withTable,overlay,ite_eq_right nz,dite_eq_right hs]

def Predicate0 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 18)) + ((-(1 : ℚ)) * (x 19)) + ((-(1 : ℚ)) * (x 20)) + ((-(1 : ℚ)) * (x 21))) ≤ (-(1 : ℚ)))
theorem predicate0 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate0 x) :
    BetaKernel.nonzeroSquare.Holds x 0 := by
  change r0.Holds x
  norm_num [r0,Row.Holds,Form.eval,hx]
  unfold Predicate0 at h
  linarith only [h]

def Predicate1 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 19)) + ((1 : ℚ) * (x 33))) ≤ (0 : ℚ))
theorem predicate1 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate1 x) :
    BetaKernel.nonzeroSquare.Holds x 1 := by
  change r1.Holds x
  norm_num [r1,Row.Holds,Form.eval,hx]
  unfold Predicate1 at h
  linarith only [h]

def Predicate2 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 20)) + ((1 : ℚ) * (x 34))) ≤ (0 : ℚ))
theorem predicate2 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate2 x) :
    BetaKernel.nonzeroSquare.Holds x 2 := by
  change r2.Holds x
  norm_num [r2,Row.Holds,Form.eval,hx]
  unfold Predicate2 at h
  linarith only [h]

def Predicate3 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1 : ℚ)) * (x 21)) + ((1 : ℚ) * (x 35))) ≤ (0 : ℚ))
theorem predicate3 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate3 x) :
    BetaKernel.nonzeroSquare.Holds x 3 := by
  change r3.Holds x
  norm_num [r3,Row.Holds,Form.eval,hx]
  unfold Predicate3 at h
  linarith only [h]

def Predicate4 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((-(1048575 : ℚ)) * (x 40))) ≤ (-(5242874 : ℚ)))
theorem predicate4 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate4 x) :
    BetaKernel.nonzeroSquare.Holds x 4 := by
  change r4.Holds x
  norm_num [r4,Row.Holds,Form.eval,hx]
  unfold Predicate4 at h
  linarith only [h]

def Predicate5 (x : ℕ → ℚ) : Prop := (((0 : ℚ) + ((524288 : ℚ) * (x 27)) + ((1048576 : ℚ) * (x 32)) + ((-(524288 : ℚ)) * (x 40))) ≤ (-(1048561 : ℚ)))
theorem predicate5 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate5 x) :
    BetaKernel.nonzeroSquare.Holds x 5 := by
  change r5.Holds x
  norm_num [r5,Row.Holds,Form.eval,hx]
  unfold Predicate5 at h
  linarith only [h]

def Predicate6 (x : ℕ → ℚ) : Prop := ((x 18) ≥ (0 : ℚ))
theorem predicate6 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate6 x) :
    BetaKernel.nonzeroSquare.Holds x 6 := by
  change r6.Holds x
  norm_num [r6,Row.Holds,Form.eval,hx]
  unfold Predicate6 at h
  linarith only [h]

def Predicate7 (x : ℕ → ℚ) : Prop := ((x 19) ≥ (0 : ℚ))
theorem predicate7 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate7 x) :
    BetaKernel.nonzeroSquare.Holds x 7 := by
  change r7.Holds x
  norm_num [r7,Row.Holds,Form.eval,hx]
  unfold Predicate7 at h
  linarith only [h]

def Predicate8 (x : ℕ → ℚ) : Prop := ((x 21) ≥ (0 : ℚ))
theorem predicate8 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate8 x) :
    BetaKernel.nonzeroSquare.Holds x 8 := by
  change r8.Holds x
  norm_num [r8,Row.Holds,Form.eval,hx]
  unfold Predicate8 at h
  linarith only [h]

def Predicate9 (x : ℕ → ℚ) : Prop := ((x 27) ≥ (0 : ℚ))
theorem predicate9 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate9 x) :
    BetaKernel.nonzeroSquare.Holds x 9 := by
  change r9.Holds x
  norm_num [r9,Row.Holds,Form.eval,hx]
  unfold Predicate9 at h
  linarith only [h]

def Predicate10 (x : ℕ → ℚ) : Prop := ((x 30) ≥ (0 : ℚ))
theorem predicate10 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate10 x) :
    BetaKernel.nonzeroSquare.Holds x 10 := by
  change r10.Holds x
  norm_num [r10,Row.Holds,Form.eval,hx]
  unfold Predicate10 at h
  linarith only [h]

def Predicate11 (x : ℕ → ℚ) : Prop := ((x 4) = ((2097152 : ℚ) * (x 18)))
theorem predicate11 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate11 x) :
    BetaKernel.nonzeroSquare.Holds x 11 := by
  change r11.Holds x
  norm_num [r11,Row.Holds,Form.eval,hx]
  unfold Predicate11 at h
  linarith only [h]

def Predicate12 (x : ℕ → ℚ) : Prop := ((x 5) = ((2097152 : ℚ) * (x 19)))
theorem predicate12 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate12 x) :
    BetaKernel.nonzeroSquare.Holds x 12 := by
  change r12.Holds x
  norm_num [r12,Row.Holds,Form.eval,hx]
  unfold Predicate12 at h
  linarith only [h]

def Predicate13 (x : ℕ → ℚ) : Prop := ((x 6) = ((2097152 : ℚ) * (x 21)))
theorem predicate13 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate13 x) :
    BetaKernel.nonzeroSquare.Holds x 13 := by
  change r13.Holds x
  norm_num [r13,Row.Holds,Form.eval,hx]
  unfold Predicate13 at h
  linarith only [h]

def Predicate14 (x : ℕ → ℚ) : Prop := ((x 1) = ((1048575 : ℚ) * (x 40)))
theorem predicate14 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate14 x) :
    BetaKernel.nonzeroSquare.Holds x 14 := by
  change r14.Holds x
  norm_num [r14,Row.Holds,Form.eval,hx]
  unfold Predicate14 at h
  linarith only [h]

def Predicate15 (x : ℕ → ℚ) : Prop := ((x 2) = ((x 1) - (5242874 : ℚ)))
theorem predicate15 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate15 x) :
    BetaKernel.nonzeroSquare.Holds x 15 := by
  change r15.Holds x
  norm_num [r15,Row.Holds,Form.eval,hx]
  unfold Predicate15 at h
  linarith only [h]

def Predicate16 (x : ℕ → ℚ) : Prop := ((x 3) = ((x 4) + (x 5)))
theorem predicate16 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate16 x) :
    BetaKernel.nonzeroSquare.Holds x 16 := by
  change r16.Holds x
  norm_num [r16,Row.Holds,Form.eval,hx]
  unfold Predicate16 at h
  linarith only [h]

def Predicate17 (x : ℕ → ℚ) : Prop := ((x 7) ≥ (0 : ℚ))
theorem predicate17 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate17 x) :
    BetaKernel.nonzeroSquare.Holds x 17 := by
  change r17.Holds x
  norm_num [r17,Row.Holds,Form.eval,hx]
  unfold Predicate17 at h
  linarith only [h]

def Predicate18 (x : ℕ → ℚ) : Prop := (((x 7) + ((3 : ℚ) * (x 6))) ≤ (75002 : ℚ))
theorem predicate18 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate18 x) :
    BetaKernel.nonzeroSquare.Holds x 18 := by
  change r18.Holds x
  norm_num [r18,Row.Holds,Form.eval,hx]
  unfold Predicate18 at h
  linarith only [h]

def Predicate19 (x : ℕ → ℚ) : Prop := (((x 2) + ((2 : ℚ) * (x 3))) < (421270 : ℚ))
theorem predicate19 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate19 x) :
    BetaKernel.nonzeroSquare.Holds x 19 := by
  change r19.Holds x
  norm_num [r19,Row.Holds,Form.eval,hx]
  unfold Predicate19 at h
  linarith only [h]

def Predicate20 (x : ℕ → ℚ) : Prop := ((x 8) ≤ (x 2))
theorem predicate20 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate20 x) :
    BetaKernel.nonzeroSquare.Holds x 20 := by
  change r20.Holds x
  norm_num [r20,Row.Holds,Form.eval,hx]
  unfold Predicate20 at h
  linarith only [h]

def Predicate21 (x : ℕ → ℚ) : Prop := (((x 9) + (2 : ℚ)) ≤ (x 2))
theorem predicate21 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate21 x) :
    BetaKernel.nonzeroSquare.Holds x 21 := by
  change r21.Holds x
  norm_num [r21,Row.Holds,Form.eval,hx]
  unfold Predicate21 at h
  linarith only [h]

def Predicate22 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 10)) = ((x 8) + (x 9)))
theorem predicate22 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate22 x) :
    BetaKernel.nonzeroSquare.Holds x 22 := by
  change r22.Holds x
  norm_num [r22,Row.Holds,Form.eval,hx]
  unfold Predicate22 at h
  linarith only [h]

def Predicate23 (x : ℕ → ℚ) : Prop := ((x 10) = ((2097152 : ℚ) * (((x 27) / (2 : ℚ)) + (x 30))))
theorem predicate23 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate23 x) :
    BetaKernel.nonzeroSquare.Holds x 23 := by
  change r23.Holds x
  norm_num [r23,Row.Holds,Form.eval,hx]
  unfold Predicate23 at h
  linarith only [h]

def Predicate24 (x : ℕ → ℚ) : Prop := ((x 11) = ((2097152 : ℚ) * ((x 28) - (x 27))))
theorem predicate24 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate24 x) :
    BetaKernel.nonzeroSquare.Holds x 24 := by
  change r24.Holds x
  norm_num [r24,Row.Holds,Form.eval,hx]
  unfold Predicate24 at h
  linarith only [h]

def Predicate25 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 13)) + (x 12) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 2)))
theorem predicate25 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate25 x) :
    BetaKernel.nonzeroSquare.Holds x 25 := by
  change r25.Holds x
  norm_num [r25,Row.Holds,Form.eval,hx]
  unfold Predicate25 at h
  linarith only [h]

def Predicate26 (x : ℕ → ℚ) : Prop := ((x 16) = ((((3 : ℚ) / (2 : ℚ)) * (2097152 : ℚ) * (x 27)) + (4194304 : ℚ) + (x 10) + ((2 : ℚ) * (x 14))))
theorem predicate26 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate26 x) :
    BetaKernel.nonzeroSquare.Holds x 26 := by
  change r26.Holds x
  norm_num [r26,Row.Holds,Form.eval,hx]
  unfold Predicate26 at h
  linarith only [h]

def Predicate27 (x : ℕ → ℚ) : Prop := ((x 16) ≥ ((2097152 : ℚ) * ((x 20) + (x 34) + ((3 : ℚ) * (x 21)) + (x 35))))
theorem predicate27 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate27 x) :
    BetaKernel.nonzeroSquare.Holds x 27 := by
  change r27.Holds x
  norm_num [r27,Row.Holds,Form.eval,hx]
  unfold Predicate27 at h
  linarith only [h]

def Predicate28 (x : ℕ → ℚ) : Prop := ((x 17) = (((4194304 : ℚ) + ((2 : ℚ) * (x 13))) - ((2097152 : ℚ) * (x 27))))
theorem predicate28 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate28 x) :
    BetaKernel.nonzeroSquare.Holds x 28 := by
  change r28.Holds x
  norm_num [r28,Row.Holds,Form.eval,hx]
  unfold Predicate28 at h
  linarith only [h]

def Predicate29 (x : ℕ → ℚ) : Prop := ((x 17) ≥ ((2097152 : ℚ) * ((x 19) + ((4 : ℚ) * (x 20)) + ((8 : ℚ) * (x 21)) + (-(x 33)) + ((-2 : ℚ) * (x 34)) + ((-2 : ℚ) * (x 35)))))
theorem predicate29 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate29 x) :
    BetaKernel.nonzeroSquare.Holds x 29 := by
  change r29.Holds x
  norm_num [r29,Row.Holds,Form.eval,hx]
  unfold Predicate29 at h
  linarith only [h]

def Predicate30 (x : ℕ → ℚ) : Prop := (((x 14) + (x 10) + (x 15) + (x 3)) ≥ (0 : ℚ))
theorem predicate30 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate30 x) :
    BetaKernel.nonzeroSquare.Holds x 30 := by
  change r30.Holds x
  norm_num [r30,Row.Holds,Form.eval,hx]
  unfold Predicate30 at h
  linarith only [h]

def Predicate31 (x : ℕ → ℚ) : Prop := ((x 12) ≥ (0 : ℚ))
theorem predicate31 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate31 x) :
    BetaKernel.nonzeroSquare.Holds x 31 := by
  change r31.Holds x
  norm_num [r31,Row.Holds,Form.eval,hx]
  unfold Predicate31 at h
  linarith only [h]

def Predicate32 (x : ℕ → ℚ) : Prop := ((x 12) ≥ ((x 11) - (1048575 : ℚ)))
theorem predicate32 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate32 x) :
    BetaKernel.nonzeroSquare.Holds x 32 := by
  change r32.Holds x
  norm_num [r32,Row.Holds,Form.eval,hx]
  unfold Predicate32 at h
  linarith only [h]

def Predicate33 (x : ℕ → ℚ) : Prop := ((((((206115319 : ℚ) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate33 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate33 x) :
    BetaKernel.nonzeroSquare.Holds x 33 := by
  change r33.Holds x
  norm_num [r33,Row.Holds,Form.eval,hx]
  unfold Predicate33 at h
  linarith only [h]

def Predicate34 (x : ℕ → ℚ) : Prop := ((((2 : ℚ) * (x 15)) + ((x 6) / (2 : ℚ))) ≤ ((x 10) + ((x 9) / (2 : ℚ)) + (((7 : ℚ) / (2 : ℚ)) * (x 3)) + (2 : ℚ)))
theorem predicate34 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate34 x) :
    BetaKernel.nonzeroSquare.Holds x 34 := by
  change r34.Holds x
  norm_num [r34,Row.Holds,Form.eval,hx]
  unfold Predicate34 at h
  linarith only [h]

def Predicate35 (x : ℕ → ℚ) : Prop := ((x 16) ≤ ((2097152 : ℚ) * (((2 : ℚ) * (x 27)) + (x 32))))
theorem predicate35 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate35 x) :
    BetaKernel.nonzeroSquare.Holds x 35 := by
  change r35.Holds x
  norm_num [r35,Row.Holds,Form.eval,hx]
  unfold Predicate35 at h
  linarith only [h]

def Predicate36 (x : ℕ → ℚ) : Prop := ((x 16) ≤ ((2097152 : ℚ) * (((2 : ℚ) * (x 28)) + (x 30))))
theorem predicate36 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate36 x) :
    BetaKernel.nonzeroSquare.Holds x 36 := by
  change r36.Holds x
  norm_num [r36,Row.Holds,Form.eval,hx]
  unfold Predicate36 at h
  linarith only [h]

def Predicate37 (x : ℕ → ℚ) : Prop := (((2 : ℚ) * (x 15)) ≤ ((x 8) + ((3 : ℚ) * (x 3))))
theorem predicate37 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate37 x) :
    BetaKernel.nonzeroSquare.Holds x 37 := by
  change r37.Holds x
  norm_num [r37,Row.Holds,Form.eval,hx]
  unfold Predicate37 at h
  linarith only [h]

def Predicate38 (x : ℕ → ℚ) : Prop := (((((((211358194 : ℚ) + ((-(1 : ℚ)) * (x 1))) + ((-(160 : ℚ)) * (x 4))) + ((-(160 : ℚ)) * (x 5))) + ((1940 : ℚ) * (x 6))) + ((-(160 : ℚ)) * (x 7))) < (0 : ℚ))
theorem predicate38 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate38 x) :
    BetaKernel.nonzeroSquare.Holds x 38 := by
  change r38.Holds x
  norm_num [r38,Row.Holds,Form.eval,hx]
  unfold Predicate38 at h
  linarith only [h]

def Predicate39 (x : ℕ → ℚ) : Prop := (((((((-(21541067527994279299652 : ℚ)) + ((3897828614895838 : ℚ) * (x 1))) + ((10733513081111996 : ℚ) * (x 4))) + ((5365823801004356 : ℚ) * (x 5))) + ((-(3415371313416986 : ℚ)) * (x 6))) + ((4708424560 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate39 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate39 x) :
    BetaKernel.nonzeroSquare.Holds x 39 := by
  change r39.Holds x
  norm_num [r39,Row.Holds,Form.eval,hx]
  unfold Predicate39 at h
  linarith only [h]

def Predicate40 (x : ℕ → ℚ) : Prop := (((((((-(21541035924691239555738 : ℚ)) + ((3897828177470696 : ℚ) * (x 1))) + ((10733516270788754 : ℚ) * (x 4))) + ((5365827593057234 : ℚ) * (x 5))) + ((-(3415195363687052 : ℚ)) * (x 6))) + ((9102643680 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate40 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate40 x) :
    BetaKernel.nonzeroSquare.Holds x 40 := by
  change r40.Holds x
  norm_num [r40,Row.Holds,Form.eval,hx]
  unfold Predicate40 at h
  linarith only [h]

def Predicate41 (x : ℕ → ℚ) : Prop := (((((((-(43082135032053990529270 : ℚ)) + ((7795657225460734 : ℚ) * (x 1))) + ((21467026150297830 : ℚ) * (x 4))) + ((10731647596046670 : ℚ) * (x 5))) + ((-(6830742623039108 : ℚ)) * (x 6))) + ((9416849120 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate41 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate41 x) :
    BetaKernel.nonzeroSquare.Holds x 41 := by
  change r41.Holds x
  norm_num [r41,Row.Holds,Form.eval,hx]
  unfold Predicate41 at h
  linarith only [h]

def Predicate42 (x : ℕ → ℚ) : Prop := (((((((-(43082071825447911041442 : ℚ)) + ((7795656350610450 : ℚ) * (x 1))) + ((21467032529651346 : ℚ) * (x 4))) + ((10731655180152426 : ℚ) * (x 5))) + ((-(6830390723579240 : ℚ)) * (x 6))) + ((18205287360 : ℚ) * (x 7))) ≤ (0 : ℚ))
theorem predicate42 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate42 x) :
    BetaKernel.nonzeroSquare.Holds x 42 := by
  change r42.Holds x
  norm_num [r42,Row.Holds,Form.eval,hx]
  unfold Predicate42 at h
  linarith only [h]

def Predicate43 (x : ℕ → ℚ) : Prop := x 6 ≤ 2*x 15+8*x 10+x 9+6*x 14+7*x 3
theorem predicate43 (x : ℕ → ℚ) (hx : x 0=1) (h : Predicate43 x) :
    BetaKernel.nonzeroSquare.Holds x 43 := by
  change r43.Holds x
  norm_num [r43,Row.Holds,Form.eval,hx]
  unfold Predicate43 at h
  linarith only [h]

structure NativeScalarRows (x : ℕ → ℚ) : Prop where
  row11 : Predicate11 x
  row12 : Predicate12 x
  row13 : Predicate13 x
  row14 : Predicate14 x
  row15 : Predicate15 x
  row16 : Predicate16 x
  row17 : Predicate17 x
  row18 : Predicate18 x
  row19 : Predicate19 x
  row20 : Predicate20 x
  row21 : Predicate21 x
  row22 : Predicate22 x
  row23 : Predicate23 x
  row24 : Predicate24 x
  row25 : Predicate25 x
  row26 : Predicate26 x
  row27 : Predicate27 x
  row28 : Predicate28 x
  row29 : Predicate29 x
  row30 : Predicate30 x
  row31 : Predicate31 x
  row32 : Predicate32 x

private theorem source_table_row0 (y : Fin 23 → ℚ) (h : RowSatLe y aRow0) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (y (0 : Fin 23))) + ((-(1 : ℚ)) * (y (1 : Fin 23))) + ((-(1 : ℚ)) * (y (2 : Fin 23))) + ((-(1 : ℚ)) * (y (3 : Fin 23)))) ≤ (-(1 : ℚ))) := by
  norm_num [aRow0,RowSatLe,evalRow,BASE_DEN,N] at h
  linarith only [h]
private theorem table_row0 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate0 (withTable S x) := by
  have z0 : withTable S x 18=pointA S 0 := table_coordinate S x 0
  have z1 : withTable S x 19=pointA S 1 := table_coordinate S x 1
  have z2 : withTable S x 20=pointA S 2 := table_coordinate S x 2
  have z3 : withTable S x 21=pointA S 3 := table_coordinate S x 3
  unfold Predicate0
  rw [z0,z1,z2,z3]
  exact source_table_row0 _ (sat.2 aRow0 (by simp [aRows]))
private theorem source_table_row1 (y : Fin 23 → ℚ) (h : RowSatLe y aRow2) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (y (1 : Fin 23))) + ((1 : ℚ) * (y (15 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow2,RowSatLe,evalRow,BASE_DEN,N] at h
  linarith only [h]
private theorem table_row1 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate1 (withTable S x) := by
  have z1 : withTable S x 19=pointA S 1 := table_coordinate S x 1
  have z15 : withTable S x 33=pointA S 15 := table_coordinate S x 15
  unfold Predicate1
  rw [z1,z15]
  exact source_table_row1 _ (sat.2 aRow2 (by simp [aRows]))
private theorem source_table_row2 (y : Fin 23 → ℚ) (h : RowSatLe y aRow5) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (y (2 : Fin 23))) + ((1 : ℚ) * (y (16 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow5,RowSatLe,evalRow,BASE_DEN,N] at h
  linarith only [h]
private theorem table_row2 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate2 (withTable S x) := by
  have z2 : withTable S x 20=pointA S 2 := table_coordinate S x 2
  have z16 : withTable S x 34=pointA S 16 := table_coordinate S x 16
  unfold Predicate2
  rw [z2,z16]
  exact source_table_row2 _ (sat.2 aRow5 (by simp [aRows]))
private theorem source_table_row3 (y : Fin 23 → ℚ) (h : RowSatLe y aRow8) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (y (3 : Fin 23))) + ((1 : ℚ) * (y (17 : Fin 23)))) ≤ (0 : ℚ)) := by
  norm_num [aRow8,RowSatLe,evalRow,BASE_DEN,N] at h
  linarith only [h]
private theorem table_row3 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate3 (withTable S x) := by
  have z3 : withTable S x 21=pointA S 3 := table_coordinate S x 3
  have z17 : withTable S x 35=pointA S 17 := table_coordinate S x 17
  unfold Predicate3
  rw [z3,z17]
  exact source_table_row3 _ (sat.2 aRow8 (by simp [aRows]))
private theorem source_table_row4 (y : Fin 23 → ℚ) (h : RowSatLe y aRow19) :
    (((0 : ℚ) + ((-(1048575 : ℚ)) * (y (22 : Fin 23)))) ≤ (-(5242874 : ℚ))) := by
  norm_num [aRow19,RowSatLe,evalRow,BASE_DEN,N] at h
  linarith only [h]
private theorem table_row4 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate4 (withTable S x) := by
  have z22 : withTable S x 40=pointA S 22 := table_coordinate S x 22
  unfold Predicate4
  rw [z22]
  exact source_table_row4 _ (sat.2 aRow19 (by simp [aRows]))
private theorem source_table_row5 (y : Fin 23 → ℚ) (h : RowSatLe y aRow22) :
    (((0 : ℚ) + ((524288 : ℚ) * (y (9 : Fin 23))) + ((1048576 : ℚ) * (y (14 : Fin 23))) + ((-(524288 : ℚ)) * (y (22 : Fin 23)))) ≤ (-(1048561 : ℚ))) := by
  norm_num [aRow22,RowSatLe,evalRow,BASE_DEN,N] at h
  linarith only [h]
private theorem table_row5 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate5 (withTable S x) := by
  have z9 : withTable S x 27=pointA S 9 := table_coordinate S x 9
  have z14 : withTable S x 32=pointA S 14 := table_coordinate S x 14
  have z22 : withTable S x 40=pointA S 22 := table_coordinate S x 22
  unfold Predicate5
  rw [z9,z14,z22]
  exact source_table_row5 _ (sat.2 aRow22 (by simp [aRows]))
private theorem table_row6 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate6 (withTable S x) := by
  have z0 : withTable S x 18=pointA S 0 := table_coordinate S x 0
  unfold Predicate6
  rw [z0]
  exact sat.1 0
private theorem table_row7 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate7 (withTable S x) := by
  have z1 : withTable S x 19=pointA S 1 := table_coordinate S x 1
  unfold Predicate7
  rw [z1]
  exact sat.1 1
private theorem table_row8 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate8 (withTable S x) := by
  have z3 : withTable S x 21=pointA S 3 := table_coordinate S x 3
  unfold Predicate8
  rw [z3]
  exact sat.1 3
private theorem table_row9 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate9 (withTable S x) := by
  have z9 : withTable S x 27=pointA S 9 := table_coordinate S x 9
  unfold Predicate9
  rw [z9]
  exact sat.1 9
private theorem table_row10 {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (sat : (∀ j, 0≤pointA S j) ∧ ∀ row∈aRows, RowSatLe (pointA S) row) :
    Predicate10 (withTable S x) := by
  have z12 : withTable S x 30=pointA S 12 := table_coordinate S x 12
  unfold Predicate10
  rw [z12]
  exact sat.1 12
theorem common_rows {D : KerD45Data} (S : KerD45Syzygy D) (x : ℕ → ℚ)
    (window : Window D) (p0 : S.P0≠0)
    (gate : D.W_F+1-5*wY+2*(D.n0+D.n1)<421270)
    (rows : NativeScalarRows (withTable S x)) :
    ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds (withTable S x) i := by
  have sat := realizeA_gate S p0 (by omega) window
  have hx : withTable S x 0=1 := overlay_zero tableSlot (pointA S) x
  suffices proof : ∀ i : Fin 33, BetaKernel.nonzeroSquare.Holds (withTable S x) i.val by
    exact fun i hi => proof ⟨i,hi⟩
  intro i
  fin_cases i
  · exact predicate0 _ hx (table_row0 S x sat)
  · exact predicate1 _ hx (table_row1 S x sat)
  · exact predicate2 _ hx (table_row2 S x sat)
  · exact predicate3 _ hx (table_row3 S x sat)
  · exact predicate4 _ hx (table_row4 S x sat)
  · exact predicate5 _ hx (table_row5 S x sat)
  · exact predicate6 _ hx (table_row6 S x sat)
  · exact predicate7 _ hx (table_row7 S x sat)
  · exact predicate8 _ hx (table_row8 S x sat)
  · exact predicate9 _ hx (table_row9 S x sat)
  · exact predicate10 _ hx (table_row10 S x sat)
  · exact predicate11 _ hx (rows.row11)
  · exact predicate12 _ hx (rows.row12)
  · exact predicate13 _ hx (rows.row13)
  · exact predicate14 _ hx (rows.row14)
  · exact predicate15 _ hx (rows.row15)
  · exact predicate16 _ hx (rows.row16)
  · exact predicate17 _ hx (rows.row17)
  · exact predicate18 _ hx (rows.row18)
  · exact predicate19 _ hx (rows.row19)
  · exact predicate20 _ hx (rows.row20)
  · exact predicate21 _ hx (rows.row21)
  · exact predicate22 _ hx (rows.row22)
  · exact predicate23 _ hx (rows.row23)
  · exact predicate24 _ hx (rows.row24)
  · exact predicate25 _ hx (rows.row25)
  · exact predicate26 _ hx (rows.row26)
  · exact predicate27 _ hx (rows.row27)
  · exact predicate28 _ hx (rows.row28)
  · exact predicate29 _ hx (rows.row29)
  · exact predicate30 _ hx (rows.row30)
  · exact predicate31 _ hx (rows.row31)
  · exact predicate32 _ hx (rows.row32)
def PriceFailure (x : ℕ → ℚ) : Prop := Predicate33 x ∨ Predicate38 x ∨ Predicate39 x ∨ Predicate40 x ∨ Predicate41 x ∨ Predicate42 x
def PoleBound (x : ℕ → ℚ) : Prop := (Predicate34 x ∧ Predicate43 x) ∨ Predicate37 x
def MinorUpper (x : ℕ → ℚ) : Prop := Predicate35 x ∨ Predicate36 x

private theorem exclude_case0 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate33 x) (h : Predicate34 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case0.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active0,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate33 x hx p
  · exact predicate34 x hx h
  · exact predicate35 x hx u

private theorem exclude_case1 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate33 x) (h : Predicate34 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case1.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active1,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate33 x hx p
  · exact predicate34 x hx h
  · exact predicate36 x hx u

private theorem exclude_case2 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate33 x) (h : Predicate37 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case2.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active2,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate33 x hx p
  · exact predicate35 x hx u
  · exact predicate37 x hx h

private theorem exclude_case3 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate33 x) (h : Predicate37 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case3.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active3,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate33 x hx p
  · exact predicate36 x hx u
  · exact predicate37 x hx h

private theorem exclude_case4 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate38 x) (h : Predicate34 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case4.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active4,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h
  · exact predicate35 x hx u
  · exact predicate38 x hx p

private theorem exclude_case5 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate38 x) (h : Predicate34 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case5.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active5,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h
  · exact predicate36 x hx u
  · exact predicate38 x hx p

private theorem exclude_case6 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate38 x) (h : Predicate37 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case6.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active6,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate35 x hx u
  · exact predicate37 x hx h
  · exact predicate38 x hx p

private theorem exclude_case7 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate38 x) (h : Predicate37 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case7.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active7,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate36 x hx u
  · exact predicate37 x hx h
  · exact predicate38 x hx p

private theorem exclude_case8 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate39 x) (h : Predicate34 x ∧ Predicate43 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case8.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active8,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h.1
  · exact predicate35 x hx u
  · exact predicate39 x hx p
  · exact predicate43 x hx h.2

private theorem exclude_case9 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate39 x) (h : Predicate34 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case9.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active9,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h
  · exact predicate36 x hx u
  · exact predicate39 x hx p

private theorem exclude_case10 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate39 x) (h : Predicate37 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case10.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active10,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate35 x hx u
  · exact predicate37 x hx h
  · exact predicate39 x hx p

private theorem exclude_case11 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate39 x) (h : Predicate37 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case11.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active11,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate36 x hx u
  · exact predicate37 x hx h
  · exact predicate39 x hx p

private theorem exclude_case12 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate40 x) (h : Predicate34 x ∧ Predicate43 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case12.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active12,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h.1
  · exact predicate35 x hx u
  · exact predicate40 x hx p
  · exact predicate43 x hx h.2

private theorem exclude_case13 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate40 x) (h : Predicate34 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case13.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active13,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h
  · exact predicate36 x hx u
  · exact predicate40 x hx p

private theorem exclude_case14 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate40 x) (h : Predicate37 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case14.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active14,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate35 x hx u
  · exact predicate37 x hx h
  · exact predicate40 x hx p

private theorem exclude_case15 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate40 x) (h : Predicate37 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case15.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active15,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate36 x hx u
  · exact predicate37 x hx h
  · exact predicate40 x hx p

private theorem exclude_case16 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate41 x) (h : Predicate34 x ∧ Predicate43 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case16.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active16,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h.1
  · exact predicate35 x hx u
  · exact predicate41 x hx p
  · exact predicate43 x hx h.2

private theorem exclude_case17 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate41 x) (h : Predicate34 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case17.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active17,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h
  · exact predicate36 x hx u
  · exact predicate41 x hx p

private theorem exclude_case18 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate41 x) (h : Predicate37 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case18.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active18,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate35 x hx u
  · exact predicate37 x hx h
  · exact predicate41 x hx p

private theorem exclude_case19 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate41 x) (h : Predicate37 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case19.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active19,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate36 x hx u
  · exact predicate37 x hx h
  · exact predicate41 x hx p

private theorem exclude_case20 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate42 x) (h : Predicate34 x ∧ Predicate43 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case20.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active20,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h.1
  · exact predicate35 x hx u
  · exact predicate42 x hx p
  · exact predicate43 x hx h.2

private theorem exclude_case21 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate42 x) (h : Predicate34 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case21.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active21,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate34 x hx h
  · exact predicate36 x hx u
  · exact predicate42 x hx p

private theorem exclude_case22 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate42 x) (h : Predicate37 x) (u : Predicate35 x) : False := by
  apply BetaKernel.nonzeroSquare.case22.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active22,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate35 x hx u
  · exact predicate37 x hx h
  · exact predicate42 x hx p

private theorem exclude_case23 (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (p : Predicate42 x) (h : Predicate37 x) (u : Predicate36 x) : False := by
  apply BetaKernel.nonzeroSquare.case23.infeasible x hx
  intro i active
  simp [BetaKernel.nonzeroSquare.active23,List.contains_cons] at active
  rcases active with c | rfl | rfl | rfl
  · exact rows i c
  · exact predicate36 x hx u
  · exact predicate37 x hx h
  · exact predicate42 x hx p

theorem exclude_rows (x : ℕ → ℚ) (hx : x 0=1)
    (rows : ∀ i, i<33 → BetaKernel.nonzeroSquare.Holds x i)
    (price : PriceFailure x) (pole : PoleBound x) (upper : MinorUpper x) : False := by
  rcases price with p|p|p|p|p|p <;> rcases pole with h|h <;> rcases upper with u|u
  · exact exclude_case0 x hx rows p h.1 u
  · exact exclude_case1 x hx rows p h.1 u
  · exact exclude_case2 x hx rows p h u
  · exact exclude_case3 x hx rows p h u
  · exact exclude_case4 x hx rows p h.1 u
  · exact exclude_case5 x hx rows p h.1 u
  · exact exclude_case6 x hx rows p h u
  · exact exclude_case7 x hx rows p h u
  · exact exclude_case8 x hx rows p h u
  · exact exclude_case9 x hx rows p h.1 u
  · exact exclude_case10 x hx rows p h u
  · exact exclude_case11 x hx rows p h u
  · exact exclude_case12 x hx rows p h u
  · exact exclude_case13 x hx rows p h.1 u
  · exact exclude_case14 x hx rows p h u
  · exact exclude_case15 x hx rows p h u
  · exact exclude_case16 x hx rows p h u
  · exact exclude_case17 x hx rows p h.1 u
  · exact exclude_case18 x hx rows p h u
  · exact exclude_case19 x hx rows p h u
  · exact exclude_case20 x hx rows p h u
  · exact exclude_case21 x hx rows p h.1 u
  · exact exclude_case22 x hx rows p h u
  · exact exclude_case23 x hx rows p h u
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.nonzeroSquare
