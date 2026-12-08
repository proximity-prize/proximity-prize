import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleArithmetic
import ProximityPrize.SubmissionBinaryLower.BetaKernelZeroMiddleProfile
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
open Polynomial B6401Params B6402HardFactor B6407IntFarkas
open B6407Table4Common B6407NativeLabelAssembly
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

noncomputable def sample (D : KerD45Data) (x : Fin 21 → ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => (D.W_F : ℚ)
  | 2 => (D.n0 : ℚ)
  | 3 => (D.n1 : ℚ)
  | 4 => (D.n3 : ℚ)
  | 5 => (exceptional D : ℚ)
  | j => x ⟨(j-6)%21,Nat.mod_lt _ (by decide)⟩

def PriceFailure (x : ℕ → ℚ) : Prop :=
  (((211413319 : ℚ) + ((-(160 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 3)) + ((1940 : ℚ) * (x 4)) + ((-(160 : ℚ)) * (x 5))) < (0 : ℚ)) ∨
  (((216656194 : ℚ) + ((-(1 : ℚ)) * (x 1)) + ((-(160 : ℚ)) * (x 2)) + ((-(160 : ℚ)) * (x 3)) + ((1940 : ℚ) * (x 4)) + ((-(160 : ℚ)) * (x 5))) < (0 : ℚ)) ∨
  (((-(23877947191765590325652 : ℚ)) + ((4330922814895838 : ℚ) * (x 1)) + ((11926129281111996 : ℚ) * (x 2)) + ((5962028001004356 : ℚ) * (x 3)) + ((-(3794857713416986 : ℚ)) * (x 4)) + ((4708424560 : ℚ) * (x 5))) ≤ (0 : ℚ)) ∨
  (((-(23877913270984148265738 : ℚ)) + ((4330922377470696 : ℚ) * (x 1)) + ((11926132470788754 : ℚ) * (x 2)) + ((5962031793057234 : ℚ) * (x 3)) + ((-(3794681763687052 : ℚ)) * (x 4)) + ((9102643680 : ℚ) * (x 5))) ≤ (0 : ℚ)) ∨
  (((-(47755894359653189923270 : ℚ)) + ((8661845625460734 : ℚ) * (x 1)) + ((23852258550297830 : ℚ) * (x 2)) + ((11924055996046670 : ℚ) * (x 3)) + ((-(7589715423039108 : ℚ)) * (x 4)) + ((9416849120 : ℚ) * (x 5))) ≤ (0 : ℚ)) ∨
  (((-(47755826518090305803442 : ℚ)) + ((8661844750610450 : ℚ) * (x 1)) + ((23852264929651346 : ℚ) * (x 2)) + ((11924063580152426 : ℚ) * (x 3)) + ((-(7589363523579240 : ℚ)) * (x 4)) + ((18205287360 : ℚ) * (x 5))) ≤ (0 : ℚ))

private def projected0_0 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked0_0 : checkPick (rows false false 0) projected0_0 (0,3) = true := by decide +kernel
theorem native0_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_0
  norm_num [projected0_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_1 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked0_1 : checkPick (rows false false 0) projected0_1 (0,4) = true := by decide +kernel
theorem native0_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_1
  norm_num [projected0_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_2 : SparseRow := ⟨[(1,8388608), (2,25165824), (3,25165824), (14,-8388608), (15,-25165824), (17,-8388608)], 15, 1048576⟩
private theorem checked0_2 : checkPick (rows false false 0) projected0_2 (0,13) = true := by decide +kernel
theorem native0_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_2
  norm_num [projected0_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_3 : SparseRow := ⟨[(6,8388608), (7,8388608), (14,-8388608), (15,-8388608), (16,-8388608), (13,-8388608)], 15, 1048576⟩
private theorem checked0_3 : checkPick (rows false false 0) projected0_3 (0,21) = true := by decide +kernel
theorem native0_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (6 : Fin 21))) + ((1048576 : ℚ) * (x (7 : Fin 21))) + ((-(1048576 : ℚ)) * (x (13 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(1048576 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_3
  norm_num [projected0_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_4 : SparseRow := ⟨[(18,16777216), (17,-8388608), (1,8388608), (2,25165824), (3,25165824), (14,-8388608), (15,-25165824), (16,-8388608)], 15, 1048576⟩
private theorem checked0_4 : checkPick (rows false false 0) projected0_4 (0,26) = true := by decide +kernel
theorem native0_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21))) + ((2097152 : ℚ) * (x (18 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_4
  norm_num [projected0_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_5 : SparseRow := ⟨[(9,-8388608), (13,8388608)], 524303, 1048576⟩
private theorem checked0_5 : checkPick (rows false false 0) projected0_5 (0,28) = true := by decide +kernel
theorem native0_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (13 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_5
  norm_num [projected0_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_6 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked0_6 : checkPick (rows false false 0) projected0_6 (0,29) = true := by decide +kernel
theorem native0_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_6
  norm_num [projected0_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_7 : SparseRow := ⟨[(10,-8388608), (17,-8388608), (1,8388608), (2,25165824), (3,58720256), (4,33554432), (0,8388608), (9,41943040), (14,16777216), (15,16777216), (16,16777216)], 15, 1048576⟩
private theorem checked0_7 : checkPick (rows false false 0) projected0_7 (0,32) = true := by decide +kernel
theorem native0_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((7340032 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (4 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((2097152 : ℚ) * (x (15 : Fin 21))) + ((2097152 : ℚ) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_7
  norm_num [projected0_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_8 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (10,8388608), (20,4194304), (9,33554432)], 3670031, 1048576⟩
private theorem checked0_8 : checkPick (rows false false 0) projected0_8 (0,33) = true := by decide +kernel
theorem native0_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21))) + ((524288 : ℚ) * (x (20 : Fin 21)))) ≤ (3670031 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_8
  norm_num [projected0_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_9 : SparseRow := ⟨[(1,25165824), (2,25165824), (3,25165824), (14,-25165824), (15,-25165824), (16,-16777216), (18,-16777216), (17,-8388608)], 15, 1048576⟩
private theorem checked0_9 : checkPick (rows false false 0) projected0_9 (0,34) = true := by decide +kernel
theorem native0_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((3145728 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(3145728 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(2097152 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21))) + ((-(2097152 : ℚ)) * (x (18 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_9
  norm_num [projected0_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_10 : SparseRow := ⟨[(10,8388608), (17,-8388608), (1,8388608), (2,25165824), (3,-8388608), (4,-33554432), (0,-8388608), (14,-41943040), (15,-67108864), (16,-25165824)], 15, 1048576⟩
private theorem checked0_10 : checkPick (rows false false 0) projected0_10 (0,36) = true := by decide +kernel
theorem native0_10 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((-(1048576 : ℚ)) * (x (3 : Fin 21))) + ((-(4194304 : ℚ)) * (x (4 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(8388608 : ℚ)) * (x (15 : Fin 21))) + ((-(3145728 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_10
  norm_num [projected0_10, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected0_11 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked0_11 : checkPick (rows false false 0) projected0_11 (2,0) = true := by decide +kernel
theorem native0_11 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked0_11
  norm_num [projected0_11, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch0 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=false) (hc : w.bCase=0)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b0_native.impossible (sample d.D w.point) rfl
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds1 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 3
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds3 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 6
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_0 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_1 w.point ub eq
  · apply holds8 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_2 w.point ub eq
  · apply holds9 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_3 w.point ub eq
  · apply holds10 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_4 w.point ub eq
  · apply holds11 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_5 w.point ub eq
  · apply holds12 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_6 w.point ub eq
  · apply holds13 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_7 w.point ub eq
  · apply holds14 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_8 w.point ub eq
  · apply holds15 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_9 w.point ub eq
  · apply holds16 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_10 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native0_11 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected1_0 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
private theorem checked1_0 : checkPick (rows false false 1) projected1_0 (0,0) = true := by decide +kernel
theorem native1_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_0
  norm_num [projected1_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_1 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked1_1 : checkPick (rows false false 1) projected1_1 (0,2) = true := by decide +kernel
theorem native1_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_1
  norm_num [projected1_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_2 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked1_2 : checkPick (rows false false 1) projected1_2 (0,3) = true := by decide +kernel
theorem native1_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_2
  norm_num [projected1_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_3 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked1_3 : checkPick (rows false false 1) projected1_3 (0,4) = true := by decide +kernel
theorem native1_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_3
  norm_num [projected1_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked1_4 : checkPick (rows false false 1) projected1_4 (0,17) = true := by decide +kernel
theorem native1_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_4
  norm_num [projected1_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_5 : SparseRow := ⟨[(6,8388608), (7,8388608), (14,-8388608), (15,-8388608), (16,-8388608), (13,-8388608)], 15, 1048576⟩
private theorem checked1_5 : checkPick (rows false false 1) projected1_5 (0,21) = true := by decide +kernel
theorem native1_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (6 : Fin 21))) + ((1048576 : ℚ) * (x (7 : Fin 21))) + ((-(1048576 : ℚ)) * (x (13 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(1048576 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_5
  norm_num [projected1_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_6 : SparseRow := ⟨[(9,-8388608), (13,8388608)], 524303, 1048576⟩
private theorem checked1_6 : checkPick (rows false false 1) projected1_6 (0,28) = true := by decide +kernel
theorem native1_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (13 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_6
  norm_num [projected1_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_7 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked1_7 : checkPick (rows false false 1) projected1_7 (0,29) = true := by decide +kernel
theorem native1_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_7
  norm_num [projected1_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_8 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (9,41943040), (11,16777216)], 3145743, 1048576⟩
private theorem checked1_8 : checkPick (rows false false 1) projected1_8 (0,30) = true := by decide +kernel
theorem native1_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((2097152 : ℚ) * (x (11 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21)))) ≤ (3145743 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_8
  norm_num [projected1_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_9 : SparseRow := ⟨[(10,-8388608), (17,-8388608), (1,8388608), (2,25165824), (3,58720256), (4,33554432), (0,8388608), (9,41943040), (14,16777216), (15,16777216), (16,16777216)], 15, 1048576⟩
private theorem checked1_9 : checkPick (rows false false 1) projected1_9 (0,32) = true := by decide +kernel
theorem native1_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((7340032 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (4 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((2097152 : ℚ) * (x (15 : Fin 21))) + ((2097152 : ℚ) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_9
  norm_num [projected1_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_10 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked1_10 : checkPick (rows false false 1) projected1_10 (2,0) = true := by decide +kernel
theorem native1_10 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_10
  norm_num [projected1_10, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected1_11 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked1_11 : checkPick (rows false false 1) projected1_11 (1,1) = true := by decide +kernel
theorem native1_11 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked1_11
  norm_num [projected1_11, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch1 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=false) (hc : w.bCase=1)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b1_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds3 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 6
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds22 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_0 w.point ub eq
  · apply holds23 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_1 w.point ub eq
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_2 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_3 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_4 w.point ub eq
  · apply holds9 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_5 w.point ub eq
  · apply holds11 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_6 w.point ub eq
  · apply holds12 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_7 w.point ub eq
  · apply holds25 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_8 w.point ub eq
  · apply holds13 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_9 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_10 w.point ub eq
  · apply holds26 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native1_11 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected3_0 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked3_0 : checkPick (rows false false 3) projected3_0 (0,2) = true := by decide +kernel
theorem native3_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_0
  norm_num [projected3_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_1 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked3_1 : checkPick (rows false false 3) projected3_1 (0,3) = true := by decide +kernel
theorem native3_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_1
  norm_num [projected3_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_2 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
private theorem checked3_2 : checkPick (rows false false 3) projected3_2 (1,0) = true := by decide +kernel
theorem native3_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (3 : Fin 21)))) ≤ (1 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_2
  norm_num [projected3_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_3 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked3_3 : checkPick (rows false false 3) projected3_3 (0,14) = true := by decide +kernel
theorem native3_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_3
  norm_num [projected3_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked3_4 : checkPick (rows false false 3) projected3_4 (0,17) = true := by decide +kernel
theorem native3_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_4
  norm_num [projected3_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_5 : SparseRow := ⟨[(1,8388608), (2,50331648), (3,100663296), (4,50331648), (11,-25165824), (17,-8388608)], 15, 1048576⟩
private theorem checked3_5 : checkPick (rows false false 3) projected3_5 (0,24) = true := by decide +kernel
theorem native3_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((6291456 : ℚ) * (x (2 : Fin 21))) + ((12582912 : ℚ) * (x (3 : Fin 21))) + ((6291456 : ℚ) * (x (4 : Fin 21))) + ((-(3145728 : ℚ)) * (x (11 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_5
  norm_num [projected3_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_6 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked3_6 : checkPick (rows false false 3) projected3_6 (0,29) = true := by decide +kernel
theorem native3_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_6
  norm_num [projected3_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_7 : SparseRow := ⟨[(9,33554432), (0,-67108864), (1,-25165824), (14,-41943040), (15,-92274688), (16,-67108864), (10,-16777216), (17,-8388608), (2,25165824), (3,25165824)], 15, 1048576⟩
private theorem checked3_7 : checkPick (rows false false 3) projected3_7 (0,31) = true := by decide +kernel
theorem native3_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(8388608 : ℚ)) * (x (0 : Fin 21))) + ((-(3145728 : ℚ)) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (9 : Fin 21))) + ((-(2097152 : ℚ)) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(11534336 : ℚ)) * (x (15 : Fin 21))) + ((-(8388608 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_7
  norm_num [projected3_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_8 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked3_8 : checkPick (rows false false 3) projected3_8 (2,0) = true := by decide +kernel
theorem native3_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_8
  norm_num [projected3_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected3_9 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked3_9 : checkPick (rows false false 3) projected3_9 (1,1) = true := by decide +kernel
theorem native3_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked3_9
  norm_num [projected3_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch3 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=false) (hc : w.bCase=3)
    (fail : PriceFailure (sample d.D w.point)) : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  rcases fail with A | A | A | A | A | A
  · apply b3_0.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds35 _ rfl
      exact A
  · apply b3_1.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds36 _ rfl
      exact A
  · apply b3_2.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_5 w.point ub eq
    · apply holds12 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds44 _ rfl
      exact A
  · apply b3_3.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_5 w.point ub eq
    · apply holds12 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds45 _ rfl
      exact A
  · apply b3_4.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_5 w.point ub eq
    · apply holds12 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds46 _ rfl
      exact A
  · apply b3_5.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_5 w.point ub eq
    · apply holds12 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native3_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds47 _ rfl
      exact A

private def projected4_0 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked4_0 : checkPick (rows false false 4) projected4_0 (0,3) = true := by decide +kernel
theorem native4_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_0
  norm_num [projected4_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_1 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked4_1 : checkPick (rows false false 4) projected4_1 (0,4) = true := by decide +kernel
theorem native4_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_1
  norm_num [projected4_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_2 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked4_2 : checkPick (rows false false 4) projected4_2 (0,17) = true := by decide +kernel
theorem native4_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_2
  norm_num [projected4_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_3 : SparseRow := ⟨[(6,8388608), (7,8388608), (14,-8388608), (15,-8388608), (16,-8388608), (13,-8388608)], 15, 1048576⟩
private theorem checked4_3 : checkPick (rows false false 4) projected4_3 (0,21) = true := by decide +kernel
theorem native4_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (6 : Fin 21))) + ((1048576 : ℚ) * (x (7 : Fin 21))) + ((-(1048576 : ℚ)) * (x (13 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(1048576 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_3
  norm_num [projected4_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_4 : SparseRow := ⟨[(9,-8388608), (13,8388608)], 524303, 1048576⟩
private theorem checked4_4 : checkPick (rows false false 4) projected4_4 (0,28) = true := by decide +kernel
theorem native4_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (13 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_4
  norm_num [projected4_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_5 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked4_5 : checkPick (rows false false 4) projected4_5 (0,29) = true := by decide +kernel
theorem native4_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_5
  norm_num [projected4_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_6 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (9,41943040), (11,16777216)], 3145743, 1048576⟩
private theorem checked4_6 : checkPick (rows false false 4) projected4_6 (0,30) = true := by decide +kernel
theorem native4_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((2097152 : ℚ) * (x (11 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21)))) ≤ (3145743 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_6
  norm_num [projected4_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_7 : SparseRow := ⟨[(17,-8388608), (10,-8388608), (1,16777216), (2,33554432), (3,33554432), (14,-16777216), (15,-33554432)], 15, 1048576⟩
private theorem checked4_7 : checkPick (rows false false 4) projected4_7 (0,31) = true := by decide +kernel
theorem native4_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((2097152 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (2 : Fin 21))) + ((4194304 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(4194304 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_7
  norm_num [projected4_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_8 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked4_8 : checkPick (rows false false 4) projected4_8 (2,0) = true := by decide +kernel
theorem native4_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_8
  norm_num [projected4_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected4_9 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked4_9 : checkPick (rows false false 4) projected4_9 (1,1) = true := by decide +kernel
theorem native4_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked4_9
  norm_num [projected4_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch4 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=false) (hc : w.bCase=4)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b4_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds3 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 6
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds40 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 16
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_0 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_1 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_2 w.point ub eq
  · apply holds9 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_3 w.point ub eq
  · apply holds11 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_4 w.point ub eq
  · apply holds12 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_5 w.point ub eq
  · apply holds25 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_6 w.point ub eq
  · apply holds48 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_7 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_8 w.point ub eq
  · apply holds26 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native4_9 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected5_0 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked5_0 : checkPick (rows false false 5) projected5_0 (0,3) = true := by decide +kernel
theorem native5_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_0
  norm_num [projected5_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_1 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked5_1 : checkPick (rows false false 5) projected5_1 (0,4) = true := by decide +kernel
theorem native5_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_1
  norm_num [projected5_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_2 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked5_2 : checkPick (rows false false 5) projected5_2 (0,17) = true := by decide +kernel
theorem native5_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_2
  norm_num [projected5_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_3 : SparseRow := ⟨[(6,8388608), (7,8388608), (14,-8388608), (15,-8388608), (16,-8388608), (13,-8388608)], 15, 1048576⟩
private theorem checked5_3 : checkPick (rows false false 5) projected5_3 (0,21) = true := by decide +kernel
theorem native5_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (6 : Fin 21))) + ((1048576 : ℚ) * (x (7 : Fin 21))) + ((-(1048576 : ℚ)) * (x (13 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(1048576 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_3
  norm_num [projected5_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_4 : SparseRow := ⟨[(9,-8388608), (13,8388608)], 524303, 1048576⟩
private theorem checked5_4 : checkPick (rows false false 5) projected5_4 (0,28) = true := by decide +kernel
theorem native5_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (13 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_4
  norm_num [projected5_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_5 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked5_5 : checkPick (rows false false 5) projected5_5 (0,29) = true := by decide +kernel
theorem native5_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_5
  norm_num [projected5_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_6 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (9,41943040), (11,16777216)], 3145743, 1048576⟩
private theorem checked5_6 : checkPick (rows false false 5) projected5_6 (0,30) = true := by decide +kernel
theorem native5_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((2097152 : ℚ) * (x (11 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21)))) ≤ (3145743 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_6
  norm_num [projected5_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_7 : SparseRow := ⟨[(17,-8388608), (10,-8388608), (1,16777216), (2,33554432), (3,33554432), (14,-16777216), (15,-33554432)], 15, 1048576⟩
private theorem checked5_7 : checkPick (rows false false 5) projected5_7 (0,31) = true := by decide +kernel
theorem native5_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((2097152 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (2 : Fin 21))) + ((4194304 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(4194304 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_7
  norm_num [projected5_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_8 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked5_8 : checkPick (rows false false 5) projected5_8 (2,0) = true := by decide +kernel
theorem native5_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_8
  norm_num [projected5_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected5_9 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked5_9 : checkPick (rows false false 5) projected5_9 (1,1) = true := by decide +kernel
theorem native5_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked5_9
  norm_num [projected5_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch5 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=false) (hc : w.bCase=5)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b5_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds3 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 6
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds40 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 16
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_0 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_1 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_2 w.point ub eq
  · apply holds9 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_3 w.point ub eq
  · apply holds11 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_4 w.point ub eq
  · apply holds12 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_5 w.point ub eq
  · apply holds25 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_6 w.point ub eq
  · apply holds48 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_7 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_8 w.point ub eq
  · apply holds26 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native5_9 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected6_0 : SparseRow := ⟨[(1,8388608), (2,25165824), (3,25165824), (14,-8388608), (15,-25165824), (17,-8388608)], 15, 1048576⟩
private theorem checked6_0 : checkPick (rows false true 0) projected6_0 (0,13) = true := by decide +kernel
theorem native6_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_0
  norm_num [projected6_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_1 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked6_1 : checkPick (rows false true 0) projected6_1 (0,17) = true := by decide +kernel
theorem native6_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_1
  norm_num [projected6_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_2 : SparseRow := ⟨[(18,16777216), (17,-8388608), (1,8388608), (2,25165824), (3,25165824), (14,-8388608), (15,-25165824), (16,-8388608)], 15, 1048576⟩
private theorem checked6_2 : checkPick (rows false true 0) projected6_2 (0,26) = true := by decide +kernel
theorem native6_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21))) + ((2097152 : ℚ) * (x (18 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_2
  norm_num [projected6_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_3 : SparseRow := ⟨[(9,-8388608), (12,8388608)], 524303, 1048576⟩
private theorem checked6_3 : checkPick (rows false true 0) projected6_3 (0,27) = true := by decide +kernel
theorem native6_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (12 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_3
  norm_num [projected6_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_4 : SparseRow := ⟨[(17,8388608), (10,-8388608), (12,-33554432)], 15, 1048576⟩
private theorem checked6_4 : checkPick (rows false true 0) projected6_4 (0,29) = true := by decide +kernel
theorem native6_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(4194304 : ℚ)) * (x (12 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_4
  norm_num [projected6_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_5 : SparseRow := ⟨[(10,-8388608), (17,-8388608), (1,8388608), (2,25165824), (3,58720256), (4,33554432), (0,8388608), (9,41943040), (14,16777216), (15,16777216), (16,16777216)], 15, 1048576⟩
private theorem checked6_5 : checkPick (rows false true 0) projected6_5 (0,32) = true := by decide +kernel
theorem native6_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((7340032 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (4 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((2097152 : ℚ) * (x (15 : Fin 21))) + ((2097152 : ℚ) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_5
  norm_num [projected6_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_6 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (10,8388608), (20,4194304), (9,33554432)], 3670031, 1048576⟩
private theorem checked6_6 : checkPick (rows false true 0) projected6_6 (0,33) = true := by decide +kernel
theorem native6_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21))) + ((524288 : ℚ) * (x (20 : Fin 21)))) ≤ (3670031 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_6
  norm_num [projected6_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_7 : SparseRow := ⟨[(1,25165824), (2,25165824), (3,25165824), (14,-25165824), (15,-25165824), (16,-16777216), (18,-16777216), (17,-8388608)], 15, 1048576⟩
private theorem checked6_7 : checkPick (rows false true 0) projected6_7 (0,34) = true := by decide +kernel
theorem native6_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((3145728 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(3145728 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(2097152 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21))) + ((-(2097152 : ℚ)) * (x (18 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_7
  norm_num [projected6_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_8 : SparseRow := ⟨[(10,8388608), (17,-8388608), (1,8388608), (2,25165824), (3,-8388608), (4,-33554432), (0,-8388608), (14,-41943040), (15,-67108864), (16,-25165824)], 15, 1048576⟩
private theorem checked6_8 : checkPick (rows false true 0) projected6_8 (0,36) = true := by decide +kernel
theorem native6_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((-(1048576 : ℚ)) * (x (3 : Fin 21))) + ((-(4194304 : ℚ)) * (x (4 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(8388608 : ℚ)) * (x (15 : Fin 21))) + ((-(3145728 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_8
  norm_num [projected6_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected6_9 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked6_9 : checkPick (rows false true 0) projected6_9 (2,0) = true := by decide +kernel
theorem native6_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked6_9
  norm_num [projected6_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch6 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=true) (hc : w.bCase=0)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b6_native.impossible (sample d.D w.point) rfl
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds1 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 3
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds8 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_0 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_1 w.point ub eq
  · apply holds10 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_2 w.point ub eq
  · apply holds49 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_3 w.point ub eq
  · apply holds50 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_4 w.point ub eq
  · apply holds13 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_5 w.point ub eq
  · apply holds14 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_6 w.point ub eq
  · apply holds15 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_7 w.point ub eq
  · apply holds16 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_8 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native6_9 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring

private def projected7_0 : SparseRow := ⟨[(0,-8388608), (5,8388608)], 0, 1⟩
private theorem checked7_0 : checkPick (rows false true 1) projected7_0 (0,0) = true := by decide +kernel
theorem native7_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (5 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_0
  norm_num [projected7_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_1 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked7_1 : checkPick (rows false true 1) projected7_1 (0,2) = true := by decide +kernel
theorem native7_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_1
  norm_num [projected7_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_2 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked7_2 : checkPick (rows false true 1) projected7_2 (0,3) = true := by decide +kernel
theorem native7_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_2
  norm_num [projected7_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_3 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked7_3 : checkPick (rows false true 1) projected7_3 (0,4) = true := by decide +kernel
theorem native7_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_3
  norm_num [projected7_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked7_4 : checkPick (rows false true 1) projected7_4 (0,17) = true := by decide +kernel
theorem native7_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_4
  norm_num [projected7_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_5 : SparseRow := ⟨[(6,8388608), (7,8388608), (14,-8388608), (15,-8388608), (16,-8388608), (13,-8388608)], 15, 1048576⟩
private theorem checked7_5 : checkPick (rows false true 1) projected7_5 (0,21) = true := by decide +kernel
theorem native7_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (6 : Fin 21))) + ((1048576 : ℚ) * (x (7 : Fin 21))) + ((-(1048576 : ℚ)) * (x (13 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(1048576 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_5
  norm_num [projected7_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_6 : SparseRow := ⟨[(9,-8388608), (12,8388608)], 524303, 1048576⟩
private theorem checked7_6 : checkPick (rows false true 1) projected7_6 (0,27) = true := by decide +kernel
theorem native7_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (12 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_6
  norm_num [projected7_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_7 : SparseRow := ⟨[(9,-8388608), (13,8388608)], 524303, 1048576⟩
private theorem checked7_7 : checkPick (rows false true 1) projected7_7 (0,28) = true := by decide +kernel
theorem native7_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (13 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_7
  norm_num [projected7_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_8 : SparseRow := ⟨[(17,8388608), (10,-8388608), (12,-33554432)], 15, 1048576⟩
private theorem checked7_8 : checkPick (rows false true 1) projected7_8 (0,29) = true := by decide +kernel
theorem native7_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(4194304 : ℚ)) * (x (12 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_8
  norm_num [projected7_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_9 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (9,41943040), (11,16777216)], 3145743, 1048576⟩
private theorem checked7_9 : checkPick (rows false true 1) projected7_9 (0,30) = true := by decide +kernel
theorem native7_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((2097152 : ℚ) * (x (11 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21)))) ≤ (3145743 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_9
  norm_num [projected7_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_10 : SparseRow := ⟨[(10,-8388608), (17,-8388608), (1,8388608), (2,25165824), (3,58720256), (4,33554432), (0,8388608), (9,41943040), (14,16777216), (15,16777216), (16,16777216)], 15, 1048576⟩
private theorem checked7_10 : checkPick (rows false true 1) projected7_10 (0,32) = true := by decide +kernel
theorem native7_10 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((7340032 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (4 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((2097152 : ℚ) * (x (15 : Fin 21))) + ((2097152 : ℚ) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_10
  norm_num [projected7_10, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_11 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked7_11 : checkPick (rows false true 1) projected7_11 (2,0) = true := by decide +kernel
theorem native7_11 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_11
  norm_num [projected7_11, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected7_12 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked7_12 : checkPick (rows false true 1) projected7_12 (1,1) = true := by decide +kernel
theorem native7_12 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked7_12
  norm_num [projected7_12, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch7 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=true) (hc : w.bCase=1)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b7_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds3 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 6
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds22 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_0 w.point ub eq
  · apply holds23 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_1 w.point ub eq
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_2 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_3 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_4 w.point ub eq
  · apply holds9 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_5 w.point ub eq
  · apply holds49 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_6 w.point ub eq
  · apply holds11 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_7 w.point ub eq
  · apply holds50 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_8 w.point ub eq
  · apply holds25 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_9 w.point ub eq
  · apply holds13 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_10 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_11 w.point ub eq
  · apply holds26 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native7_12 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected9_0 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked9_0 : checkPick (rows false true 3) projected9_0 (0,2) = true := by decide +kernel
theorem native9_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_0
  norm_num [projected9_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_1 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked9_1 : checkPick (rows false true 3) projected9_1 (0,3) = true := by decide +kernel
theorem native9_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_1
  norm_num [projected9_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_2 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
private theorem checked9_2 : checkPick (rows false true 3) projected9_2 (1,0) = true := by decide +kernel
theorem native9_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (3 : Fin 21)))) ≤ (1 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_2
  norm_num [projected9_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_3 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked9_3 : checkPick (rows false true 3) projected9_3 (0,14) = true := by decide +kernel
theorem native9_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_3
  norm_num [projected9_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked9_4 : checkPick (rows false true 3) projected9_4 (0,17) = true := by decide +kernel
theorem native9_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_4
  norm_num [projected9_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_5 : SparseRow := ⟨[(1,8388608), (2,50331648), (3,100663296), (4,50331648), (11,-25165824), (17,-8388608)], 15, 1048576⟩
private theorem checked9_5 : checkPick (rows false true 3) projected9_5 (0,24) = true := by decide +kernel
theorem native9_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((6291456 : ℚ) * (x (2 : Fin 21))) + ((12582912 : ℚ) * (x (3 : Fin 21))) + ((6291456 : ℚ) * (x (4 : Fin 21))) + ((-(3145728 : ℚ)) * (x (11 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_5
  norm_num [projected9_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_6 : SparseRow := ⟨[(9,-8388608), (12,8388608)], 524303, 1048576⟩
private theorem checked9_6 : checkPick (rows false true 3) projected9_6 (0,27) = true := by decide +kernel
theorem native9_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (12 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_6
  norm_num [projected9_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_7 : SparseRow := ⟨[(17,8388608), (10,-8388608), (12,-33554432)], 15, 1048576⟩
private theorem checked9_7 : checkPick (rows false true 3) projected9_7 (0,29) = true := by decide +kernel
theorem native9_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(4194304 : ℚ)) * (x (12 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_7
  norm_num [projected9_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_8 : SparseRow := ⟨[(9,33554432), (0,-67108864), (1,-25165824), (14,-41943040), (15,-92274688), (16,-67108864), (10,-16777216), (17,-8388608), (2,25165824), (3,25165824)], 15, 1048576⟩
private theorem checked9_8 : checkPick (rows false true 3) projected9_8 (0,31) = true := by decide +kernel
theorem native9_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(8388608 : ℚ)) * (x (0 : Fin 21))) + ((-(3145728 : ℚ)) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (9 : Fin 21))) + ((-(2097152 : ℚ)) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(11534336 : ℚ)) * (x (15 : Fin 21))) + ((-(8388608 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_8
  norm_num [projected9_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_9 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked9_9 : checkPick (rows false true 3) projected9_9 (2,0) = true := by decide +kernel
theorem native9_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_9
  norm_num [projected9_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected9_10 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked9_10 : checkPick (rows false true 3) projected9_10 (1,1) = true := by decide +kernel
theorem native9_10 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked9_10
  norm_num [projected9_10, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch9 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=true) (hc : w.bCase=3)
    (fail : PriceFailure (sample d.D w.point)) : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  rcases fail with A | A | A | A | A | A
  · apply b9_0.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds35 _ rfl
      exact A
  · apply b9_1.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds36 _ rfl
      exact A
  · apply b9_2.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_5 w.point ub eq
    · apply holds49 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_6 w.point ub eq
    · apply holds50 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_7 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_8 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_9 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_10 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds44 _ rfl
      exact A
  · apply b9_3.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_5 w.point ub eq
    · apply holds49 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_6 w.point ub eq
    · apply holds50 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_7 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_8 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_9 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_10 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds45 _ rfl
      exact A
  · apply b9_4.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_5 w.point ub eq
    · apply holds49 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_6 w.point ub eq
    · apply holds50 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_7 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_8 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_9 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_10 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds46 _ rfl
      exact A
  · apply b9_5.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_5 w.point ub eq
    · apply holds49 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_6 w.point ub eq
    · apply holds50 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_7 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_8 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_9 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native9_10 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds47 _ rfl
      exact A

private def projected10_0 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked10_0 : checkPick (rows false true 4) projected10_0 (0,3) = true := by decide +kernel
theorem native10_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_0
  norm_num [projected10_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_1 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked10_1 : checkPick (rows false true 4) projected10_1 (0,4) = true := by decide +kernel
theorem native10_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_1
  norm_num [projected10_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_2 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked10_2 : checkPick (rows false true 4) projected10_2 (0,17) = true := by decide +kernel
theorem native10_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_2
  norm_num [projected10_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_3 : SparseRow := ⟨[(6,8388608), (7,8388608), (14,-8388608), (15,-8388608), (16,-8388608), (13,-8388608)], 15, 1048576⟩
private theorem checked10_3 : checkPick (rows false true 4) projected10_3 (0,21) = true := by decide +kernel
theorem native10_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (6 : Fin 21))) + ((1048576 : ℚ) * (x (7 : Fin 21))) + ((-(1048576 : ℚ)) * (x (13 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(1048576 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_3
  norm_num [projected10_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_4 : SparseRow := ⟨[(9,-8388608), (12,8388608)], 524303, 1048576⟩
private theorem checked10_4 : checkPick (rows false true 4) projected10_4 (0,27) = true := by decide +kernel
theorem native10_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (12 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_4
  norm_num [projected10_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_5 : SparseRow := ⟨[(9,-8388608), (13,8388608)], 524303, 1048576⟩
private theorem checked10_5 : checkPick (rows false true 4) projected10_5 (0,28) = true := by decide +kernel
theorem native10_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (13 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_5
  norm_num [projected10_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_6 : SparseRow := ⟨[(17,8388608), (10,-8388608), (12,-33554432)], 15, 1048576⟩
private theorem checked10_6 : checkPick (rows false true 4) projected10_6 (0,29) = true := by decide +kernel
theorem native10_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(4194304 : ℚ)) * (x (12 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_6
  norm_num [projected10_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_7 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (9,41943040), (11,16777216)], 3145743, 1048576⟩
private theorem checked10_7 : checkPick (rows false true 4) projected10_7 (0,30) = true := by decide +kernel
theorem native10_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((2097152 : ℚ) * (x (11 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21)))) ≤ (3145743 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_7
  norm_num [projected10_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_8 : SparseRow := ⟨[(17,-8388608), (10,-8388608), (1,16777216), (2,33554432), (3,33554432), (14,-16777216), (15,-33554432)], 15, 1048576⟩
private theorem checked10_8 : checkPick (rows false true 4) projected10_8 (0,31) = true := by decide +kernel
theorem native10_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((2097152 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (2 : Fin 21))) + ((4194304 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(4194304 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_8
  norm_num [projected10_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_9 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked10_9 : checkPick (rows false true 4) projected10_9 (2,0) = true := by decide +kernel
theorem native10_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_9
  norm_num [projected10_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected10_10 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked10_10 : checkPick (rows false true 4) projected10_10 (1,1) = true := by decide +kernel
theorem native10_10 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked10_10
  norm_num [projected10_10, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch10 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=true) (hc : w.bCase=4)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b10_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds3 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 6
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds40 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 16
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_0 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_1 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_2 w.point ub eq
  · apply holds9 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_3 w.point ub eq
  · apply holds49 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_4 w.point ub eq
  · apply holds11 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_5 w.point ub eq
  · apply holds50 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_6 w.point ub eq
  · apply holds25 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_7 w.point ub eq
  · apply holds48 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_8 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_9 w.point ub eq
  · apply holds26 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native10_10 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected11_0 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked11_0 : checkPick (rows false true 5) projected11_0 (0,3) = true := by decide +kernel
theorem native11_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_0
  norm_num [projected11_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_1 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked11_1 : checkPick (rows false true 5) projected11_1 (0,4) = true := by decide +kernel
theorem native11_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_1
  norm_num [projected11_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_2 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked11_2 : checkPick (rows false true 5) projected11_2 (0,17) = true := by decide +kernel
theorem native11_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_2
  norm_num [projected11_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_3 : SparseRow := ⟨[(6,8388608), (7,8388608), (14,-8388608), (15,-8388608), (16,-8388608), (13,-8388608)], 15, 1048576⟩
private theorem checked11_3 : checkPick (rows false true 5) projected11_3 (0,21) = true := by decide +kernel
theorem native11_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (6 : Fin 21))) + ((1048576 : ℚ) * (x (7 : Fin 21))) + ((-(1048576 : ℚ)) * (x (13 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(1048576 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_3
  norm_num [projected11_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_4 : SparseRow := ⟨[(9,-8388608), (12,8388608)], 524303, 1048576⟩
private theorem checked11_4 : checkPick (rows false true 5) projected11_4 (0,27) = true := by decide +kernel
theorem native11_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (12 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_4
  norm_num [projected11_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_5 : SparseRow := ⟨[(9,-8388608), (13,8388608)], 524303, 1048576⟩
private theorem checked11_5 : checkPick (rows false true 5) projected11_5 (0,28) = true := by decide +kernel
theorem native11_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (13 : Fin 21)))) ≤ (524303 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_5
  norm_num [projected11_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_6 : SparseRow := ⟨[(17,8388608), (10,-8388608), (12,-33554432)], 15, 1048576⟩
private theorem checked11_6 : checkPick (rows false true 5) projected11_6 (0,29) = true := by decide +kernel
theorem native11_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(4194304 : ℚ)) * (x (12 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_6
  norm_num [projected11_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_7 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (9,41943040), (11,16777216)], 3145743, 1048576⟩
private theorem checked11_7 : checkPick (rows false true 5) projected11_7 (0,30) = true := by decide +kernel
theorem native11_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((2097152 : ℚ) * (x (11 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21)))) ≤ (3145743 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_7
  norm_num [projected11_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_8 : SparseRow := ⟨[(17,-8388608), (10,-8388608), (1,16777216), (2,33554432), (3,33554432), (14,-16777216), (15,-33554432)], 15, 1048576⟩
private theorem checked11_8 : checkPick (rows false true 5) projected11_8 (0,31) = true := by decide +kernel
theorem native11_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((2097152 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (2 : Fin 21))) + ((4194304 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(4194304 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_8
  norm_num [projected11_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_9 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked11_9 : checkPick (rows false true 5) projected11_9 (2,0) = true := by decide +kernel
theorem native11_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_9
  norm_num [projected11_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected11_10 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked11_10 : checkPick (rows false true 5) projected11_10 (1,1) = true := by decide +kernel
theorem native11_10 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked11_10
  norm_num [projected11_10, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch11 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=false) (hb : w.r4g4=true) (hc : w.bCase=5)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b11_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds3 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 6
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds40 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 16
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_0 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_1 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_2 w.point ub eq
  · apply holds9 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_3 w.point ub eq
  · apply holds49 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_4 w.point ub eq
  · apply holds11 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_5 w.point ub eq
  · apply holds50 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_6 w.point ub eq
  · apply holds25 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_7 w.point ub eq
  · apply holds48 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_8 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_9 w.point ub eq
  · apply holds26 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native11_10 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected12_0 : SparseRow := ⟨[(1,8388608), (2,25165824), (3,25165824), (14,-8388608), (15,-25165824), (17,-8388608)], 15, 1048576⟩
private theorem checked12_0 : checkPick (rows true false 0) projected12_0 (0,13) = true := by decide +kernel
theorem native12_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked12_0
  norm_num [projected12_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected12_1 : SparseRow := ⟨[(18,16777216), (17,-8388608), (1,8388608), (2,25165824), (3,25165824), (14,-8388608), (15,-25165824), (16,-8388608)], 15, 1048576⟩
private theorem checked12_1 : checkPick (rows true false 0) projected12_1 (0,26) = true := by decide +kernel
theorem native12_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21))) + ((2097152 : ℚ) * (x (18 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked12_1
  norm_num [projected12_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected12_2 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked12_2 : checkPick (rows true false 0) projected12_2 (0,28) = true := by decide +kernel
theorem native12_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked12_2
  norm_num [projected12_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected12_3 : SparseRow := ⟨[(10,-8388608), (17,-8388608), (1,8388608), (2,25165824), (3,58720256), (4,33554432), (0,8388608), (9,41943040), (14,16777216), (15,16777216), (16,16777216)], 15, 1048576⟩
private theorem checked12_3 : checkPick (rows true false 0) projected12_3 (0,31) = true := by decide +kernel
theorem native12_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((7340032 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (4 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((2097152 : ℚ) * (x (15 : Fin 21))) + ((2097152 : ℚ) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked12_3
  norm_num [projected12_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected12_4 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (10,8388608), (20,4194304), (9,33554432)], 3670031, 1048576⟩
private theorem checked12_4 : checkPick (rows true false 0) projected12_4 (0,32) = true := by decide +kernel
theorem native12_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21))) + ((524288 : ℚ) * (x (20 : Fin 21)))) ≤ (3670031 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked12_4
  norm_num [projected12_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected12_5 : SparseRow := ⟨[(1,25165824), (2,25165824), (3,25165824), (14,-25165824), (15,-25165824), (16,-16777216), (18,-16777216), (17,-8388608)], 15, 1048576⟩
private theorem checked12_5 : checkPick (rows true false 0) projected12_5 (0,33) = true := by decide +kernel
theorem native12_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((3145728 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((-(3145728 : ℚ)) * (x (14 : Fin 21))) + ((-(3145728 : ℚ)) * (x (15 : Fin 21))) + ((-(2097152 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21))) + ((-(2097152 : ℚ)) * (x (18 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked12_5
  norm_num [projected12_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected12_6 : SparseRow := ⟨[(10,8388608), (17,-8388608), (1,8388608), (2,25165824), (3,-8388608), (4,-33554432), (0,-8388608), (14,-41943040), (15,-67108864), (16,-25165824)], 15, 1048576⟩
private theorem checked12_6 : checkPick (rows true false 0) projected12_6 (0,35) = true := by decide +kernel
theorem native12_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((-(1048576 : ℚ)) * (x (3 : Fin 21))) + ((-(4194304 : ℚ)) * (x (4 : Fin 21))) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(8388608 : ℚ)) * (x (15 : Fin 21))) + ((-(3145728 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked12_6
  norm_num [projected12_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected12_7 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked12_7 : checkPick (rows true false 0) projected12_7 (2,0) = true := by decide +kernel
theorem native12_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked12_7
  norm_num [projected12_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch12 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=false) (hc : w.bCase=0)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b12_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds51 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 10
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds8 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native12_0 w.point ub eq
  · apply holds10 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native12_1 w.point ub eq
  · apply holds12 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native12_2 w.point ub eq
  · apply holds13 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native12_3 w.point ub eq
  · apply holds14 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native12_4 w.point ub eq
  · apply holds15 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native12_5 w.point ub eq
  · apply holds16 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native12_6 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native12_7 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring

private def projected13_0 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked13_0 : checkPick (rows true false 1) projected13_0 (0,2) = true := by decide +kernel
theorem native13_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked13_0
  norm_num [projected13_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected13_1 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked13_1 : checkPick (rows true false 1) projected13_1 (0,3) = true := by decide +kernel
theorem native13_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked13_1
  norm_num [projected13_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected13_2 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked13_2 : checkPick (rows true false 1) projected13_2 (0,17) = true := by decide +kernel
theorem native13_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked13_2
  norm_num [projected13_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected13_3 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked13_3 : checkPick (rows true false 1) projected13_3 (0,28) = true := by decide +kernel
theorem native13_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked13_3
  norm_num [projected13_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected13_4 : SparseRow := ⟨[(10,-8388608), (17,-8388608), (1,8388608), (2,25165824), (3,58720256), (4,33554432), (0,8388608), (9,41943040), (14,16777216), (15,16777216), (16,16777216)], 15, 1048576⟩
private theorem checked13_4 : checkPick (rows true false 1) projected13_4 (0,31) = true := by decide +kernel
theorem native13_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((7340032 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (4 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((2097152 : ℚ) * (x (15 : Fin 21))) + ((2097152 : ℚ) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked13_4
  norm_num [projected13_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected13_5 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked13_5 : checkPick (rows true false 1) projected13_5 (2,0) = true := by decide +kernel
theorem native13_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked13_5
  norm_num [projected13_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch13 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=false) (hc : w.bCase=1)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b13_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds30 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 5
  · apply holds52 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 9
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds40 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 16
  · apply holds23 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native13_0 w.point ub eq
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native13_1 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native13_2 w.point ub eq
  · apply holds12 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native13_3 w.point ub eq
  · apply holds13 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native13_4 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native13_5 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds34 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.shell
    rw [← d.D.a_sum_eq_card] at h
    have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected15_0 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked15_0 : checkPick (rows true false 3) projected15_0 (0,2) = true := by decide +kernel
theorem native15_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_0
  norm_num [projected15_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_1 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked15_1 : checkPick (rows true false 3) projected15_1 (0,3) = true := by decide +kernel
theorem native15_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_1
  norm_num [projected15_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_2 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
private theorem checked15_2 : checkPick (rows true false 3) projected15_2 (1,0) = true := by decide +kernel
theorem native15_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (3 : Fin 21)))) ≤ (1 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_2
  norm_num [projected15_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_3 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked15_3 : checkPick (rows true false 3) projected15_3 (0,14) = true := by decide +kernel
theorem native15_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_3
  norm_num [projected15_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked15_4 : checkPick (rows true false 3) projected15_4 (0,17) = true := by decide +kernel
theorem native15_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_4
  norm_num [projected15_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_5 : SparseRow := ⟨[(1,8388608), (2,50331648), (3,100663296), (4,50331648), (11,-25165824), (17,-8388608)], 15, 1048576⟩
private theorem checked15_5 : checkPick (rows true false 3) projected15_5 (0,24) = true := by decide +kernel
theorem native15_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((6291456 : ℚ) * (x (2 : Fin 21))) + ((12582912 : ℚ) * (x (3 : Fin 21))) + ((6291456 : ℚ) * (x (4 : Fin 21))) + ((-(3145728 : ℚ)) * (x (11 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_5
  norm_num [projected15_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_6 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked15_6 : checkPick (rows true false 3) projected15_6 (0,28) = true := by decide +kernel
theorem native15_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_6
  norm_num [projected15_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_7 : SparseRow := ⟨[(9,33554432), (0,-67108864), (1,-25165824), (14,-41943040), (15,-92274688), (16,-67108864), (10,-16777216), (17,-8388608), (2,25165824), (3,25165824)], 15, 1048576⟩
private theorem checked15_7 : checkPick (rows true false 3) projected15_7 (0,30) = true := by decide +kernel
theorem native15_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(8388608 : ℚ)) * (x (0 : Fin 21))) + ((-(3145728 : ℚ)) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (9 : Fin 21))) + ((-(2097152 : ℚ)) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(11534336 : ℚ)) * (x (15 : Fin 21))) + ((-(8388608 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_7
  norm_num [projected15_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_8 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked15_8 : checkPick (rows true false 3) projected15_8 (2,0) = true := by decide +kernel
theorem native15_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_8
  norm_num [projected15_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected15_9 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked15_9 : checkPick (rows true false 3) projected15_9 (1,1) = true := by decide +kernel
theorem native15_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked15_9
  norm_num [projected15_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch15 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=false) (hc : w.bCase=3)
    (fail : PriceFailure (sample d.D w.point)) : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  rcases fail with A | A | A | A | A | A
  · apply b15_0.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds35 _ rfl
      exact A
  · apply b15_1.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds36 _ rfl
      exact A
  · apply b15_2.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_5 w.point ub eq
    · apply holds12 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds44 _ rfl
      exact A
  · apply b15_3.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_5 w.point ub eq
    · apply holds12 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds45 _ rfl
      exact A
  · apply b15_4.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_5 w.point ub eq
    · apply holds12 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds46 _ rfl
      exact A
  · apply b15_5.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_5 w.point ub eq
    · apply holds12 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native15_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds47 _ rfl
      exact A

private def projected16_0 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
private theorem checked16_0 : checkPick (rows true false 4) projected16_0 (0,1) = true := by decide +kernel
theorem native16_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_0
  norm_num [projected16_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_1 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked16_1 : checkPick (rows true false 4) projected16_1 (0,2) = true := by decide +kernel
theorem native16_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_1
  norm_num [projected16_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_2 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked16_2 : checkPick (rows true false 4) projected16_2 (0,3) = true := by decide +kernel
theorem native16_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_2
  norm_num [projected16_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_3 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked16_3 : checkPick (rows true false 4) projected16_3 (0,4) = true := by decide +kernel
theorem native16_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_3
  norm_num [projected16_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked16_4 : checkPick (rows true false 4) projected16_4 (0,17) = true := by decide +kernel
theorem native16_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_4
  norm_num [projected16_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_5 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked16_5 : checkPick (rows true false 4) projected16_5 (0,28) = true := by decide +kernel
theorem native16_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_5
  norm_num [projected16_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_6 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (9,41943040), (11,16777216)], 3145743, 1048576⟩
private theorem checked16_6 : checkPick (rows true false 4) projected16_6 (0,29) = true := by decide +kernel
theorem native16_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((2097152 : ℚ) * (x (11 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21)))) ≤ (3145743 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_6
  norm_num [projected16_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_7 : SparseRow := ⟨[(17,-8388608), (10,-8388608), (1,16777216), (2,33554432), (3,33554432), (14,-16777216), (15,-33554432)], 15, 1048576⟩
private theorem checked16_7 : checkPick (rows true false 4) projected16_7 (0,30) = true := by decide +kernel
theorem native16_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((2097152 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (2 : Fin 21))) + ((4194304 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(4194304 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_7
  norm_num [projected16_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_8 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked16_8 : checkPick (rows true false 4) projected16_8 (2,0) = true := by decide +kernel
theorem native16_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_8
  norm_num [projected16_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected16_9 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked16_9 : checkPick (rows true false 4) projected16_9 (1,1) = true := by decide +kernel
theorem native16_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked16_9
  norm_num [projected16_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch16 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=false) (hc : w.bCase=4)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b16_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds40 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 16
  · apply holds53 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_0 w.point ub eq
  · apply holds23 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_1 w.point ub eq
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_2 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_3 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_4 w.point ub eq
  · apply holds12 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_5 w.point ub eq
  · apply holds25 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_6 w.point ub eq
  · apply holds48 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_7 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_8 w.point ub eq
  · apply holds26 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native16_9 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected17_0 : SparseRow := ⟨[(1,-8388608), (6,8388608)], 0, 1⟩
private theorem checked17_0 : checkPick (rows true false 5) projected17_0 (0,1) = true := by decide +kernel
theorem native17_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (6 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_0
  norm_num [projected17_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_1 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked17_1 : checkPick (rows true false 5) projected17_1 (0,2) = true := by decide +kernel
theorem native17_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_1
  norm_num [projected17_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_2 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked17_2 : checkPick (rows true false 5) projected17_2 (0,3) = true := by decide +kernel
theorem native17_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_2
  norm_num [projected17_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_3 : SparseRow := ⟨[(5,-8388608), (6,-8388608), (7,-8388608), (8,-8388608)], -1482269, 2097152⟩
private theorem checked17_3 : checkPick (rows true false 5) projected17_3 (0,4) = true := by decide +kernel
theorem native17_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(2097152 : ℚ)) * (x (5 : Fin 21))) + ((-(2097152 : ℚ)) * (x (6 : Fin 21))) + ((-(2097152 : ℚ)) * (x (7 : Fin 21))) + ((-(2097152 : ℚ)) * (x (8 : Fin 21)))) ≤ (-(1482269 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_3
  norm_num [projected17_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked17_4 : checkPick (rows true false 5) projected17_4 (0,17) = true := by decide +kernel
theorem native17_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_4
  norm_num [projected17_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_5 : SparseRow := ⟨[(17,8388608), (9,-33554432), (20,-4194304)], -524273, 1048576⟩
private theorem checked17_5 : checkPick (rows true false 5) projected17_5 (0,28) = true := by decide +kernel
theorem native17_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(524273 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_5
  norm_num [projected17_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_6 : SparseRow := ⟨[(0,50331648), (1,33554432), (14,16777216), (15,50331648), (9,41943040), (11,16777216)], 3145743, 1048576⟩
private theorem checked17_6 : checkPick (rows true false 5) projected17_6 (0,29) = true := by decide +kernel
theorem native17_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((6291456 : ℚ) * (x (0 : Fin 21))) + ((4194304 : ℚ) * (x (1 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((2097152 : ℚ) * (x (11 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((6291456 : ℚ) * (x (15 : Fin 21)))) ≤ (3145743 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_6
  norm_num [projected17_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_7 : SparseRow := ⟨[(17,-8388608), (10,-8388608), (1,16777216), (2,33554432), (3,33554432), (14,-16777216), (15,-33554432)], 15, 1048576⟩
private theorem checked17_7 : checkPick (rows true false 5) projected17_7 (0,30) = true := by decide +kernel
theorem native17_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((2097152 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (2 : Fin 21))) + ((4194304 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(4194304 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_7
  norm_num [projected17_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_8 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked17_8 : checkPick (rows true false 5) projected17_8 (2,0) = true := by decide +kernel
theorem native17_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_8
  norm_num [projected17_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected17_9 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked17_9 : checkPick (rows true false 5) projected17_9 (1,1) = true := by decide +kernel
theorem native17_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked17_9
  norm_num [projected17_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch17 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=false) (hc : w.bCase=5)
    : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  apply b17_native.impossible (sample d.D w.point) rfl
  · apply holds21 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ (5540540 : ℚ))
    exact_mod_cast low.degreeHi
  · apply holds0 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) ≤ ((5518542 : ℚ) + ((2 : ℚ) * (d.D.n3 : ℚ))))
    exact_mod_cast low.weightHi
  · apply holds2 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 4
  · apply holds4 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 14
  · apply holds5 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 15
  · apply holds40 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact w.nonnegative 16
  · apply holds53 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_0 w.point ub eq
  · apply holds23 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_1 w.point ub eq
  · apply holds6 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_2 w.point ub eq
  · apply holds7 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_3 w.point ub eq
  · apply holds24 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_4 w.point ub eq
  · apply holds12 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_5 w.point ub eq
  · apply holds25 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_6 w.point ub eq
  · apply holds48 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_7 w.point ub eq
  · apply holds17 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_8 w.point ub eq
  · apply holds26 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    exact native17_9 w.point ub eq
  · apply holds18 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
    rw [w.n3]
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    ring
  · apply holds19 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
    rw [w.weight]
    simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
    ring
  · apply holds20 _ rfl
    simp only [sample, Nat.reduceSub, Nat.reduceMod]
    change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
    rw [w.a0,w.a1,w.a2,w.a3]
    have h := low.gapHi
    rw [gap_native] at h
    push_cast at h
    have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
    simp only [show N=2097152 from rfl,Nat.cast_ofNat]
    linarith only [hh]

private def projected19_0 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked19_0 : checkPick (rows true true 1) projected19_0 (0,2) = true := by decide +kernel
theorem native19_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_0
  norm_num [projected19_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected19_1 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked19_1 : checkPick (rows true true 1) projected19_1 (0,3) = true := by decide +kernel
theorem native19_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_1
  norm_num [projected19_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected19_2 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
private theorem checked19_2 : checkPick (rows true true 1) projected19_2 (1,0) = true := by decide +kernel
theorem native19_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (3 : Fin 21)))) ≤ (1 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_2
  norm_num [projected19_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected19_3 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked19_3 : checkPick (rows true true 1) projected19_3 (0,14) = true := by decide +kernel
theorem native19_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_3
  norm_num [projected19_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected19_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked19_4 : checkPick (rows true true 1) projected19_4 (0,17) = true := by decide +kernel
theorem native19_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_4
  norm_num [projected19_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected19_5 : SparseRow := ⟨[(10,-8388608), (17,-8388608), (1,8388608), (2,25165824), (3,58720256), (4,33554432), (0,8388608), (9,41943040), (14,16777216), (15,16777216), (16,16777216)], 15, 1048576⟩
private theorem checked19_5 : checkPick (rows true true 1) projected19_5 (0,31) = true := by decide +kernel
theorem native19_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (0 : Fin 21))) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((7340032 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (4 : Fin 21))) + ((5242880 : ℚ) * (x (9 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((2097152 : ℚ) * (x (14 : Fin 21))) + ((2097152 : ℚ) * (x (15 : Fin 21))) + ((2097152 : ℚ) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_5
  norm_num [projected19_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected19_6 : SparseRow := ⟨[(0,-50331648), (1,-33554432), (14,-16777216), (15,-50331648), (10,-8388608), (20,-4194304), (9,-33554432)], -3670001, 1048576⟩
private theorem checked19_6 : checkPick (rows true true 1) projected19_6 (0,32) = true := by decide +kernel
theorem native19_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(6291456 : ℚ)) * (x (0 : Fin 21))) + ((-(4194304 : ℚ)) * (x (1 : Fin 21))) + ((-(4194304 : ℚ)) * (x (9 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(6291456 : ℚ)) * (x (15 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(3670001 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_6
  norm_num [projected19_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected19_7 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked19_7 : checkPick (rows true true 1) projected19_7 (2,0) = true := by decide +kernel
theorem native19_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_7
  norm_num [projected19_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected19_8 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked19_8 : checkPick (rows true true 1) projected19_8 (1,1) = true := by decide +kernel
theorem native19_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked19_8
  norm_num [projected19_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch19 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=true) (hc : w.bCase=1)
    (fail : PriceFailure (sample d.D w.point)) : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  rcases fail with A | A | A | A | A | A
  · apply b19_0.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds35 _ rfl
      exact A
  · apply b19_1.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds36 _ rfl
      exact A
  · apply b19_2.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_4 w.point ub eq
    · apply holds13 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_5 w.point ub eq
    · apply holds54 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_6 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_7 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_8 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds44 _ rfl
      exact A
  · apply b19_3.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_4 w.point ub eq
    · apply holds13 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_5 w.point ub eq
    · apply holds54 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_6 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_7 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_8 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds45 _ rfl
      exact A
  · apply b19_4.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_4 w.point ub eq
    · apply holds13 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_5 w.point ub eq
    · apply holds54 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_6 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_7 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_8 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds46 _ rfl
      exact A
  · apply b19_5.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_4 w.point ub eq
    · apply holds13 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_5 w.point ub eq
    · apply holds54 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_6 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_7 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native19_8 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds47 _ rfl
      exact A

private def projected21_0 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked21_0 : checkPick (rows true true 3) projected21_0 (0,2) = true := by decide +kernel
theorem native21_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_0
  norm_num [projected21_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_1 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked21_1 : checkPick (rows true true 3) projected21_1 (0,3) = true := by decide +kernel
theorem native21_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_1
  norm_num [projected21_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_2 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
private theorem checked21_2 : checkPick (rows true true 3) projected21_2 (1,0) = true := by decide +kernel
theorem native21_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (3 : Fin 21)))) ≤ (1 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_2
  norm_num [projected21_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_3 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked21_3 : checkPick (rows true true 3) projected21_3 (0,14) = true := by decide +kernel
theorem native21_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_3
  norm_num [projected21_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked21_4 : checkPick (rows true true 3) projected21_4 (0,17) = true := by decide +kernel
theorem native21_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_4
  norm_num [projected21_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_5 : SparseRow := ⟨[(1,8388608), (2,50331648), (3,100663296), (4,50331648), (11,-25165824), (17,-8388608)], 15, 1048576⟩
private theorem checked21_5 : checkPick (rows true true 3) projected21_5 (0,24) = true := by decide +kernel
theorem native21_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (1 : Fin 21))) + ((6291456 : ℚ) * (x (2 : Fin 21))) + ((12582912 : ℚ) * (x (3 : Fin 21))) + ((6291456 : ℚ) * (x (4 : Fin 21))) + ((-(3145728 : ℚ)) * (x (11 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_5
  norm_num [projected21_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_6 : SparseRow := ⟨[(0,-50331648), (1,-33554432), (14,-16777216), (15,-50331648), (9,-41943040), (11,-16777216)], -3145713, 1048576⟩
private theorem checked21_6 : checkPick (rows true true 3) projected21_6 (0,29) = true := by decide +kernel
theorem native21_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(6291456 : ℚ)) * (x (0 : Fin 21))) + ((-(4194304 : ℚ)) * (x (1 : Fin 21))) + ((-(5242880 : ℚ)) * (x (9 : Fin 21))) + ((-(2097152 : ℚ)) * (x (11 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(6291456 : ℚ)) * (x (15 : Fin 21)))) ≤ (-(3145713 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_6
  norm_num [projected21_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_7 : SparseRow := ⟨[(9,33554432), (0,-67108864), (1,-25165824), (14,-41943040), (15,-92274688), (16,-67108864), (10,-16777216), (17,-8388608), (2,25165824), (3,25165824)], 15, 1048576⟩
private theorem checked21_7 : checkPick (rows true true 3) projected21_7 (0,30) = true := by decide +kernel
theorem native21_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(8388608 : ℚ)) * (x (0 : Fin 21))) + ((-(3145728 : ℚ)) * (x (1 : Fin 21))) + ((3145728 : ℚ) * (x (2 : Fin 21))) + ((3145728 : ℚ) * (x (3 : Fin 21))) + ((4194304 : ℚ) * (x (9 : Fin 21))) + ((-(2097152 : ℚ)) * (x (10 : Fin 21))) + ((-(5242880 : ℚ)) * (x (14 : Fin 21))) + ((-(11534336 : ℚ)) * (x (15 : Fin 21))) + ((-(8388608 : ℚ)) * (x (16 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_7
  norm_num [projected21_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_8 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked21_8 : checkPick (rows true true 3) projected21_8 (2,0) = true := by decide +kernel
theorem native21_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_8
  norm_num [projected21_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected21_9 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked21_9 : checkPick (rows true true 3) projected21_9 (1,1) = true := by decide +kernel
theorem native21_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked21_9
  norm_num [projected21_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch21 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=true) (hc : w.bCase=3)
    (fail : PriceFailure (sample d.D w.point)) : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  rcases fail with A | A | A | A | A | A
  · apply b21_0.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds35 _ rfl
      exact A
  · apply b21_1.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds36 _ rfl
      exact A
  · apply b21_2.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_5 w.point ub eq
    · apply holds55 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds44 _ rfl
      exact A
  · apply b21_3.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_5 w.point ub eq
    · apply holds55 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds45 _ rfl
      exact A
  · apply b21_4.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_5 w.point ub eq
    · apply holds55 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds46 _ rfl
      exact A
  · apply b21_5.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_4 w.point ub eq
    · apply holds42 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_5 w.point ub eq
    · apply holds55 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_6 w.point ub eq
    · apply holds43 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_7 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_8 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native21_9 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds47 _ rfl
      exact A

private def projected22_0 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked22_0 : checkPick (rows true true 4) projected22_0 (0,2) = true := by decide +kernel
theorem native22_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked22_0
  norm_num [projected22_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected22_1 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked22_1 : checkPick (rows true true 4) projected22_1 (0,3) = true := by decide +kernel
theorem native22_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked22_1
  norm_num [projected22_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected22_2 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
private theorem checked22_2 : checkPick (rows true true 4) projected22_2 (1,0) = true := by decide +kernel
theorem native22_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (3 : Fin 21)))) ≤ (1 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked22_2
  norm_num [projected22_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected22_3 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked22_3 : checkPick (rows true true 4) projected22_3 (0,14) = true := by decide +kernel
theorem native22_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked22_3
  norm_num [projected22_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected22_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked22_4 : checkPick (rows true true 4) projected22_4 (0,17) = true := by decide +kernel
theorem native22_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked22_4
  norm_num [projected22_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected22_5 : SparseRow := ⟨[(17,-8388608), (10,-8388608), (1,16777216), (2,33554432), (3,33554432), (14,-16777216), (15,-33554432)], 15, 1048576⟩
private theorem checked22_5 : checkPick (rows true true 4) projected22_5 (0,30) = true := by decide +kernel
theorem native22_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((2097152 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (2 : Fin 21))) + ((4194304 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(4194304 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked22_5
  norm_num [projected22_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected22_6 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked22_6 : checkPick (rows true true 4) projected22_6 (2,0) = true := by decide +kernel
theorem native22_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked22_6
  norm_num [projected22_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected22_7 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked22_7 : checkPick (rows true true 4) projected22_7 (1,1) = true := by decide +kernel
theorem native22_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked22_7
  norm_num [projected22_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch22 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=true) (hc : w.bCase=4)
    (fail : PriceFailure (sample d.D w.point)) : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  rcases fail with A | A | A | A | A | A
  · apply b22_0.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds35 _ rfl
      exact A
  · apply b22_1.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds36 _ rfl
      exact A
  · apply b22_2.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_4 w.point ub eq
    · apply holds48 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_5 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_6 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_7 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds44 _ rfl
      exact A
  · apply b22_3.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_4 w.point ub eq
    · apply holds48 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_5 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_6 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_7 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds45 _ rfl
      exact A
  · apply b22_4.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_4 w.point ub eq
    · apply holds48 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_5 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_6 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_7 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds46 _ rfl
      exact A
  · apply b22_5.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_4 w.point ub eq
    · apply holds48 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_5 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_6 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native22_7 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds47 _ rfl
      exact A

private def projected23_0 : SparseRow := ⟨[(2,-8388608), (7,8388608)], 0, 1⟩
private theorem checked23_0 : checkPick (rows true true 5) projected23_0 (0,2) = true := by decide +kernel
theorem native23_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (7 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked23_0
  norm_num [projected23_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected23_1 : SparseRow := ⟨[(3,-8388608), (8,8388608)], 0, 1⟩
private theorem checked23_1 : checkPick (rows true true 5) projected23_1 (0,3) = true := by decide +kernel
theorem native23_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (3 : Fin 21))) + ((1 : ℚ) * (x (8 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked23_1
  norm_num [projected23_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected23_2 : SparseRow := ⟨[(0,8388608), (1,8388608), (2,8388608), (3,8388608)], 1, 1⟩
private theorem checked23_2 : checkPick (rows true true 5) projected23_2 (1,0) = true := by decide +kernel
theorem native23_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (0 : Fin 21))) + ((1 : ℚ) * (x (1 : Fin 21))) + ((1 : ℚ) * (x (2 : Fin 21))) + ((1 : ℚ) * (x (3 : Fin 21)))) ≤ (1 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked23_2
  norm_num [projected23_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected23_3 : SparseRow := ⟨[(11,67108864), (17,8388608), (10,-8388608), (20,-33554432)], -10485745, 1048576⟩
private theorem checked23_3 : checkPick (rows true true 5) projected23_3 (0,14) = true := by decide +kernel
theorem native23_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((8388608 : ℚ) * (x (11 : Fin 21))) + ((1048576 : ℚ) * (x (17 : Fin 21))) + ((-(4194304 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(10485745 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked23_3
  norm_num [projected23_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected23_4 : SparseRow := ⟨[(10,8388608), (20,-4194304)], -2621425, 1048576⟩
private theorem checked23_4 : checkPick (rows true true 5) projected23_4 (0,17) = true := by decide +kernel
theorem native23_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1048576 : ℚ) * (x (10 : Fin 21))) + ((-(524288 : ℚ)) * (x (20 : Fin 21)))) ≤ (-(2621425 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked23_4
  norm_num [projected23_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected23_5 : SparseRow := ⟨[(17,-8388608), (10,-8388608), (1,16777216), (2,33554432), (3,33554432), (14,-16777216), (15,-33554432)], 15, 1048576⟩
private theorem checked23_5 : checkPick (rows true true 5) projected23_5 (0,30) = true := by decide +kernel
theorem native23_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((2097152 : ℚ) * (x (1 : Fin 21))) + ((4194304 : ℚ) * (x (2 : Fin 21))) + ((4194304 : ℚ) * (x (3 : Fin 21))) + ((-(1048576 : ℚ)) * (x (10 : Fin 21))) + ((-(2097152 : ℚ)) * (x (14 : Fin 21))) + ((-(4194304 : ℚ)) * (x (15 : Fin 21))) + ((-(1048576 : ℚ)) * (x (17 : Fin 21)))) ≤ (15 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked23_5
  norm_num [projected23_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected23_6 : SparseRow := ⟨[(0,-8388608), (1,-8388608), (2,-8388608), (3,-8388608)], -1, 1⟩
private theorem checked23_6 : checkPick (rows true true 5) projected23_6 (2,0) = true := by decide +kernel
theorem native23_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((-(1 : ℚ)) * (x (0 : Fin 21))) + ((-(1 : ℚ)) * (x (1 : Fin 21))) + ((-(1 : ℚ)) * (x (2 : Fin 21))) + ((-(1 : ℚ)) * (x (3 : Fin 21)))) ≤ (-(1 : ℚ))) := by
  have sat := checkPick_sound x _ ub eq _ _ checked23_6
  norm_num [projected23_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def projected23_7 : SparseRow := ⟨[(2,8388608), (3,25165824), (4,16777216), (14,8388608), (15,8388608), (16,8388608), (11,-8388608)], 0, 1⟩
private theorem checked23_7 : checkPick (rows true true 5) projected23_7 (1,1) = true := by decide +kernel
theorem native23_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (((0 : ℚ) + ((1 : ℚ) * (x (2 : Fin 21))) + ((3 : ℚ) * (x (3 : Fin 21))) + ((2 : ℚ) * (x (4 : Fin 21))) + ((-(1 : ℚ)) * (x (11 : Fin 21))) + ((1 : ℚ) * (x (14 : Fin 21))) + ((1 : ℚ) * (x (15 : Fin 21))) + ((1 : ℚ) * (x (16 : Fin 21)))) ≤ (0 : ℚ)) := by
  have sat := checkPick_sound x _ ub eq _ _ checked23_7
  norm_num [projected23_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch23 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt=true) (hb : w.r4g4=true) (hc : w.bCase=5)
    (fail : PriceFailure (sample d.D w.point)) : False := by
  have ub := w.upper
  have eq := w.equal
  rw [ha,hb,hc] at ub eq
  rcases fail with A | A | A | A | A | A
  · apply b23_0.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds35 _ rfl
      exact A
  · apply b23_1.impossible (sample d.D w.point) rfl
    · apply holds27 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) ≥ (5242874 : ℚ))
      have h := d.D.hWF_lo
      change 5242875≤d.D.W_F+1 at h
      exact_mod_cast (show 5242874≤d.D.W_F by omega)
    · apply holds28 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds29 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((exceptional d.D : ℚ) + ((3 : ℚ) * (d.D.n3 : ℚ))) ≤ (32999 : ℚ))
      exact_mod_cast native_charge d window low
    · apply holds30 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 5
    · apply holds23 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_0 w.point ub eq
    · apply holds6 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_1 w.point ub eq
    · apply holds31 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_2 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds34 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change (((2097152 : ℚ) * ((w.point (5 : Fin 21)) + (w.point (6 : Fin 21)) + (w.point (7 : Fin 21)) + (w.point (8 : Fin 21)))) ≤ (1482999 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.shell
      rw [← d.D.a_sum_eq_card] at h
      have hh : (d.D.a0:ℚ)+d.D.a1+d.D.a2+d.D.a3≤1482999 := by exact_mod_cast h
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds20 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((((d.D.W_F : ℚ) + ((2097152 : ℚ) * (w.point (5 : Fin 21)))) - ((2097152 : ℚ) * ((w.point (6 : Fin 21)) + ((3 : ℚ) * (w.point (7 : Fin 21))) + ((5 : ℚ) * (w.point (8 : Fin 21))))) - (1048574 : ℚ)) ≤ (20971 : ℚ))
      rw [w.a0,w.a1,w.a2,w.a3]
      have h := low.gapHi
      rw [gap_native] at h
      push_cast at h
      have hh : (d.D.W_F:ℚ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 := by exact_mod_cast (show (d.D.W_F:ℤ)-1048574-d.D.a1-3*d.D.a2-5*d.D.a3+d.D.a0≤20971 by linarith only [h])
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      linarith only [hh]
    · apply holds36 _ rfl
      exact A
  · apply b23_2.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_4 w.point ub eq
    · apply holds48 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_5 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_6 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_7 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds44 _ rfl
      exact A
  · apply b23_3.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_4 w.point ub eq
    · apply holds48 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_5 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_6 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_7 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds45 _ rfl
      exact A
  · apply b23_4.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_4 w.point ub eq
    · apply holds48 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_5 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_6 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_7 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds46 _ rfl
      exact A
  · apply b23_5.impossible (sample d.D w.point) rfl
    · apply holds37 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds38 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds39 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((exceptional d.D : ℚ) ≥ (0 : ℚ))
      positivity
    · apply holds1 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 3
    · apply holds2 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 4
    · apply holds4 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 14
    · apply holds5 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 15
    · apply holds40 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact w.nonnegative 16
    · apply holds41 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_3 w.point ub eq
    · apply holds24 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_4 w.point ub eq
    · apply holds48 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_5 w.point ub eq
    · apply holds17 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_6 w.point ub eq
    · apply holds26 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      exact native23_7 w.point ub eq
    · apply holds32 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n0 : ℚ) = ((2097152 : ℚ) * (w.point (0 : Fin 21))))
      rw [w.n0]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds33 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n1 : ℚ) = ((2097152 : ℚ) * (w.point (1 : Fin 21))))
      rw [w.n1]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds18 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.n3 : ℚ) = ((2097152 : ℚ) * (w.point (3 : Fin 21))))
      rw [w.n3]
      simp only [show N=2097152 from rfl,Nat.cast_ofNat]
      ring
    · apply holds19 _ rfl
      simp only [sample, Nat.reduceSub, Nat.reduceMod]
      change ((d.D.W_F : ℚ) = ((1048575 : ℚ) * (w.point (20 : Fin 21))))
      rw [w.weight]
      simp only [show wY=1048575 from rfl,Nat.cast_ofNat]
      ring
    · apply holds47 _ rfl
      exact A

def Remaining {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s) : Prop :=
  (w.rGt=false ∧ w.r4g4=false ∧ w.bCase=2) ∨
  (w.rGt=false ∧ w.r4g4=true ∧ w.bCase=2) ∨
  (w.rGt=true ∧ w.r4g4=false ∧ w.bCase=2) ∨
  (w.rGt=true ∧ w.r4g4=true ∧ w.bCase=0) ∨
  (w.rGt=true ∧ w.r4g4=true ∧ w.bCase=2)

theorem remaining_of_failure {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (fail : PriceFailure (sample d.D w.point)) : Remaining w := by
  have branches : w.bCase=0 ∨ w.bCase=1 ∨ w.bCase=2 ∨ w.bCase=3 ∨ w.bCase=4 ∨ w.bCase=5 := by
    generalize w.bCase=c
    fin_cases c <;> decide
  cases ha : w.rGt <;> cases hb : w.r4g4 <;>
    rcases branches with hc | hc | hc | hc | hc | hc
  · exact (branch0 d window low w ha hb hc).elim
  · exact (branch1 d window low w ha hb hc).elim
  · simp [Remaining,ha,hb,hc]
  · exact (branch3 d window low w ha hb hc fail).elim
  · exact (branch4 d window low w ha hb hc).elim
  · exact (branch5 d window low w ha hb hc).elim
  · exact (branch6 d window low w ha hb hc).elim
  · exact (branch7 d window low w ha hb hc).elim
  · simp [Remaining,ha,hb,hc]
  · exact (branch9 d window low w ha hb hc fail).elim
  · exact (branch10 d window low w ha hb hc).elim
  · exact (branch11 d window low w ha hb hc).elim
  · exact (branch12 d window low w ha hb hc).elim
  · exact (branch13 d window low w ha hb hc).elim
  · simp [Remaining,ha,hb,hc]
  · exact (branch15 d window low w ha hb hc fail).elim
  · exact (branch16 d window low w ha hb hc).elim
  · exact (branch17 d window low w ha hb hc).elim
  · simp [Remaining,ha,hb,hc]
  · exact (branch19 d window low w ha hb hc fail).elim
  · simp [Remaining,ha,hb,hc]
  · exact (branch21 d window low w ha hb hc fail).elim
  · exact (branch22 d window low w ha hb hc fail).elim
  · exact (branch23 d window low w ha hb hc fail).elim
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
