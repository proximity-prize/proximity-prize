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

def PriceFailure (wf n0 n1 n3 E : ℚ) : Prop :=
  ((-21541067527994279299652 : ℚ) + 3897828614895838 * wf + 10733513081111996 * n0 + 5365823801004356 * n1 - 3415371313416986 * n3 + 4708424560 * E ≤ 0) ∨
  ((-21541035924691239555738 : ℚ) + 3897828177470696 * wf + 10733516270788754 * n0 + 5365827593057234 * n1 - 3415195363687052 * n3 + 9102643680 * E ≤ 0) ∨
  ((-43082135032053990529270 : ℚ) + 7795657225460734 * wf + 21467026150297830 * n0 + 10731647596046670 * n1 - 6830742623039108 * n3 + 9416849120 * E ≤ 0) ∨
  ((-43082071825447911041442 : ℚ) + 7795656350610450 * wf + 21467032529651346 * n0 + 10731655180152426 * n1 - 6830390723579240 * n3 + 18205287360 * E ≤ 0)

def ExtPriceFailure (wf n0 n1 n3 E : ℚ) : Prop :=
  ((134592119 : ℚ) - 560 * (n0 + n1 + E) + 11040 * n3 < 0) ∨
  ((139834994 : ℚ) - wf - 560 * (n0 + n1 + E) + 11040 * n3 < 0) ∨
  ((-982579823699215850898762 : ℚ) + 177898585300154348 * wf + 482751154800452556 * n0 + 241367809125138856 * n1 - 192309215935519136 * n3 + 582159056360 * E ≤ 0) ∨
  ((-982569771645058403211498 : ℚ) + 177898567021214546 * wf + 482752056481741874 * n0 + 241368735608200274 * n1 - 192267887665847912 * n3 + 1533442233680 * E ≤ 0) ∨
  ((-1965159646398845193155870 : ℚ) + 355797170419329094 * wf + 965502309109797310 * n0 + 482735618004732010 * n1 - 384618431675400568 * n3 + 1164318112720 * E ≤ 0) ∨
  ((-1965139542290530297781342 : ℚ) + 355797133861449490 * wf + 965504112472375946 * n0 + 482737470970854846 * n1 - 384535775136058120 * n3 + 3066884467360 * E ≤ 0)

def RTPriceFailure (wf n0 n1 n3 E : ℚ) : Prop :=
  ((-16406516881 : ℚ) + 3000 * wf - 560 * (n0 + n1 + E) + 5040 * n3 < 0) ∨
  ((-16401274006 : ℚ) + 2999 * wf - 560 * (n0 + n1 + E) + 5040 * n3 < 0) ∨
  ((-1933259298222571856325762 : ℚ) + 350330105958863348 * wf + 716217760837042556 * n0 + 421934156909851856 * n1 - 542660866752937136 * n3 + 582159056360 * E ≤ 0) ∨
  ((-1933360590953788841925522 : ℚ) + 350349102482787278 * wf + 716259312323645686 * n0 + 421957678442943486 * n1 - 542684550791748296 * n3 + 911811642560 * E ≤ 0) ∨
  ((-3866518594410100321718870 : ℚ) + 700660211548950094 * wf + 1432435520920165310 * n0 + 843868313375558010 * n1 - 1085321732934642568 * n3 + 1164318112720 * E ≤ 0) ∨
  ((-3866721179872534292918390 : ℚ) + 700698204596797954 * wf + 1432518623893371570 * n0 + 843915356441741270 * n1 - 1085369101012264888 * n3 + 1823623285120 * E ≤ 0)

private lemma phys_whi {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (1048575 : ℚ) * w.point 20 - 4194304 * w.point 3 ≤ 5535847 := by
  have h1 : (d.D.W_F : ℚ) ≤ 5535847 + 2 * (d.D.n3 : ℚ) := by
    have h0 : d.D.W_F ≤ 5535847 + 2 * d.D.n3 := low.weightHi.trans (by omega)
    exact_mod_cast h0
  have hw := w.weight; have hn := w.n3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn
  linarith only [h1, hw, hn]

private lemma phys_dhi {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (1048575 : ℚ) * w.point 20 ≤ 5544499 := by
  have h1 : (d.D.W_F : ℚ) ≤ 5544499 := by exact_mod_cast low.degreeHi
  have hw := w.weight
  simp only [show wY = 1048575 from rfl, Nat.cast_ofNat] at hw
  linarith only [h1, hw]

private lemma phys_gap {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (1048575 : ℚ) * w.point 20 + 2097152 * w.point 5 - 2097152 * w.point 6 -
      6291456 * w.point 7 - 10485760 * w.point 8 ≤ 1069545 := by
  have h := low.gapHi
  rw [gap_native] at h
  push_cast at h
  have hh : (d.D.W_F : ℚ) - 1048574 - d.D.a1 - 3 * d.D.a2 - 5 * d.D.a3 + d.D.a0 ≤ 20971 := by
    exact_mod_cast (show (d.D.W_F : ℤ) - 1048574 - d.D.a1 - 3 * d.D.a2 - 5 * d.D.a3 + d.D.a0 ≤ 20971 by linarith only [h])
  have hw := w.weight; have ha0 := w.a0; have ha1 := w.a1; have ha2 := w.a2; have ha3 := w.a3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw ha0 ha1 ha2 ha3
  linarith only [hh, hw, ha0, ha1, ha2, ha3]

private lemma phys_shl {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (2097152 : ℚ) * (w.point 5 + w.point 6 + w.point 7 + w.point 8) ≤ 1482999 := by
  have h := low.shell
  rw [← d.D.a_sum_eq_card] at h
  have hh : (d.D.a0 : ℚ) + d.D.a1 + d.D.a2 + d.D.a3 ≤ 1482999 := by exact_mod_cast h
  have ha0 := w.a0; have ha1 := w.a1; have ha2 := w.a2; have ha3 := w.a3
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at ha0 ha1 ha2 ha3
  linarith only [hh, ha0, ha1, ha2, ha3]

private lemma phys_chg {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (exceptional d.D : ℚ) + 6291456 * w.point 3 ≤ 75002 := by
  have h : (exceptional d.D : ℚ) + 3 * (d.D.n3 : ℚ) ≤ 75002 := by exact_mod_cast native_charge d window low
  have hn := w.n3
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at hn
  linarith only [h, hn]

private lemma phys_n3 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} {d : NativeAt f z P Az} (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s) :
    (2097152 : ℚ) * w.point 3 ≤ 25000 := by
  have h : (d.D.n3 : ℚ) ≤ 25000 := by exact_mod_cast (low.n3Cap.trans (by decide))
  have hn := w.n3
  simp only [show N = 2097152 from rfl, Nat.cast_ofNat] at hn
  linarith only [h, hn]

private def p_0_0 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_0_0 : checkPick (rows false false 0) p_0_0 (2, 0) = true := by decide +kernel
private theorem r_0_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_0_0
  norm_num [p_0_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_0_1 : SparseRow := ⟨[(1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem c_0_1 : checkPick (rows false false 0) p_0_1 (0, 13) = true := by decide +kernel
private theorem r_0_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_0_1
  norm_num [p_0_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_0_2 : SparseRow := ⟨[(18, 16777216), (17, -8388608), (1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (16, -8388608)], 120, 8388608⟩
private theorem c_0_2 : checkPick (rows false false 0) p_0_2 (0, 26) = true := by decide +kernel
private theorem r_0_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) + (2097152 : ℚ) * x (18 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_0_2
  norm_num [p_0_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_0_3 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_0_3 : checkPick (rows false false 0) p_0_3 (0, 29) = true := by decide +kernel
private theorem r_0_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_0_3
  norm_num [p_0_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_0_4 : SparseRow := ⟨[(10, -8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, 58720256), (4, 33554432), (0, 8388608), (9, 41943040), (14, 16777216), (15, 16777216), (16, 16777216)], 120, 8388608⟩
private theorem c_0_4 : checkPick (rows false false 0) p_0_4 (0, 32) = true := by decide +kernel
private theorem r_0_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (7340032 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (4 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (2097152 : ℚ) * x (15 : Fin 21) + (2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_0_4
  norm_num [p_0_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_0_5 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (10, 8388608), (20, 4194304), (9, 33554432)], 29360248, 8388608⟩
private theorem c_0_5 : checkPick (rows false false 0) p_0_5 (0, 33) = true := by decide +kernel
private theorem r_0_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) + (524288 : ℚ) * x (20 : Fin 21) ≤ (3670031 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_0_5
  norm_num [p_0_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_0_6 : SparseRow := ⟨[(1, 25165824), (2, 25165824), (3, 25165824), (14, -25165824), (15, -25165824), (16, -16777216), (18, -16777216), (17, -8388608)], 120, 8388608⟩
private theorem c_0_6 : checkPick (rows false false 0) p_0_6 (0, 34) = true := by decide +kernel
private theorem r_0_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (3145728 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-3145728 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) + (-2097152 : ℚ) * x (18 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_0_6
  norm_num [p_0_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_0_7 : SparseRow := ⟨[(10, 8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, -8388608), (4, -33554432), (0, -8388608), (14, -41943040), (15, -67108864), (16, -25165824)], 120, 8388608⟩
private theorem c_0_7 : checkPick (rows false false 0) p_0_7 (0, 36) = true := by decide +kernel
private theorem r_0_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 0).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (-1048576 : ℚ) * x (3 : Fin 21) + (-4194304 : ℚ) * x (4 : Fin 21) + (1048576 : ℚ) * x (10 : Fin 21) + (-5242880 : ℚ) * x (14 : Fin 21) + (-8388608 : ℚ) * x (15 : Fin 21) + (-3145728 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_0_7
  norm_num [p_0_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch0 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = false) (hc : w.bCase = 0) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_0_1 w.point ub eq, r_0_2 w.point ub eq, r_0_3 w.point ub eq, r_0_4 w.point ub eq, r_0_5 w.point ub eq, r_0_6 w.point ub eq, r_0_7 w.point ub eq, r_0_0 w.point ub eq, phys_whi low w, w.nonnegative 3, w.nonnegative 4, w.nonnegative 9, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_1_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_1_0 : checkPick (rows false false 1) p_1_0 (1, 1) = true := by decide +kernel
private theorem r_1_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_0
  norm_num [p_1_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_1_1 : checkPick (rows false false 1) p_1_1 (2, 0) = true := by decide +kernel
private theorem r_1_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_1
  norm_num [p_1_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_2 : SparseRow := ⟨[(2, -8388608), (7, 8388608)], 0, 8388608⟩
private theorem c_1_2 : checkPick (rows false false 1) p_1_2 (0, 2) = true := by decide +kernel
private theorem r_1_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (2 : Fin 21) + (1 : ℚ) * x (7 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_2
  norm_num [p_1_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_3 : SparseRow := ⟨[(3, -8388608), (8, 8388608)], 0, 8388608⟩
private theorem c_1_3 : checkPick (rows false false 1) p_1_3 (0, 3) = true := by decide +kernel
private theorem r_1_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (3 : Fin 21) + (1 : ℚ) * x (8 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_3
  norm_num [p_1_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_4 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_1_4 : checkPick (rows false false 1) p_1_4 (0, 17) = true := by decide +kernel
private theorem r_1_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_4
  norm_num [p_1_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_5 : SparseRow := ⟨[(6, 8388608), (7, 8388608), (14, -8388608), (15, -8388608), (16, -8388608), (13, -8388608)], 120, 8388608⟩
private theorem c_1_5 : checkPick (rows false false 1) p_1_5 (0, 21) = true := by decide +kernel
private theorem r_1_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (6 : Fin 21) + (1048576 : ℚ) * x (7 : Fin 21) + (-1048576 : ℚ) * x (13 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-1048576 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_5
  norm_num [p_1_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_6 : SparseRow := ⟨[(9, -8388608), (13, 8388608)], 4194424, 8388608⟩
private theorem c_1_6 : checkPick (rows false false 1) p_1_6 (0, 28) = true := by decide +kernel
private theorem r_1_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (13 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_6
  norm_num [p_1_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_7 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_1_7 : checkPick (rows false false 1) p_1_7 (0, 29) = true := by decide +kernel
private theorem r_1_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_7
  norm_num [p_1_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_8 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (9, 41943040), (11, 16777216)], 25165944, 8388608⟩
private theorem c_1_8 : checkPick (rows false false 1) p_1_8 (0, 30) = true := by decide +kernel
private theorem r_1_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (2097152 : ℚ) * x (11 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) ≤ (3145743 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_8
  norm_num [p_1_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_1_9 : SparseRow := ⟨[(10, -8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, 58720256), (4, 33554432), (0, 8388608), (9, 41943040), (14, 16777216), (15, 16777216), (16, 16777216)], 120, 8388608⟩
private theorem c_1_9 : checkPick (rows false false 1) p_1_9 (0, 32) = true := by decide +kernel
private theorem r_1_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (7340032 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (4 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (2097152 : ℚ) * x (15 : Fin 21) + (2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_1_9
  norm_num [p_1_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch1 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = false) (hc : w.bCase = 1) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_1_2 w.point ub eq, r_1_3 w.point ub eq, r_1_4 w.point ub eq, r_1_5 w.point ub eq, r_1_6 w.point ub eq, r_1_7 w.point ub eq, r_1_8 w.point ub eq, r_1_9 w.point ub eq, r_1_1 w.point ub eq, r_1_0 w.point ub eq, phys_dhi low w, phys_gap low w, w.nonnegative 0, w.nonnegative 4, w.nonnegative 5, w.nonnegative 6, w.nonnegative 14, w.nonnegative 15]

private def p_4_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_4_0 : checkPick (rows false false 4) p_4_0 (1, 1) = true := by decide +kernel
private theorem r_4_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_0
  norm_num [p_4_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_4_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_4_1 : checkPick (rows false false 4) p_4_1 (2, 0) = true := by decide +kernel
private theorem r_4_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_1
  norm_num [p_4_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_4_2 : SparseRow := ⟨[(3, -8388608), (8, 8388608)], 0, 8388608⟩
private theorem c_4_2 : checkPick (rows false false 4) p_4_2 (0, 3) = true := by decide +kernel
private theorem r_4_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (3 : Fin 21) + (1 : ℚ) * x (8 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_2
  norm_num [p_4_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_4_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_4_3 : checkPick (rows false false 4) p_4_3 (0, 17) = true := by decide +kernel
private theorem r_4_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_3
  norm_num [p_4_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_4_4 : SparseRow := ⟨[(6, 8388608), (7, 8388608), (14, -8388608), (15, -8388608), (16, -8388608), (13, -8388608)], 120, 8388608⟩
private theorem c_4_4 : checkPick (rows false false 4) p_4_4 (0, 21) = true := by decide +kernel
private theorem r_4_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (6 : Fin 21) + (1048576 : ℚ) * x (7 : Fin 21) + (-1048576 : ℚ) * x (13 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-1048576 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_4
  norm_num [p_4_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_4_5 : SparseRow := ⟨[(9, -8388608), (13, 8388608)], 4194424, 8388608⟩
private theorem c_4_5 : checkPick (rows false false 4) p_4_5 (0, 28) = true := by decide +kernel
private theorem r_4_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (13 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_5
  norm_num [p_4_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_4_6 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_4_6 : checkPick (rows false false 4) p_4_6 (0, 29) = true := by decide +kernel
private theorem r_4_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_6
  norm_num [p_4_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_4_7 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (9, 41943040), (11, 16777216)], 25165944, 8388608⟩
private theorem c_4_7 : checkPick (rows false false 4) p_4_7 (0, 30) = true := by decide +kernel
private theorem r_4_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (2097152 : ℚ) * x (11 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) ≤ (3145743 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_7
  norm_num [p_4_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_4_8 : SparseRow := ⟨[(17, -8388608), (10, -8388608), (1, 16777216), (2, 33554432), (3, 33554432), (14, -16777216), (15, -33554432)], 120, 8388608⟩
private theorem c_4_8 : checkPick (rows false false 4) p_4_8 (0, 31) = true := by decide +kernel
private theorem r_4_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 4).2.toList, RowSatEq x r) :
    (2097152 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (2 : Fin 21) + (4194304 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-4194304 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_4_8
  norm_num [p_4_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch4 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = false) (hc : w.bCase = 4) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_4_2 w.point ub eq, r_4_3 w.point ub eq, r_4_4 w.point ub eq, r_4_5 w.point ub eq, r_4_6 w.point ub eq, r_4_7 w.point ub eq, r_4_8 w.point ub eq, r_4_1 w.point ub eq, r_4_0 w.point ub eq, phys_whi low w, phys_dhi low w, phys_gap low w, w.nonnegative 4, w.nonnegative 5, w.nonnegative 6, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_5_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_5_0 : checkPick (rows false false 5) p_5_0 (1, 1) = true := by decide +kernel
private theorem r_5_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_0
  norm_num [p_5_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_5_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_5_1 : checkPick (rows false false 5) p_5_1 (2, 0) = true := by decide +kernel
private theorem r_5_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_1
  norm_num [p_5_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_5_2 : SparseRow := ⟨[(3, -8388608), (8, 8388608)], 0, 8388608⟩
private theorem c_5_2 : checkPick (rows false false 5) p_5_2 (0, 3) = true := by decide +kernel
private theorem r_5_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (3 : Fin 21) + (1 : ℚ) * x (8 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_2
  norm_num [p_5_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_5_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_5_3 : checkPick (rows false false 5) p_5_3 (0, 17) = true := by decide +kernel
private theorem r_5_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_3
  norm_num [p_5_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_5_4 : SparseRow := ⟨[(6, 8388608), (7, 8388608), (14, -8388608), (15, -8388608), (16, -8388608), (13, -8388608)], 120, 8388608⟩
private theorem c_5_4 : checkPick (rows false false 5) p_5_4 (0, 21) = true := by decide +kernel
private theorem r_5_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (6 : Fin 21) + (1048576 : ℚ) * x (7 : Fin 21) + (-1048576 : ℚ) * x (13 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-1048576 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_4
  norm_num [p_5_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_5_5 : SparseRow := ⟨[(9, -8388608), (13, 8388608)], 4194424, 8388608⟩
private theorem c_5_5 : checkPick (rows false false 5) p_5_5 (0, 28) = true := by decide +kernel
private theorem r_5_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (13 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_5
  norm_num [p_5_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_5_6 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_5_6 : checkPick (rows false false 5) p_5_6 (0, 29) = true := by decide +kernel
private theorem r_5_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_6
  norm_num [p_5_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_5_7 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (9, 41943040), (11, 16777216)], 25165944, 8388608⟩
private theorem c_5_7 : checkPick (rows false false 5) p_5_7 (0, 30) = true := by decide +kernel
private theorem r_5_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (2097152 : ℚ) * x (11 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) ≤ (3145743 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_7
  norm_num [p_5_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_5_8 : SparseRow := ⟨[(17, -8388608), (10, -8388608), (1, 16777216), (2, 33554432), (3, 33554432), (14, -16777216), (15, -33554432)], 120, 8388608⟩
private theorem c_5_8 : checkPick (rows false false 5) p_5_8 (0, 31) = true := by decide +kernel
private theorem r_5_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 5).2.toList, RowSatEq x r) :
    (2097152 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (2 : Fin 21) + (4194304 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-4194304 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_5_8
  norm_num [p_5_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch5 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = false) (hc : w.bCase = 5) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_5_2 w.point ub eq, r_5_3 w.point ub eq, r_5_4 w.point ub eq, r_5_5 w.point ub eq, r_5_6 w.point ub eq, r_5_7 w.point ub eq, r_5_8 w.point ub eq, r_5_1 w.point ub eq, r_5_0 w.point ub eq, phys_whi low w, phys_dhi low w, phys_gap low w, w.nonnegative 4, w.nonnegative 5, w.nonnegative 6, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_6_0 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_6_0 : checkPick (rows false true 0) p_6_0 (2, 0) = true := by decide +kernel
private theorem r_6_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_0
  norm_num [p_6_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_1 : SparseRow := ⟨[(1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem c_6_1 : checkPick (rows false true 0) p_6_1 (0, 13) = true := by decide +kernel
private theorem r_6_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_1
  norm_num [p_6_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_2 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_6_2 : checkPick (rows false true 0) p_6_2 (0, 17) = true := by decide +kernel
private theorem r_6_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_2
  norm_num [p_6_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_3 : SparseRow := ⟨[(18, 16777216), (17, -8388608), (1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (16, -8388608)], 120, 8388608⟩
private theorem c_6_3 : checkPick (rows false true 0) p_6_3 (0, 26) = true := by decide +kernel
private theorem r_6_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) + (2097152 : ℚ) * x (18 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_3
  norm_num [p_6_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_4 : SparseRow := ⟨[(9, -8388608), (12, 8388608)], 4194424, 8388608⟩
private theorem c_6_4 : checkPick (rows false true 0) p_6_4 (0, 27) = true := by decide +kernel
private theorem r_6_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (12 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_4
  norm_num [p_6_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_5 : SparseRow := ⟨[(17, 8388608), (10, -8388608), (12, -33554432)], 120, 8388608⟩
private theorem c_6_5 : checkPick (rows false true 0) p_6_5 (0, 29) = true := by decide +kernel
private theorem r_6_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (-4194304 : ℚ) * x (12 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_5
  norm_num [p_6_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_6 : SparseRow := ⟨[(10, -8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, 58720256), (4, 33554432), (0, 8388608), (9, 41943040), (14, 16777216), (15, 16777216), (16, 16777216)], 120, 8388608⟩
private theorem c_6_6 : checkPick (rows false true 0) p_6_6 (0, 32) = true := by decide +kernel
private theorem r_6_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (7340032 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (4 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (2097152 : ℚ) * x (15 : Fin 21) + (2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_6
  norm_num [p_6_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_7 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (10, 8388608), (20, 4194304), (9, 33554432)], 29360248, 8388608⟩
private theorem c_6_7 : checkPick (rows false true 0) p_6_7 (0, 33) = true := by decide +kernel
private theorem r_6_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) + (524288 : ℚ) * x (20 : Fin 21) ≤ (3670031 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_7
  norm_num [p_6_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_8 : SparseRow := ⟨[(1, 25165824), (2, 25165824), (3, 25165824), (14, -25165824), (15, -25165824), (16, -16777216), (18, -16777216), (17, -8388608)], 120, 8388608⟩
private theorem c_6_8 : checkPick (rows false true 0) p_6_8 (0, 34) = true := by decide +kernel
private theorem r_6_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (3145728 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-3145728 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) + (-2097152 : ℚ) * x (18 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_8
  norm_num [p_6_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_6_9 : SparseRow := ⟨[(10, 8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, -8388608), (4, -33554432), (0, -8388608), (14, -41943040), (15, -67108864), (16, -25165824)], 120, 8388608⟩
private theorem c_6_9 : checkPick (rows false true 0) p_6_9 (0, 36) = true := by decide +kernel
private theorem r_6_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 0).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (-1048576 : ℚ) * x (3 : Fin 21) + (-4194304 : ℚ) * x (4 : Fin 21) + (1048576 : ℚ) * x (10 : Fin 21) + (-5242880 : ℚ) * x (14 : Fin 21) + (-8388608 : ℚ) * x (15 : Fin 21) + (-3145728 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_6_9
  norm_num [p_6_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch6 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = true) (hc : w.bCase = 0) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_6_1 w.point ub eq, r_6_2 w.point ub eq, r_6_3 w.point ub eq, r_6_4 w.point ub eq, r_6_5 w.point ub eq, r_6_6 w.point ub eq, r_6_7 w.point ub eq, r_6_8 w.point ub eq, r_6_9 w.point ub eq, r_6_0 w.point ub eq, phys_whi low w, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15]

private def p_7_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_7_0 : checkPick (rows false true 1) p_7_0 (1, 1) = true := by decide +kernel
private theorem r_7_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_0
  norm_num [p_7_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_7_1 : checkPick (rows false true 1) p_7_1 (2, 0) = true := by decide +kernel
private theorem r_7_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_1
  norm_num [p_7_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_2 : SparseRow := ⟨[(2, -8388608), (7, 8388608)], 0, 8388608⟩
private theorem c_7_2 : checkPick (rows false true 1) p_7_2 (0, 2) = true := by decide +kernel
private theorem r_7_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (2 : Fin 21) + (1 : ℚ) * x (7 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_2
  norm_num [p_7_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_3 : SparseRow := ⟨[(3, -8388608), (8, 8388608)], 0, 8388608⟩
private theorem c_7_3 : checkPick (rows false true 1) p_7_3 (0, 3) = true := by decide +kernel
private theorem r_7_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (3 : Fin 21) + (1 : ℚ) * x (8 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_3
  norm_num [p_7_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_4 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_7_4 : checkPick (rows false true 1) p_7_4 (0, 17) = true := by decide +kernel
private theorem r_7_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_4
  norm_num [p_7_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_5 : SparseRow := ⟨[(6, 8388608), (7, 8388608), (14, -8388608), (15, -8388608), (16, -8388608), (13, -8388608)], 120, 8388608⟩
private theorem c_7_5 : checkPick (rows false true 1) p_7_5 (0, 21) = true := by decide +kernel
private theorem r_7_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (6 : Fin 21) + (1048576 : ℚ) * x (7 : Fin 21) + (-1048576 : ℚ) * x (13 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-1048576 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_5
  norm_num [p_7_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_6 : SparseRow := ⟨[(9, -8388608), (12, 8388608)], 4194424, 8388608⟩
private theorem c_7_6 : checkPick (rows false true 1) p_7_6 (0, 27) = true := by decide +kernel
private theorem r_7_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (12 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_6
  norm_num [p_7_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_7 : SparseRow := ⟨[(9, -8388608), (13, 8388608)], 4194424, 8388608⟩
private theorem c_7_7 : checkPick (rows false true 1) p_7_7 (0, 28) = true := by decide +kernel
private theorem r_7_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (13 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_7
  norm_num [p_7_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_8 : SparseRow := ⟨[(17, 8388608), (10, -8388608), (12, -33554432)], 120, 8388608⟩
private theorem c_7_8 : checkPick (rows false true 1) p_7_8 (0, 29) = true := by decide +kernel
private theorem r_7_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (-4194304 : ℚ) * x (12 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_8
  norm_num [p_7_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_9 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (9, 41943040), (11, 16777216)], 25165944, 8388608⟩
private theorem c_7_9 : checkPick (rows false true 1) p_7_9 (0, 30) = true := by decide +kernel
private theorem r_7_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (2097152 : ℚ) * x (11 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) ≤ (3145743 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_9
  norm_num [p_7_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_7_10 : SparseRow := ⟨[(10, -8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, 58720256), (4, 33554432), (0, 8388608), (9, 41943040), (14, 16777216), (15, 16777216), (16, 16777216)], 120, 8388608⟩
private theorem c_7_10 : checkPick (rows false true 1) p_7_10 (0, 32) = true := by decide +kernel
private theorem r_7_10 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (7340032 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (4 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (2097152 : ℚ) * x (15 : Fin 21) + (2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_7_10
  norm_num [p_7_10, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch7 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = true) (hc : w.bCase = 1) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_7_2 w.point ub eq, r_7_3 w.point ub eq, r_7_4 w.point ub eq, r_7_5 w.point ub eq, r_7_6 w.point ub eq, r_7_7 w.point ub eq, r_7_8 w.point ub eq, r_7_9 w.point ub eq, r_7_10 w.point ub eq, r_7_1 w.point ub eq, r_7_0 w.point ub eq, phys_dhi low w, phys_gap low w, w.nonnegative 0, w.nonnegative 4, w.nonnegative 5, w.nonnegative 6, w.nonnegative 14, w.nonnegative 15]

private def p_10_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_10_0 : checkPick (rows false true 4) p_10_0 (1, 1) = true := by decide +kernel
private theorem r_10_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_0
  norm_num [p_10_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_10_1 : checkPick (rows false true 4) p_10_1 (2, 0) = true := by decide +kernel
private theorem r_10_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_1
  norm_num [p_10_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_2 : SparseRow := ⟨[(3, -8388608), (8, 8388608)], 0, 8388608⟩
private theorem c_10_2 : checkPick (rows false true 4) p_10_2 (0, 3) = true := by decide +kernel
private theorem r_10_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (3 : Fin 21) + (1 : ℚ) * x (8 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_2
  norm_num [p_10_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_10_3 : checkPick (rows false true 4) p_10_3 (0, 17) = true := by decide +kernel
private theorem r_10_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_3
  norm_num [p_10_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_4 : SparseRow := ⟨[(6, 8388608), (7, 8388608), (14, -8388608), (15, -8388608), (16, -8388608), (13, -8388608)], 120, 8388608⟩
private theorem c_10_4 : checkPick (rows false true 4) p_10_4 (0, 21) = true := by decide +kernel
private theorem r_10_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (6 : Fin 21) + (1048576 : ℚ) * x (7 : Fin 21) + (-1048576 : ℚ) * x (13 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-1048576 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_4
  norm_num [p_10_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_5 : SparseRow := ⟨[(9, -8388608), (12, 8388608)], 4194424, 8388608⟩
private theorem c_10_5 : checkPick (rows false true 4) p_10_5 (0, 27) = true := by decide +kernel
private theorem r_10_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (12 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_5
  norm_num [p_10_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_6 : SparseRow := ⟨[(9, -8388608), (13, 8388608)], 4194424, 8388608⟩
private theorem c_10_6 : checkPick (rows false true 4) p_10_6 (0, 28) = true := by decide +kernel
private theorem r_10_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (13 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_6
  norm_num [p_10_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_7 : SparseRow := ⟨[(17, 8388608), (10, -8388608), (12, -33554432)], 120, 8388608⟩
private theorem c_10_7 : checkPick (rows false true 4) p_10_7 (0, 29) = true := by decide +kernel
private theorem r_10_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (-4194304 : ℚ) * x (12 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_7
  norm_num [p_10_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_8 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (9, 41943040), (11, 16777216)], 25165944, 8388608⟩
private theorem c_10_8 : checkPick (rows false true 4) p_10_8 (0, 30) = true := by decide +kernel
private theorem r_10_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (2097152 : ℚ) * x (11 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) ≤ (3145743 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_8
  norm_num [p_10_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_10_9 : SparseRow := ⟨[(17, -8388608), (10, -8388608), (1, 16777216), (2, 33554432), (3, 33554432), (14, -16777216), (15, -33554432)], 120, 8388608⟩
private theorem c_10_9 : checkPick (rows false true 4) p_10_9 (0, 31) = true := by decide +kernel
private theorem r_10_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 4).2.toList, RowSatEq x r) :
    (2097152 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (2 : Fin 21) + (4194304 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-4194304 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_10_9
  norm_num [p_10_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch10 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = true) (hc : w.bCase = 4) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_10_2 w.point ub eq, r_10_3 w.point ub eq, r_10_4 w.point ub eq, r_10_5 w.point ub eq, r_10_6 w.point ub eq, r_10_7 w.point ub eq, r_10_8 w.point ub eq, r_10_9 w.point ub eq, r_10_1 w.point ub eq, r_10_0 w.point ub eq, phys_whi low w, phys_dhi low w, phys_gap low w, w.nonnegative 4, w.nonnegative 5, w.nonnegative 6, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_11_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_11_0 : checkPick (rows false true 5) p_11_0 (1, 1) = true := by decide +kernel
private theorem r_11_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_0
  norm_num [p_11_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_11_1 : checkPick (rows false true 5) p_11_1 (2, 0) = true := by decide +kernel
private theorem r_11_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_1
  norm_num [p_11_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_2 : SparseRow := ⟨[(3, -8388608), (8, 8388608)], 0, 8388608⟩
private theorem c_11_2 : checkPick (rows false true 5) p_11_2 (0, 3) = true := by decide +kernel
private theorem r_11_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (3 : Fin 21) + (1 : ℚ) * x (8 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_2
  norm_num [p_11_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_11_3 : checkPick (rows false true 5) p_11_3 (0, 17) = true := by decide +kernel
private theorem r_11_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_3
  norm_num [p_11_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_4 : SparseRow := ⟨[(6, 8388608), (7, 8388608), (14, -8388608), (15, -8388608), (16, -8388608), (13, -8388608)], 120, 8388608⟩
private theorem c_11_4 : checkPick (rows false true 5) p_11_4 (0, 21) = true := by decide +kernel
private theorem r_11_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (6 : Fin 21) + (1048576 : ℚ) * x (7 : Fin 21) + (-1048576 : ℚ) * x (13 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-1048576 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_4
  norm_num [p_11_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_5 : SparseRow := ⟨[(9, -8388608), (12, 8388608)], 4194424, 8388608⟩
private theorem c_11_5 : checkPick (rows false true 5) p_11_5 (0, 27) = true := by decide +kernel
private theorem r_11_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (12 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_5
  norm_num [p_11_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_6 : SparseRow := ⟨[(9, -8388608), (13, 8388608)], 4194424, 8388608⟩
private theorem c_11_6 : checkPick (rows false true 5) p_11_6 (0, 28) = true := by decide +kernel
private theorem r_11_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (13 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_6
  norm_num [p_11_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_7 : SparseRow := ⟨[(17, 8388608), (10, -8388608), (12, -33554432)], 120, 8388608⟩
private theorem c_11_7 : checkPick (rows false true 5) p_11_7 (0, 29) = true := by decide +kernel
private theorem r_11_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (-4194304 : ℚ) * x (12 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_7
  norm_num [p_11_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_8 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (9, 41943040), (11, 16777216)], 25165944, 8388608⟩
private theorem c_11_8 : checkPick (rows false true 5) p_11_8 (0, 30) = true := by decide +kernel
private theorem r_11_8 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (2097152 : ℚ) * x (11 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) ≤ (3145743 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_8
  norm_num [p_11_8, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_11_9 : SparseRow := ⟨[(17, -8388608), (10, -8388608), (1, 16777216), (2, 33554432), (3, 33554432), (14, -16777216), (15, -33554432)], 120, 8388608⟩
private theorem c_11_9 : checkPick (rows false true 5) p_11_9 (0, 31) = true := by decide +kernel
private theorem r_11_9 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 5).2.toList, RowSatEq x r) :
    (2097152 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (2 : Fin 21) + (4194304 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-4194304 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_11_9
  norm_num [p_11_9, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch11 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = true) (hc : w.bCase = 5) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_11_2 w.point ub eq, r_11_3 w.point ub eq, r_11_4 w.point ub eq, r_11_5 w.point ub eq, r_11_6 w.point ub eq, r_11_7 w.point ub eq, r_11_8 w.point ub eq, r_11_9 w.point ub eq, r_11_1 w.point ub eq, r_11_0 w.point ub eq, phys_whi low w, phys_dhi low w, phys_gap low w, w.nonnegative 4, w.nonnegative 5, w.nonnegative 6, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_12_0 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_12_0 : checkPick (rows true false 0) p_12_0 (2, 0) = true := by decide +kernel
private theorem r_12_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_12_0
  norm_num [p_12_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_12_1 : SparseRow := ⟨[(1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem c_12_1 : checkPick (rows true false 0) p_12_1 (0, 13) = true := by decide +kernel
private theorem r_12_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_12_1
  norm_num [p_12_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_12_2 : SparseRow := ⟨[(18, 16777216), (17, -8388608), (1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (16, -8388608)], 120, 8388608⟩
private theorem c_12_2 : checkPick (rows true false 0) p_12_2 (0, 26) = true := by decide +kernel
private theorem r_12_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) + (2097152 : ℚ) * x (18 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_12_2
  norm_num [p_12_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_12_3 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_12_3 : checkPick (rows true false 0) p_12_3 (0, 28) = true := by decide +kernel
private theorem r_12_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_12_3
  norm_num [p_12_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_12_4 : SparseRow := ⟨[(10, -8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, 58720256), (4, 33554432), (0, 8388608), (9, 41943040), (14, 16777216), (15, 16777216), (16, 16777216)], 120, 8388608⟩
private theorem c_12_4 : checkPick (rows true false 0) p_12_4 (0, 31) = true := by decide +kernel
private theorem r_12_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (7340032 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (4 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (2097152 : ℚ) * x (15 : Fin 21) + (2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_12_4
  norm_num [p_12_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_12_5 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (10, 8388608), (20, 4194304), (9, 33554432)], 29360248, 8388608⟩
private theorem c_12_5 : checkPick (rows true false 0) p_12_5 (0, 32) = true := by decide +kernel
private theorem r_12_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) + (524288 : ℚ) * x (20 : Fin 21) ≤ (3670031 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_12_5
  norm_num [p_12_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_12_6 : SparseRow := ⟨[(1, 25165824), (2, 25165824), (3, 25165824), (14, -25165824), (15, -25165824), (16, -16777216), (18, -16777216), (17, -8388608)], 120, 8388608⟩
private theorem c_12_6 : checkPick (rows true false 0) p_12_6 (0, 33) = true := by decide +kernel
private theorem r_12_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (3145728 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (-3145728 : ℚ) * x (14 : Fin 21) + (-3145728 : ℚ) * x (15 : Fin 21) + (-2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) + (-2097152 : ℚ) * x (18 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_12_6
  norm_num [p_12_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_12_7 : SparseRow := ⟨[(10, 8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, -8388608), (4, -33554432), (0, -8388608), (14, -41943040), (15, -67108864), (16, -25165824)], 120, 8388608⟩
private theorem c_12_7 : checkPick (rows true false 0) p_12_7 (0, 35) = true := by decide +kernel
private theorem r_12_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 0).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 0).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (-1048576 : ℚ) * x (3 : Fin 21) + (-4194304 : ℚ) * x (4 : Fin 21) + (1048576 : ℚ) * x (10 : Fin 21) + (-5242880 : ℚ) * x (14 : Fin 21) + (-8388608 : ℚ) * x (15 : Fin 21) + (-3145728 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_12_7
  norm_num [p_12_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch12 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = false) (hc : w.bCase = 0) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_12_1 w.point ub eq, r_12_2 w.point ub eq, r_12_3 w.point ub eq, r_12_4 w.point ub eq, r_12_5 w.point ub eq, r_12_6 w.point ub eq, r_12_7 w.point ub eq, r_12_0 w.point ub eq, phys_whi low w, w.nonnegative 3, w.nonnegative 4, w.nonnegative 9, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_13_0 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_13_0 : checkPick (rows true false 1) p_13_0 (2, 0) = true := by decide +kernel
private theorem r_13_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_13_0
  norm_num [p_13_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_13_1 : SparseRow := ⟨[(2, -8388608), (7, 8388608)], 0, 8388608⟩
private theorem c_13_1 : checkPick (rows true false 1) p_13_1 (0, 2) = true := by decide +kernel
private theorem r_13_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (2 : Fin 21) + (1 : ℚ) * x (7 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_13_1
  norm_num [p_13_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_13_2 : SparseRow := ⟨[(3, -8388608), (8, 8388608)], 0, 8388608⟩
private theorem c_13_2 : checkPick (rows true false 1) p_13_2 (0, 3) = true := by decide +kernel
private theorem r_13_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (3 : Fin 21) + (1 : ℚ) * x (8 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_13_2
  norm_num [p_13_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_13_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_13_3 : checkPick (rows true false 1) p_13_3 (0, 17) = true := by decide +kernel
private theorem r_13_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_13_3
  norm_num [p_13_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_13_4 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_13_4 : checkPick (rows true false 1) p_13_4 (0, 28) = true := by decide +kernel
private theorem r_13_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_13_4
  norm_num [p_13_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_13_5 : SparseRow := ⟨[(10, -8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, 58720256), (4, 33554432), (0, 8388608), (9, 41943040), (14, 16777216), (15, 16777216), (16, 16777216)], 120, 8388608⟩
private theorem c_13_5 : checkPick (rows true false 1) p_13_5 (0, 31) = true := by decide +kernel
private theorem r_13_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (7340032 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (4 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (2097152 : ℚ) * x (15 : Fin 21) + (2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_13_5
  norm_num [p_13_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch13 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = false) (hc : w.bCase = 1) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_13_1 w.point ub eq, r_13_2 w.point ub eq, r_13_3 w.point ub eq, r_13_4 w.point ub eq, r_13_5 w.point ub eq, r_13_0 w.point ub eq, phys_whi low w, phys_dhi low w, phys_gap low w, phys_shl low w, w.nonnegative 4, w.nonnegative 5, w.nonnegative 9, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_16_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_16_0 : checkPick (rows true false 4) p_16_0 (1, 1) = true := by decide +kernel
private theorem r_16_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_16_0
  norm_num [p_16_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_16_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_16_1 : checkPick (rows true false 4) p_16_1 (2, 0) = true := by decide +kernel
private theorem r_16_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_16_1
  norm_num [p_16_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_16_2 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_16_2 : checkPick (rows true false 4) p_16_2 (0, 17) = true := by decide +kernel
private theorem r_16_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_16_2
  norm_num [p_16_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_16_3 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_16_3 : checkPick (rows true false 4) p_16_3 (0, 28) = true := by decide +kernel
private theorem r_16_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_16_3
  norm_num [p_16_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_16_4 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (9, 41943040), (11, 16777216)], 25165944, 8388608⟩
private theorem c_16_4 : checkPick (rows true false 4) p_16_4 (0, 29) = true := by decide +kernel
private theorem r_16_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (2097152 : ℚ) * x (11 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) ≤ (3145743 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_16_4
  norm_num [p_16_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_16_5 : SparseRow := ⟨[(17, -8388608), (10, -8388608), (1, 16777216), (2, 33554432), (3, 33554432), (14, -16777216), (15, -33554432)], 120, 8388608⟩
private theorem c_16_5 : checkPick (rows true false 4) p_16_5 (0, 30) = true := by decide +kernel
private theorem r_16_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 4).2.toList, RowSatEq x r) :
    (2097152 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (2 : Fin 21) + (4194304 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-4194304 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_16_5
  norm_num [p_16_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch16 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = false) (hc : w.bCase = 4) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_16_2 w.point ub eq, r_16_3 w.point ub eq, r_16_4 w.point ub eq, r_16_5 w.point ub eq, r_16_1 w.point ub eq, r_16_0 w.point ub eq, phys_whi low w, phys_dhi low w, w.nonnegative 4, w.nonnegative 9, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_17_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_17_0 : checkPick (rows true false 5) p_17_0 (1, 1) = true := by decide +kernel
private theorem r_17_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_17_0
  norm_num [p_17_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_17_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_17_1 : checkPick (rows true false 5) p_17_1 (2, 0) = true := by decide +kernel
private theorem r_17_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_17_1
  norm_num [p_17_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_17_2 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_17_2 : checkPick (rows true false 5) p_17_2 (0, 17) = true := by decide +kernel
private theorem r_17_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_17_2
  norm_num [p_17_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_17_3 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_17_3 : checkPick (rows true false 5) p_17_3 (0, 28) = true := by decide +kernel
private theorem r_17_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_17_3
  norm_num [p_17_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_17_4 : SparseRow := ⟨[(0, 50331648), (1, 33554432), (14, 16777216), (15, 50331648), (9, 41943040), (11, 16777216)], 25165944, 8388608⟩
private theorem c_17_4 : checkPick (rows true false 5) p_17_4 (0, 29) = true := by decide +kernel
private theorem r_17_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (6291456 : ℚ) * x (0 : Fin 21) + (4194304 : ℚ) * x (1 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (2097152 : ℚ) * x (11 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (6291456 : ℚ) * x (15 : Fin 21) ≤ (3145743 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_17_4
  norm_num [p_17_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_17_5 : SparseRow := ⟨[(17, -8388608), (10, -8388608), (1, 16777216), (2, 33554432), (3, 33554432), (14, -16777216), (15, -33554432)], 120, 8388608⟩
private theorem c_17_5 : checkPick (rows true false 5) p_17_5 (0, 30) = true := by decide +kernel
private theorem r_17_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 5).2.toList, RowSatEq x r) :
    (2097152 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (2 : Fin 21) + (4194304 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-4194304 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_17_5
  norm_num [p_17_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch17 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = false) (hc : w.bCase = 5) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  linarith only [r_17_2 w.point ub eq, r_17_3 w.point ub eq, r_17_4 w.point ub eq, r_17_5 w.point ub eq, r_17_1 w.point ub eq, r_17_0 w.point ub eq, phys_whi low w, phys_dhi low w, w.nonnegative 4, w.nonnegative 9, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_3_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_3_0 : checkPick (rows false false 3) p_3_0 (1, 1) = true := by decide +kernel
private theorem r_3_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_3_0
  norm_num [p_3_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_3_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_3_1 : checkPick (rows false false 3) p_3_1 (2, 0) = true := by decide +kernel
private theorem r_3_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_3_1
  norm_num [p_3_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_3_2 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem c_3_2 : checkPick (rows false false 3) p_3_2 (0, 14) = true := by decide +kernel
private theorem r_3_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (8388608 : ℚ) * x (11 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-4194304 : ℚ) * x (20 : Fin 21) ≤ (-10485745 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_3_2
  norm_num [p_3_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_3_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_3_3 : checkPick (rows false false 3) p_3_3 (0, 17) = true := by decide +kernel
private theorem r_3_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_3_3
  norm_num [p_3_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_3_4 : SparseRow := ⟨[(1, 8388608), (2, 50331648), (3, 100663296), (4, 50331648), (11, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem c_3_4 : checkPick (rows false false 3) p_3_4 (0, 24) = true := by decide +kernel
private theorem r_3_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (6291456 : ℚ) * x (2 : Fin 21) + (12582912 : ℚ) * x (3 : Fin 21) + (6291456 : ℚ) * x (4 : Fin 21) + (-3145728 : ℚ) * x (11 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_3_4
  norm_num [p_3_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_3_5 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_3_5 : checkPick (rows false false 3) p_3_5 (0, 29) = true := by decide +kernel
private theorem r_3_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_3_5
  norm_num [p_3_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_3_6 : SparseRow := ⟨[(9, 33554432), (0, -67108864), (1, -25165824), (14, -41943040), (15, -92274688), (16, -67108864), (10, -16777216), (17, -8388608), (2, 25165824), (3, 25165824)], 120, 8388608⟩
private theorem c_3_6 : checkPick (rows false false 3) p_3_6 (0, 31) = true := by decide +kernel
private theorem r_3_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false false 3).2.toList, RowSatEq x r) :
    (-8388608 : ℚ) * x (0 : Fin 21) + (-3145728 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (9 : Fin 21) + (-2097152 : ℚ) * x (10 : Fin 21) + (-5242880 : ℚ) * x (14 : Fin 21) + (-11534336 : ℚ) * x (15 : Fin 21) + (-8388608 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_3_6
  norm_num [p_3_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch3 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = false) (hc : w.bCase = 3)
    (fail : PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  have hw := w.weight; have hn0 := w.n0; have hn1 := w.n1; have hn3 := w.n3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn0 hn1 hn3
  rcases fail with hfail | hfail | hfail | hfail
  · linarith only [hfail, hw, hn0, hn1, hn3, r_3_2 w.point ub eq, r_3_3 w.point ub eq, r_3_4 w.point ub eq, r_3_5 w.point ub eq, r_3_6 w.point ub eq, r_3_1 w.point ub eq, r_3_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_3_2 w.point ub eq, r_3_3 w.point ub eq, r_3_4 w.point ub eq, r_3_5 w.point ub eq, r_3_6 w.point ub eq, r_3_1 w.point ub eq, r_3_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_3_2 w.point ub eq, r_3_3 w.point ub eq, r_3_4 w.point ub eq, r_3_5 w.point ub eq, r_3_6 w.point ub eq, r_3_1 w.point ub eq, r_3_0 w.point ub eq, w.nonnegative 0, w.nonnegative 1, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_3_2 w.point ub eq, r_3_3 w.point ub eq, r_3_4 w.point ub eq, r_3_5 w.point ub eq, r_3_6 w.point ub eq, r_3_1 w.point ub eq, r_3_0 w.point ub eq, w.nonnegative 0, w.nonnegative 1, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]

private def p_9_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_9_0 : checkPick (rows false true 3) p_9_0 (1, 1) = true := by decide +kernel
private theorem r_9_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_9_0
  norm_num [p_9_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_9_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_9_1 : checkPick (rows false true 3) p_9_1 (2, 0) = true := by decide +kernel
private theorem r_9_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_9_1
  norm_num [p_9_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_9_2 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem c_9_2 : checkPick (rows false true 3) p_9_2 (0, 14) = true := by decide +kernel
private theorem r_9_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (8388608 : ℚ) * x (11 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-4194304 : ℚ) * x (20 : Fin 21) ≤ (-10485745 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_9_2
  norm_num [p_9_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_9_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_9_3 : checkPick (rows false true 3) p_9_3 (0, 17) = true := by decide +kernel
private theorem r_9_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_9_3
  norm_num [p_9_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_9_4 : SparseRow := ⟨[(1, 8388608), (2, 50331648), (3, 100663296), (4, 50331648), (11, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem c_9_4 : checkPick (rows false true 3) p_9_4 (0, 24) = true := by decide +kernel
private theorem r_9_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (6291456 : ℚ) * x (2 : Fin 21) + (12582912 : ℚ) * x (3 : Fin 21) + (6291456 : ℚ) * x (4 : Fin 21) + (-3145728 : ℚ) * x (11 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_9_4
  norm_num [p_9_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_9_5 : SparseRow := ⟨[(9, -8388608), (12, 8388608)], 4194424, 8388608⟩
private theorem c_9_5 : checkPick (rows false true 3) p_9_5 (0, 27) = true := by decide +kernel
private theorem r_9_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (12 : Fin 21) ≤ (524303 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_9_5
  norm_num [p_9_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_9_6 : SparseRow := ⟨[(17, 8388608), (10, -8388608), (12, -33554432)], 120, 8388608⟩
private theorem c_9_6 : checkPick (rows false true 3) p_9_6 (0, 29) = true := by decide +kernel
private theorem r_9_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (-4194304 : ℚ) * x (12 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_9_6
  norm_num [p_9_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_9_7 : SparseRow := ⟨[(9, 33554432), (0, -67108864), (1, -25165824), (14, -41943040), (15, -92274688), (16, -67108864), (10, -16777216), (17, -8388608), (2, 25165824), (3, 25165824)], 120, 8388608⟩
private theorem c_9_7 : checkPick (rows false true 3) p_9_7 (0, 31) = true := by decide +kernel
private theorem r_9_7 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows false true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows false true 3).2.toList, RowSatEq x r) :
    (-8388608 : ℚ) * x (0 : Fin 21) + (-3145728 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (9 : Fin 21) + (-2097152 : ℚ) * x (10 : Fin 21) + (-5242880 : ℚ) * x (14 : Fin 21) + (-11534336 : ℚ) * x (15 : Fin 21) + (-8388608 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_9_7
  norm_num [p_9_7, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch9 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = false) (hb : w.r4g4 = true) (hc : w.bCase = 3)
    (fail : PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  have hw := w.weight; have hn0 := w.n0; have hn1 := w.n1; have hn3 := w.n3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn0 hn1 hn3
  rcases fail with hfail | hfail | hfail | hfail
  · linarith only [hfail, hw, hn0, hn1, hn3, r_9_2 w.point ub eq, r_9_3 w.point ub eq, r_9_4 w.point ub eq, r_9_5 w.point ub eq, r_9_6 w.point ub eq, r_9_7 w.point ub eq, r_9_1 w.point ub eq, r_9_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_9_2 w.point ub eq, r_9_3 w.point ub eq, r_9_4 w.point ub eq, r_9_5 w.point ub eq, r_9_6 w.point ub eq, r_9_7 w.point ub eq, r_9_1 w.point ub eq, r_9_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_9_2 w.point ub eq, r_9_3 w.point ub eq, r_9_4 w.point ub eq, r_9_5 w.point ub eq, r_9_6 w.point ub eq, r_9_7 w.point ub eq, r_9_1 w.point ub eq, r_9_0 w.point ub eq, w.nonnegative 0, w.nonnegative 1, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_9_2 w.point ub eq, r_9_3 w.point ub eq, r_9_4 w.point ub eq, r_9_5 w.point ub eq, r_9_6 w.point ub eq, r_9_7 w.point ub eq, r_9_1 w.point ub eq, r_9_0 w.point ub eq, w.nonnegative 0, w.nonnegative 1, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]

private def p_15_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_15_0 : checkPick (rows true false 3) p_15_0 (1, 1) = true := by decide +kernel
private theorem r_15_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_15_0
  norm_num [p_15_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_15_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_15_1 : checkPick (rows true false 3) p_15_1 (2, 0) = true := by decide +kernel
private theorem r_15_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_15_1
  norm_num [p_15_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_15_2 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem c_15_2 : checkPick (rows true false 3) p_15_2 (0, 14) = true := by decide +kernel
private theorem r_15_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (8388608 : ℚ) * x (11 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-4194304 : ℚ) * x (20 : Fin 21) ≤ (-10485745 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_15_2
  norm_num [p_15_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_15_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_15_3 : checkPick (rows true false 3) p_15_3 (0, 17) = true := by decide +kernel
private theorem r_15_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_15_3
  norm_num [p_15_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_15_4 : SparseRow := ⟨[(1, 8388608), (2, 50331648), (3, 100663296), (4, 50331648), (11, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem c_15_4 : checkPick (rows true false 3) p_15_4 (0, 24) = true := by decide +kernel
private theorem r_15_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (6291456 : ℚ) * x (2 : Fin 21) + (12582912 : ℚ) * x (3 : Fin 21) + (6291456 : ℚ) * x (4 : Fin 21) + (-3145728 : ℚ) * x (11 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_15_4
  norm_num [p_15_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_15_5 : SparseRow := ⟨[(17, 8388608), (9, -33554432), (20, -4194304)], -4194184, 8388608⟩
private theorem c_15_5 : checkPick (rows true false 3) p_15_5 (0, 28) = true := by decide +kernel
private theorem r_15_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (-4194304 : ℚ) * x (9 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-524273 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_15_5
  norm_num [p_15_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_15_6 : SparseRow := ⟨[(9, 33554432), (0, -67108864), (1, -25165824), (14, -41943040), (15, -92274688), (16, -67108864), (10, -16777216), (17, -8388608), (2, 25165824), (3, 25165824)], 120, 8388608⟩
private theorem c_15_6 : checkPick (rows true false 3) p_15_6 (0, 30) = true := by decide +kernel
private theorem r_15_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true false 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true false 3).2.toList, RowSatEq x r) :
    (-8388608 : ℚ) * x (0 : Fin 21) + (-3145728 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (9 : Fin 21) + (-2097152 : ℚ) * x (10 : Fin 21) + (-5242880 : ℚ) * x (14 : Fin 21) + (-11534336 : ℚ) * x (15 : Fin 21) + (-8388608 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_15_6
  norm_num [p_15_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch15 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = false) (hc : w.bCase = 3)
    (fail : PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  have hw := w.weight; have hn0 := w.n0; have hn1 := w.n1; have hn3 := w.n3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn0 hn1 hn3
  rcases fail with hfail | hfail | hfail | hfail
  · linarith only [hfail, hw, hn0, hn1, hn3, r_15_2 w.point ub eq, r_15_3 w.point ub eq, r_15_4 w.point ub eq, r_15_5 w.point ub eq, r_15_6 w.point ub eq, r_15_1 w.point ub eq, r_15_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_15_2 w.point ub eq, r_15_3 w.point ub eq, r_15_4 w.point ub eq, r_15_5 w.point ub eq, r_15_6 w.point ub eq, r_15_1 w.point ub eq, r_15_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_15_2 w.point ub eq, r_15_3 w.point ub eq, r_15_4 w.point ub eq, r_15_5 w.point ub eq, r_15_6 w.point ub eq, r_15_1 w.point ub eq, r_15_0 w.point ub eq, w.nonnegative 0, w.nonnegative 1, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_15_2 w.point ub eq, r_15_3 w.point ub eq, r_15_4 w.point ub eq, r_15_5 w.point ub eq, r_15_6 w.point ub eq, r_15_1 w.point ub eq, r_15_0 w.point ub eq, w.nonnegative 0, w.nonnegative 1, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 16]

private def p_19_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_19_0 : checkPick (rows true true 1) p_19_0 (1, 1) = true := by decide +kernel
private theorem r_19_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_19_0
  norm_num [p_19_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_19_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_19_1 : checkPick (rows true true 1) p_19_1 (2, 0) = true := by decide +kernel
private theorem r_19_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_19_1
  norm_num [p_19_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_19_2 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem c_19_2 : checkPick (rows true true 1) p_19_2 (0, 14) = true := by decide +kernel
private theorem r_19_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (8388608 : ℚ) * x (11 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-4194304 : ℚ) * x (20 : Fin 21) ≤ (-10485745 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_19_2
  norm_num [p_19_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_19_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_19_3 : checkPick (rows true true 1) p_19_3 (0, 17) = true := by decide +kernel
private theorem r_19_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_19_3
  norm_num [p_19_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_19_4 : SparseRow := ⟨[(10, -8388608), (17, -8388608), (1, 8388608), (2, 25165824), (3, 58720256), (4, 33554432), (0, 8388608), (9, 41943040), (14, 16777216), (15, 16777216), (16, 16777216)], 120, 8388608⟩
private theorem c_19_4 : checkPick (rows true true 1) p_19_4 (0, 31) = true := by decide +kernel
private theorem r_19_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (0 : Fin 21) + (1048576 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (7340032 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (4 : Fin 21) + (5242880 : ℚ) * x (9 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (2097152 : ℚ) * x (14 : Fin 21) + (2097152 : ℚ) * x (15 : Fin 21) + (2097152 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_19_4
  norm_num [p_19_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_19_5 : SparseRow := ⟨[(0, -50331648), (1, -33554432), (14, -16777216), (15, -50331648), (10, -8388608), (20, -4194304), (9, -33554432)], -29360008, 8388608⟩
private theorem c_19_5 : checkPick (rows true true 1) p_19_5 (0, 32) = true := by decide +kernel
private theorem r_19_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 1).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 1).2.toList, RowSatEq x r) :
    (-6291456 : ℚ) * x (0 : Fin 21) + (-4194304 : ℚ) * x (1 : Fin 21) + (-4194304 : ℚ) * x (9 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-6291456 : ℚ) * x (15 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-3670001 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_19_5
  norm_num [p_19_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch19 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = true) (hc : w.bCase = 1)
    (fail : PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  have hw := w.weight; have hn0 := w.n0; have hn1 := w.n1; have hn3 := w.n3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn0 hn1 hn3
  rcases fail with hfail | hfail | hfail | hfail
  · linarith only [hfail, hw, hn0, hn1, hn3, r_19_2 w.point ub eq, r_19_3 w.point ub eq, r_19_4 w.point ub eq, r_19_5 w.point ub eq, r_19_1 w.point ub eq, r_19_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_19_2 w.point ub eq, r_19_3 w.point ub eq, r_19_4 w.point ub eq, r_19_5 w.point ub eq, r_19_1 w.point ub eq, r_19_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_19_2 w.point ub eq, r_19_3 w.point ub eq, r_19_4 w.point ub eq, r_19_5 w.point ub eq, r_19_1 w.point ub eq, r_19_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_19_2 w.point ub eq, r_19_3 w.point ub eq, r_19_4 w.point ub eq, r_19_5 w.point ub eq, r_19_1 w.point ub eq, r_19_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_21_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_21_0 : checkPick (rows true true 3) p_21_0 (1, 1) = true := by decide +kernel
private theorem r_21_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_0
  norm_num [p_21_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_21_1 : checkPick (rows true true 3) p_21_1 (2, 0) = true := by decide +kernel
private theorem r_21_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_1
  norm_num [p_21_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_2 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem c_21_2 : checkPick (rows true true 3) p_21_2 (0, 14) = true := by decide +kernel
private theorem r_21_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (8388608 : ℚ) * x (11 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-4194304 : ℚ) * x (20 : Fin 21) ≤ (-10485745 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_2
  norm_num [p_21_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_21_3 : checkPick (rows true true 3) p_21_3 (0, 17) = true := by decide +kernel
private theorem r_21_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_3
  norm_num [p_21_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_4 : SparseRow := ⟨[(1, 8388608), (2, 50331648), (3, 100663296), (4, 50331648), (11, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem c_21_4 : checkPick (rows true true 3) p_21_4 (0, 24) = true := by decide +kernel
private theorem r_21_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (1 : Fin 21) + (6291456 : ℚ) * x (2 : Fin 21) + (12582912 : ℚ) * x (3 : Fin 21) + (6291456 : ℚ) * x (4 : Fin 21) + (-3145728 : ℚ) * x (11 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_4
  norm_num [p_21_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_5 : SparseRow := ⟨[(0, -50331648), (1, -33554432), (14, -16777216), (15, -50331648), (9, -41943040), (11, -16777216)], -25165704, 8388608⟩
private theorem c_21_5 : checkPick (rows true true 3) p_21_5 (0, 29) = true := by decide +kernel
private theorem r_21_5 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-6291456 : ℚ) * x (0 : Fin 21) + (-4194304 : ℚ) * x (1 : Fin 21) + (-5242880 : ℚ) * x (9 : Fin 21) + (-2097152 : ℚ) * x (11 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-6291456 : ℚ) * x (15 : Fin 21) ≤ (-3145713 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_5
  norm_num [p_21_5, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_21_6 : SparseRow := ⟨[(9, 33554432), (0, -67108864), (1, -25165824), (14, -41943040), (15, -92274688), (16, -67108864), (10, -16777216), (17, -8388608), (2, 25165824), (3, 25165824)], 120, 8388608⟩
private theorem c_21_6 : checkPick (rows true true 3) p_21_6 (0, 30) = true := by decide +kernel
private theorem r_21_6 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-8388608 : ℚ) * x (0 : Fin 21) + (-3145728 : ℚ) * x (1 : Fin 21) + (3145728 : ℚ) * x (2 : Fin 21) + (3145728 : ℚ) * x (3 : Fin 21) + (4194304 : ℚ) * x (9 : Fin 21) + (-2097152 : ℚ) * x (10 : Fin 21) + (-5242880 : ℚ) * x (14 : Fin 21) + (-11534336 : ℚ) * x (15 : Fin 21) + (-8388608 : ℚ) * x (16 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_21_6
  norm_num [p_21_6, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def mid6419_e0 : SparseRow := ⟨[(0, 8388608), (1, 8388608), (2, 8388608), (3, 8388608)], 8388608, 8388608⟩
private theorem cert_mid6419_e0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1:ℚ)*x 0+(1:ℚ)*x 1+(1:ℚ)*x 2+(1:ℚ)*x 3 = (1:ℚ) := by
  have h1 := checkPick_sound x _ ub eq mid6419_e0 (1,0) (by decide +kernel)
  have h2 := checkPick_sound x _ ub eq (signed (-1) mid6419_e0) (2,0) (by decide +kernel)
  norm_num [mid6419_e0,signed,RowSatLe,evalRow,BASE_DEN,N] at h1 h2
  linarith only [h1,h2]

private def mid6419_e1 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem cert_mid6419_e1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1:ℚ)*x 2+(3:ℚ)*x 3+(2:ℚ)*x 4+(1:ℚ)*x 14+(1:ℚ)*x 15+(1:ℚ)*x 16+(-1:ℚ)*x 11 = (0:ℚ) := by
  have h1 := checkPick_sound x _ ub eq mid6419_e1 (1,1) (by decide +kernel)
  have h2 := checkPick_sound x _ ub eq (signed (-1) mid6419_e1) (2,1) (by decide +kernel)
  norm_num [mid6419_e1,signed,RowSatLe,evalRow,BASE_DEN,N] at h1 h2
  linarith only [h1,h2]

private def mid6419_u13 : SparseRow := ⟨[(1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (17, -8388608)], 120, 8388608⟩
private theorem cert_mid6419_u13 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1048576:ℚ)*x 1+(3145728:ℚ)*x 2+(3145728:ℚ)*x 3+(-1048576:ℚ)*x 14+(-3145728:ℚ)*x 15+(-1048576:ℚ)*x 17 ≤ (15:ℚ) := by
  have h0 := checkPick_sound x _ ub eq mid6419_u13 (0,13) (by decide +kernel)
  norm_num [mid6419_u13,RowSatLe,evalRow,BASE_DEN,N] at h0
  linarith only [h0]

private def mid6419_u14 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem cert_mid6419_u14 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (8388608:ℚ)*x 11+(1048576:ℚ)*x 17+(-1048576:ℚ)*x 10+(-4194304:ℚ)*x 20 ≤ (-10485745:ℚ) := by
  have h0 := checkPick_sound x _ ub eq mid6419_u14 (0,14) (by decide +kernel)
  norm_num [mid6419_u14,RowSatLe,evalRow,BASE_DEN,N] at h0
  linarith only [h0]

private def mid6419_u17 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem cert_mid6419_u17 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (1048576:ℚ)*x 10+(-524288:ℚ)*x 20 ≤ (-2621425:ℚ) := by
  have h0 := checkPick_sound x _ ub eq mid6419_u17 (0,17) (by decide +kernel)
  norm_num [mid6419_u17,RowSatLe,evalRow,BASE_DEN,N] at h0
  linarith only [h0]

private def mid6419_u26 : SparseRow := ⟨[(18, 16777216), (17, -8388608), (1, 8388608), (2, 25165824), (3, 25165824), (14, -8388608), (15, -25165824), (16, -8388608)], 120, 8388608⟩
private theorem cert_mid6419_u26 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (2097152:ℚ)*x 18+(-1048576:ℚ)*x 17+(1048576:ℚ)*x 1+(3145728:ℚ)*x 2+(3145728:ℚ)*x 3+(-1048576:ℚ)*x 14+(-3145728:ℚ)*x 15+(-1048576:ℚ)*x 16 ≤ (15:ℚ) := by
  have h0 := checkPick_sound x _ ub eq mid6419_u26 (0,26) (by decide +kernel)
  norm_num [mid6419_u26,RowSatLe,evalRow,BASE_DEN,N] at h0
  linarith only [h0]

private def mid6419_u29 : SparseRow := ⟨[(0, -50331648), (1, -33554432), (14, -16777216), (15, -50331648), (9, -41943040), (11, -16777216)], -25165704, 8388608⟩
private theorem cert_mid6419_u29 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (-6291456:ℚ)*x 0+(-4194304:ℚ)*x 1+(-2097152:ℚ)*x 14+(-6291456:ℚ)*x 15+(-5242880:ℚ)*x 9+(-2097152:ℚ)*x 11 ≤ (-3145713:ℚ) := by
  have h0 := checkPick_sound x _ ub eq mid6419_u29 (0,29) (by decide +kernel)
  norm_num [mid6419_u29,RowSatLe,evalRow,BASE_DEN,N] at h0
  linarith only [h0]

private def mid6419_u30 : SparseRow := ⟨[(9, 33554432), (0, -67108864), (1, -25165824), (14, -41943040), (15, -92274688), (16, -67108864), (10, -16777216), (17, -8388608), (2, 25165824), (3, 25165824)], 120, 8388608⟩
private theorem cert_mid6419_u30 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 3).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 3).2.toList, RowSatEq x r) :
    (4194304:ℚ)*x 9+(-8388608:ℚ)*x 0+(-3145728:ℚ)*x 1+(-5242880:ℚ)*x 14+(-11534336:ℚ)*x 15+(-8388608:ℚ)*x 16+(-2097152:ℚ)*x 10+(-1048576:ℚ)*x 17+(3145728:ℚ)*x 2+(3145728:ℚ)*x 3 ≤ (15:ℚ) := by
  have h0 := checkPick_sound x _ ub eq mid6419_u30 (0,30) (by decide +kernel)
  norm_num [mid6419_u30,RowSatLe,evalRow,BASE_DEN,N] at h0
  linarith only [h0]

private theorem branch21 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = true) (hc : w.bCase = 3)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤52109)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤150005)
    (fail : PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (extFail : ExtPriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (rtFail : RTPriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  have hw := w.weight; have hn0 := w.n0; have hn1 := w.n1; have hn3 := w.n3
  have hE0 : (0 : ℚ) ≤ exceptional d.D := Nat.cast_nonneg _
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn0 hn1 hn3
  have finLe := finiteOnes_le d.D
  have tan : (6:ℚ)*d.D.n0+3*((d.D.n1:ℚ)-finiteOnes d.D)≤52109 := by
    have t : (((6*d.D.n0+3*(d.D.n1-finiteOnes d.D)):ℕ):ℤ)≤52109 := by exact_mod_cast tangent
    push_cast [Nat.cast_sub finLe] at t
    exact_mod_cast t
  have alph : (finiteOnes d.D:ℚ)+2*exceptional d.D+6*d.D.n3≤150005 := by exact_mod_cast alphabet
  have fit : (finiteOnes d.D:ℚ)≤2097152 * (w.point 14+w.point 16+w.point 18) := by
    have h : (finiteOnes d.D:ℚ)≤(w.e1:ℚ)+w.erem+s.D1.natDegree := by exact_mod_cast finiteOnes_le_e1_erem_D1 w
    have h14 := w.fit1; have h16 := w.fitRemainder; have h18 := w.D1
    simp only [show N = 2097152 from rfl,Nat.cast_ofNat] at h14 h16 h18
    linarith only [h,h14,h16,h18]
  have ve0 := cert_mid6419_e0 w.point ub eq
  have ve1 := cert_mid6419_e1 w.point ub eq
  have vu13 := cert_mid6419_u13 w.point ub eq
  have vu14 := cert_mid6419_u14 w.point ub eq
  have vu17 := cert_mid6419_u17 w.point ub eq
  have vu26 := cert_mid6419_u26 w.point ub eq
  have vu29 := cert_mid6419_u29 w.point ub eq
  have vu30 := cert_mid6419_u30 w.point ub eq
  rcases extFail with he | he | he | he | he | he
  · rcases rtFail with hr | hr | hr | hr | hr | hr
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
  · rcases rtFail with hr | hr | hr | hr | hr | hr
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 3, tan, alph, hE0]
  · rcases rtFail with hr | hr | hr | hr | hr | hr
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 3, w.nonnegative 16, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, alph, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 3, w.nonnegative 16, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, alph, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
  · rcases rtFail with hr | hr | hr | hr | hr | hr
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 3, w.nonnegative 16, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, alph, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 3, w.nonnegative 16, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, alph, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
  · rcases rtFail with hr | hr | hr | hr | hr | hr
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 3, w.nonnegative 16, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, alph, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 3, w.nonnegative 16, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, alph, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
  · rcases rtFail with hr | hr | hr | hr | hr | hr
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 3, w.nonnegative 16, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, alph, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 3, w.nonnegative 16, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, alph, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]
    · linarith only [he, hr, hw, hn0, hn1, hn3, w.nonnegative 0, w.nonnegative 4, w.nonnegative 16, vu13, vu14, vu17, vu29, vu30, tan, w.nonnegative 14, ve0, ve1, hE0, vu26, fit]

private def p_22_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_22_0 : checkPick (rows true true 4) p_22_0 (1, 1) = true := by decide +kernel
private theorem r_22_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_22_0
  norm_num [p_22_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_22_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_22_1 : checkPick (rows true true 4) p_22_1 (2, 0) = true := by decide +kernel
private theorem r_22_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_22_1
  norm_num [p_22_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_22_2 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem c_22_2 : checkPick (rows true true 4) p_22_2 (0, 14) = true := by decide +kernel
private theorem r_22_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (8388608 : ℚ) * x (11 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-4194304 : ℚ) * x (20 : Fin 21) ≤ (-10485745 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_22_2
  norm_num [p_22_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_22_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_22_3 : checkPick (rows true true 4) p_22_3 (0, 17) = true := by decide +kernel
private theorem r_22_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_22_3
  norm_num [p_22_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_22_4 : SparseRow := ⟨[(17, -8388608), (10, -8388608), (1, 16777216), (2, 33554432), (3, 33554432), (14, -16777216), (15, -33554432)], 120, 8388608⟩
private theorem c_22_4 : checkPick (rows true true 4) p_22_4 (0, 30) = true := by decide +kernel
private theorem r_22_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 4).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 4).2.toList, RowSatEq x r) :
    (2097152 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (2 : Fin 21) + (4194304 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-4194304 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_22_4
  norm_num [p_22_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch22 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = true) (hc : w.bCase = 4)
    (fail : PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  have hw := w.weight; have hn0 := w.n0; have hn1 := w.n1; have hn3 := w.n3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn0 hn1 hn3
  rcases fail with hfail | hfail | hfail | hfail
  · linarith only [hfail, hw, hn0, hn1, hn3, r_22_2 w.point ub eq, r_22_3 w.point ub eq, r_22_4 w.point ub eq, r_22_1 w.point ub eq, r_22_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_22_2 w.point ub eq, r_22_3 w.point ub eq, r_22_4 w.point ub eq, r_22_1 w.point ub eq, r_22_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_22_2 w.point ub eq, r_22_3 w.point ub eq, r_22_4 w.point ub eq, r_22_1 w.point ub eq, r_22_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_22_2 w.point ub eq, r_22_3 w.point ub eq, r_22_4 w.point ub eq, r_22_1 w.point ub eq, r_22_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

private def p_23_0 : SparseRow := ⟨[(2, 8388608), (3, 25165824), (4, 16777216), (14, 8388608), (15, 8388608), (16, 8388608), (11, -8388608)], 0, 8388608⟩
private theorem c_23_0 : checkPick (rows true true 5) p_23_0 (1, 1) = true := by decide +kernel
private theorem r_23_0 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (1 : ℚ) * x (2 : Fin 21) + (3 : ℚ) * x (3 : Fin 21) + (2 : ℚ) * x (4 : Fin 21) + (-1 : ℚ) * x (11 : Fin 21) + (1 : ℚ) * x (14 : Fin 21) + (1 : ℚ) * x (15 : Fin 21) + (1 : ℚ) * x (16 : Fin 21) ≤ (0 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_23_0
  norm_num [p_23_0, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_23_1 : SparseRow := ⟨[(0, -8388608), (1, -8388608), (2, -8388608), (3, -8388608)], -8388608, 8388608⟩
private theorem c_23_1 : checkPick (rows true true 5) p_23_1 (2, 0) = true := by decide +kernel
private theorem r_23_1 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (-1 : ℚ) * x (0 : Fin 21) + (-1 : ℚ) * x (1 : Fin 21) + (-1 : ℚ) * x (2 : Fin 21) + (-1 : ℚ) * x (3 : Fin 21) ≤ (-1 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_23_1
  norm_num [p_23_1, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_23_2 : SparseRow := ⟨[(11, 67108864), (17, 8388608), (10, -8388608), (20, -33554432)], -83885960, 8388608⟩
private theorem c_23_2 : checkPick (rows true true 5) p_23_2 (0, 14) = true := by decide +kernel
private theorem r_23_2 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (-1048576 : ℚ) * x (10 : Fin 21) + (8388608 : ℚ) * x (11 : Fin 21) + (1048576 : ℚ) * x (17 : Fin 21) + (-4194304 : ℚ) * x (20 : Fin 21) ≤ (-10485745 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_23_2
  norm_num [p_23_2, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_23_3 : SparseRow := ⟨[(10, 8388608), (20, -4194304)], -20971400, 8388608⟩
private theorem c_23_3 : checkPick (rows true true 5) p_23_3 (0, 17) = true := by decide +kernel
private theorem r_23_3 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (1048576 : ℚ) * x (10 : Fin 21) + (-524288 : ℚ) * x (20 : Fin 21) ≤ (-2621425 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_23_3
  norm_num [p_23_3, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private def p_23_4 : SparseRow := ⟨[(17, -8388608), (10, -8388608), (1, 16777216), (2, 33554432), (3, 33554432), (14, -16777216), (15, -33554432)], 120, 8388608⟩
private theorem c_23_4 : checkPick (rows true true 5) p_23_4 (0, 30) = true := by decide +kernel
private theorem r_23_4 (x : Fin 21 → ℚ)
    (ub : ∀ r ∈ (rows true true 5).1.toList, RowSatLe x r)
    (eq : ∀ r ∈ (rows true true 5).2.toList, RowSatEq x r) :
    (2097152 : ℚ) * x (1 : Fin 21) + (4194304 : ℚ) * x (2 : Fin 21) + (4194304 : ℚ) * x (3 : Fin 21) + (-1048576 : ℚ) * x (10 : Fin 21) + (-2097152 : ℚ) * x (14 : Fin 21) + (-4194304 : ℚ) * x (15 : Fin 21) + (-1048576 : ℚ) * x (17 : Fin 21) ≤ (15 : ℚ) := by
  have sat := checkPick_sound x _ ub eq _ _ c_23_4
  norm_num [p_23_4, RowSatLe, evalRow, BASE_DEN, N] at sat
  linarith only [sat]

private theorem branch23 {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (ha : w.rGt = true) (hb : w.r4g4 = true) (hc : w.bCase = 5)
    (fail : PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : False := by
  have ub := w.upper; have eq := w.equal; rw [ha, hb, hc] at ub eq
  have hw := w.weight; have hn0 := w.n0; have hn1 := w.n1; have hn3 := w.n3
  simp only [show wY = 1048575 from rfl, show N = 2097152 from rfl, Nat.cast_ofNat] at hw hn0 hn1 hn3
  rcases fail with hfail | hfail | hfail | hfail
  · linarith only [hfail, hw, hn0, hn1, hn3, r_23_2 w.point ub eq, r_23_3 w.point ub eq, r_23_4 w.point ub eq, r_23_1 w.point ub eq, r_23_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_23_2 w.point ub eq, r_23_3 w.point ub eq, r_23_4 w.point ub eq, r_23_1 w.point ub eq, r_23_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_23_2 w.point ub eq, r_23_3 w.point ub eq, r_23_4 w.point ub eq, r_23_1 w.point ub eq, r_23_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]
  · linarith only [hfail, hw, hn0, hn1, hn3, r_23_2 w.point ub eq, r_23_3 w.point ub eq, r_23_4 w.point ub eq, r_23_1 w.point ub eq, r_23_0 w.point ub eq, phys_whi low w, w.nonnegative 0, w.nonnegative 3, w.nonnegative 4, w.nonnegative 14, w.nonnegative 15, w.nonnegative 16]

def Remaining {D : KerD45Data} {s : KerD45Syzygy D} (w : Witness D s) : Prop :=
  (w.rGt = false ∧ w.r4g4 = false ∧ w.bCase = 2) ∨
  (w.rGt = false ∧ w.r4g4 = true ∧ w.bCase = 2) ∨
  (w.rGt = true ∧ w.r4g4 = false ∧ w.bCase = 2) ∨
  (w.rGt = true ∧ w.r4g4 = true ∧ w.bCase = 0) ∨
  (w.rGt = true ∧ w.r4g4 = true ∧ w.bCase = 2)

theorem remaining_of_failure {u₀ u₁ : I → K} {seed : ℕ} {f : Model u₀ u₁ seed}
    {z : K} {P : K[X]} {Az : Finset I} (d : NativeAt f z P Az)
    (window : ResidualWindow f) (low : LowRepresentative d)
    {s : KerD45Syzygy d.D} (w : Witness d.D s)
    (tangent : 6*d.D.n0+3*(d.D.n1-finiteOnes d.D)≤52109)
    (alphabet : finiteOnes d.D+2*exceptional d.D+6*d.D.n3≤150005)
    (fail : PriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (extFail : ExtPriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D))
    (rtFail : RTPriceFailure d.D.W_F d.D.n0 d.D.n1 d.D.n3 (exceptional d.D)) : Remaining w := by
  have branches : w.bCase = 0 ∨ w.bCase = 1 ∨ w.bCase = 2 ∨ w.bCase = 3 ∨ w.bCase = 4 ∨ w.bCase = 5 := by
    generalize w.bCase = c
    fin_cases c <;> decide
  cases ha : w.rGt <;> cases hb : w.r4g4 <;>
    rcases branches with hc | hc | hc | hc | hc | hc
  · exact (branch0 d window low w ha hb hc).elim
  · exact (branch1 d window low w ha hb hc).elim
  · simp [Remaining, ha, hb, hc]
  · exact (branch3 d window low w ha hb hc fail).elim
  · exact (branch4 d window low w ha hb hc).elim
  · exact (branch5 d window low w ha hb hc).elim
  · exact (branch6 d window low w ha hb hc).elim
  · exact (branch7 d window low w ha hb hc).elim
  · simp [Remaining, ha, hb, hc]
  · exact (branch9 d window low w ha hb hc fail).elim
  · exact (branch10 d window low w ha hb hc).elim
  · exact (branch11 d window low w ha hb hc).elim
  · exact (branch12 d window low w ha hb hc).elim
  · exact (branch13 d window low w ha hb hc).elim
  · simp [Remaining, ha, hb, hc]
  · exact (branch15 d window low w ha hb hc fail).elim
  · exact (branch16 d window low w ha hb hc).elim
  · exact (branch17 d window low w ha hb hc).elim
  · simp [Remaining, ha, hb, hc]
  · exact (branch19 d window low w ha hb hc fail).elim
  · simp [Remaining, ha, hb, hc]
  · exact (branch21 d window low w ha hb hc tangent alphabet fail extFail rtFail).elim
  · exact (branch22 d window low w ha hb hc fail).elim
  · exact (branch23 d window low w ha hb hc fail).elim
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.ZeroMiddle
