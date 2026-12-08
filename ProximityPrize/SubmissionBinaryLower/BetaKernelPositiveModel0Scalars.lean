import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel0Local
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveScalar
import ProximityPrize.SubmissionBinaryLower.BetaMarked20000Affine6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
open Polynomial B6401Params B6407Table4Common B6407Table4K B6407NativePlace BetaKernel.Table
open BetaKernelPositiveModel0Rows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 8500
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
local notation "Fld" => BinaryIRSProfile.Field

private theorem semanticScalar112 (x : ℕ → ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 2)) + ((4 : ℚ) * (x 11)) + (x 7) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))) :
    positiveBeta0.Holds x 112 := by
  change r112.Holds x
  norm_num [r112,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar112 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 112 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar112 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co7 : actual B hm kd 7 = (0) := by
    rw [actual_base B hm kd 7 (by decide)] <;> rfl
  have co11 : actual B hm kd 11 = ((spatialDegree data.R:ℚ)) := by
    rw [actual_base B hm kd 11 (by decide)] <;> rfl
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  simp only [co2,co7,co11,co1]
  all_goals
    have h := (Int.cast_le (R:=ℚ)).2 (positive_root_infinity_slack data B.base.inputs)
    push_cast at h
    linarith only [h]

private theorem semanticScalar113 (x : ℕ → ℚ) (one : x 0=1) (h : ((((3 : ℚ) * ((x 10) - (x 667))) + ((3 : ℚ) * (x 665))) ≤ (23699 : ℚ))) :
    positiveBeta0.Holds x 113 := by
  change r113.Holds x
  norm_num [r113,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar113 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 113 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar113 (actual B hm kd) (actual_zero B hm kd)
  have co10 : actual B hm kd 10 = ((D.n0:ℚ)+D.n1) := by
    rw [actual_base B hm kd 10 (by decide)] <;> rfl
  have co667 : actual B hm kd 667 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 667 (by decide)] <;> rfl
  have co665 : actual B hm kd 665 = (D.n0) := by
    rw [actual_base B hm kd 665 (by decide)] <;> rfl
  simp only [co10,co667,co665]
  all_goals
    have h := (Int.cast_le (R:=ℚ)).2 tangent
    push_cast at h
    linarith only [h]

private theorem semanticScalar127 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 3) + (2 : ℚ)) ≤ (x 1))) :
    positiveBeta0.Holds x 127 := by
  change r127.Holds x
  norm_num [r127,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar127 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 127 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar127 (actual B hm kd) (actual_zero B hm kd)
  have co3 : actual B hm kd 3 = (((D.gj 1).natDegree:ℚ)-2097152) := by
    rw [actual_base B hm kd 3 (by decide)] <;> rfl
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  simp only [co3,co1]
  all_goals
    unfold j0Weight
    push_cast
    have h := j0_middle_slack D
    linarith only [h]

private theorem semanticScalar129 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 667) + ((2 : ℚ) * (x 668)) + ((6 : ℚ) * (x 666))) ≤ (65399 : ℚ))) :
    positiveBeta0.Holds x 129 := by
  change r129.Holds x
  norm_num [r129,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar129 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 129 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar129 (actual B hm kd) (actual_zero B hm kd)
  have co668 : actual B hm kd 668 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 668 (by decide)] <;> rfl
  have co667 : actual B hm kd 667 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 667 (by decide)] <;> rfl
  have co666 : actual B hm kd 666 = (D.n3) := by
    rw [actual_base B hm kd 666 (by decide)] <;> rfl
  simp only [co668,co667,co666]
  all_goals
    have h := (Int.cast_le (R:=ℚ)).2 alphabet
    push_cast at h
    linarith only [h]

private theorem semanticScalar225 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 13) ≤ ((x 4) + (((1 : ℚ) / (16 : ℚ)) * (x 5))))) :
    positiveBeta0.Holds x 225 := by
  change r225.Holds x
  norm_num [r225,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar225 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 225 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar225 (actual B hm kd) (actual_zero B hm kd)
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  have co5 : actual B hm kd 5 = ((data.source.natDegree:ℚ)-8*data.e.natDegree) := by
    rw [actual_base B hm kd 5 (by decide)] <;> rfl
  have co13 : actual B hm kd 13 = ((largeRootExcess B.level:ℚ)/(B.level.modeledOrder:ℚ)) := by
    rw [actual_base B hm kd 13 (by decide)] <;> rfl
  simp only [co4,co5,co13]
  all_goals
    have Hkernel : B.level.modeledOrder=2 := B.order_eq.trans (by rw [hm]; decide +kernel)
    have low : B.level.j≤4 := by
      by_contra! high
      have r : B.level.modeledOrder=16 := by
        unfold NativeRootLevel.modeledOrder
        rw [min_eq_right (by omega : 4≤B.level.j)]
        decide
      rw [r] at Hkernel
      omega
    have h := B.derivative_excess low
    rw [Hkernel] at h ⊢
    push_cast at h
    linarith only [h]

private theorem semanticScalar241 (x : ℕ → ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 6)) + ((8 : ℚ) * (x 4)) + (x 5)) = ((x 2) + (x 3)))) :
    positiveBeta0.Holds x 241 := by
  change r241.Holds x
  norm_num [r241,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar241 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 241 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar241 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  have co5 : actual B hm kd 5 = ((data.source.natDegree:ℚ)-8*data.e.natDegree) := by
    rw [actual_base B hm kd 5 (by decide)] <;> rfl
  have co3 : actual B hm kd 3 = (((D.gj 1).natDegree:ℚ)-2097152) := by
    rw [actual_base B hm kd 3 (by decide)] <;> rfl
  have co6 : actual B hm kd 6 = ((betaFirstDegree data:ℚ)) := by
    rw [actual_base B hm kd 6 (by decide)] <;> rfl
  simp only [co2,co4,co5,co3,co6]
  all_goals
    have hInt : ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152=2*betaFirstDegree data+data.source.natDegree := data.degree_coefficient_source B.base.inputs.middle
    have h := congrArg (fun z : ℤ => (z:ℚ)) hInt
    push_cast at h
    linarith only [h]

private theorem semanticScalar242 (x : ℕ → ℚ) (one : x 0=1) (h : (((1048576 : ℚ) + (x 6) + ((4 : ℚ) * (x 4))) = ((2097152 : ℚ) * ((((5 : ℚ) / (2 : ℚ)) * (x 685)) + ((-2 : ℚ) * (x 693)) + (x 686) + (x 692))))) :
    positiveBeta0.Holds x 242 := by
  change r242.Holds x
  norm_num [r242,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar242 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 242 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar242 (actual B hm kd) (actual_zero B hm kd)
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  have co6 : actual B hm kd 6 = ((betaFirstDegree data:ℚ)) := by
    rw [actual_base B hm kd 6 (by decide)] <;> rfl
  have co686 : actual B hm kd 686=pointB S kd 10 := actual_table B hm kd 10
  have co692 : actual B hm kd 692=pointB S kd 16 := actual_table B hm kd 16
  have co693 : actual B hm kd 693=pointB S kd 17 := actual_table B hm kd 17
  have co685 : actual B hm kd 685=pointB S kd 9 := actual_table B hm kd 9
  simp only [co4,co6,co686,co692,co693,co685]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c9,c10,c16,c17]
    simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
    have h := (j0_signed_degree_links data B.base.inputs p0 m21).1
    try dsimp only at h
    linarith only [h]

private theorem semanticScalar243 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 2) + ((2 : ℚ) * (x 11))) = (((2097152 : ℚ) * ((x 692) + (x 689) + ((x 685) / (2 : ℚ)))) - (2097152 : ℚ)))) :
    positiveBeta0.Holds x 243 := by
  change r243.Holds x
  norm_num [r243,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar243 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 243 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar243 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co11 : actual B hm kd 11 = ((spatialDegree data.R:ℚ)) := by
    rw [actual_base B hm kd 11 (by decide)] <;> rfl
  have co689 : actual B hm kd 689=pointB S kd 13 := actual_table B hm kd 13
  have co692 : actual B hm kd 692=pointB S kd 16 := actual_table B hm kd 16
  have co685 : actual B hm kd 685=pointB S kd 9 := actual_table B hm kd 9
  simp only [co2,co11,co689,co692,co685]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c9,c13,c16]
    simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
    have h := (j0_signed_degree_links data B.base.inputs p0 m21).2
    try dsimp only at h
    linarith only [h]

private theorem semanticScalar265 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 2) = ((2097152 : ℚ) * (x 687)))) :
    positiveBeta0.Holds x 265 := by
  change r265.Holds x
  norm_num [r265,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar265 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 265 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar265 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co687 : actual B hm kd 687=pointB S kd 11 := actual_table B hm kd 11
  simp only [co2,co687]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c11]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar267 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 3) = ((2097152 : ℚ) * ((x 688) - (1 : ℚ))))) :
    positiveBeta0.Holds x 267 := by
  change r267.Holds x
  norm_num [r267,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar267 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 267 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar267 (actual B hm kd) (actual_zero B hm kd)
  have co3 : actual B hm kd 3 = (((D.gj 1).natDegree:ℚ)-2097152) := by
    rw [actual_base B hm kd 3 (by decide)] <;> rfl
  have co688 : actual B hm kd 688=pointB S kd 12 := actual_table B hm kd 12
  simp only [co3,co688]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c12]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar268 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 671) = ((x 10) - (x 665)))) :
    positiveBeta0.Holds x 268 := by
  change r268.Holds x
  norm_num [r268,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar268 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 268 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar268 (actual B hm kd) (actual_zero B hm kd)
  have co10 : actual B hm kd 10 = ((D.n0:ℚ)+D.n1) := by
    rw [actual_base B hm kd 10 (by decide)] <;> rfl
  have co671 : actual B hm kd 671 = (D.n1) := by
    rw [actual_base B hm kd 671 (by decide)] <;> rfl
  have co665 : actual B hm kd 665 = (D.n0) := by
    rw [actual_base B hm kd 665 (by decide)] <;> rfl
  simp only [co10,co671,co665]
  all_goals
    try unfold j0Weight
    push_cast
    ring

private theorem semanticScalar298 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 669) = ((1048575 : ℚ) * (x 724)))) :
    positiveBeta0.Holds x 298 := by
  change r298.Holds x
  norm_num [r298,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar298 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 298 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar298 (actual B hm kd) (actual_zero B hm kd)
  have co669 : actual B hm kd 669 = (D.W_F) := by
    rw [actual_base B hm kd 669 (by decide)] <;> rfl
  have co724 : actual B hm kd 724=pointB S kd 48 := actual_table B hm kd 48
  simp only [co669,co724]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c48]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar299 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 669) = ((x 1) + (5242874 : ℚ)))) :
    positiveBeta0.Holds x 299 := by
  change r299.Holds x
  norm_num [r299,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar299 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 299 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar299 (actual B hm kd) (actual_zero B hm kd)
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  have co669 : actual B hm kd 669 = (D.W_F) := by
    rw [actual_base B hm kd 669 (by decide)] <;> rfl
  simp only [co1,co669]
  all_goals
    try unfold j0Weight
    push_cast
    ring

private theorem semanticScalar300 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 664) ≥ (0 : ℚ))) :
    positiveBeta0.Holds x 300 := by
  change r300.Holds x
  norm_num [r300,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar300 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 300 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar300 (actual B hm kd) (actual_zero B hm kd)
  have co664 : actual B hm kd 664 = (0) := by
    rw [actual_base B hm kd 664 (by decide)] <;> rfl
  simp only [co664]
  all_goals
    positivity

private theorem semanticScalar301 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 488) ≥ (0 : ℚ))) :
    positiveBeta0.Holds x 301 := by
  change r301.Holds x
  norm_num [r301,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar301 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 301 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar301 (actual B hm kd) (actual_zero B hm kd)
  have co488 : actual B hm kd 488 = (0) := by
    rw [actual_base B hm kd 488 (by decide)] <;> rfl
  simp only [co488]
  all_goals
    positivity

private theorem semanticScalar441 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 8) ≥ (0 : ℚ))) :
    positiveBeta0.Holds x 441 := by
  change r441.Holds x
  norm_num [r441,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar441 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 441 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar441 (actual B hm kd) (actual_zero B hm kd)
  have co8 : actual B hm kd 8 = (B.base.scalarCoordinates 8) := by
    rw [actual_base B hm kd 8 (by decide)] <;> rfl
  simp only [co8]
  all_goals
    simp only [J0Ledger.scalarCoordinates]
    exact_mod_cast off_root_zeros_nonnegative data

private theorem semanticScalar442 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 9) ≥ (0 : ℚ))) :
    positiveBeta0.Holds x 442 := by
  change r442.Holds x
  norm_num [r442,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar442 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 442 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar442 (actual B hm kd) (actual_zero B hm kd)
  have co9 : actual B hm kd 9 = ((B.foldedLeadingResidual:ℚ)) := by
    rw [actual_base B hm kd 9 (by decide)] <;> rfl
  simp only [co9]
  all_goals
    exact_mod_cast B.folded_leading_residual_nonnegative

private theorem semanticScalar469 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 7) ≥ (0 : ℚ))) :
    positiveBeta0.Holds x 469 := by
  change r469.Holds x
  norm_num [r469,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar469 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 469 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar469 (actual B hm kd) (actual_zero B hm kd)
  have co7 : actual B hm kd 7 = (0) := by
    rw [actual_base B hm kd 7 (by decide)] <;> rfl
  simp only [co7]
  all_goals
    positivity

private theorem semanticScalar582 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 668) ≥ (0 : ℚ))) :
    positiveBeta0.Holds x 582 := by
  change r582.Holds x
  norm_num [r582,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar582 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 582 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar582 (actual B hm kd) (actual_zero B hm kd)
  have co668 : actual B hm kd 668 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 668 (by decide)] <;> rfl
  simp only [co668]
  all_goals
    positivity

private theorem semanticScalar583 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 667) ≥ (0 : ℚ))) :
    positiveBeta0.Holds x 583 := by
  change r583.Holds x
  norm_num [r583,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar583 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 583 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar583 (actual B hm kd) (actual_zero B hm kd)
  have co667 : actual B hm kd 667 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 667 (by decide)] <;> rfl
  simp only [co667]
  all_goals
    positivity

private theorem semanticScalar584 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 665) ≥ (0 : ℚ))) :
    positiveBeta0.Holds x 584 := by
  change r584.Holds x
  norm_num [r584,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar584 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 584 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar584 (actual B hm kd) (actual_zero B hm kd)
  have co665 : actual B hm kd 665 = (D.n0) := by
    rw [actual_base B hm kd 665 (by decide)] <;> rfl
  simp only [co665]
  all_goals
    positivity

private theorem semanticScalar646 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 5) ≥ (1 : ℚ))) :
    positiveBeta0.Holds x 646 := by
  change r646.Holds x
  norm_num [r646,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar646 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 646 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar646 (actual B hm kd) (actual_zero B hm kd)
  have co5 : actual B hm kd 5 = ((data.source.natDegree:ℚ)-8*data.e.natDegree) := by
    rw [actual_base B hm kd 5 (by decide)] <;> rfl
  simp only [co5]
  all_goals
    have h : 8*(data.e.natDegree:ℚ)+1≤data.source.natDegree := by exact_mod_cast data.degree_source
    linarith only [h]

private theorem semanticScalar647 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(343890054421 : ℚ)) + ((1369897 : ℚ) * (x 1)) + ((3028826 : ℚ) * (x 665)) + ((1514289 : ℚ) * (x 671)) + ((-(1509084 : ℚ)) * (x 666)) + ((20 : ℚ) * (x 668)) + ((3045 : ℚ) * (x 667)) + ((-(162912 : ℚ)) * (x 674))) ≤ (0 : ℚ))) :
    positiveBeta0.Holds x 647 := by
  change r647.Holds x
  norm_num [r647,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar647 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=0)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta0.Holds (actual B hm (mkKerD45KData S p0 m21)) 647 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar647 (actual B hm kd) (actual_zero B hm kd)
  have co671 : actual B hm kd 671 = (D.n1) := by
    rw [actual_base B hm kd 671 (by decide)] <;> rfl
  have co668 : actual B hm kd 668 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 668 (by decide)] <;> rfl
  have co667 : actual B hm kd 667 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 667 (by decide)] <;> rfl
  have co666 : actual B hm kd 666 = (D.n3) := by
    rw [actual_base B hm kd 666 (by decide)] <;> rfl
  have co665 : actual B hm kd 665 = (D.n0) := by
    rw [actual_base B hm kd 665 (by decide)] <;> rfl
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  have co674 : actual B hm kd 674 = (J0Ledger.taxDegree D) := by
    rw [actual_base B hm kd 674 (by decide)] <;> rfl
  simp only [co671,co668,co667,co666,co665,co1,co674]
  all_goals
    unfold B6407BetaMarked.J20000.affineMargin B6407BetaMarked.affineMargin at affineFail
    have h := (Int.cast_le (R:=ℚ)).2 affineFail
    push_cast at h
    linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint0
