import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel1Local
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveScalar
import ProximityPrize.SubmissionBinaryLower.BetaMarked20000Affine6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
open Polynomial B6401Params B6407Table4Common B6407Table4K B6407NativePlace BetaKernel.Table
open BetaKernelPositiveModel1Rows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 8500
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
local notation "Fld" => BinaryIRSProfile.Field

private theorem semanticScalar109 (x : ℕ → ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 2)) + ((4 : ℚ) * (x 11)) + (x 7) + (5 : ℚ)) ≤ ((2 : ℚ) * (x 1)))) :
    positiveBeta1.Holds x 109 := by
  change r109.Holds x
  norm_num [r109,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar109 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 109 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar109 (actual B hm kd) (actual_zero B hm kd)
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

private theorem semanticScalar110 (x : ℕ → ℚ) (one : x 0=1) (h : ((((3 : ℚ) * ((x 10) - (x 675))) + ((3 : ℚ) * (x 673))) ≤ (23699 : ℚ))) :
    positiveBeta1.Holds x 110 := by
  change r110.Holds x
  norm_num [r110,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar110 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 110 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar110 (actual B hm kd) (actual_zero B hm kd)
  have co10 : actual B hm kd 10 = ((D.n0:ℚ)+D.n1) := by
    rw [actual_base B hm kd 10 (by decide)] <;> rfl
  have co675 : actual B hm kd 675 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 675 (by decide)] <;> rfl
  have co673 : actual B hm kd 673 = (D.n0) := by
    rw [actual_base B hm kd 673 (by decide)] <;> rfl
  simp only [co10,co675,co673]
  all_goals
    have h := (Int.cast_le (R:=ℚ)).2 tangent
    push_cast at h
    linarith only [h]

private theorem semanticScalar121 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 3) + (2 : ℚ)) ≤ (x 1))) :
    positiveBeta1.Holds x 121 := by
  change r121.Holds x
  norm_num [r121,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar121 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 121 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar121 (actual B hm kd) (actual_zero B hm kd)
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

private theorem semanticScalar123 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 675) + ((2 : ℚ) * (x 676)) + ((6 : ℚ) * (x 674))) ≤ (65399 : ℚ))) :
    positiveBeta1.Holds x 123 := by
  change r123.Holds x
  norm_num [r123,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar123 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 123 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar123 (actual B hm kd) (actual_zero B hm kd)
  have co676 : actual B hm kd 676 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 676 (by decide)] <;> rfl
  have co675 : actual B hm kd 675 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 675 (by decide)] <;> rfl
  have co674 : actual B hm kd 674 = (D.n3) := by
    rw [actual_base B hm kd 674 (by decide)] <;> rfl
  simp only [co676,co675,co674]
  all_goals
    have h := (Int.cast_le (R:=ℚ)).2 alphabet
    push_cast at h
    linarith only [h]

private theorem semanticScalar221 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 13) ≤ ((((1 : ℚ) / (2 : ℚ)) * (x 4)) + (((1 : ℚ) / (32 : ℚ)) * (x 5))))) :
    positiveBeta1.Holds x 221 := by
  change r221.Holds x
  norm_num [r221,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar221 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 221 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar221 (actual B hm kd) (actual_zero B hm kd)
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  have co5 : actual B hm kd 5 = ((data.source.natDegree:ℚ)-8*data.e.natDegree) := by
    rw [actual_base B hm kd 5 (by decide)] <;> rfl
  have co13 : actual B hm kd 13 = ((largeRootExcess B.level:ℚ)/(B.level.modeledOrder:ℚ)) := by
    rw [actual_base B hm kd 13 (by decide)] <;> rfl
  simp only [co4,co5,co13]
  all_goals
    have Hkernel : B.level.modeledOrder=4 := B.order_eq.trans (by rw [hm]; decide +kernel)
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

private theorem semanticScalar233 (x : ℕ → ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 6)) + ((8 : ℚ) * (x 4)) + (x 5)) = ((x 2) + (x 3)))) :
    positiveBeta1.Holds x 233 := by
  change r233.Holds x
  norm_num [r233,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar233 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 233 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar233 (actual B hm kd) (actual_zero B hm kd)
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

private theorem semanticScalar235 (x : ℕ → ℚ) (one : x 0=1) (h : (((1048576 : ℚ) + (x 6) + ((4 : ℚ) * (x 4))) = ((2097152 : ℚ) * ((((5 : ℚ) / (2 : ℚ)) * (x 693)) + ((-2 : ℚ) * (x 701)) + (x 694) + (x 700))))) :
    positiveBeta1.Holds x 235 := by
  change r235.Holds x
  norm_num [r235,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar235 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 235 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar235 (actual B hm kd) (actual_zero B hm kd)
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  have co6 : actual B hm kd 6 = ((betaFirstDegree data:ℚ)) := by
    rw [actual_base B hm kd 6 (by decide)] <;> rfl
  have co694 : actual B hm kd 694=pointB S kd 10 := actual_table B hm kd 10
  have co700 : actual B hm kd 700=pointB S kd 16 := actual_table B hm kd 16
  have co701 : actual B hm kd 701=pointB S kd 17 := actual_table B hm kd 17
  have co693 : actual B hm kd 693=pointB S kd 9 := actual_table B hm kd 9
  simp only [co4,co6,co694,co700,co701,co693]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c9,c10,c16,c17]
    simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
    have h := (j0_signed_degree_links data B.base.inputs p0 m21).1
    try dsimp only at h
    linarith only [h]

private theorem semanticScalar236 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 2) + ((2 : ℚ) * (x 11))) = (((2097152 : ℚ) * ((x 700) + (x 697) + ((x 693) / (2 : ℚ)))) - (2097152 : ℚ)))) :
    positiveBeta1.Holds x 236 := by
  change r236.Holds x
  norm_num [r236,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar236 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 236 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar236 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co11 : actual B hm kd 11 = ((spatialDegree data.R:ℚ)) := by
    rw [actual_base B hm kd 11 (by decide)] <;> rfl
  have co697 : actual B hm kd 697=pointB S kd 13 := actual_table B hm kd 13
  have co700 : actual B hm kd 700=pointB S kd 16 := actual_table B hm kd 16
  have co693 : actual B hm kd 693=pointB S kd 9 := actual_table B hm kd 9
  simp only [co2,co11,co697,co700,co693]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c9,c13,c16]
    simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
    have h := (j0_signed_degree_links data B.base.inputs p0 m21).2
    try dsimp only at h
    linarith only [h]

private theorem semanticScalar258 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 2) = ((2097152 : ℚ) * (x 695)))) :
    positiveBeta1.Holds x 258 := by
  change r258.Holds x
  norm_num [r258,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar258 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 258 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar258 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co695 : actual B hm kd 695=pointB S kd 11 := actual_table B hm kd 11
  simp only [co2,co695]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c11]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar260 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 3) = ((2097152 : ℚ) * ((x 696) - (1 : ℚ))))) :
    positiveBeta1.Holds x 260 := by
  change r260.Holds x
  norm_num [r260,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar260 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 260 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar260 (actual B hm kd) (actual_zero B hm kd)
  have co3 : actual B hm kd 3 = (((D.gj 1).natDegree:ℚ)-2097152) := by
    rw [actual_base B hm kd 3 (by decide)] <;> rfl
  have co696 : actual B hm kd 696=pointB S kd 12 := actual_table B hm kd 12
  simp only [co3,co696]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c12]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar261 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 679) = ((x 10) - (x 673)))) :
    positiveBeta1.Holds x 261 := by
  change r261.Holds x
  norm_num [r261,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar261 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 261 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar261 (actual B hm kd) (actual_zero B hm kd)
  have co10 : actual B hm kd 10 = ((D.n0:ℚ)+D.n1) := by
    rw [actual_base B hm kd 10 (by decide)] <;> rfl
  have co679 : actual B hm kd 679 = (D.n1) := by
    rw [actual_base B hm kd 679 (by decide)] <;> rfl
  have co673 : actual B hm kd 673 = (D.n0) := by
    rw [actual_base B hm kd 673 (by decide)] <;> rfl
  simp only [co10,co679,co673]
  all_goals
    try unfold j0Weight
    push_cast
    ring

private theorem semanticScalar297 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 677) = ((1048575 : ℚ) * (x 732)))) :
    positiveBeta1.Holds x 297 := by
  change r297.Holds x
  norm_num [r297,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar297 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 297 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar297 (actual B hm kd) (actual_zero B hm kd)
  have co677 : actual B hm kd 677 = (D.W_F) := by
    rw [actual_base B hm kd 677 (by decide)] <;> rfl
  have co732 : actual B hm kd 732=pointB S kd 48 := actual_table B hm kd 48
  simp only [co677,co732]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c48]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar298 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 677) = ((x 1) + (5242874 : ℚ)))) :
    positiveBeta1.Holds x 298 := by
  change r298.Holds x
  norm_num [r298,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar298 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 298 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar298 (actual B hm kd) (actual_zero B hm kd)
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  have co677 : actual B hm kd 677 = (D.W_F) := by
    rw [actual_base B hm kd 677 (by decide)] <;> rfl
  simp only [co1,co677]
  all_goals
    try unfold j0Weight
    push_cast
    ring

private theorem semanticScalar299 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 672) ≥ (0 : ℚ))) :
    positiveBeta1.Holds x 299 := by
  change r299.Holds x
  norm_num [r299,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar299 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 299 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar299 (actual B hm kd) (actual_zero B hm kd)
  have co672 : actual B hm kd 672 = (0) := by
    rw [actual_base B hm kd 672 (by decide)] <;> rfl
  simp only [co672]
  all_goals
    positivity

private theorem semanticScalar300 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 493) ≥ (0 : ℚ))) :
    positiveBeta1.Holds x 300 := by
  change r300.Holds x
  norm_num [r300,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar300 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 300 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar300 (actual B hm kd) (actual_zero B hm kd)
  have co493 : actual B hm kd 493 = (0) := by
    rw [actual_base B hm kd 493 (by decide)] <;> rfl
  simp only [co493]
  all_goals
    positivity

private theorem semanticScalar447 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 8) ≥ (0 : ℚ))) :
    positiveBeta1.Holds x 447 := by
  change r447.Holds x
  norm_num [r447,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar447 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 447 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar447 (actual B hm kd) (actual_zero B hm kd)
  have co8 : actual B hm kd 8 = (B.base.scalarCoordinates 8) := by
    rw [actual_base B hm kd 8 (by decide)] <;> rfl
  simp only [co8]
  all_goals
    simp only [J0Ledger.scalarCoordinates]
    exact_mod_cast off_root_zeros_nonnegative data

private theorem semanticScalar448 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 9) ≥ (0 : ℚ))) :
    positiveBeta1.Holds x 448 := by
  change r448.Holds x
  norm_num [r448,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar448 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 448 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar448 (actual B hm kd) (actual_zero B hm kd)
  have co9 : actual B hm kd 9 = ((B.foldedLeadingResidual:ℚ)) := by
    rw [actual_base B hm kd 9 (by decide)] <;> rfl
  simp only [co9]
  all_goals
    exact_mod_cast B.folded_leading_residual_nonnegative

private theorem semanticScalar476 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 4) ≥ (0 : ℚ))) :
    positiveBeta1.Holds x 476 := by
  change r476.Holds x
  norm_num [r476,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar476 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 476 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar476 (actual B hm kd) (actual_zero B hm kd)
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  simp only [co4]
  all_goals
    positivity

private theorem semanticScalar477 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 7) ≥ (0 : ℚ))) :
    positiveBeta1.Holds x 477 := by
  change r477.Holds x
  norm_num [r477,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar477 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 477 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar477 (actual B hm kd) (actual_zero B hm kd)
  have co7 : actual B hm kd 7 = (0) := by
    rw [actual_base B hm kd 7 (by decide)] <;> rfl
  simp only [co7]
  all_goals
    positivity

private theorem semanticScalar580 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 676) ≥ (0 : ℚ))) :
    positiveBeta1.Holds x 580 := by
  change r580.Holds x
  norm_num [r580,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar580 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 580 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar580 (actual B hm kd) (actual_zero B hm kd)
  have co676 : actual B hm kd 676 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 676 (by decide)] <;> rfl
  simp only [co676]
  all_goals
    positivity

private theorem semanticScalar581 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 673) ≥ (0 : ℚ))) :
    positiveBeta1.Holds x 581 := by
  change r581.Holds x
  norm_num [r581,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar581 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 581 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar581 (actual B hm kd) (actual_zero B hm kd)
  have co673 : actual B hm kd 673 = (D.n0) := by
    rw [actual_base B hm kd 673 (by decide)] <;> rfl
  simp only [co673]
  all_goals
    positivity

private theorem semanticScalar658 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(343890054421 : ℚ)) + ((1369897 : ℚ) * (x 1)) + ((3028826 : ℚ) * (x 673)) + ((1514289 : ℚ) * (x 679)) + ((-(1509084 : ℚ)) * (x 674)) + ((20 : ℚ) * (x 676)) + ((3045 : ℚ) * (x 675)) + ((-(162912 : ℚ)) * (x 682))) ≤ (0 : ℚ))) :
    positiveBeta1.Holds x 658 := by
  change r658.Holds x
  norm_num [r658,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar658 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=1)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0) :
    positiveBeta1.Holds (actual B hm (mkKerD45KData S p0 m21)) 658 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar658 (actual B hm kd) (actual_zero B hm kd)
  have co679 : actual B hm kd 679 = (D.n1) := by
    rw [actual_base B hm kd 679 (by decide)] <;> rfl
  have co676 : actual B hm kd 676 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 676 (by decide)] <;> rfl
  have co675 : actual B hm kd 675 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 675 (by decide)] <;> rfl
  have co674 : actual B hm kd 674 = (D.n3) := by
    rw [actual_base B hm kd 674 (by decide)] <;> rfl
  have co673 : actual B hm kd 673 = (D.n0) := by
    rw [actual_base B hm kd 673 (by decide)] <;> rfl
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  have co682 : actual B hm kd 682 = (J0Ledger.taxDegree D) := by
    rw [actual_base B hm kd 682 (by decide)] <;> rfl
  simp only [co679,co676,co675,co674,co673,co1,co682]
  all_goals
    unfold B6407BetaMarked.J20000.affineMargin B6407BetaMarked.affineMargin at affineFail
    have h := (Int.cast_le (R:=ℚ)).2 affineFail
    push_cast at h
    linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint1
