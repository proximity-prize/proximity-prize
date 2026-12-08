import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel2Local
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveScalar
import ProximityPrize.SubmissionBinaryLower.BetaMarked20000Affine6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
open Polynomial B6401Params B6407Table4Common B6407Table4K B6407NativePlace BetaKernel.Table
open BetaKernelPositiveModel2Rows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 8500
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
local notation "Fld" => BinaryIRSProfile.Field

private theorem semanticScalar123 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 3) + (2 : ℚ)) ≤ (x 1))) :
    positiveBeta2.Holds x 123 := by
  change r123.Holds x
  norm_num [r123,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar123 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 123 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar123 (actual B hm kd) (actual_zero B hm kd)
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

private theorem semanticScalar125 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 718) + ((2 : ℚ) * (x 719)) + ((6 : ℚ) * (x 717))) ≤ (65399 : ℚ))) :
    positiveBeta2.Holds x 125 := by
  change r125.Holds x
  norm_num [r125,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar125 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 125 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar125 (actual B hm kd) (actual_zero B hm kd)
  have co719 : actual B hm kd 719 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 719 (by decide)] <;> rfl
  have co718 : actual B hm kd 718 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 718 (by decide)] <;> rfl
  have co717 : actual B hm kd 717 = (D.n3) := by
    rw [actual_base B hm kd 717 (by decide)] <;> rfl
  simp only [co719,co718,co717]
  all_goals
    have h := (Int.cast_le (R:=ℚ)).2 alphabet
    push_cast at h
    linarith only [h]

private theorem semanticScalar220 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 13) ≤ ((((1 : ℚ) / (4 : ℚ)) * (x 4)) + (((1 : ℚ) / (64 : ℚ)) * (x 5))))) :
    positiveBeta2.Holds x 220 := by
  change r220.Holds x
  norm_num [r220,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar220 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 220 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar220 (actual B hm kd) (actual_zero B hm kd)
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  have co5 : actual B hm kd 5 = ((data.source.natDegree:ℚ)-8*data.e.natDegree) := by
    rw [actual_base B hm kd 5 (by decide)] <;> rfl
  have co13 : actual B hm kd 13 = ((largeRootExcess B.level:ℚ)/(B.level.modeledOrder:ℚ)) := by
    rw [actual_base B hm kd 13 (by decide)] <;> rfl
  simp only [co4,co5,co13]
  all_goals
    have Hkernel : B.level.modeledOrder=8 := B.order_eq.trans (by rw [hm]; decide +kernel)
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

private theorem semanticScalar236 (x : ℕ → ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 6)) + ((8 : ℚ) * (x 4)) + (x 5)) = ((x 2) + (x 3)))) :
    positiveBeta2.Holds x 236 := by
  change r236.Holds x
  norm_num [r236,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar236 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 236 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar236 (actual B hm kd) (actual_zero B hm kd)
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

private theorem semanticScalar238 (x : ℕ → ℚ) (one : x 0=1) (h : (((1048576 : ℚ) + (x 6) + ((4 : ℚ) * (x 4))) = ((2097152 : ℚ) * ((((5 : ℚ) / (2 : ℚ)) * (x 736)) + ((-2 : ℚ) * (x 744)) + (x 737) + (x 743))))) :
    positiveBeta2.Holds x 238 := by
  change r238.Holds x
  norm_num [r238,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar238 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 238 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar238 (actual B hm kd) (actual_zero B hm kd)
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  have co6 : actual B hm kd 6 = ((betaFirstDegree data:ℚ)) := by
    rw [actual_base B hm kd 6 (by decide)] <;> rfl
  have co737 : actual B hm kd 737=pointB S kd 10 := actual_table B hm kd 10
  have co743 : actual B hm kd 743=pointB S kd 16 := actual_table B hm kd 16
  have co744 : actual B hm kd 744=pointB S kd 17 := actual_table B hm kd 17
  have co736 : actual B hm kd 736=pointB S kd 9 := actual_table B hm kd 9
  simp only [co4,co6,co737,co743,co744,co736]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c9,c10,c16,c17]
    simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
    have h := (j0_signed_degree_links data B.base.inputs p0 m21).1
    try dsimp only at h
    linarith only [h]

private theorem semanticScalar239 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 2) + ((2 : ℚ) * (x 11))) = (((2097152 : ℚ) * ((x 743) + (x 740) + ((x 736) / (2 : ℚ)))) - (2097152 : ℚ)))) :
    positiveBeta2.Holds x 239 := by
  change r239.Holds x
  norm_num [r239,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar239 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 239 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar239 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co11 : actual B hm kd 11 = ((spatialDegree data.R:ℚ)) := by
    rw [actual_base B hm kd 11 (by decide)] <;> rfl
  have co740 : actual B hm kd 740=pointB S kd 13 := actual_table B hm kd 13
  have co743 : actual B hm kd 743=pointB S kd 16 := actual_table B hm kd 16
  have co736 : actual B hm kd 736=pointB S kd 9 := actual_table B hm kd 9
  simp only [co2,co11,co740,co743,co736]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c9,c13,c16]
    simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
    have h := (j0_signed_degree_links data B.base.inputs p0 m21).2
    try dsimp only at h
    linarith only [h]

private theorem semanticScalar261 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 2) = ((2097152 : ℚ) * (x 738)))) :
    positiveBeta2.Holds x 261 := by
  change r261.Holds x
  norm_num [r261,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar261 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 261 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar261 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co738 : actual B hm kd 738=pointB S kd 11 := actual_table B hm kd 11
  simp only [co2,co738]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c11]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar263 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 3) = ((2097152 : ℚ) * ((x 739) - (1 : ℚ))))) :
    positiveBeta2.Holds x 263 := by
  change r263.Holds x
  norm_num [r263,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar263 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 263 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar263 (actual B hm kd) (actual_zero B hm kd)
  have co3 : actual B hm kd 3 = (((D.gj 1).natDegree:ℚ)-2097152) := by
    rw [actual_base B hm kd 3 (by decide)] <;> rfl
  have co739 : actual B hm kd 739=pointB S kd 12 := actual_table B hm kd 12
  simp only [co3,co739]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c12]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar264 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 721) = ((2097152 : ℚ) * (x 727)))) :
    positiveBeta2.Holds x 264 := by
  change r264.Holds x
  norm_num [r264,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar264 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 264 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar264 (actual B hm kd) (actual_zero B hm kd)
  have co721 : actual B hm kd 721 = (D.n0) := by
    rw [actual_base B hm kd 721 (by decide)] <;> rfl
  have co727 : actual B hm kd 727=pointB S kd 0 := actual_table B hm kd 0
  simp only [co721,co727]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c0]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar265 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 721) = (x 716))) :
    positiveBeta2.Holds x 265 := by
  change r265.Holds x
  norm_num [r265,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar265 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 265 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar265 (actual B hm kd) (actual_zero B hm kd)
  have co721 : actual B hm kd 721 = (D.n0) := by
    rw [actual_base B hm kd 721 (by decide)] <;> rfl
  have co716 : actual B hm kd 716 = (D.n0) := by
    rw [actual_base B hm kd 716 (by decide)] <;> rfl
  simp only [co721,co716]
  all_goals
    rfl

private theorem semanticScalar266 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 722) = ((2097152 : ℚ) * (x 728)))) :
    positiveBeta2.Holds x 266 := by
  change r266.Holds x
  norm_num [r266,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar266 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 266 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar266 (actual B hm kd) (actual_zero B hm kd)
  have co722 : actual B hm kd 722 = (D.n1) := by
    rw [actual_base B hm kd 722 (by decide)] <;> rfl
  have co728 : actual B hm kd 728=pointB S kd 1 := actual_table B hm kd 1
  simp only [co722,co728]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c1]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar267 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 722) = ((x 10) - (x 716)))) :
    positiveBeta2.Holds x 267 := by
  change r267.Holds x
  norm_num [r267,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar267 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 267 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar267 (actual B hm kd) (actual_zero B hm kd)
  have co10 : actual B hm kd 10 = ((D.n0:ℚ)+D.n1) := by
    rw [actual_base B hm kd 10 (by decide)] <;> rfl
  have co722 : actual B hm kd 722 = (D.n1) := by
    rw [actual_base B hm kd 722 (by decide)] <;> rfl
  have co716 : actual B hm kd 716 = (D.n0) := by
    rw [actual_base B hm kd 716 (by decide)] <;> rfl
  simp only [co10,co722,co716]
  all_goals
    try unfold j0Weight
    push_cast
    ring

private theorem semanticScalar268 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 723) = ((2097152 : ℚ) * (x 730)))) :
    positiveBeta2.Holds x 268 := by
  change r268.Holds x
  norm_num [r268,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar268 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 268 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar268 (actual B hm kd) (actual_zero B hm kd)
  have co723 : actual B hm kd 723 = (D.n3) := by
    rw [actual_base B hm kd 723 (by decide)] <;> rfl
  have co730 : actual B hm kd 730=pointB S kd 3 := actual_table B hm kd 3
  simp only [co723,co730]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c3]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar269 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 723) = (x 717))) :
    positiveBeta2.Holds x 269 := by
  change r269.Holds x
  norm_num [r269,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar269 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 269 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar269 (actual B hm kd) (actual_zero B hm kd)
  have co723 : actual B hm kd 723 = (D.n3) := by
    rw [actual_base B hm kd 723 (by decide)] <;> rfl
  have co717 : actual B hm kd 717 = (D.n3) := by
    rw [actual_base B hm kd 717 (by decide)] <;> rfl
  simp only [co723,co717]
  all_goals
    rfl

private theorem semanticScalar302 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 720) = ((1048575 : ℚ) * (x 775)))) :
    positiveBeta2.Holds x 302 := by
  change r302.Holds x
  norm_num [r302,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar302 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 302 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar302 (actual B hm kd) (actual_zero B hm kd)
  have co720 : actual B hm kd 720 = (D.W_F) := by
    rw [actual_base B hm kd 720 (by decide)] <;> rfl
  have co775 : actual B hm kd 775=pointB S kd 48 := actual_table B hm kd 48
  simp only [co720,co775]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c48]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar303 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 720) = ((x 1) + (5242874 : ℚ)))) :
    positiveBeta2.Holds x 303 := by
  change r303.Holds x
  norm_num [r303,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar303 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 303 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar303 (actual B hm kd) (actual_zero B hm kd)
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  have co720 : actual B hm kd 720 = (D.W_F) := by
    rw [actual_base B hm kd 720 (by decide)] <;> rfl
  simp only [co1,co720]
  all_goals
    try unfold j0Weight
    push_cast
    ring

private theorem semanticScalar304 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 735) = (x 730))) :
    positiveBeta2.Holds x 304 := by
  change r304.Holds x
  norm_num [r304,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar304 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 304 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar304 (actual B hm kd) (actual_zero B hm kd)
  have co730 : actual B hm kd 730=pointB S kd 3 := actual_table B hm kd 3
  have co735 : actual B hm kd 735=pointB S kd 8 := actual_table B hm kd 8
  simp only [co730,co735]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c8,c3,forced]

private theorem semanticScalar305 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 715) ≥ (0 : ℚ))) :
    positiveBeta2.Holds x 305 := by
  change r305.Holds x
  norm_num [r305,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar305 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 305 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar305 (actual B hm kd) (actual_zero B hm kd)
  have co715 : actual B hm kd 715 = (0) := by
    rw [actual_base B hm kd 715 (by decide)] <;> rfl
  simp only [co715]
  all_goals
    positivity

private theorem semanticScalar306 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 525) ≥ (0 : ℚ))) :
    positiveBeta2.Holds x 306 := by
  change r306.Holds x
  norm_num [r306,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar306 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 306 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar306 (actual B hm kd) (actual_zero B hm kd)
  have co525 : actual B hm kd 525 = (0) := by
    rw [actual_base B hm kd 525 (by decide)] <;> rfl
  simp only [co525]
  all_goals
    positivity

private theorem semanticScalar483 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 8) ≥ (0 : ℚ))) :
    positiveBeta2.Holds x 483 := by
  change r483.Holds x
  norm_num [r483,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar483 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 483 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar483 (actual B hm kd) (actual_zero B hm kd)
  have co8 : actual B hm kd 8 = (B.base.scalarCoordinates 8) := by
    rw [actual_base B hm kd 8 (by decide)] <;> rfl
  simp only [co8]
  all_goals
    simp only [J0Ledger.scalarCoordinates]
    exact_mod_cast off_root_zeros_nonnegative data

private theorem semanticScalar484 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 9) ≥ (0 : ℚ))) :
    positiveBeta2.Holds x 484 := by
  change r484.Holds x
  norm_num [r484,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar484 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 484 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar484 (actual B hm kd) (actual_zero B hm kd)
  have co9 : actual B hm kd 9 = ((B.foldedLeadingResidual:ℚ)) := by
    rw [actual_base B hm kd 9 (by decide)] <;> rfl
  simp only [co9]
  all_goals
    exact_mod_cast B.folded_leading_residual_nonnegative

private theorem semanticScalar647 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 719) ≥ (0 : ℚ))) :
    positiveBeta2.Holds x 647 := by
  change r647.Holds x
  norm_num [r647,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar647 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 647 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar647 (actual B hm kd) (actual_zero B hm kd)
  have co719 : actual B hm kd 719 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 719 (by decide)] <;> rfl
  simp only [co719]
  all_goals
    positivity

private theorem semanticScalar648 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 718) ≥ (0 : ℚ))) :
    positiveBeta2.Holds x 648 := by
  change r648.Holds x
  norm_num [r648,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar648 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 648 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar648 (actual B hm kd) (actual_zero B hm kd)
  have co718 : actual B hm kd 718 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 718 (by decide)] <;> rfl
  simp only [co718]
  all_goals
    positivity

private theorem semanticScalar649 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 716) ≥ (0 : ℚ))) :
    positiveBeta2.Holds x 649 := by
  change r649.Holds x
  norm_num [r649,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar649 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 649 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar649 (actual B hm kd) (actual_zero B hm kd)
  have co716 : actual B hm kd 716 = (D.n0) := by
    rw [actual_base B hm kd 716 (by decide)] <;> rfl
  simp only [co716]
  all_goals
    positivity

private theorem semanticScalar697 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 5) ≥ (1 : ℚ))) :
    positiveBeta2.Holds x 697 := by
  change r697.Holds x
  norm_num [r697,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar697 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 697 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar697 (actual B hm kd) (actual_zero B hm kd)
  have co5 : actual B hm kd 5 = ((data.source.natDegree:ℚ)-8*data.e.natDegree) := by
    rw [actual_base B hm kd 5 (by decide)] <;> rfl
  simp only [co5]
  all_goals
    have h : 8*(data.e.natDegree:ℚ)+1≤data.source.natDegree := by exact_mod_cast data.degree_source
    linarith only [h]

private theorem semanticScalar698 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(343890054421 : ℚ)) + ((1369897 : ℚ) * (x 1)) + ((3028826 : ℚ) * (x 716)) + ((1514289 : ℚ) * (x 722)) + ((-(1509084 : ℚ)) * (x 717)) + ((20 : ℚ) * (x 719)) + ((3045 : ℚ) * (x 718)) + ((-(162912 : ℚ)) * (x 725))) ≤ (0 : ℚ))) :
    positiveBeta2.Holds x 698 := by
  change r698.Holds x
  norm_num [r698,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar698 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=2)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta2.Holds (actual B hm (mkKerD45KData S p0 m21)) 698 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar698 (actual B hm kd) (actual_zero B hm kd)
  have co722 : actual B hm kd 722 = (D.n1) := by
    rw [actual_base B hm kd 722 (by decide)] <;> rfl
  have co719 : actual B hm kd 719 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 719 (by decide)] <;> rfl
  have co718 : actual B hm kd 718 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 718 (by decide)] <;> rfl
  have co717 : actual B hm kd 717 = (D.n3) := by
    rw [actual_base B hm kd 717 (by decide)] <;> rfl
  have co716 : actual B hm kd 716 = (D.n0) := by
    rw [actual_base B hm kd 716 (by decide)] <;> rfl
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  have co725 : actual B hm kd 725 = (J0Ledger.taxDegree D) := by
    rw [actual_base B hm kd 725 (by decide)] <;> rfl
  simp only [co722,co719,co718,co717,co716,co1,co725]
  all_goals
    unfold B6407BetaMarked.J20000.affineMargin B6407BetaMarked.affineMargin at affineFail
    have h := (Int.cast_le (R:=ℚ)).2 affineFail
    push_cast at h
    linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint2
