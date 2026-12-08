import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3Local
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveScalar
import ProximityPrize.SubmissionBinaryLower.BetaMarked20000Affine6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open Polynomial B6401Params B6407Table4Common B6407Table4K B6407NativePlace BetaKernel.Table
open BetaKernelPositiveModel3Rows ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 8500
set_option maxHeartbeats 3600000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
local notation "Fld" => BinaryIRSProfile.Field

private theorem semanticScalar97 (x : ℕ → ℚ) (one : x 0=1) (h : ((((3 : ℚ) * ((x 10) - (x 854))) + ((3 : ℚ) * (x 852))) ≤ (23699 : ℚ))) :
    positiveBeta3.Holds x 97 := by
  change r97.Holds x
  norm_num [r97,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar97 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 97 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar97 (actual B hm kd) (actual_zero B hm kd)
  have co10 : actual B hm kd 10 = ((D.n0:ℚ)+D.n1) := by
    rw [actual_base B hm kd 10 (by decide)] <;> rfl
  have co854 : actual B hm kd 854 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 854 (by decide)] <;> rfl
  have co852 : actual B hm kd 852 = (D.n0) := by
    rw [actual_base B hm kd 852 (by decide)] <;> rfl
  simp only [co10,co854,co852]
  all_goals
    have h := (Int.cast_le (R:=ℚ)).2 tangent
    push_cast at h
    linarith only [h]

private theorem semanticScalar124 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 854) + ((2 : ℚ) * (x 855)) + ((6 : ℚ) * (x 853))) ≤ (65399 : ℚ))) :
    positiveBeta3.Holds x 124 := by
  change r124.Holds x
  norm_num [r124,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar124 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 124 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar124 (actual B hm kd) (actual_zero B hm kd)
  have co855 : actual B hm kd 855 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 855 (by decide)] <;> rfl
  have co854 : actual B hm kd 854 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 854 (by decide)] <;> rfl
  have co853 : actual B hm kd 853 = (D.n3) := by
    rw [actual_base B hm kd 853 (by decide)] <;> rfl
  simp only [co855,co854,co853]
  all_goals
    have h := (Int.cast_le (R:=ℚ)).2 alphabet
    push_cast at h
    linarith only [h]

private theorem semanticScalar224 (x : ℕ → ℚ) (one : x 0=1) (h : ((((2 : ℚ) * (x 6)) + ((8 : ℚ) * (x 4)) + (x 5)) = ((x 2) + (x 3)))) :
    positiveBeta3.Holds x 224 := by
  change r224.Holds x
  norm_num [r224,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar224 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 224 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar224 (actual B hm kd) (actual_zero B hm kd)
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

private theorem semanticScalar225 (x : ℕ → ℚ) (one : x 0=1) (h : (((1048576 : ℚ) + (x 6) + ((4 : ℚ) * (x 4))) = ((2097152 : ℚ) * ((((5 : ℚ) / (2 : ℚ)) * (x 872)) + ((-2 : ℚ) * (x 880)) + (x 873) + (x 879))))) :
    positiveBeta3.Holds x 225 := by
  change r225.Holds x
  norm_num [r225,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar225 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 225 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar225 (actual B hm kd) (actual_zero B hm kd)
  have co4 : actual B hm kd 4 = ((data.e.natDegree:ℚ)) := by
    rw [actual_base B hm kd 4 (by decide)] <;> rfl
  have co6 : actual B hm kd 6 = ((betaFirstDegree data:ℚ)) := by
    rw [actual_base B hm kd 6 (by decide)] <;> rfl
  have co873 : actual B hm kd 873=pointB S kd 10 := actual_table B hm kd 10
  have co879 : actual B hm kd 879=pointB S kd 16 := actual_table B hm kd 16
  have co880 : actual B hm kd 880=pointB S kd 17 := actual_table B hm kd 17
  have co872 : actual B hm kd 872=pointB S kd 9 := actual_table B hm kd 9
  simp only [co4,co6,co873,co879,co880,co872]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c9,c10,c16,c17]
    simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
    have h := (j0_signed_degree_links data B.base.inputs p0 m21).1
    try dsimp only at h
    linarith only [h]

private theorem semanticScalar226 (x : ℕ → ℚ) (one : x 0=1) (h : (((x 2) + ((2 : ℚ) * (x 11))) = (((2097152 : ℚ) * ((x 879) + (x 876) + ((x 872) / (2 : ℚ)))) - (2097152 : ℚ)))) :
    positiveBeta3.Holds x 226 := by
  change r226.Holds x
  norm_num [r226,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar226 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 226 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar226 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co11 : actual B hm kd 11 = ((spatialDegree data.R:ℚ)) := by
    rw [actual_base B hm kd 11 (by decide)] <;> rfl
  have co876 : actual B hm kd 876=pointB S kd 13 := actual_table B hm kd 13
  have co879 : actual B hm kd 879=pointB S kd 16 := actual_table B hm kd 16
  have co872 : actual B hm kd 872=pointB S kd 9 := actual_table B hm kd 9
  simp only [co2,co11,co876,co879,co872]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c9,c13,c16]
    simp only [show N=2097152 by rfl,Nat.cast_ofNat,Nat.cast_mul]
    have h := (j0_signed_degree_links data B.base.inputs p0 m21).2
    try dsimp only at h
    linarith only [h]

private theorem semanticScalar248 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 2) = ((2097152 : ℚ) * (x 874)))) :
    positiveBeta3.Holds x 248 := by
  change r248.Holds x
  norm_num [r248,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar248 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 248 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar248 (actual B hm kd) (actual_zero B hm kd)
  have co2 : actual B hm kd 2 = (((D.gj 2).natDegree:ℚ)) := by
    rw [actual_base B hm kd 2 (by decide)] <;> rfl
  have co874 : actual B hm kd 874=pointB S kd 11 := actual_table B hm kd 11
  simp only [co2,co874]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c11]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar250 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 3) = ((2097152 : ℚ) * ((x 875) - (1 : ℚ))))) :
    positiveBeta3.Holds x 250 := by
  change r250.Holds x
  norm_num [r250,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar250 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 250 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar250 (actual B hm kd) (actual_zero B hm kd)
  have co3 : actual B hm kd 3 = (((D.gj 1).natDegree:ℚ)-2097152) := by
    rw [actual_base B hm kd 3 (by decide)] <;> rfl
  have co875 : actual B hm kd 875=pointB S kd 12 := actual_table B hm kd 12
  simp only [co3,co875]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c12]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar251 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 857) = ((2097152 : ℚ) * (x 863)))) :
    positiveBeta3.Holds x 251 := by
  change r251.Holds x
  norm_num [r251,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar251 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 251 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar251 (actual B hm kd) (actual_zero B hm kd)
  have co857 : actual B hm kd 857 = (D.n0) := by
    rw [actual_base B hm kd 857 (by decide)] <;> rfl
  have co863 : actual B hm kd 863=pointB S kd 0 := actual_table B hm kd 0
  simp only [co857,co863]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c0]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar252 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 857) = (x 852))) :
    positiveBeta3.Holds x 252 := by
  change r252.Holds x
  norm_num [r252,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar252 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 252 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar252 (actual B hm kd) (actual_zero B hm kd)
  have co857 : actual B hm kd 857 = (D.n0) := by
    rw [actual_base B hm kd 857 (by decide)] <;> rfl
  have co852 : actual B hm kd 852 = (D.n0) := by
    rw [actual_base B hm kd 852 (by decide)] <;> rfl
  simp only [co857,co852]
  all_goals
    rfl

private theorem semanticScalar253 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 858) = ((2097152 : ℚ) * (x 864)))) :
    positiveBeta3.Holds x 253 := by
  change r253.Holds x
  norm_num [r253,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar253 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 253 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar253 (actual B hm kd) (actual_zero B hm kd)
  have co858 : actual B hm kd 858 = (D.n1) := by
    rw [actual_base B hm kd 858 (by decide)] <;> rfl
  have co864 : actual B hm kd 864=pointB S kd 1 := actual_table B hm kd 1
  simp only [co858,co864]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c1]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar254 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 858) = ((x 10) - (x 852)))) :
    positiveBeta3.Holds x 254 := by
  change r254.Holds x
  norm_num [r254,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar254 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 254 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar254 (actual B hm kd) (actual_zero B hm kd)
  have co10 : actual B hm kd 10 = ((D.n0:ℚ)+D.n1) := by
    rw [actual_base B hm kd 10 (by decide)] <;> rfl
  have co858 : actual B hm kd 858 = (D.n1) := by
    rw [actual_base B hm kd 858 (by decide)] <;> rfl
  have co852 : actual B hm kd 852 = (D.n0) := by
    rw [actual_base B hm kd 852 (by decide)] <;> rfl
  simp only [co10,co858,co852]
  all_goals
    try unfold j0Weight
    push_cast
    ring

private theorem semanticScalar255 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 859) = ((2097152 : ℚ) * (x 866)))) :
    positiveBeta3.Holds x 255 := by
  change r255.Holds x
  norm_num [r255,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar255 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 255 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar255 (actual B hm kd) (actual_zero B hm kd)
  have co859 : actual B hm kd 859 = (D.n3) := by
    rw [actual_base B hm kd 859 (by decide)] <;> rfl
  have co866 : actual B hm kd 866=pointB S kd 3 := actual_table B hm kd 3
  simp only [co859,co866]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c3]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar256 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 859) = (x 853))) :
    positiveBeta3.Holds x 256 := by
  change r256.Holds x
  norm_num [r256,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar256 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 256 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar256 (actual B hm kd) (actual_zero B hm kd)
  have co859 : actual B hm kd 859 = (D.n3) := by
    rw [actual_base B hm kd 859 (by decide)] <;> rfl
  have co853 : actual B hm kd 853 = (D.n3) := by
    rw [actual_base B hm kd 853 (by decide)] <;> rfl
  simp only [co859,co853]
  all_goals
    rfl

private theorem semanticScalar280 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 856) = ((1048575 : ℚ) * (x 911)))) :
    positiveBeta3.Holds x 280 := by
  change r280.Holds x
  norm_num [r280,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar280 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 280 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar280 (actual B hm kd) (actual_zero B hm kd)
  have co856 : actual B hm kd 856 = (D.W_F) := by
    rw [actual_base B hm kd 856 (by decide)] <;> rfl
  have co911 : actual B hm kd 911=pointB S kd 48 := actual_table B hm kd 48
  simp only [co856,co911]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c48]
    simp only [show N=2097152 by rfl,show wY=1048575 by rfl,Nat.cast_ofNat]
    ring

private theorem semanticScalar281 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 856) = ((x 1) + (5242874 : ℚ)))) :
    positiveBeta3.Holds x 281 := by
  change r281.Holds x
  norm_num [r281,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar281 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 281 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar281 (actual B hm kd) (actual_zero B hm kd)
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  have co856 : actual B hm kd 856 = (D.W_F) := by
    rw [actual_base B hm kd 856 (by decide)] <;> rfl
  simp only [co1,co856]
  all_goals
    try unfold j0Weight
    push_cast
    ring

private theorem semanticScalar282 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 871) = (x 866))) :
    positiveBeta3.Holds x 282 := by
  change r282.Holds x
  norm_num [r282,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar282 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 282 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar282 (actual B hm kd) (actual_zero B hm kd)
  have co866 : actual B hm kd 866=pointB S kd 3 := actual_table B hm kd 3
  have co871 : actual B hm kd 871=pointB S kd 8 := actual_table B hm kd 8
  simp only [co866,co871]
  all_goals
    rcases coordinatesB S kd with ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c48⟩
    rw [c8,c3,forced]

private theorem semanticScalar283 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 851) ≥ (0 : ℚ))) :
    positiveBeta3.Holds x 283 := by
  change r283.Holds x
  norm_num [r283,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar283 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 283 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar283 (actual B hm kd) (actual_zero B hm kd)
  have co851 : actual B hm kd 851 = (0) := by
    rw [actual_base B hm kd 851 (by decide)] <;> rfl
  simp only [co851]
  all_goals
    positivity

private theorem semanticScalar284 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 629) ≥ (0 : ℚ))) :
    positiveBeta3.Holds x 284 := by
  change r284.Holds x
  norm_num [r284,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar284 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 284 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar284 (actual B hm kd) (actual_zero B hm kd)
  have co629 : actual B hm kd 629 = (0) := by
    rw [actual_base B hm kd 629 (by decide)] <;> rfl
  simp only [co629]
  all_goals
    positivity

private theorem semanticScalar557 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 8) ≥ (0 : ℚ))) :
    positiveBeta3.Holds x 557 := by
  change r557.Holds x
  norm_num [r557,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar557 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 557 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar557 (actual B hm kd) (actual_zero B hm kd)
  have co8 : actual B hm kd 8 = (B.base.scalarCoordinates 8) := by
    rw [actual_base B hm kd 8 (by decide)] <;> rfl
  simp only [co8]
  all_goals
    simp only [J0Ledger.scalarCoordinates]
    exact_mod_cast off_root_zeros_nonnegative data

private theorem semanticScalar558 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 9) ≥ (0 : ℚ))) :
    positiveBeta3.Holds x 558 := by
  change r558.Holds x
  norm_num [r558,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar558 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 558 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar558 (actual B hm kd) (actual_zero B hm kd)
  have co9 : actual B hm kd 9 = ((B.foldedLeadingResidual:ℚ)) := by
    rw [actual_base B hm kd 9 (by decide)] <;> rfl
  simp only [co9]
  all_goals
    exact_mod_cast B.folded_leading_residual_nonnegative

private theorem semanticScalar700 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 855) ≥ (0 : ℚ))) :
    positiveBeta3.Holds x 700 := by
  change r700.Holds x
  norm_num [r700,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar700 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 700 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar700 (actual B hm kd) (actual_zero B hm kd)
  have co855 : actual B hm kd 855 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 855 (by decide)] <;> rfl
  simp only [co855]
  all_goals
    positivity

private theorem semanticScalar762 (x : ℕ → ℚ) (one : x 0=1) (h : ((x 5) ≥ (1 : ℚ))) :
    positiveBeta3.Holds x 762 := by
  change r762.Holds x
  norm_num [r762,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar762 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 762 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar762 (actual B hm kd) (actual_zero B hm kd)
  have co5 : actual B hm kd 5 = ((data.source.natDegree:ℚ)-8*data.e.natDegree) := by
    rw [actual_base B hm kd 5 (by decide)] <;> rfl
  simp only [co5]
  all_goals
    have h : 8*(data.e.natDegree:ℚ)+1≤data.source.natDegree := by exact_mod_cast data.degree_source
    linarith only [h]

private theorem semanticScalar763 (x : ℕ → ℚ) (one : x 0=1) (h : (((-(343890054421 : ℚ)) + ((1369897 : ℚ) * (x 1)) + ((3028826 : ℚ) * (x 852)) + ((1514289 : ℚ) * (x 858)) + ((-(1509084 : ℚ)) * (x 853)) + ((20 : ℚ) * (x 855)) + ((3045 : ℚ) * (x 854)) + ((-(162912 : ℚ)) * (x 861))) ≤ (0 : ℚ))) :
    positiveBeta3.Holds x 763 := by
  change r763.Holds x
  norm_num [r763,Row.Holds,Form.eval,one]
  linarith only [h]

theorem nativeScalar763 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (p0 : S.P0=0) (m21 : S.M21≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) 763 := by
  let kd := mkKerD45KData S p0 m21
  apply semanticScalar763 (actual B hm kd) (actual_zero B hm kd)
  have co858 : actual B hm kd 858 = (D.n1) := by
    rw [actual_base B hm kd 858 (by decide)] <;> rfl
  have co855 : actual B hm kd 855 = (J0Ledger.exceptionalCount D) := by
    rw [actual_base B hm kd 855 (by decide)] <;> rfl
  have co854 : actual B hm kd 854 = (J0Ledger.finiteOneCount D) := by
    rw [actual_base B hm kd 854 (by decide)] <;> rfl
  have co853 : actual B hm kd 853 = (D.n3) := by
    rw [actual_base B hm kd 853 (by decide)] <;> rfl
  have co852 : actual B hm kd 852 = (D.n0) := by
    rw [actual_base B hm kd 852 (by decide)] <;> rfl
  have co1 : actual B hm kd 1 = ((j0Weight D:ℚ)) := by
    rw [actual_base B hm kd 1 (by decide)] <;> rfl
  have co861 : actual B hm kd 861 = (J0Ledger.taxDegree D) := by
    rw [actual_base B hm kd 861 (by decide)] <;> rfl
  simp only [co858,co855,co854,co853,co852,co1,co861]
  all_goals
    unfold B6407BetaMarked.J20000.affineMargin B6407BetaMarked.affineMargin at affineFail
    have h := (Int.cast_le (R:=ℚ)).2 affineFail
    push_cast at h
    linarith only [h]

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
