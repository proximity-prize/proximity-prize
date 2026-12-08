import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3Local
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3Scalars
import ProximityPrize.SubmissionBinaryLower.BetaKernelPositiveModel3NativeWide761
set_option Elab.async false

-- merged module BetaKernelPositiveModel3RowBlock5
section Merged_BetaKernelPositiveModel3RowBlock5
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000
attribute [local irreducible] actual positiveBeta3.Holds
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeRowBlock0 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 0 ≤ i) (hi : i < 28) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow0 B hm kd
  · exact nativeLocalRow1 B hm kd
  · exact nativeLocalRow2 B hm kd
  · exact nativeLocalRow3 B hm kd
  · exact nativeLocalRow4 B hm kd
  · exact nativeLocalRow5 B hm kd
  · exact nativeLocalRow6 B hm kd
  · exact nativeLocalRow7 B hm kd
  · exact nativeLocalRow8 B hm kd
  · exact nativeLocalRow9 B hm kd
  · exact nativeLocalRow10 B hm kd
  · exact nativeLocalRow11 B hm kd
  · exact nativeLocalRow12 B hm kd
  · exact nativeLocalRow13 B hm kd
  · exact nativeLocalRow14 B hm kd
  · exact nativeLocalRow15 B hm kd
  · exact nativeLocalRow16 B hm kd
  · exact nativeLocalRow17 B hm kd
  · exact nativeLocalRow18 B hm kd
  · exact nativeLocalRow19 B hm kd
  · exact nativeLocalRow20 B hm kd
  · exact nativeLocalRow21 B hm kd
  · exact nativeLocalRow22 B hm kd
  · exact nativeLocalRow23 B hm kd
  · exact nativeLocalRow24 B hm kd
  · exact nativeLocalRow25 B hm kd
  · exact nativeLocalRow26 B hm kd
  · exact nativeLocalRow27 B hm kd

theorem nativeRowBlock1 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 28 ≤ i) (hi : i < 56) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow28 B hm kd
  · exact nativeLocalRow29 B hm kd
  · exact nativeLocalRow30 B hm kd
  · exact nativeLocalRow31 B hm kd
  · exact nativeLocalRow32 B hm kd
  · exact nativeLocalRow33 B hm kd
  · exact nativeLocalRow34 B hm kd
  · exact nativeLocalRow35 B hm kd
  · exact nativeLocalRow36 B hm kd
  · exact nativeLocalRow37 B hm kd
  · exact nativeLocalRow38 B hm kd
  · exact nativeLocalRow39 B hm kd
  · exact nativeLocalRow40 B hm kd
  · exact nativeLocalRow41 B hm kd
  · exact nativeLocalRow42 B hm kd
  · exact nativeLocalRow43 B hm kd
  · exact nativeLocalRow44 B hm kd
  · exact nativeLocalRow45 B hm kd
  · exact nativeLocalRow46 B hm kd
  · exact nativeLocalRow47 B hm kd
  · exact nativeLocalRow48 B hm kd
  · exact nativeLocalRow49 B hm kd
  · exact nativeLocalRow50 B hm kd
  · exact nativeLocalRow51 B hm kd
  · exact nativeLocalRow52 B hm kd
  · exact nativeLocalRow53 B hm kd
  · exact nativeLocalRow54 B hm kd
  · exact nativeLocalRow55 B hm kd

theorem nativeRowBlock2 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 56 ≤ i) (hi : i < 84) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow56 B hm kd
  · exact nativeLocalRow57 B hm kd
  · exact nativeLocalRow58 B hm kd
  · exact nativeLocalRow59 B hm kd
  · exact nativeLocalRow60 B hm kd
  · exact nativeLocalRow61 B hm kd
  · exact nativeLocalRow62 B hm kd
  · exact nativeLocalRow63 B hm kd
  · exact nativeLocalRow64 B hm kd
  · exact nativeLocalRow65 B hm kd
  · exact nativeLocalRow66 B hm kd
  · exact nativeLocalRow67 B hm kd
  · exact nativeLocalRow68 B hm kd
  · exact nativeLocalRow69 B hm kd
  · exact nativeLocalRow70 B hm kd
  · exact nativeLocalRow71 B hm kd
  · exact nativeLocalRow72 B hm kd
  · exact nativeLocalRow73 B hm kd
  · exact nativeLocalRow74 B hm kd
  · exact nativeLocalRow75 B hm kd
  · exact nativeLocalRow76 B hm kd
  · exact nativeLocalRow77 B hm kd
  · exact nativeLocalRow78 B hm kd
  · exact nativeLocalRow79 B hm kd
  · exact nativeLocalRow80 B hm kd
  · exact nativeLocalRow81 B hm kd
  · exact nativeLocalRow82 B hm kd
  · exact nativeLocalRow83 B hm kd

theorem nativeRowBlock3 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 84 ≤ i) (hi : i < 112) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow84 B hm kd
  · exact nativeLocalRow85 B hm kd
  · exact nativeLocalRow86 B hm kd
  · exact nativeLocalRow87 B hm kd
  · exact nativeLocalRow88 B hm kd
  · exact nativeLocalRow89 B hm kd
  · exact nativeLocalRow90 B hm kd
  · exact nativeLocalRow91 B hm kd
  · exact nativeLocalRow92 B hm kd
  · exact nativeLocalRow93 B hm kd
  · exact nativeLocalRow94 B hm kd
  · exact nativeLocalRow95 B hm kd
  · exact nativeLocalRow96 B hm kd
  · exact nativeScalar97 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeLocalRow98 B hm kd
  · exact nativeLocalRow99 B hm kd
  · exact nativeLocalRow100 B hm kd
  · exact nativeLocalRow101 B hm kd
  · exact nativeLocalRow102 B hm kd
  · exact nativeLocalRow103 B hm kd
  · exact nativeLocalRow104 B hm kd
  · exact nativeLocalRow105 B hm kd
  · exact nativeLocalRow106 B hm kd
  · exact nativeLocalRow107 B hm kd
  · exact nativeLocalRow108 B hm kd
  · exact nativeLocalRow109 B hm kd
  · exact nativeLocalRow110 B hm kd
  · exact nativeLocalRow111 B hm kd

theorem nativeRowBlock4 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 112 ≤ i) (hi : i < 140) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow112 B hm kd
  · exact nativeLocalRow113 B hm kd
  · exact nativeLocalRow114 B hm kd
  · unfold actual
    exact Table.positiveBeta3.realizedB (pointB S kd) (basePoint B hm) tableRows.1 tableRows.2 0
  · unfold actual
    exact Table.positiveBeta3.realizedB (pointB S kd) (basePoint B hm) tableRows.1 tableRows.2 1
  · unfold actual
    exact Table.positiveBeta3.realizedB (pointB S kd) (basePoint B hm) tableRows.1 tableRows.2 3
  · unfold actual
    exact Table.positiveBeta3.realizedB (pointB S kd) (basePoint B hm) tableRows.1 tableRows.2 2
  · unfold actual
    exact Table.positiveBeta3.realizedB (pointB S kd) (basePoint B hm) tableRows.1 tableRows.2 4
  · exact nativeWide120 B hm kd cap primitive
  · exact nativeWide121 B hm kd cap primitive
  · exact nativeLocalRow122 B hm kd
  · exact nativeWide123 B hm kd cap primitive
  · exact nativeScalar124 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeLocalRow125 B hm kd
  · exact nativeLocalRow126 B hm kd
  · exact nativeLocalRow127 B hm kd
  · exact nativeLocalRow128 B hm kd
  · exact nativeLocalRow129 B hm kd
  · exact nativeLocalRow130 B hm kd
  · exact nativeLocalRow131 B hm kd
  · exact nativeLocalRow132 B hm kd
  · exact nativeLocalRow133 B hm kd
  · exact nativeLocalRow134 B hm kd
  · exact nativeLocalRow135 B hm kd
  · exact nativeLocalRow136 B hm kd
  · exact nativeLocalRow137 B hm kd
  · exact nativeLocalRow138 B hm kd
  · exact nativeLocalRow139 B hm kd

theorem nativeRowBlock5 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 140 ≤ i) (hi : i < 168) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow140 B hm kd
  · exact nativeLocalRow141 B hm kd
  · exact nativeLocalRow142 B hm kd
  · exact nativeLocalRow143 B hm kd
  · exact nativeLocalRow144 B hm kd
  · exact nativeLocalRow145 B hm kd
  · exact nativeLocalRow146 B hm kd
  · exact nativeLocalRow147 B hm kd
  · exact nativeLocalRow148 B hm kd
  · exact nativeLocalRow149 B hm kd
  · exact nativeLocalRow150 B hm kd
  · exact nativeLocalRow151 B hm kd
  · exact nativeLocalRow152 B hm kd
  · exact nativeLocalRow153 B hm kd
  · exact nativeLocalRow154 B hm kd
  · exact nativeLocalRow155 B hm kd
  · exact nativeLocalRow156 B hm kd
  · exact nativeLocalRow157 B hm kd
  · exact nativeLocalRow158 B hm kd
  · exact nativeLocalRow159 B hm kd
  · exact nativeLocalRow160 B hm kd
  · exact nativeLocalRow161 B hm kd
  · exact nativeLocalRow162 B hm kd
  · exact nativeLocalRow163 B hm kd
  · exact nativeLocalRow164 B hm kd
  · exact nativeLocalRow165 B hm kd
  · exact nativeLocalRow166 B hm kd
  · exact nativeLocalRow167 B hm kd

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3RowBlock5

-- merged module BetaKernelPositiveModel3RowBlock11
section Merged_BetaKernelPositiveModel3RowBlock11
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000
attribute [local irreducible] actual positiveBeta3.Holds
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeRowBlock6 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 168 ≤ i) (hi : i < 196) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow168 B hm kd
  · exact nativeLocalRow169 B hm kd
  · exact nativeLocalRow170 B hm kd
  · exact nativeLocalRow171 B hm kd
  · exact nativeLocalRow172 B hm kd
  · exact nativeLocalRow173 B hm kd
  · exact nativeLocalRow174 B hm kd
  · exact nativeLocalRow175 B hm kd
  · exact nativeLocalRow176 B hm kd
  · exact nativeLocalRow177 B hm kd
  · exact nativeLocalRow178 B hm kd
  · exact nativeLocalRow179 B hm kd
  · exact nativeLocalRow180 B hm kd
  · exact nativeLocalRow181 B hm kd
  · exact nativeLocalRow182 B hm kd
  · exact nativeLocalRow183 B hm kd
  · exact nativeLocalRow184 B hm kd
  · exact nativeLocalRow185 B hm kd
  · exact nativeLocalRow186 B hm kd
  · exact nativeLocalRow187 B hm kd
  · exact nativeLocalRow188 B hm kd
  · exact nativeLocalRow189 B hm kd
  · exact nativeLocalRow190 B hm kd
  · exact nativeLocalRow191 B hm kd
  · exact nativeLocalRow192 B hm kd
  · exact nativeLocalRow193 B hm kd
  · exact nativeLocalRow194 B hm kd
  · exact nativeLocalRow195 B hm kd

theorem nativeRowBlock7 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 196 ≤ i) (hi : i < 224) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow196 B hm kd
  · exact nativeLocalRow197 B hm kd
  · exact nativeLocalRow198 B hm kd
  · exact nativeLocalRow199 B hm kd
  · exact nativeLocalRow200 B hm kd
  · exact nativeLocalRow201 B hm kd
  · exact nativeLocalRow202 B hm kd
  · exact nativeLocalRow203 B hm kd
  · exact nativeLocalRow204 B hm kd
  · exact nativeLocalRow205 B hm kd
  · exact nativeLocalRow206 B hm kd
  · exact nativeLocalRow207 B hm kd
  · exact nativeLocalRow208 B hm kd
  · exact nativeLocalRow209 B hm kd
  · exact nativeLocalRow210 B hm kd
  · exact nativeLocalRow211 B hm kd
  · exact nativeLocalRow212 B hm kd
  · exact nativeLocalRow213 B hm kd
  · exact nativeLocalRow214 B hm kd
  · exact nativeLocalRow215 B hm kd
  · exact nativeLocalRow216 B hm kd
  · exact nativeLocalRow217 B hm kd
  · exact nativeLocalRow218 B hm kd
  · exact nativeLocalRow219 B hm kd
  · exact nativeLocalRow220 B hm kd
  · exact nativeLocalRow221 B hm kd
  · exact nativeLocalRow222 B hm kd
  · exact nativeWide223 B hm kd cap primitive

theorem nativeRowBlock8 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 224 ≤ i) (hi : i < 252) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeScalar224 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar225 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar226 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeLocalRow227 B hm kd
  · exact nativeLocalRow228 B hm kd
  · exact nativeLocalRow229 B hm kd
  · exact nativeLocalRow230 B hm kd
  · exact nativeLocalRow231 B hm kd
  · exact nativeLocalRow232 B hm kd
  · exact nativeLocalRow233 B hm kd
  · exact nativeLocalRow234 B hm kd
  · exact nativeLocalRow235 B hm kd
  · exact nativeLocalRow236 B hm kd
  · exact nativeLocalRow237 B hm kd
  · exact nativeLocalRow238 B hm kd
  · exact nativeLocalRow239 B hm kd
  · exact nativeLocalRow240 B hm kd
  · exact nativeLocalRow241 B hm kd
  · exact nativeLocalRow242 B hm kd
  · exact nativeLocalRow243 B hm kd
  · exact nativeLocalRow244 B hm kd
  · exact nativeLocalRow245 B hm kd
  · exact nativeLocalRow246 B hm kd
  · exact nativeLocalRow247 B hm kd
  · exact nativeScalar248 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeWide249 B hm kd cap primitive
  · exact nativeScalar250 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar251 B hm p0 m21 tangent alphabet taxCap affineFail forced

theorem nativeRowBlock9 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 252 ≤ i) (hi : i < 280) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeScalar252 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar253 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar254 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar255 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar256 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeWide257 B hm kd cap primitive
  · exact nativeLocalRow258 B hm kd
  · exact nativeLocalRow259 B hm kd
  · exact nativeLocalRow260 B hm kd
  · exact nativeLocalRow261 B hm kd
  · exact nativeLocalRow262 B hm kd
  · exact nativeLocalRow263 B hm kd
  · exact nativeLocalRow264 B hm kd
  · exact nativeLocalRow265 B hm kd
  · exact nativeLocalRow266 B hm kd
  · exact nativeLocalRow267 B hm kd
  · exact nativeLocalRow268 B hm kd
  · exact nativeLocalRow269 B hm kd
  · exact nativeLocalRow270 B hm kd
  · exact nativeLocalRow271 B hm kd
  · exact nativeLocalRow272 B hm kd
  · exact nativeLocalRow273 B hm kd
  · exact nativeLocalRow274 B hm kd
  · exact nativeLocalRow275 B hm kd
  · exact nativeLocalRow276 B hm kd
  · exact nativeLocalRow277 B hm kd
  · exact nativeLocalRow278 B hm kd
  · exact nativeLocalRow279 B hm kd

theorem nativeRowBlock10 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 280 ≤ i) (hi : i < 308) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeScalar280 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar281 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar282 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar283 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar284 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeLocalRow285 B hm kd
  · exact nativeLocalRow286 B hm kd
  · exact nativeLocalRow287 B hm kd
  · exact nativeLocalRow288 B hm kd
  · exact nativeLocalRow289 B hm kd
  · exact nativeLocalRow290 B hm kd
  · exact nativeLocalRow291 B hm kd
  · exact nativeLocalRow292 B hm kd
  · exact nativeLocalRow293 B hm kd
  · exact nativeLocalRow294 B hm kd
  · exact nativeLocalRow295 B hm kd
  · exact nativeLocalRow296 B hm kd
  · exact nativeLocalRow297 B hm kd
  · exact nativeLocalRow298 B hm kd
  · exact nativeLocalRow299 B hm kd
  · exact nativeLocalRow300 B hm kd
  · exact nativeLocalRow301 B hm kd
  · exact nativeLocalRow302 B hm kd
  · exact nativeLocalRow303 B hm kd
  · exact nativeLocalRow304 B hm kd
  · exact nativeLocalRow305 B hm kd
  · exact nativeLocalRow306 B hm kd
  · exact nativeLocalRow307 B hm kd

theorem nativeRowBlock11 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 308 ≤ i) (hi : i < 336) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow308 B hm kd
  · exact nativeLocalRow309 B hm kd
  · exact nativeLocalRow310 B hm kd
  · exact nativeLocalRow311 B hm kd
  · exact nativeLocalRow312 B hm kd
  · exact nativeLocalRow313 B hm kd
  · exact nativeLocalRow314 B hm kd
  · exact nativeLocalRow315 B hm kd
  · exact nativeLocalRow316 B hm kd
  · exact nativeLocalRow317 B hm kd
  · exact nativeLocalRow318 B hm kd
  · exact nativeLocalRow319 B hm kd
  · exact nativeLocalRow320 B hm kd
  · exact nativeLocalRow321 B hm kd
  · exact nativeLocalRow322 B hm kd
  · exact nativeLocalRow323 B hm kd
  · exact nativeLocalRow324 B hm kd
  · exact nativeLocalRow325 B hm kd
  · exact nativeLocalRow326 B hm kd
  · exact nativeLocalRow327 B hm kd
  · exact nativeLocalRow328 B hm kd
  · exact nativeLocalRow329 B hm kd
  · exact nativeLocalRow330 B hm kd
  · exact nativeLocalRow331 B hm kd
  · exact nativeLocalRow332 B hm kd
  · exact nativeLocalRow333 B hm kd
  · exact nativeLocalRow334 B hm kd
  · exact nativeLocalRow335 B hm kd

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3RowBlock11

-- merged module BetaKernelPositiveModel3RowBlock17
section Merged_BetaKernelPositiveModel3RowBlock17
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000
attribute [local irreducible] actual positiveBeta3.Holds
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeRowBlock12 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 336 ≤ i) (hi : i < 364) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow336 B hm kd
  · exact nativeLocalRow337 B hm kd
  · exact nativeLocalRow338 B hm kd
  · exact nativeLocalRow339 B hm kd
  · exact nativeLocalRow340 B hm kd
  · exact nativeLocalRow341 B hm kd
  · exact nativeLocalRow342 B hm kd
  · exact nativeLocalRow343 B hm kd
  · exact nativeLocalRow344 B hm kd
  · exact nativeLocalRow345 B hm kd
  · exact nativeLocalRow346 B hm kd
  · exact nativeLocalRow347 B hm kd
  · exact nativeLocalRow348 B hm kd
  · exact nativeLocalRow349 B hm kd
  · exact nativeLocalRow350 B hm kd
  · exact nativeLocalRow351 B hm kd
  · exact nativeLocalRow352 B hm kd
  · exact nativeLocalRow353 B hm kd
  · exact nativeLocalRow354 B hm kd
  · exact nativeLocalRow355 B hm kd
  · exact nativeLocalRow356 B hm kd
  · exact nativeLocalRow357 B hm kd
  · exact nativeLocalRow358 B hm kd
  · exact nativeLocalRow359 B hm kd
  · exact nativeLocalRow360 B hm kd
  · exact nativeLocalRow361 B hm kd
  · exact nativeLocalRow362 B hm kd
  · exact nativeLocalRow363 B hm kd

theorem nativeRowBlock13 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 364 ≤ i) (hi : i < 392) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow364 B hm kd
  · exact nativeLocalRow365 B hm kd
  · exact nativeLocalRow366 B hm kd
  · exact nativeLocalRow367 B hm kd
  · exact nativeLocalRow368 B hm kd
  · exact nativeLocalRow369 B hm kd
  · exact nativeLocalRow370 B hm kd
  · exact nativeLocalRow371 B hm kd
  · exact nativeLocalRow372 B hm kd
  · exact nativeLocalRow373 B hm kd
  · exact nativeLocalRow374 B hm kd
  · exact nativeLocalRow375 B hm kd
  · exact nativeLocalRow376 B hm kd
  · exact nativeLocalRow377 B hm kd
  · exact nativeLocalRow378 B hm kd
  · exact nativeLocalRow379 B hm kd
  · exact nativeLocalRow380 B hm kd
  · exact nativeLocalRow381 B hm kd
  · exact nativeLocalRow382 B hm kd
  · exact nativeLocalRow383 B hm kd
  · exact nativeLocalRow384 B hm kd
  · exact nativeLocalRow385 B hm kd
  · exact nativeLocalRow386 B hm kd
  · exact nativeLocalRow387 B hm kd
  · exact nativeLocalRow388 B hm kd
  · exact nativeLocalRow389 B hm kd
  · exact nativeLocalRow390 B hm kd
  · exact nativeLocalRow391 B hm kd

theorem nativeRowBlock14 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 392 ≤ i) (hi : i < 420) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow392 B hm kd
  · exact nativeLocalRow393 B hm kd
  · exact nativeLocalRow394 B hm kd
  · exact nativeLocalRow395 B hm kd
  · exact nativeLocalRow396 B hm kd
  · exact nativeLocalRow397 B hm kd
  · exact nativeLocalRow398 B hm kd
  · exact nativeLocalRow399 B hm kd
  · exact nativeLocalRow400 B hm kd
  · exact nativeLocalRow401 B hm kd
  · exact nativeLocalRow402 B hm kd
  · exact nativeLocalRow403 B hm kd
  · exact nativeLocalRow404 B hm kd
  · exact nativeLocalRow405 B hm kd
  · exact nativeLocalRow406 B hm kd
  · exact nativeLocalRow407 B hm kd
  · exact nativeLocalRow408 B hm kd
  · exact nativeLocalRow409 B hm kd
  · exact nativeLocalRow410 B hm kd
  · exact nativeLocalRow411 B hm kd
  · exact nativeLocalRow412 B hm kd
  · exact nativeLocalRow413 B hm kd
  · exact nativeLocalRow414 B hm kd
  · exact nativeLocalRow415 B hm kd
  · exact nativeLocalRow416 B hm kd
  · exact nativeLocalRow417 B hm kd
  · exact nativeLocalRow418 B hm kd
  · exact nativeLocalRow419 B hm kd

theorem nativeRowBlock15 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 420 ≤ i) (hi : i < 448) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow420 B hm kd
  · exact nativeLocalRow421 B hm kd
  · exact nativeLocalRow422 B hm kd
  · exact nativeLocalRow423 B hm kd
  · exact nativeLocalRow424 B hm kd
  · exact nativeLocalRow425 B hm kd
  · exact nativeLocalRow426 B hm kd
  · exact nativeLocalRow427 B hm kd
  · exact nativeLocalRow428 B hm kd
  · exact nativeLocalRow429 B hm kd
  · exact nativeLocalRow430 B hm kd
  · exact nativeLocalRow431 B hm kd
  · exact nativeLocalRow432 B hm kd
  · exact nativeLocalRow433 B hm kd
  · exact nativeLocalRow434 B hm kd
  · exact nativeLocalRow435 B hm kd
  · exact nativeLocalRow436 B hm kd
  · exact nativeLocalRow437 B hm kd
  · exact nativeLocalRow438 B hm kd
  · exact nativeLocalRow439 B hm kd
  · exact nativeLocalRow440 B hm kd
  · exact nativeLocalRow441 B hm kd
  · exact nativeLocalRow442 B hm kd
  · exact nativeLocalRow443 B hm kd
  · exact nativeLocalRow444 B hm kd
  · exact nativeLocalRow445 B hm kd
  · exact nativeLocalRow446 B hm kd
  · exact nativeLocalRow447 B hm kd

theorem nativeRowBlock16 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 448 ≤ i) (hi : i < 476) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow448 B hm kd
  · exact nativeLocalRow449 B hm kd
  · exact nativeLocalRow450 B hm kd
  · exact nativeLocalRow451 B hm kd
  · exact nativeLocalRow452 B hm kd
  · exact nativeLocalRow453 B hm kd
  · exact nativeLocalRow454 B hm kd
  · exact nativeLocalRow455 B hm kd
  · exact nativeLocalRow456 B hm kd
  · exact nativeLocalRow457 B hm kd
  · exact nativeLocalRow458 B hm kd
  · exact nativeLocalRow459 B hm kd
  · exact nativeLocalRow460 B hm kd
  · exact nativeLocalRow461 B hm kd
  · exact nativeLocalRow462 B hm kd
  · exact nativeLocalRow463 B hm kd
  · exact nativeLocalRow464 B hm kd
  · exact nativeLocalRow465 B hm kd
  · exact nativeLocalRow466 B hm kd
  · exact nativeLocalRow467 B hm kd
  · exact nativeLocalRow468 B hm kd
  · exact nativeLocalRow469 B hm kd
  · exact nativeLocalRow470 B hm kd
  · exact nativeLocalRow471 B hm kd
  · exact nativeLocalRow472 B hm kd
  · exact nativeLocalRow473 B hm kd
  · exact nativeLocalRow474 B hm kd
  · exact nativeLocalRow475 B hm kd

theorem nativeRowBlock17 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 476 ≤ i) (hi : i < 504) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow476 B hm kd
  · exact nativeLocalRow477 B hm kd
  · exact nativeLocalRow478 B hm kd
  · exact nativeLocalRow479 B hm kd
  · exact nativeLocalRow480 B hm kd
  · exact nativeLocalRow481 B hm kd
  · exact nativeLocalRow482 B hm kd
  · exact nativeLocalRow483 B hm kd
  · exact nativeLocalRow484 B hm kd
  · exact nativeLocalRow485 B hm kd
  · exact nativeLocalRow486 B hm kd
  · exact nativeLocalRow487 B hm kd
  · exact nativeLocalRow488 B hm kd
  · exact nativeLocalRow489 B hm kd
  · exact nativeLocalRow490 B hm kd
  · exact nativeLocalRow491 B hm kd
  · exact nativeLocalRow492 B hm kd
  · exact nativeLocalRow493 B hm kd
  · exact nativeLocalRow494 B hm kd
  · exact nativeLocalRow495 B hm kd
  · exact nativeLocalRow496 B hm kd
  · exact nativeLocalRow497 B hm kd
  · exact nativeLocalRow498 B hm kd
  · exact nativeLocalRow499 B hm kd
  · exact nativeLocalRow500 B hm kd
  · exact nativeLocalRow501 B hm kd
  · exact nativeLocalRow502 B hm kd
  · exact nativeLocalRow503 B hm kd

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3RowBlock17

-- merged module BetaKernelPositiveModel3RowBlock23
section Merged_BetaKernelPositiveModel3RowBlock23
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000
attribute [local irreducible] actual positiveBeta3.Holds
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeRowBlock18 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 504 ≤ i) (hi : i < 532) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow504 B hm kd
  · exact nativeLocalRow505 B hm kd
  · exact nativeLocalRow506 B hm kd
  · exact nativeLocalRow507 B hm kd
  · exact nativeLocalRow508 B hm kd
  · exact nativeLocalRow509 B hm kd
  · exact nativeLocalRow510 B hm kd
  · exact nativeLocalRow511 B hm kd
  · exact nativeLocalRow512 B hm kd
  · exact nativeLocalRow513 B hm kd
  · exact nativeLocalRow514 B hm kd
  · exact nativeLocalRow515 B hm kd
  · exact nativeLocalRow516 B hm kd
  · exact nativeLocalRow517 B hm kd
  · exact nativeLocalRow518 B hm kd
  · exact nativeLocalRow519 B hm kd
  · exact nativeLocalRow520 B hm kd
  · exact nativeLocalRow521 B hm kd
  · exact nativeLocalRow522 B hm kd
  · exact nativeLocalRow523 B hm kd
  · exact nativeLocalRow524 B hm kd
  · exact nativeLocalRow525 B hm kd
  · exact nativeLocalRow526 B hm kd
  · exact nativeLocalRow527 B hm kd
  · exact nativeLocalRow528 B hm kd
  · exact nativeLocalRow529 B hm kd
  · exact nativeLocalRow530 B hm kd
  · exact nativeLocalRow531 B hm kd

theorem nativeRowBlock19 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 532 ≤ i) (hi : i < 560) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow532 B hm kd
  · exact nativeLocalRow533 B hm kd
  · exact nativeLocalRow534 B hm kd
  · exact nativeLocalRow535 B hm kd
  · exact nativeLocalRow536 B hm kd
  · exact nativeLocalRow537 B hm kd
  · exact nativeLocalRow538 B hm kd
  · exact nativeLocalRow539 B hm kd
  · exact nativeLocalRow540 B hm kd
  · exact nativeLocalRow541 B hm kd
  · exact nativeLocalRow542 B hm kd
  · exact nativeLocalRow543 B hm kd
  · exact nativeLocalRow544 B hm kd
  · exact nativeLocalRow545 B hm kd
  · exact nativeLocalRow546 B hm kd
  · exact nativeLocalRow547 B hm kd
  · exact nativeLocalRow548 B hm kd
  · exact nativeLocalRow549 B hm kd
  · exact nativeLocalRow550 B hm kd
  · exact nativeLocalRow551 B hm kd
  · exact nativeLocalRow552 B hm kd
  · exact nativeLocalRow553 B hm kd
  · exact nativeLocalRow554 B hm kd
  · exact nativeLocalRow555 B hm kd
  · exact nativeLocalRow556 B hm kd
  · exact nativeScalar557 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar558 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeLocalRow559 B hm kd

theorem nativeRowBlock20 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 560 ≤ i) (hi : i < 588) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow560 B hm kd
  · exact nativeLocalRow561 B hm kd
  · exact nativeLocalRow562 B hm kd
  · exact nativeLocalRow563 B hm kd
  · exact nativeLocalRow564 B hm kd
  · exact nativeLocalRow565 B hm kd
  · exact nativeLocalRow566 B hm kd
  · exact nativeLocalRow567 B hm kd
  · exact nativeLocalRow568 B hm kd
  · exact nativeLocalRow569 B hm kd
  · exact nativeLocalRow570 B hm kd
  · exact nativeLocalRow571 B hm kd
  · exact nativeLocalRow572 B hm kd
  · exact nativeLocalRow573 B hm kd
  · exact nativeLocalRow574 B hm kd
  · exact nativeLocalRow575 B hm kd
  · exact nativeLocalRow576 B hm kd
  · exact nativeLocalRow577 B hm kd
  · exact nativeLocalRow578 B hm kd
  · exact nativeLocalRow579 B hm kd
  · exact nativeLocalRow580 B hm kd
  · exact nativeLocalRow581 B hm kd
  · exact nativeLocalRow582 B hm kd
  · exact nativeLocalRow583 B hm kd
  · exact nativeLocalRow584 B hm kd
  · exact nativeLocalRow585 B hm kd
  · exact nativeLocalRow586 B hm kd
  · exact nativeLocalRow587 B hm kd

theorem nativeRowBlock21 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 588 ≤ i) (hi : i < 616) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow588 B hm kd
  · exact nativeLocalRow589 B hm kd
  · exact nativeLocalRow590 B hm kd
  · exact nativeLocalRow591 B hm kd
  · exact nativeLocalRow592 B hm kd
  · exact nativeLocalRow593 B hm kd
  · exact nativeLocalRow594 B hm kd
  · exact nativeLocalRow595 B hm kd
  · exact nativeLocalRow596 B hm kd
  · exact nativeLocalRow597 B hm kd
  · exact nativeLocalRow598 B hm kd
  · exact nativeLocalRow599 B hm kd
  · exact nativeLocalRow600 B hm kd
  · exact nativeLocalRow601 B hm kd
  · exact nativeLocalRow602 B hm kd
  · exact nativeLocalRow603 B hm kd
  · exact nativeLocalRow604 B hm kd
  · exact nativeLocalRow605 B hm kd
  · exact nativeLocalRow606 B hm kd
  · exact nativeLocalRow607 B hm kd
  · exact nativeLocalRow608 B hm kd
  · exact nativeLocalRow609 B hm kd
  · exact nativeLocalRow610 B hm kd
  · exact nativeLocalRow611 B hm kd
  · exact nativeLocalRow612 B hm kd
  · exact nativeLocalRow613 B hm kd
  · exact nativeLocalRow614 B hm kd
  · exact nativeLocalRow615 B hm kd

theorem nativeRowBlock22 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 616 ≤ i) (hi : i < 644) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow616 B hm kd
  · exact nativeLocalRow617 B hm kd
  · exact nativeLocalRow618 B hm kd
  · exact nativeLocalRow619 B hm kd
  · exact nativeLocalRow620 B hm kd
  · exact nativeLocalRow621 B hm kd
  · exact nativeLocalRow622 B hm kd
  · exact nativeLocalRow623 B hm kd
  · exact nativeLocalRow624 B hm kd
  · exact nativeLocalRow625 B hm kd
  · exact nativeLocalRow626 B hm kd
  · exact nativeLocalRow627 B hm kd
  · exact nativeLocalRow628 B hm kd
  · exact nativeLocalRow629 B hm kd
  · exact nativeLocalRow630 B hm kd
  · exact nativeLocalRow631 B hm kd
  · exact nativeLocalRow632 B hm kd
  · exact nativeLocalRow633 B hm kd
  · exact nativeLocalRow634 B hm kd
  · exact nativeLocalRow635 B hm kd
  · exact nativeLocalRow636 B hm kd
  · exact nativeLocalRow637 B hm kd
  · exact nativeLocalRow638 B hm kd
  · exact nativeLocalRow639 B hm kd
  · exact nativeLocalRow640 B hm kd
  · exact nativeLocalRow641 B hm kd
  · exact nativeLocalRow642 B hm kd
  · exact nativeLocalRow643 B hm kd

theorem nativeRowBlock23 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 644 ≤ i) (hi : i < 672) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow644 B hm kd
  · exact nativeLocalRow645 B hm kd
  · exact nativeLocalRow646 B hm kd
  · exact nativeLocalRow647 B hm kd
  · exact nativeLocalRow648 B hm kd
  · exact nativeLocalRow649 B hm kd
  · exact nativeLocalRow650 B hm kd
  · exact nativeLocalRow651 B hm kd
  · exact nativeLocalRow652 B hm kd
  · exact nativeLocalRow653 B hm kd
  · exact nativeLocalRow654 B hm kd
  · exact nativeLocalRow655 B hm kd
  · exact nativeLocalRow656 B hm kd
  · exact nativeLocalRow657 B hm kd
  · exact nativeLocalRow658 B hm kd
  · exact nativeLocalRow659 B hm kd
  · exact nativeLocalRow660 B hm kd
  · exact nativeLocalRow661 B hm kd
  · exact nativeLocalRow662 B hm kd
  · exact nativeLocalRow663 B hm kd
  · exact nativeLocalRow664 B hm kd
  · exact nativeLocalRow665 B hm kd
  · exact nativeLocalRow666 B hm kd
  · exact nativeLocalRow667 B hm kd
  · exact nativeLocalRow668 B hm kd
  · exact nativeLocalRow669 B hm kd
  · exact nativeLocalRow670 B hm kd
  · exact nativeLocalRow671 B hm kd

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3RowBlock23

-- merged module BetaKernelPositiveModel3RowBlock27
section Merged_BetaKernelPositiveModel3RowBlock27
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000
attribute [local irreducible] actual positiveBeta3.Holds
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem nativeRowBlock24 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 672 ≤ i) (hi : i < 700) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow672 B hm kd
  · exact nativeLocalRow673 B hm kd
  · exact nativeLocalRow674 B hm kd
  · exact nativeLocalRow675 B hm kd
  · exact nativeLocalRow676 B hm kd
  · exact nativeLocalRow677 B hm kd
  · exact nativeLocalRow678 B hm kd
  · exact nativeLocalRow679 B hm kd
  · exact nativeLocalRow680 B hm kd
  · exact nativeLocalRow681 B hm kd
  · exact nativeLocalRow682 B hm kd
  · exact nativeLocalRow683 B hm kd
  · exact nativeLocalRow684 B hm kd
  · exact nativeLocalRow685 B hm kd
  · exact nativeLocalRow686 B hm kd
  · exact nativeLocalRow687 B hm kd
  · exact nativeLocalRow688 B hm kd
  · exact nativeLocalRow689 B hm kd
  · exact nativeLocalRow690 B hm kd
  · exact nativeLocalRow691 B hm kd
  · exact nativeLocalRow692 B hm kd
  · exact nativeLocalRow693 B hm kd
  · exact nativeLocalRow694 B hm kd
  · exact nativeLocalRow695 B hm kd
  · exact nativeLocalRow696 B hm kd
  · exact nativeLocalRow697 B hm kd
  · exact nativeLocalRow698 B hm kd
  · exact nativeLocalRow699 B hm kd

theorem nativeRowBlock25 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 700 ≤ i) (hi : i < 728) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeScalar700 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeLocalRow701 B hm kd
  · exact nativeLocalRow702 B hm kd
  · exact nativeLocalRow703 B hm kd
  · exact nativeLocalRow704 B hm kd
  · exact nativeLocalRow705 B hm kd
  · exact nativeLocalRow706 B hm kd
  · exact nativeLocalRow707 B hm kd
  · exact nativeLocalRow708 B hm kd
  · exact nativeLocalRow709 B hm kd
  · exact nativeLocalRow710 B hm kd
  · exact nativeLocalRow711 B hm kd
  · exact nativeLocalRow712 B hm kd
  · exact nativeLocalRow713 B hm kd
  · exact nativeLocalRow714 B hm kd
  · exact nativeLocalRow715 B hm kd
  · exact nativeLocalRow716 B hm kd
  · exact nativeLocalRow717 B hm kd
  · exact nativeLocalRow718 B hm kd
  · exact nativeLocalRow719 B hm kd
  · exact nativeLocalRow720 B hm kd
  · exact nativeLocalRow721 B hm kd
  · exact nativeLocalRow722 B hm kd
  · exact nativeLocalRow723 B hm kd
  · exact nativeLocalRow724 B hm kd
  · exact nativeLocalRow725 B hm kd
  · exact nativeLocalRow726 B hm kd
  · exact nativeLocalRow727 B hm kd

theorem nativeRowBlock26 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 728 ≤ i) (hi : i < 756) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow728 B hm kd
  · exact nativeLocalRow729 B hm kd
  · exact nativeLocalRow730 B hm kd
  · exact nativeLocalRow731 B hm kd
  · exact nativeLocalRow732 B hm kd
  · exact nativeLocalRow733 B hm kd
  · exact nativeLocalRow734 B hm kd
  · exact nativeLocalRow735 B hm kd
  · exact nativeLocalRow736 B hm kd
  · exact nativeLocalRow737 B hm kd
  · exact nativeLocalRow738 B hm kd
  · exact nativeLocalRow739 B hm kd
  · exact nativeLocalRow740 B hm kd
  · exact nativeLocalRow741 B hm kd
  · exact nativeLocalRow742 B hm kd
  · exact nativeLocalRow743 B hm kd
  · exact nativeLocalRow744 B hm kd
  · exact nativeLocalRow745 B hm kd
  · exact nativeLocalRow746 B hm kd
  · exact nativeLocalRow747 B hm kd
  · exact nativeLocalRow748 B hm kd
  · exact nativeLocalRow749 B hm kd
  · exact nativeLocalRow750 B hm kd
  · exact nativeLocalRow751 B hm kd
  · exact nativeLocalRow752 B hm kd
  · exact nativeLocalRow753 B hm kd
  · exact nativeLocalRow754 B hm kd
  · exact nativeLocalRow755 B hm kd

theorem nativeRowBlock27 {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) (i : ℕ) (lo : 756 ≤ i) (hi : i < 764) :
    positiveBeta3.Holds (actual B hm (mkKerD45KData S p0 m21)) i := by
  let kd := mkKerD45KData S p0 m21
  have tableRows := realizeB_at S kd window
  interval_cases i
  · exact nativeLocalRow756 B hm kd
  · exact nativeLocalRow757 B hm kd
  · exact nativeLocalRow758 B hm kd
  · exact nativeLocalRow759 B hm kd
  · exact nativeWide760 B hm kd cap primitive
  · exact nativeWide761 B hm kd cap primitive
  · exact nativeScalar762 B hm p0 m21 tangent alphabet taxCap affineFail forced
  · exact nativeScalar763 B hm p0 m21 tangent alphabet taxCap affineFail forced

end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3RowBlock27

-- merged module BetaKernelPositiveModel3Connected
section Merged_BetaKernelPositiveModel3Connected
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3
open Polynomial B6401Params B6402HardFactor B6407Table4Common B6407Table4K
open B6407NativePlace B6407NativeLabelAssembly BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 5200000
set_option maxRecDepth 10000
attribute [local irreducible] actual positiveBeta3.Holds
local notation "Fld" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

theorem native_infeasible {D : KerD45Data} {S : KerD45Syzygy D} {p q r : Fld[X]}
    {data : NativeFlatBetaData S p q r} (B : PositiveLedger data) (hm : B.mode=3)
    (window : Window D) (p0 : S.P0=0) (m21 : S.M21≠0)
    (cap : ∀ i,D.k i≤3)
    (primitive : ∀ i,D.k i=3 → D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    (tangent : 6*(D.n0:ℤ)+3*((D.n1:ℤ)-J0Ledger.finiteOneCount D)≤23699)
    (alphabet : (J0Ledger.finiteOneCount D:ℤ)+2*J0Ledger.exceptionalCount D+6*D.n3≤65399)
    (taxCap : 27*(J0Ledger.taxDegree D:ℤ)≤ -3984642+25*j0Weight D+42*D.n0+16*D.n1-16*D.n3+16*J0Ledger.exceptionalCount D+16*J0Ledger.finiteOneCount D)
    (affineFail : B6407BetaMarked.J20000.affineMargin (j0Weight D) D.n0 D.n1 D.n3 (J0Ledger.exceptionalCount D) (J0Ledger.finiteOneCount D) (J0Ledger.taxDegree D)≤0)
    (forced : D.a3=D.n3) : False := by
  let kd := mkKerD45KData S p0 m21
  apply positiveBeta3.infeasible (actual B hm kd) (actual_zero B hm kd)
  intro i hi
  have bound : i < 764 := by simpa [positiveBeta3.active,positiveBeta3.activeall] using hi
  by_cases hx0 : i < 28
  · exact nativeRowBlock0 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx0
  by_cases hx1 : i < 56
  · exact nativeRowBlock1 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx1
  by_cases hx2 : i < 84
  · exact nativeRowBlock2 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx2
  by_cases hx3 : i < 112
  · exact nativeRowBlock3 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx3
  by_cases hx4 : i < 140
  · exact nativeRowBlock4 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx4
  by_cases hx5 : i < 168
  · exact nativeRowBlock5 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx5
  by_cases hx6 : i < 196
  · exact nativeRowBlock6 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx6
  by_cases hx7 : i < 224
  · exact nativeRowBlock7 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx7
  by_cases hx8 : i < 252
  · exact nativeRowBlock8 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx8
  by_cases hx9 : i < 280
  · exact nativeRowBlock9 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx9
  by_cases hx10 : i < 308
  · exact nativeRowBlock10 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx10
  by_cases hx11 : i < 336
  · exact nativeRowBlock11 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx11
  by_cases hx12 : i < 364
  · exact nativeRowBlock12 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx12
  by_cases hx13 : i < 392
  · exact nativeRowBlock13 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx13
  by_cases hx14 : i < 420
  · exact nativeRowBlock14 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx14
  by_cases hx15 : i < 448
  · exact nativeRowBlock15 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx15
  by_cases hx16 : i < 476
  · exact nativeRowBlock16 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx16
  by_cases hx17 : i < 504
  · exact nativeRowBlock17 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx17
  by_cases hx18 : i < 532
  · exact nativeRowBlock18 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx18
  by_cases hx19 : i < 560
  · exact nativeRowBlock19 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx19
  by_cases hx20 : i < 588
  · exact nativeRowBlock20 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx20
  by_cases hx21 : i < 616
  · exact nativeRowBlock21 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx21
  by_cases hx22 : i < 644
  · exact nativeRowBlock22 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx22
  by_cases hx23 : i < 672
  · exact nativeRowBlock23 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx23
  by_cases hx24 : i < 700
  · exact nativeRowBlock24 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx24
  by_cases hx25 : i < 728
  · exact nativeRowBlock25 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx25
  by_cases hx26 : i < 756
  · exact nativeRowBlock26 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) hx26
  exact nativeRowBlock27 B hm window p0 m21 cap primitive tangent alphabet taxCap affineFail forced i (by omega) bound
end ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes.PositivePoint3

end Merged_BetaKernelPositiveModel3Connected
