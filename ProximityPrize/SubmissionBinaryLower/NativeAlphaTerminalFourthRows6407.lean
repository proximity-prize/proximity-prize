import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalFourthErrors6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalHighDegrees6407
import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSFinite6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 5800

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
local notation "ι" => algebraMap L[X] EL

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def terminalExcess (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (z : L) : ℤ :=
  ord z (ext (planeMap (A.secondG B)))-3*ord z (ext (A.terminalD B))

noncomputable def terminalContactOrder (data : A.TerminalData B r) (z : L) : ℤ :=
  4*max 0 (-ord z (ext (A.terminalV B)))+4*squarePolarAllowance D z+
    min (ord z (ext data.fourthErrA)) (ord z (ext data.fourthErrB))

structure TerminalFourthPlaceRows (data : A.TerminalData B r) : Prop where
  denominator : ∀ z : L, 2*max 0 (-ord z (ext (A.terminalV B)))-2*ord z (ext (A.terminalD B))+
    ord z (ext (terminalCost s p q r))≤6*squarePolarAllowance D z-orderOneCredit D z-5*alphaThreeCredit D z
  active_root : ∀ z : L, 0<terminalExcess A B z → 0<ord z (ext (planeMap (A.secondG B)))
  combined : ∀ z : L,
    4*max 0 (-ord z (ext (A.terminalV B)))-
      ((4*(if 0<terminalExcess A B z then (terminalContactOrder data z).toNat/4 else 0):ℕ):ℤ)≤
    7*ord z (ext (A.terminalD B))-ord z (ext (planeMap (A.secondG B)))-
      2*ord z (ext (terminalCost s p q r))+12*squarePolarAllowance D z-
      2*orderOneCredit D z-10*alphaThreeCredit D z
  combined_zz : ∀ z : L,
    4*max 0 (-ord z (ext (A.terminalV B)))-
      ((4*(if 0<terminalExcess A B z then (terminalContactOrder data z).toNat/4 else 0):ℕ):ℤ)≤
    7*ord z (ext (A.terminalD B))-ord z (ext (planeMap (A.secondG B)))-
      2*ord z (ext (terminalCost s p q r))+3*ord z (ext (A.terminalY B))+
      12*squarePolarAllowance D z-2*orderOneCredit D z-13*alphaThreeCredit D z

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
