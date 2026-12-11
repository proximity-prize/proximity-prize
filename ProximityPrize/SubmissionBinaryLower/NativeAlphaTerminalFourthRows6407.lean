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

noncomputable def terminalInactiveOrder (data : A.TerminalData B r) (z : L) : ℤ :=
  ord z (ext (A.terminalV B))+ord z (ext data.S)+ord z (ext (A.terminalY B))+
    4*max 0 (-ord z (ext (A.terminalV B)))+4*squarePolarAllowance D z

structure TerminalFourthPlaceRows (data : A.TerminalData B r) : Prop where
  denominator : ∀ z : L, 2*max 0 (-ord z (ext (A.terminalV B)))-2*ord z (ext (A.terminalD B))+
    ord z (ext (terminalCost s p q r))≤6*squarePolarAllowance D z-orderOneCredit D z-5*alphaThreeCredit D z
  active_root : ∀ z : L, 0<terminalExcess A B z → 0<ord z (ext (planeMap (A.secondG B)))
  combined : ∀ z : L,
    8*max 0 (-ord z (ext (A.terminalV B)))-
      ((8*(if 0<terminalExcess A B z then (terminalContactOrder data z).toNat/4
           else (terminalInactiveOrder data z).toNat/4):ℕ):ℤ)≤
    12*ord z (ext (A.terminalD B))-2*ord z (ext (planeMap (A.secondG B)))-
      3*ord z (ext (terminalCost s p q r))+19*squarePolarAllowance D z-
      4*orderOneCredit D z-23*alphaThreeCredit D z

end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table
