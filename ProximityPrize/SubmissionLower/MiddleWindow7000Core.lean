import ProximityPrize.SubmissionLower.Cascade26A
import ProximityPrize.SubmissionLower.MasterBridge7000

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

/-!
# Middle Window Assembly (`[1641, 3353]`) for KoalaBear `70.11` Bits

Instantiates `MiddleBanks7000.middle_banks_7000` across the ten middle windows
`win0`..`win9` covering every overhead `1641 ≤ M.overhead ≤ 3353`, strips static
content from the two-pole donors `(H0, H1)` via `FloorBeforeFrob7000.stripStaticContent5`,
covers the static and moving caps of the second donor by finite inequalities, and
exports `middle_window_3215 : IsolatedJet22JSpec → MiddleWindow3215`.
-/

namespace Koala7000.MiddleWindow7000

open Koala7000.Protocol
open Koala7000.MiddleBanks (WindowCert MiddleBanksData middle_banks_7000 win win0 win1 win2 win3 win4 win5 win6 win7 win8 win9)
open Koala7000.Bezout3Cap
open Koala7000.StaticDiff (IsZFree zCoeff T7000 b7000 hasCap3_mono)
open Koala7000.StaticSurface
open Koala7000.FloorBeforeFrob
open Koala7000.Cascade26A
open Koala7000.IsolatedJet22J
open Koala7000.Closing
open Koala6971.Order2 (Source2 evalAt2 sourceHasse2)

noncomputable section

abbrev K := K1.K
abbrev L := K1_14.L

/-- Pure-`Nat` verifier for one certificate box: checks static-weight bounds `< p7000`,
all 10-stage ladder guards (`ladderGuardsBool`), and `ladderBoundNat ≤ midBudget7000`. -/
def boxCertOK (W : WindowCert) (C0 C1 C0_stat C1_stat : Cap3)
    (B0 g0 B1 g1 : ℕ) (selfCascade : Bool) : Bool :=
  decide (W.h0.S * T7000 + 2 * W.hi * (W.h0.D + W.h0.w) ≤ p7000) &&
  decide (W.h1.S * T7000 + 2 * W.hi * (W.h1.D + W.h1.w) ≤ p7000) &&
  ladderGuardsBool W.hi W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 &&
  decide (ladderBoundNat (b7000 + W.hi) W.ones C0 C1 C0_stat C1_stat B0 g0 B1 g1 selfCascade ≤ midBudget7000)


/-- Static and moving caps for the second donor, with both admissible applications of
the ladder. The first child uses the two different donors. The second reuses the
second donor and accounts for its static contribution only once. -/
def CoverAt (W : WindowCert) (S H : Cap3) : Prop :=
  ∃ s m : Cap3, leCap3 S s ∧ leCap3 H m ∧
    (boxCertOK W (W.h0.D, W.h0.t, W.h0.u) m (W.h0.D, W.h0.t, W.h0.u) s
       W.h0.A W.h0.g W.h1.A W.h1.g false = true ∨
     boxCertOK W m m s s W.h1.A W.h1.g W.h1.A W.h1.g true = true)

end

end Koala7000.MiddleWindow7000
