import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def MoveBill69 (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
 LLBill69 x z db dp dt cash ∨ RatioBill69 x z db dp dt ∨ EdgeBill70 x db dp cash
def Bypass69 {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r:K[X]) : Prop :=
 ∀ (cut pole T₀:K[X]), T₀≠0 → cut≠0 → pole≠0 →
  (∀ data:A.TerminalData B r,TSupport51 data cut pole T₀) →
  MoveBill69 (terminalCoordinates A B r)
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
    cut.natDegree pole.natDegree T₀.natDegree (rebate49 D cut pole)
end ProximityPrize.SubmissionBinaryLower.T60
