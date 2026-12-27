import ProximityPrize.SubmissionBinaryLower.CompanionFourM63
import ProximityPrize.SubmissionBinaryLower.Bypass69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)

noncomputable section

/-- Only copies after the first are charged. -/
def poleBoost72 (t:K[X]):ℕ :=
 50*(t.natDegree-(t.map jK).roots.toFinset.card)
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def FastF73 {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r:K[X]) : Prop :=
 ∀ (cut pole T₀:K[X]), T₀≠0 → cut≠0 → pole≠0 →
  (∀ data:A.TerminalData B r,TSupport51 data cut pole T₀) →
  (let x:=terminalCoordinates A B r
   Point39.WitnessSp73 .f 128 cut.natDegree pole.natDegree (rebate49 D cut pole) T₀.natDegree
    (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)
    (x 8-((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) (poleBoost72 T₀) (x 23))
def FastRoute73 {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r:K[X]) : Prop :=
 wall1RowI (terminalCoordinates A B r) ∧ lossE (terminalCoordinates A B r) ∧ FastF73 A B r
end ProximityPrize.SubmissionBinaryLower.T60
