import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def uAYz (x:ℕ->ℚ) (z db dp dt cash:ℚ) : Prop :=
 uwU x z db dp dt cash \/ uARB x z db dp dt \/ up6 x db dp cash dt
def uoJ {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r:K[X]) : Prop :=
 ∀ (cut pole T₀:K[X]), T₀≠0 -> cut≠0 -> pole≠0 ->
  (∀ data:A.TerminalData B r,um0 data cut pole T₀) ->
  uAYz (terminalCoordinates A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ)
    cut.natDegree pole.natDegree T₀.natDegree (ujD D cut pole)
end ProximityPrize.SubmissionBinaryLower.T60
