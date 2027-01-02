import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.TEdgeLedger70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
def fms(x:ℕ→ℚ)(z db a dt cash:ℚ):Prop:=
 uwU x z db a dt cash\/edg x z db a dt\/up6 x db a cash
def uoJ{D:kA}{s:pX D}{p q:K[X]}{R T:E}
   (A:CQ s p q R T)
   (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
   (r:K[X]):Prop:=
 ∀ (jS OY T₀:K[X]),T₀≠0->jS≠0->OY≠0 ->
  (∀ data:A.OR B r,um0 data jS OY T₀) ->
  fms (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ)
   jS.natDegree OY.natDegree T₀.natDegree (ujD D jS OY)
