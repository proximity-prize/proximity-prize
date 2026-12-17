import ProximityPrize.SubmissionBinaryLower.FourthABHigh48
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
open Family47 B6430Wall1R
namespace AbForce48
noncomputable section
set_option maxHeartbeats 2600000
variable {s:KerD45Syzygy D} {t:K[X]}

open B6407Prefix.Sphere47

theorem loc_coprime (g:K[X]) (A:Finset I) (hn:∀i∈A,g.eval (BinaryIRSProfile.domain i)≠0):
    IsCoprime g (loc A):=by
  apply IsCoprime.prod_right
  intro i hi
  let x:=BinaryIRSProfile.domain i
  have n:g.eval x≠0:=hn i hi
  refine ⟨C (g.eval x)⁻¹,-C (g.eval x)⁻¹*(g /ₘ (X-C x)),?_⟩
  have e:=modByMonic_add_div g (X-C x)
  rw [modByMonic_X_sub_C_eq_C_eval] at e
  change C (g.eval x)⁻¹*g+ -C (g.eval x)⁻¹*(g /ₘ (X-C x))*(X-C x)=1
  calc
    _=C (g.eval x)⁻¹*C (g.eval x):=by linear_combination -C (g.eval x)⁻¹*e
    _=1:=by rw [←map_mul,inv_mul_cancel₀ n,map_one]

end
end AbForce48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
