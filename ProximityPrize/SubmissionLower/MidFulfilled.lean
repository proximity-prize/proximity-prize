import ProximityPrize.SubmissionLower.EntryNarrowFinish
import ProximityPrize.SubmissionLower.EntryJointSeal
import ProximityPrize.SubmissionLower.MidHeaviest

set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open ProximityPrize.Benchmark Aster71 Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Aster71.Census Aster71.Raw Aster71.Tests Aster71.Contact Aster71.Layers
open Aster71.Contact.Entry Banner Aster71.Bevel MvPolynomial
open scoped Classical
local notation "baseK" => AlgebraicClosure K
local notation "extK" => FractionRing (Polynomial baseK)
local notation "embedK" => algebraMap K baseK
variable {f : Family} {D : Polynomial baseK} {S : Axis baseK}
theorem MidLayer.resolved (h : MidLayer f D S) (paths : Entry.Trail.Complete)
    (limit : MidLayer.PrincipalLimit f D S) : False := by
  let _ : CharP baseK 2130706433 := charP_of_injective_ringHom (algebraMap K baseK).injective 2130706433
  let _ : CharP extK 2130706433 :=
    charP_of_injective_ringHom (lifted extK (F:=baseK)).injective 2130706433
  let _ : Infinite extK := Infinite.of_injective (algebraMap (Polynomial baseK) extK)
    (IsFractionRing.injective ..)
  obtain ⟨F,H,seed,lead⟩ := h.opening
  obtain ⟨J,W,a,hb,hu,branch,largest⟩ :=
    lead.find_small h.table.some h.fits seed h.count Entry.Eligible Entry.Auto.all_paid
  exact a.small_resolved_of h.table.some h.fits h.track h.lower h.upper (h.stock limit)
    h.count seed hb hu branch largest paths

end Aster71.Swell
end
