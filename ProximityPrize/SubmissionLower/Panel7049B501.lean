import ProximityPrize.SubmissionLower.Cases7049
import ProximityPrize.SubmissionLower.Routes7049B501R0
import ProximityPrize.SubmissionLower.Routes7049B501R1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 28000
namespace Koala7049
open Koala7000.Plucker.Sliced
open Koala7000.MiddleBanks
open Koala7014.ReverseCheck Koala7014.Bezout4Cap Koala7014.CascadePair.Surface
open Koala7039 Koala7049.Facts
open Appendix Lift
namespace Bank501
theorem panel : Panel W0 := by
  refine ⟨(Plane.byW 40 Route0.paid (Plane.byD 119 Route1.paid (Plane.byW 52 Route2.paid (Plane.byD 152 Route3.paid Route4.paid)))),?_⟩
  intro h
  exact False.elim ((by decide : ¬1760 < W0.hi) h)
end Bank501

end Koala7049
