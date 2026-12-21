import ProximityPrize.SubmissionLower.Cases7049
import ProximityPrize.SubmissionLower.Routes7049B1481R0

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
namespace Bank1481
theorem panel : Panel W0 := by
  refine ⟨Route0.paid,?_⟩
  intro h
  refine ⟨5,28,0,by decide +kernel,?_,?_⟩
  · apply all_difficult
    · exact fun he => False.elim ((by decide : ¬edge 1 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 2 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 3 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 4 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 5 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 6 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 7 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 8 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 5 3 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 6 3 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 7 3 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 8 3 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 9 3 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 10 3 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 11 3 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 9 4 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 10 4 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 11 4 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 12 4 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 13 4 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 9 4 2 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 10 4 2 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 11 4 2 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 12 4 2 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 13 4 2 < W0.hi) he)
  · intro he
    exact False.elim ((by decide : ¬2340 < W0.hi) he)
end Bank1481

end Koala7049
