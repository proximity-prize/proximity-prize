import ProximityPrize.SubmissionLower.Cases7049
import ProximityPrize.SubmissionLower.Routes7049B2901R0
import ProximityPrize.SubmissionLower.Routes7049B2901R1
import ProximityPrize.SubmissionLower.Routes7049B2901R2
import ProximityPrize.SubmissionLower.LiftTariff7049B2901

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
namespace Bank2901
private theorem sharp1 : Sharp (fitWindow W0 0 0 5) 42 8 2 1 1388000000000000 := by decide +kernel
private theorem sharp2 : Sharp (fitWindow W0 0 0 5) 42 8 3 1 2166000000000000 := by decide +kernel
private theorem sharp3 : Sharp (fitWindow W0 0 0 5) 42 11 3 1 2841000000000000 := by decide +kernel
private theorem sharp4 : Sharp (fitWindow W0 0 0 5) 42 12 4 2 4748000000000000 := by decide +kernel
theorem panel : Panel W0 := by
  refine ⟨Route0.paid,?_⟩
  intro h
  refine ⟨5,42,26728000000000000,by decide +kernel,?_,?_⟩
  · apply all_difficult
    · exact fun he => False.elim ((by decide : ¬edge 1 2 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 2 2 1 < W0.hi) he)
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band2901_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band2901_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band2901_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band2901_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band2901_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band2901_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band2901_8_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band2901_8_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band2901_8_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band2901_8_3 Route2.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band2901_11_3 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band2901_11_3 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band2901_11_3 Route3.paid
    · exact fun he => False.elim ((by decide : ¬edge 9 4 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 10 4 1 < W0.hi) he)
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band2901_12_4 Route4.paid
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band2901_12_4 Route4.paid
    · exact fun he => False.elim ((by decide : ¬edge 13 4 1 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 9 4 2 < W0.hi) he)
    · exact fun he => False.elim ((by decide : ¬edge 10 4 2 < W0.hi) he)
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band2901_12_4 Route4.paid
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band2901_12_4 Route4.paid
    · exact fun he => False.elim ((by decide : ¬edge 13 4 2 < W0.hi) he)
  · intro he
    exact ⟨Route4.v,68838000000000000,by unfold leClass4 leCap4;decide,by decide +kernel,Route4.paid⟩
end Bank2901

end Koala7049
