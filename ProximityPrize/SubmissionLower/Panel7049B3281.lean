import ProximityPrize.SubmissionLower.Cases7049
import ProximityPrize.SubmissionLower.Routes7049B3281R0
import ProximityPrize.SubmissionLower.Routes7049B3281R1
import ProximityPrize.SubmissionLower.LiftTariff7049B3281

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
namespace Bank3281
private theorem sharp1 : Sharp (fitWindow W0 0 0 6) 40 6 2 1 1063000000000000 := by decide +kernel
private theorem sharp1b : Sharp (fitWindow W0 0 0 6) 40 8 2 1 1350000000000000 := by decide +kernel
private theorem sharp2 : Sharp (fitWindow W0 0 0 6) 40 8 3 1 2123000000000000 := by decide +kernel
private theorem sharp3 : Sharp (fitWindow W0 0 0 6) 40 11 3 1 2783000000000000 := by decide +kernel
private theorem sharp4 : Sharp (fitWindow W0 0 0 6) 40 11 4 2 4291000000000000 := by decide +kernel
private theorem sharp5 : Sharp (fitWindow W0 0 0 6) 40 13 4 2 4937000000000000 := by decide +kernel
theorem panel : Panel W0 := by
  refine ⟨Route0.paid,?_⟩
  intro h
  refine ⟨6,40,24840000000000000,by decide +kernel,?_,?_⟩
  · apply all_difficult
    · exact fun he => False.elim ((by decide : ¬edge 1 2 1 < W0.hi) he)
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_6_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_6_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_6_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_6_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_6_2 Route1.paid
    · intro _
      exact permit_of (v := Route1b.v) (by unfold leClass4 leCap4; decide +kernel) sharp1b band3281_8_2 Route1b.paid
    · intro _
      exact permit_of (v := Route1b.v) (by unfold leClass4 leCap4; decide +kernel) sharp1b band3281_8_2 Route1b.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_8_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_8_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_8_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_8_3 Route2.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_11_3 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_11_3 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_11_3 Route3.paid
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band3281_11_4 Route4.paid
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band3281_11_4 Route4.paid
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band3281_11_4 Route4.paid
    · intro _
      exact permit_of (v := Route5.v) (by unfold leClass4 leCap4; decide +kernel) sharp5 band3281_13_4 Route5.paid
    · intro _
      exact permit_of (v := Route5.v) (by unfold leClass4 leCap4; decide +kernel) sharp5 band3281_13_4 Route5.paid
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band3281_11_4 Route4.paid
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band3281_11_4 Route4.paid
    · intro _
      exact permit_of (v := Route4.v) (by unfold leClass4 leCap4; decide +kernel) sharp4 band3281_11_4 Route4.paid
    · intro _
      exact permit_of (v := Route5.v) (by unfold leClass4 leCap4; decide +kernel) sharp5 band3281_13_4 Route5.paid
    · intro _
      exact permit_of (v := Route5.v) (by unfold leClass4 leCap4; decide +kernel) sharp5 band3281_13_4 Route5.paid
  · intro he
    exact ⟨Route4.v,60891000000000000,by unfold leClass4 leCap4;decide,by decide +kernel,Route4.paid⟩
end Bank3281

end Koala7049
