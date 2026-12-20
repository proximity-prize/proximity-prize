import ProximityPrize.SubmissionLower.Cases7049
import ProximityPrize.SubmissionLower.Routes7049B3430R0
import ProximityPrize.SubmissionLower.Routes7049B3430R1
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
namespace Bank3430
private theorem sharp1 : Sharp (fitWindow W0 0 0 6) 40 8 2 1 1500000000000000 := by decide +kernel
private theorem sharp2 : Sharp (fitWindow W0 0 0 6) 40 11 3 1 3100000000000000 := by decide +kernel
private theorem sharp3 : Sharp (fitWindow W0 0 0 6) 40 13 4 2 5100000000000000 := by decide +kernel
theorem panel : Panel W0 := by
  refine ⟨Route0.paid,?_⟩
  intro h
  refine ⟨6,40,23840000000000000,by decide +kernel,?_,?_⟩
  · apply all_difficult
    · exact fun he => False.elim ((by decide : ¬edge 1 2 1 < W0.hi) he)
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route1.v) (by unfold leClass4 leCap4; decide +kernel) sharp1 band3281_8_2 Route1.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_11_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_11_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_11_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_11_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_11_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_11_3 Route2.paid
    · intro _
      exact permit_of (v := Route2.v) (by unfold leClass4 leCap4; decide +kernel) sharp2 band3281_11_3 Route2.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
    · intro _
      exact permit_of (v := Route3.v) (by unfold leClass4 leCap4; decide +kernel) sharp3 band3281_13_4 Route3.paid
  · intro he
    exact ⟨Route3.v,64730000000000000,by unfold leClass4 leCap4;decide,by decide +kernel,Route3.paid⟩
end Bank3430

end Koala7049
