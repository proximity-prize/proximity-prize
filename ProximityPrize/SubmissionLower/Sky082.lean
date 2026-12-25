import ProximityPrize.SubmissionLower.QuartzPlans0
import ProximityPrize.SubmissionLower.QuartzPlans1
import ProximityPrize.SubmissionLower.QuartzPlans2
set_option autoImplicit false
set_option Elab.async true
/- QuartzRoundSet1 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem cover_ordinary {v : Profile} (hc : v.Condition) (hs : v.ordinary) : Covered v false := by
  by_contra h
  have hb := base v hc
  have ht := ordinary_row v hs
  have hx := Row.bounded hc
  rcases miss5 hc h with h5 | h5 | h5 | h5
  · rcases miss10 hc h with h10 | h10 | h10 | h10
    · rcases miss2 hc h with h2 | h2 | h2 | h2
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h5 1010747) (Row.mul hb.h7 731392))) (Row.sum (Row.mul ht 1300971) (Row.sum (Row.mul h10 9) (Row.mul h2 31)))) (by decide +kernel)
      · rcases miss20 hc h with h20 | h20 | h20 | h20
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1502653122) (Row.mul ht 1666666667))) (Row.sum (Row.mul h10 15848) (Row.sum (Row.mul h2 33125296) (Row.mul h20 22618)))) (by decide +kernel)
        · rcases miss12 hc h with h12 | h12 | h12 | h12
          · rcases miss7 hc h with h7 | h7 | h7 | h7
            · rcases miss4 hc h with h4 | h4 | h4 | h4
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 13667201) (Row.mul ht 16666667))) (Row.sum (Row.mul h20 265108) (Row.sum (Row.mul h4 104) (Row.mul h15 297)))) (by decide +kernel)
                · rcases miss21 hc h with h21 | h21 | h21 | h21
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1535057713) (Row.mul ht 1666666667))) (Row.sum (Row.mul h4 10824) (Row.sum (Row.mul h15 31302312) (Row.mul h21 32153)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1441138671) (Row.mul ht 1666666667))) (Row.sum (Row.mul h7 40422) (Row.sum (Row.mul h4 6975) (Row.mul h21 34174876)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h15 506) (Row.mul h21 25))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 297) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h15 273) (Row.mul h21 439))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h5 401726) (Row.mul ht 166667))) (Row.sum (Row.mul h20 22194) (Row.sum (Row.mul h7 4) (Row.mul h15 496)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul h2 51) (Row.mul h15 200)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 14412103) (Row.mul ht 16666667))) (Row.sum (Row.mul h10 39) (Row.sum (Row.mul h7 403) (Row.mul h4 521535)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h2 67) (Row.mul h4 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul ht 423) (Row.sum (Row.mul h2 539) (Row.mul h4 1000))) (by decide +kernel)
            · rcases miss33 hc h with h33 | h33 | h33 | h33
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 15459746) (Row.mul ht 16666667))) (Row.sum (Row.mul h10 176) (Row.sum (Row.mul h7 376249) (Row.mul h33 204)))) (by decide +kernel)
              · rcases miss32 hc h with h32 | h32 | h32 | h32
                · rcases miss56 hc h with h56 | h56 | h56 | h56
                  · rcases miss13 hc h with h13 | h13 | h13 | h13
                    · rcases miss14 hc h with h14 | h14 | h14 | h14
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1398303563) (Row.mul ht 1666666667))) (Row.sum (Row.mul h33 58678993) (Row.sum (Row.mul h13 12078) (Row.mul h14 28442)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1891593780) (Row.mul ht 1666666667))) (Row.sum (Row.mul h56 21282) (Row.sum (Row.mul h13 15739) (Row.mul h14 49141347)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 10000000) (Row.mul h5 4)) (Row.sum (Row.mul h7 582557) (Row.mul h14 14694))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul h2 99) (Row.mul h14 100)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1412068050) (Row.mul ht 1666666667))) (Row.sum (Row.mul h10 1689) (Row.sum (Row.mul h56 26968) (Row.mul h13 96325082)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h33 575) (Row.mul h13 9))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul h33 12) (Row.mul h13 25)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 15585305) (Row.mul ht 16666667))) (Row.sum (Row.mul h10 54) (Row.sum (Row.mul h32 260) (Row.mul h56 1082581)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h2 63) (Row.mul h56 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul h33 467) (Row.mul h56 500)) (by decide +kernel)
                · rcases miss31 hc h with h31 | h31 | h31 | h31
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1830322334) (Row.mul ht 1666666667))) (Row.sum (Row.mul h10 17336) (Row.sum (Row.mul h32 53930608) (Row.mul h31 24248)))) (by decide +kernel)
                  · rcases miss59 hc h with h59 | h59 | h59 | h59
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 21713971) (Row.mul ht 16666667))) (Row.sum (Row.mul h10 120) (Row.sum (Row.mul h31 925092) (Row.mul h59 197)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1492791892) (Row.mul ht 1666666667))) (Row.sum (Row.mul h10 15900) (Row.sum (Row.mul h12 30088) (Row.mul h59 52057320)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 34697113) (Row.mul ht 16666667))) (Row.sum (Row.mul h12 348) (Row.sum (Row.mul h31 2168374) (Row.mul h59 13212)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1000) (Row.mul h2 234)) (Row.sum (Row.mul h33 737) (Row.mul h59 937))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h32 506) (Row.mul h31 27))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul h33 275) (Row.sum (Row.mul h32 658) (Row.mul h31 1000))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 10000000) (Row.mul h5 5)) (Row.sum (Row.mul h7 690201) (Row.sum (Row.mul h33 1205) (Row.mul h32 46006)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul h2 250) (Row.mul h32 231)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h5 5803608) (Row.mul ht 1666667))) (Row.sum (Row.sum (Row.mul h5 31) (Row.mul h10 2)) (Row.sum (Row.mul h7 435633) (Row.mul h33 7342)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1000) (Row.mul ht 601)) (Row.sum (Row.mul h2 546) (Row.mul h33 719))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h2 71) (Row.mul h7 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h20 213) (Row.mul h7 229))) (by decide +kernel)
          · rcases miss54 hc h with h54 | h54 | h54 | h54
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h5 4021946598)) (Row.sum (Row.mul ht 1666666667) (Row.sum (Row.mul h12 308755151) (Row.mul h54 22804)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 13424594) (Row.mul hb.h12 9946))) (Row.sum (Row.mul ht 16666667) (Row.sum (Row.mul h5 226) (Row.mul h54 2481076)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 500) (Row.sum (Row.mul h2 45) (Row.mul h54 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 548) (Row.mul ht 295)) (Row.sum (Row.mul h2 31) (Row.mul h54 1000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h2 64) (Row.mul h12 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul h2 257) (Row.sum (Row.mul h20 524) (Row.mul h12 1000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h2 788) (Row.mul h20 25))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.mul h2 100) (Row.mul h20 87)) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 100000) (Row.mul hb.h7 56664)) (Row.sum (Row.mul h10 1) (Row.mul h2 50))) (by decide +kernel)
      · exact Row.reject hx (Row.mul h2 1) (by decide +kernel)
    · rcases miss54 hc h with h54 | h54 | h54 | h54
      · rcases miss56 hc h with h56 | h56 | h56 | h56
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h5 15361136)) (Row.sum (Row.mul ht 16666667) (Row.sum (Row.mul h10 1046499) (Row.mul h56 275)))) (by decide +kernel)
        · rcases miss12 hc h with h12 | h12 | h12 | h12
          · rcases miss31 hc h with h31 | h31 | h31 | h31
            · rcases miss8 hc h with h8 | h8 | h8 | h8
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1510338961) (Row.mul ht 1666666667))) (Row.sum (Row.mul h56 70203125) (Row.sum (Row.mul h31 9693) (Row.mul h8 27902)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h5 1920108663)) (Row.sum (Row.mul ht 1666666667) (Row.sum (Row.mul h31 29741) (Row.mul h8 157260411)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1809213344) (Row.mul ht 1666666667))) (Row.sum (Row.mul h56 147270860) (Row.sum (Row.mul h31 28142) (Row.mul h8 458443)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul h10 693) (Row.sum (Row.mul h56 207) (Row.mul h8 1000))) (by decide +kernel)
            · rcases miss51 hc h with h51 | h51 | h51 | h51
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 1150330053) (Row.mul ht 1666666667))) (Row.sum (Row.mul h12 3673) (Row.sum (Row.mul h31 205303311) (Row.mul h51 24855)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 5103849741) (Row.mul ht 1666666667))) (Row.sum (Row.mul h12 34759) (Row.sum (Row.mul h31 143767967) (Row.mul h51 65913773)))) (by decide +kernel)
              · exact Row.reject hx (Row.mul h51 1) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul h10 1000) (Row.sum (Row.mul h31 81) (Row.mul h51 585))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 10000000) (Row.mul h5 2)) (Row.sum (Row.mul h56 583860) (Row.mul h31 27253))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul h10 23) (Row.sum (Row.mul h56 189) (Row.mul h31 200))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h5 4021946598)) (Row.sum (Row.mul ht 1666666667) (Row.sum (Row.mul h54 22804) (Row.mul h12 308755151)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h10 491) (Row.mul h12 9))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul h56 249) (Row.mul h12 250)) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 500000) (Row.mul h5 1)) (Row.sum (Row.mul h10 24203) (Row.mul h56 282))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h10 224) (Row.mul h56 143))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 13424594) (Row.mul hb.h12 9946))) (Row.sum (Row.mul ht 16666667) (Row.sum (Row.mul h5 226) (Row.mul h54 2481076)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h10 655) (Row.mul h54 11))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.mul hb.h5 278) (Row.sum (Row.mul h10 139) (Row.mul h54 500))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000) (Row.mul hb.h5 11111)) (Row.sum (Row.mul hb.h6 11111) (Row.sum (Row.mul hb.h7 33333) (Row.mul h10 5)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.mul hb.h5 1) (Row.mul h10 1)) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h5 21644) (Row.mul hb.h9 108767))) (Row.sum (Row.mul hb.h12 328) (Row.sum (Row.mul ht 21644) (Row.mul h5 21644)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000) (Row.sum (Row.mul hb.h5 3447) (Row.mul hb.h6 5819))) (Row.sum (Row.mul hb.h7 15085) (Row.sum (Row.mul hb.h8 791) (Row.mul h5 2)))) (by decide +kernel)
  · exact Row.reject hx (Row.mul h5 1) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
set_option autoImplicit false
set_option Elab.async true
/- QuartzRoundSet1 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
theorem cover_balanced {v : Profile} (hc : v.Condition) (hs : v.balanced) : Covered v false := by
  by_contra h
  have hb := base v hc
  have ht := balanced_row v hs
  have hx := Row.bounded hc
  rcases miss12 hc h with h12 | h12 | h12 | h12
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 3858919) (Row.mul hb.h9 84723)) (Row.sum (Row.mul ht 10000000) (Row.mul h12 124))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.mul hb.h5 84202)) (Row.sum (Row.mul hb.h12 735) (Row.sum (Row.mul ht 500000) (Row.mul h12 8420)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 3109) (Row.mul hb.h6 3557)) (Row.sum (Row.mul hb.h7 10000) (Row.sum (Row.mul ht 224) (Row.mul h12 3)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000) (Row.mul hb.h10 361)) (Row.sum (Row.mul ht 320) (Row.mul h12 27))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
