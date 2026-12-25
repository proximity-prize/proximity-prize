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
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 618190) (Row.mul hb.h5 1010747))) (Row.sum (Row.sum (Row.mul hb.h7 731392) (Row.mul ht 1300971)) (Row.sum (Row.mul h10 9) (Row.mul h2 31)))) (by decide +kernel)
      · rcases miss20 hc h with h20 | h20 | h20 | h20
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 25527075) (Row.mul hb.h5 75132656))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h10 792)) (Row.sum (Row.mul h2 1656265) (Row.mul h20 1131)))) (by decide +kernel)
        · rcases miss12 hc h with h12 | h12 | h12 | h12
          · rcases miss7 hc h with h7 | h7 | h7 | h7
            · rcases miss4 hc h with h4 | h4 | h4 | h4
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2420430) (Row.mul hb.h5 6833601))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h20 132554)) (Row.sum (Row.mul h4 52) (Row.mul h15 149)))) (by decide +kernel)
                · rcases miss21 hc h with h21 | h21 | h21 | h21
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 58070710) (Row.mul hb.h5 153505771))) (Row.sum (Row.sum (Row.mul ht 166666667) (Row.mul h4 1082)) (Row.sum (Row.mul h15 3130231) (Row.mul h21 3215)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 31537560) (Row.mul hb.h5 72056934))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h7 2021)) (Row.sum (Row.mul h4 349) (Row.mul h21 1708744)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 167) (Row.mul hb.h5 5000)) (Row.sum (Row.mul h15 253) (Row.mul h21 12))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 5) (Row.sum (Row.mul h15 3) (Row.mul h21 4)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000) (Row.sum (Row.mul hb.h3 32475) (Row.mul hb.h5 200863))) (Row.sum (Row.sum (Row.mul ht 83333) (Row.mul h20 11097)) (Row.sum (Row.mul h7 2) (Row.mul h15 248)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h15 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4636407) (Row.mul hb.h5 7206052))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 19)) (Row.sum (Row.mul h7 202) (Row.mul h4 260768)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 44) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h2 67) (Row.mul h4 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.sum (Row.mul hb.h4 10) (Row.mul hb.h5 2))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h2 1) (Row.mul h4 1)))) (by decide +kernel)
            · rcases miss33 hc h with h33 | h33 | h33 | h33
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 3587457) (Row.mul hb.h5 7729873))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 88)) (Row.sum (Row.mul h7 188125) (Row.mul h33 102)))) (by decide +kernel)
              · rcases miss32 hc h with h32 | h32 | h32 | h32
                · rcases miss56 hc h with h56 | h56 | h56 | h56
                  · rcases miss13 hc h with h13 | h13 | h13 | h13
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 358816880) (Row.mul hb.h5 771875368))) (Row.sum (Row.sum (Row.mul ht 833333333) (Row.mul h33 28331976)) (Row.sum (Row.mul h56 11019) (Row.mul h13 6255)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 55551707) (Row.mul hb.h5 70603403))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h10 84)) (Row.sum (Row.mul h56 1348) (Row.mul h13 4816254)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 389) (Row.mul hb.h5 10000)) (Row.sum (Row.mul h33 575) (Row.mul h13 9))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h5 1) (Row.sum (Row.mul ht 1) (Row.mul h13 1)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 1460096) (Row.mul hb.h5 3117061))) (Row.sum (Row.sum (Row.mul ht 3333333) (Row.mul h10 11)) (Row.sum (Row.mul h32 52) (Row.mul h56 216516)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 43) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h2 63) (Row.mul h56 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul hb.h5 3) (Row.sum (Row.mul h33 3) (Row.mul h56 4)))) (by decide +kernel)
                · rcases miss31 hc h with h31 | h31 | h31 | h31
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 16737659) (Row.mul hb.h5 36606447))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h10 347)) (Row.sum (Row.mul h32 1078612) (Row.mul h31 485)))) (by decide +kernel)
                  · rcases miss59 hc h with h59 | h59 | h59 | h59
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 3822181) (Row.mul hb.h5 10856986))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 60)) (Row.sum (Row.mul h31 462546) (Row.mul h59 98)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 8547114) (Row.mul hb.h5 14927919))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h10 159)) (Row.sum (Row.mul h12 301) (Row.mul h59 520573)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 3991958) (Row.mul hb.h5 17348557))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h12 174)) (Row.sum (Row.mul h31 1084187) (Row.mul h59 6606)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 8) (Row.mul hb.h5 4))) (Row.sum (Row.mul h2 1) (Row.sum (Row.mul h33 2) (Row.mul h59 2)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 68) (Row.mul hb.h5 2000)) (Row.sum (Row.mul h32 101) (Row.mul h31 5))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 5)) (Row.sum (Row.mul h33 2) (Row.sum (Row.mul h32 4) (Row.mul h31 7)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 186809) (Row.sum (Row.mul hb.h5 2000000) (Row.mul h5 1))) (Row.sum (Row.mul h7 138040) (Row.sum (Row.mul h33 241) (Row.mul h32 9201)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h2 3) (Row.mul h32 3))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.mul hb.h3 2478961)) (Row.sum (Row.mul hb.h5 11607216) (Row.mul ht 3333333))) (Row.sum (Row.sum (Row.mul h5 63) (Row.mul h10 3)) (Row.sum (Row.mul h7 871267) (Row.mul h33 14683)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 4) (Row.mul hb.h5 8))) (Row.sum (Row.mul ht 4) (Row.sum (Row.mul h2 2) (Row.mul h33 3)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 24) (Row.mul hb.h5 500)) (Row.sum (Row.mul h2 35) (Row.mul h7 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h20 1) (Row.mul h7 1))) (by decide +kernel)
          · rcases miss54 hc h with h54 | h54 | h54 | h54
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 184286200) (Row.mul hb.h5 804389320))) (Row.sum (Row.mul ht 333333333) (Row.sum (Row.mul h12 61751030) (Row.mul h54 4561)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 1779580) (Row.mul hb.h5 2684919))) (Row.sum (Row.sum (Row.mul hb.h12 1989) (Row.mul ht 3333333)) (Row.sum (Row.mul h5 45) (Row.mul h54 496215)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 36) (Row.mul hb.h5 500)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h2 45) (Row.mul h54 1)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 20) (Row.mul hb.h4 20)) (Row.sum (Row.mul hb.h5 14) (Row.mul h54 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 21) (Row.mul hb.h5 500)) (Row.sum (Row.mul h2 32) (Row.mul h12 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h5 3))) (Row.sum (Row.sum (Row.mul ht 2) (Row.mul h2 1)) (Row.sum (Row.mul h20 7) (Row.mul h12 10)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 106601) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h2 157680) (Row.mul h20 5022)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h5 4)) (Row.sum (Row.mul h2 5) (Row.mul h20 4))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 48042) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 56664) (Row.sum (Row.mul h10 1) (Row.mul h2 50)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 1)) (Row.sum (Row.mul hb.h15 10) (Row.sum (Row.mul ht 2) (Row.mul h2 1)))) (by decide +kernel)
    · rcases miss54 hc h with h54 | h54 | h54 | h54
      · rcases miss56 hc h with h56 | h56 | h56 | h56
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 2282205) (Row.mul hb.h5 3072227))) (Row.sum (Row.mul ht 3333333) (Row.sum (Row.mul h10 209300) (Row.mul h56 55)))) (by decide +kernel)
        · rcases miss12 hc h with h12 | h12 | h12 | h12
          · rcases miss31 hc h with h31 | h31 | h31 | h31
            · rcases miss8 hc h with h8 | h8 | h8 | h8
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 157377275) (Row.mul hb.h5 302067792))) (Row.sum (Row.sum (Row.mul ht 333333333) (Row.mul h56 14040625)) (Row.sum (Row.mul h31 1939) (Row.mul h8 5580)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 20717704) (Row.mul hb.h5 38402173))) (Row.sum (Row.mul ht 33333333) (Row.sum (Row.mul h31 595) (Row.mul h8 3145208)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 14228546) (Row.mul hb.h5 36184267))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h56 2945417)) (Row.sum (Row.mul h31 563) (Row.mul h8 9169)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h11 3)) (Row.sum (Row.mul h10 3) (Row.sum (Row.mul h56 1) (Row.mul h8 5)))) (by decide +kernel)
            · rcases miss51 hc h with h51 | h51 | h51 | h51
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 78724193) (Row.mul hb.h5 115033005))) (Row.sum (Row.sum (Row.mul ht 166666667) (Row.mul h12 367)) (Row.sum (Row.mul h31 20530331) (Row.mul h51 2486)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 39676948) (Row.mul hb.h5 255192487))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h12 1738)) (Row.sum (Row.mul h31 7188398) (Row.mul h51 3295689)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 50) (Row.sum (Row.mul hb.h5 33) (Row.mul hb.h6 50))) (Row.sum (Row.mul hb.h15 37) (Row.sum (Row.mul h10 17) (Row.mul h51 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 7)) (Row.sum (Row.mul hb.h6 10) (Row.sum (Row.mul h10 3) (Row.mul h51 1)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 197361) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h56 291930) (Row.mul h31 13626)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.sum (Row.mul hb.h5 10) (Row.mul hb.h6 6))) (Row.sum (Row.mul h10 2) (Row.sum (Row.mul h56 3) (Row.mul h31 4)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 184286200) (Row.mul hb.h5 804389320))) (Row.sum (Row.mul ht 333333333) (Row.sum (Row.mul h54 4561) (Row.mul h12 61751030)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 147933) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h10 24313) (Row.mul h12 459)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2) (Row.mul hb.h3 3)) (Row.sum (Row.mul hb.h11 1) (Row.sum (Row.mul h56 5) (Row.mul h12 5)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 147264) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h10 24203) (Row.mul h56 282)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 7) (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 9))) (Row.sum (Row.mul hb.h11 3) (Row.sum (Row.mul h10 2) (Row.mul h56 1)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 1779580) (Row.mul hb.h5 2684919))) (Row.sum (Row.sum (Row.mul hb.h12 1989) (Row.mul ht 3333333)) (Row.sum (Row.mul h5 45) (Row.mul h54 496215)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 199270) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h10 32750) (Row.mul h54 561)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 20) (Row.mul hb.h4 20)) (Row.sum (Row.mul hb.h5 16) (Row.mul h54 1))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000) (Row.sum (Row.mul hb.h3 2348) (Row.mul hb.h4 126))) (Row.sum (Row.sum (Row.mul hb.h5 2222) (Row.mul hb.h6 2222)) (Row.sum (Row.mul hb.h7 6667) (Row.mul h10 1)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 13) (Row.mul hb.h4 13))) (Row.sum (Row.sum (Row.mul hb.h7 5) (Row.mul hb.h8 1)) (Row.sum (Row.mul hb.h15 1) (Row.mul h10 1)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000) (Row.sum (Row.mul hb.h3 46679) (Row.mul hb.h5 10822))) (Row.sum (Row.sum (Row.mul hb.h9 54384) (Row.mul hb.h12 164)) (Row.sum (Row.mul ht 10822) (Row.mul h5 10822)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000) (Row.sum (Row.mul hb.h3 4238) (Row.mul hb.h5 3447))) (Row.sum (Row.sum (Row.mul hb.h6 5819) (Row.mul hb.h7 15085)) (Row.sum (Row.mul hb.h8 791) (Row.mul h5 2)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 14) (Row.mul hb.h4 13))) (Row.sum (Row.sum (Row.mul hb.h7 3) (Row.mul hb.h8 1)) (Row.sum (Row.mul hb.h11 1) (Row.mul h5 1)))) (by decide +kernel)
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
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 75588) (Row.mul hb.h5 771784)) (Row.sum (Row.mul hb.h9 16945) (Row.sum (Row.mul ht 2000000) (Row.mul h12 25)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000) (Row.sum (Row.mul hb.h3 17001) (Row.mul hb.h5 16840))) (Row.sum (Row.mul hb.h12 147) (Row.sum (Row.mul ht 100000) (Row.mul h12 1684)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3109) (Row.sum (Row.mul hb.h5 3109) (Row.mul hb.h6 3557))) (Row.sum (Row.mul hb.h7 10000) (Row.sum (Row.mul ht 224) (Row.mul h12 3)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h4 9))) (Row.sum (Row.sum (Row.mul hb.h8 1) (Row.mul hb.h11 3)) (Row.sum (Row.mul ht 5) (Row.mul h12 1)))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
