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
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 448845) (Row.mul hb.h5 1099106))) (Row.sum (Row.sum (Row.mul hb.h7 330182) (Row.mul ht 1501576)) (Row.sum (Row.mul h10 11) (Row.mul h2 29)))) (by decide +kernel)
      · rcases miss20 hc h with h20 | h20 | h20 | h20
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2623563) (Row.mul hb.h5 7002408))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 73)) (Row.sum (Row.mul h2 118573) (Row.mul h20 97)))) (by decide +kernel)
        · rcases miss12 hc h with h12 | h12 | h12 | h12
          · rcases miss7 hc h with h7 | h7 | h7 | h7
            · rcases miss4 hc h with h4 | h4 | h4 | h4
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2442832) (Row.mul hb.h5 6254263))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h20 88367)) (Row.sum (Row.mul h4 50) (Row.mul h15 128)))) (by decide +kernel)
                · rcases miss21 hc h with h21 | h21 | h21 | h21
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 5861453) (Row.mul hb.h5 13807992))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h4 105)) (Row.sum (Row.mul h15 210214) (Row.mul h21 274)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 1275896) (Row.mul hb.h5 2585369))) (Row.sum (Row.sum (Row.mul ht 3333333) (Row.mul h7 71)) (Row.sum (Row.mul h4 15) (Row.mul h21 42013)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 167) (Row.mul hb.h5 5000)) (Row.sum (Row.mul h15 253) (Row.mul h21 12))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 5) (Row.sum (Row.mul h15 3) (Row.mul h21 4)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 175182) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h20 265289) (Row.sum (Row.mul h7 1) (Row.mul h15 8433)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h15 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4335359) (Row.mul hb.h5 6778849))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 32)) (Row.sum (Row.mul h7 168) (Row.mul h4 190072)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 44) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h2 67) (Row.mul h4 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.sum (Row.mul hb.h4 10) (Row.mul hb.h5 2))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h2 1) (Row.mul h4 1)))) (by decide +kernel)
            · rcases miss33 hc h with h33 | h33 | h33 | h33
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 7262393) (Row.mul hb.h5 14615143))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h10 163)) (Row.sum (Row.mul h7 278536) (Row.mul h33 173)))) (by decide +kernel)
              · rcases miss32 hc h with h32 | h32 | h32 | h32
                · rcases miss56 hc h with h56 | h56 | h56 | h56
                  · rcases miss13 hc h with h13 | h13 | h13 | h13
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 36835818) (Row.mul hb.h5 74433136))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h33 2313148)) (Row.sum (Row.mul h56 901) (Row.mul h13 620)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 53945295) (Row.mul hb.h5 69718697))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h10 192)) (Row.sum (Row.mul h56 1096) (Row.mul h13 4266859)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 389) (Row.mul hb.h5 10000)) (Row.sum (Row.mul h33 575) (Row.mul h13 9))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h5 1) (Row.sum (Row.mul ht 1) (Row.mul h13 1)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 3754928) (Row.mul hb.h5 7433131))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 35)) (Row.sum (Row.mul h32 108) (Row.mul h56 462069)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 43) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h2 63) (Row.mul h56 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul hb.h5 3) (Row.sum (Row.mul h33 3) (Row.mul h56 4)))) (by decide +kernel)
                · rcases miss31 hc h with h31 | h31 | h31 | h31
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 84842765) (Row.mul hb.h5 169955532))) (Row.sum (Row.sum (Row.mul ht 166666667) (Row.mul h10 1603)) (Row.sum (Row.mul h32 4387584) (Row.mul h31 2025)))) (by decide +kernel)
                  · rcases miss59 hc h with h59 | h59 | h59 | h59
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 3919350) (Row.mul hb.h5 9792370))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 63)) (Row.sum (Row.mul h31 363809) (Row.mul h59 81)))) (by decide +kernel)
                    · rcases miss51 hc h with h51 | h51 | h51 | h51
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4058603) (Row.mul ht 8333333))) (Row.sum (Row.sum (Row.mul h10 35) (Row.mul h12 9)) (Row.sum (Row.mul h59 563623) (Row.mul h51 100)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 7826793) (Row.mul hb.h5 54705375))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h12 293)) (Row.sum (Row.mul h59 957314) (Row.mul h51 979368)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 500) (Row.mul hb.h4 500)) (Row.sum (Row.mul hb.h15 138) (Row.mul h51 1))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 20) (Row.mul hb.h4 19)) (Row.sum (Row.mul h32 1) (Row.mul h51 1))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4002206) (Row.mul hb.h5 17513993))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h12 147)) (Row.sum (Row.mul h31 1099298) (Row.mul h59 7078)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 8) (Row.mul hb.h5 4))) (Row.sum (Row.mul h2 1) (Row.sum (Row.mul h33 2) (Row.mul h59 2)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 68) (Row.mul hb.h5 2000)) (Row.sum (Row.mul h32 101) (Row.mul h31 5))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 5)) (Row.sum (Row.mul h33 2) (Row.sum (Row.mul h32 4) (Row.mul h31 7)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 186809) (Row.sum (Row.mul hb.h5 2000000) (Row.mul h5 1))) (Row.sum (Row.mul h7 138040) (Row.sum (Row.mul h33 241) (Row.mul h32 9201)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h2 3) (Row.mul h32 3))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 180082) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h7 133186) (Row.mul h33 2844)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 4) (Row.mul hb.h5 8))) (Row.sum (Row.mul ht 4) (Row.sum (Row.mul h2 2) (Row.mul h33 3)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 24) (Row.mul hb.h5 500)) (Row.sum (Row.mul h2 35) (Row.mul h7 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h20 1) (Row.mul h7 1))) (by decide +kernel)
          · rcases miss54 hc h with h54 | h54 | h54 | h54
            · rcases miss51 hc h with h51 | h51 | h51 | h51
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4234313) (Row.mul hb.h5 8544640))) (Row.sum (Row.mul ht 8333333) (Row.sum (Row.mul h12 1469278) (Row.mul h51 117)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 17937332) (Row.mul hb.h5 126175561))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h12 3498526)) (Row.sum (Row.mul h54 387) (Row.mul h51 1959563)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 500) (Row.mul hb.h4 500)) (Row.sum (Row.mul hb.h15 138) (Row.mul h51 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 20) (Row.mul hb.h4 19)) (Row.sum (Row.mul h2 1) (Row.mul h51 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000) (Row.sum (Row.mul hb.h3 44702) (Row.mul hb.h5 66371))) (Row.sum (Row.sum (Row.mul hb.h12 52) (Row.mul ht 83333)) (Row.sum (Row.mul h5 1) (Row.mul h54 12431)))) (by decide +kernel)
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
        · rcases miss13 hc h with h13 | h13 | h13 | h13
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 21469769) (Row.mul hb.h5 29522248))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h10 1672976)) (Row.sum (Row.mul h56 435) (Row.mul h13 76)))) (by decide +kernel)
          · rcases miss8 hc h with h8 | h8 | h8 | h8
            · rcases miss11 hc h with h11 | h11 | h11 | h11
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 10878155) (Row.mul hb.h5 13932802))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h56 221)) (Row.sum (Row.mul h13 879924) (Row.mul h11 36)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 490427296) (Row.mul hb.h5 712367603))) (Row.sum (Row.sum (Row.mul ht 833333333) (Row.mul h56 1467)) (Row.sum (Row.mul h8 15956) (Row.mul h11 17276551)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 149651) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h13 24595) (Row.mul h11 185)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h4 5)) (Row.sum (Row.mul h10 1) (Row.mul h11 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 9237858) (Row.mul hb.h5 20541020))) (Row.sum (Row.mul ht 16666667) (Row.sum (Row.mul h56 223) (Row.mul h8 1534065)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 23155613) (Row.mul hb.h5 28907175))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h56 463)) (Row.sum (Row.mul h13 2148975) (Row.mul h8 3863)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.sum (Row.mul h13 1) (Row.mul h8 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 577774) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h5 3) (Row.sum (Row.mul h10 94958) (Row.mul h13 1555)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul hb.h5 1) (Row.sum (Row.mul h10 1) (Row.mul h13 1)))) (by decide +kernel)
        · rcases miss12 hc h with h12 | h12 | h12 | h12
          · rcases miss31 hc h with h31 | h31 | h31 | h31
            · rcases miss8 hc h with h8 | h8 | h8 | h8
              · rcases miss32 hc h with h32 | h32 | h32 | h32
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 409070543) (Row.mul hb.h5 707279464))) (Row.sum (Row.sum (Row.mul ht 833333333) (Row.mul h56 21703911)) (Row.sum (Row.mul h8 16440) (Row.mul h32 937)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 82974457) (Row.mul hb.h5 142038931))) (Row.sum (Row.sum (Row.mul ht 166666667) (Row.mul h56 3258509)) (Row.sum (Row.mul h8 3577) (Row.mul h32 314782)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 357963) (Row.mul hb.h5 924771))) (Row.sum (Row.sum (Row.mul ht 833333) (Row.mul h56 76975)) (Row.sum (Row.mul h31 12) (Row.mul h32 715)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 1)) (Row.sum (Row.mul hb.h6 1) (Row.mul h32 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 104200413) (Row.mul hb.h5 193905378))) (Row.sum (Row.mul ht 166666667) (Row.sum (Row.mul h31 2543) (Row.mul h8 15953184)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 14256202) (Row.mul hb.h5 36516544))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h56 2986482)) (Row.sum (Row.mul h31 481) (Row.mul h8 10048)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h11 3)) (Row.sum (Row.mul h10 3) (Row.sum (Row.mul h56 1) (Row.mul h8 5)))) (by decide +kernel)
            · rcases miss51 hc h with h51 | h51 | h51 | h51
              · rcases miss59 hc h with h59 | h59 | h59 | h59
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 3532124) (Row.mul hb.h5 17217969))) (Row.sum (Row.mul ht 8333333) (Row.sum (Row.mul h31 1033132) (Row.mul h59 93)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 15323517) (Row.mul hb.h5 3714850))) (Row.sum (Row.mul ht 33333333) (Row.sum (Row.mul h51 461) (Row.mul h59 3496005)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4002206) (Row.mul hb.h5 17513993))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h12 147)) (Row.sum (Row.mul h31 1099298) (Row.mul h59 7078)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 5)) (Row.sum (Row.mul hb.h6 1) (Row.mul h59 1))) (by decide +kernel)
              · rcases miss59 hc h with h59 | h59 | h59 | h59
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 3532124) (Row.mul hb.h5 26211687))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h31 687220)) (Row.sum (Row.mul h51 345912) (Row.mul h59 93)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 7826793) (Row.mul hb.h5 54705375))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h12 293)) (Row.sum (Row.mul h51 979368) (Row.mul h59 957314)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4002206) (Row.mul hb.h5 17513993))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h12 147)) (Row.sum (Row.mul h31 1099298) (Row.mul h59 7078)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 5)) (Row.sum (Row.mul hb.h6 1) (Row.mul h59 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 50) (Row.sum (Row.mul hb.h5 33) (Row.mul hb.h6 50))) (Row.sum (Row.mul hb.h15 37) (Row.sum (Row.mul h10 17) (Row.mul h51 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 7)) (Row.sum (Row.mul hb.h6 10) (Row.sum (Row.mul h10 3) (Row.mul h51 1)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 197361) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h56 291930) (Row.mul h31 13626)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.sum (Row.mul hb.h5 10) (Row.mul hb.h6 6))) (Row.sum (Row.mul h10 2) (Row.sum (Row.mul h56 3) (Row.mul h31 4)))) (by decide +kernel)
          · rcases miss51 hc h with h51 | h51 | h51 | h51
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4234313) (Row.mul hb.h5 8544640))) (Row.sum (Row.mul ht 8333333) (Row.sum (Row.mul h12 1469278) (Row.mul h51 117)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 17937332) (Row.mul hb.h5 126175561))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h54 387)) (Row.sum (Row.mul h12 3498526) (Row.mul h51 1959563)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 50) (Row.sum (Row.mul hb.h5 33) (Row.mul hb.h6 50))) (Row.sum (Row.mul hb.h15 37) (Row.sum (Row.mul h10 17) (Row.mul h51 1)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h5 3)) (Row.sum (Row.mul hb.h6 5) (Row.sum (Row.mul h10 2) (Row.mul h51 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 147933) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h10 24313) (Row.mul h12 459)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2) (Row.mul hb.h3 3)) (Row.sum (Row.mul hb.h11 1) (Row.sum (Row.mul h56 5) (Row.mul h12 5)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 147264) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h10 24203) (Row.mul h56 282)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 7) (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 9))) (Row.sum (Row.mul hb.h11 3) (Row.sum (Row.mul h10 2) (Row.mul h56 1)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000) (Row.sum (Row.mul hb.h3 44702) (Row.mul hb.h5 66371))) (Row.sum (Row.sum (Row.mul hb.h12 52) (Row.mul ht 83333)) (Row.sum (Row.mul h5 1) (Row.mul h54 12431)))) (by decide +kernel)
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
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 72471) (Row.mul hb.h5 766344)) (Row.sum (Row.mul hb.h9 8969) (Row.sum (Row.mul ht 2000000) (Row.mul h12 21)))) (by decide +kernel)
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
