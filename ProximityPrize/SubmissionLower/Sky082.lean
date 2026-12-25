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
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h3 53148) (Row.mul hb.h5 105579))) (Row.sum (Row.sum (Row.mul hb.h7 52660) (Row.mul ht 140336)) (Row.sum (Row.mul h10 1) (Row.mul h2 3)))) (by decide +kernel)
      · rcases miss20 hc h with h20 | h20 | h20 | h20
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2591693) (Row.mul hb.h5 7230139))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 76)) (Row.sum (Row.mul h2 139569) (Row.mul h20 104)))) (by decide +kernel)
        · rcases miss12 hc h with h12 | h12 | h12 | h12
          · rcases miss7 hc h with h7 | h7 | h7 | h7
            · rcases miss4 hc h with h4 | h4 | h4 | h4
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2432739) (Row.mul hb.h5 6513804))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h20 108175)) (Row.sum (Row.mul h4 51) (Row.mul h15 137)))) (by decide +kernel)
                · rcases miss21 hc h with h21 | h21 | h21 | h21
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 5837091) (Row.mul hb.h5 14498028))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h4 107)) (Row.sum (Row.mul h15 256219) (Row.mul h21 295)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 6346788) (Row.mul hb.h5 13597967))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h7 377)) (Row.sum (Row.mul h4 72) (Row.mul h21 269627)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 167) (Row.mul hb.h5 5000)) (Row.sum (Row.mul h15 253) (Row.mul h21 12))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 5) (Row.sum (Row.mul h15 3) (Row.mul h21 4)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 650113) (Row.mul hb.h5 4029972))) (Row.sum (Row.sum (Row.mul ht 1666667) (Row.mul h20 222872)) (Row.sum (Row.mul h7 39) (Row.mul h15 5012)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h15 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4472942) (Row.mul hb.h5 6975128))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 27)) (Row.sum (Row.mul h7 183) (Row.mul h4 222645)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 44) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h2 67) (Row.mul h4 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.sum (Row.mul hb.h4 10) (Row.mul hb.h5 2))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h2 1) (Row.mul h4 1)))) (by decide +kernel)
            · rcases miss33 hc h with h33 | h33 | h33 | h33
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 7222926) (Row.mul hb.h5 14994096))) (Row.sum (Row.sum (Row.mul ht 16666667) (Row.mul h10 169)) (Row.sum (Row.mul h7 322369) (Row.mul h33 187)))) (by decide +kernel)
              · rcases miss32 hc h with h32 | h32 | h32 | h32
                · rcases miss56 hc h with h56 | h56 | h56 | h56
                  · rcases miss13 hc h with h13 | h13 | h13 | h13
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 14562134) (Row.mul hb.h5 30274571))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h33 1019486)) (Row.sum (Row.mul h56 395) (Row.mul h13 250)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 54711682) (Row.mul hb.h5 70150391))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h10 146)) (Row.sum (Row.mul h56 1205) (Row.mul h13 4527589)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 389) (Row.mul hb.h5 10000)) (Row.sum (Row.mul h33 575) (Row.mul h13 9))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h5 1) (Row.sum (Row.mul ht 1) (Row.mul h13 1)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 14823245) (Row.mul hb.h5 30402570))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h10 126)) (Row.sum (Row.mul h32 471) (Row.mul h56 1995990)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 43) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h2 63) (Row.mul h56 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul hb.h5 3) (Row.sum (Row.mul h33 3) (Row.mul h56 4)))) (by decide +kernel)
                · rcases miss31 hc h with h31 | h31 | h31 | h31
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 42162454) (Row.mul hb.h5 87916268))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h10 832)) (Row.sum (Row.mul h32 2419518) (Row.mul h31 1099)))) (by decide +kernel)
                  · rcases miss59 hc h with h59 | h59 | h59 | h59
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 3875031) (Row.mul hb.h5 10274029))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h10 62)) (Row.sum (Row.mul h31 408494) (Row.mul h59 89)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 431137415) (Row.mul hb.h5 727711078))) (Row.sum (Row.sum (Row.mul ht 833333333) (Row.mul h10 7718)) (Row.sum (Row.mul h12 13534) (Row.mul h59 23546854)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 422763) (Row.mul hb.h5 2550896))) (Row.sum (Row.sum (Row.mul ht 833333) (Row.mul h12 16)) (Row.sum (Row.mul h32 143171) (Row.mul h59 1832)))) (by decide +kernel)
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
            · rcases miss51 hc h with h51 | h51 | h51 | h51
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4226379) (Row.mul hb.h5 8102946))) (Row.sum (Row.mul ht 8333333) (Row.sum (Row.mul h12 1457571) (Row.mul h51 127)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4479615) (Row.mul hb.h5 31307074))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h12 873632)) (Row.sum (Row.mul h54 104) (Row.mul h51 484005)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 500) (Row.mul hb.h4 500)) (Row.sum (Row.mul hb.h15 138) (Row.mul h51 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 20) (Row.mul hb.h4 19)) (Row.sum (Row.mul h2 1) (Row.mul h51 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 403203) (Row.mul hb.h5 882650))) (Row.sum (Row.mul ht 833333) (Row.sum (Row.mul h5 14) (Row.mul h54 127655)))) (by decide +kernel)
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
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 54501840) (Row.mul hb.h5 74535232))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h10 4461967)) (Row.sum (Row.mul h56 1198) (Row.mul h13 144)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000000) (Row.sum (Row.mul hb.h3 11500063343) (Row.mul hb.h5 14391253640))) (Row.sum (Row.mul ht 16666666667) (Row.sum (Row.mul h56 250377) (Row.mul h13 1061441026)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 144416) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h10 23735) (Row.mul h13 389)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul hb.h5 1) (Row.sum (Row.mul h10 1) (Row.mul h13 1)))) (by decide +kernel)
        · rcases miss12 hc h with h12 | h12 | h12 | h12
          · rcases miss31 hc h with h31 | h31 | h31 | h31
            · rcases miss8 hc h with h8 | h8 | h8 | h8
              · rcases miss32 hc h with h32 | h32 | h32 | h32
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 15881863) (Row.mul hb.h5 29268559))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h56 1214331)) (Row.sum (Row.mul h8 589) (Row.mul h32 127)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 41539859) (Row.mul hb.h5 74469867))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h56 1279774)) (Row.sum (Row.mul h8 1976) (Row.mul h32 543550)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 201660) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h56 298289) (Row.mul h32 15479)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 1)) (Row.sum (Row.mul hb.h6 1) (Row.mul h32 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 51966401) (Row.mul hb.h5 96538407))) (Row.sum (Row.mul ht 83333333) (Row.sum (Row.mul h31 1366) (Row.mul h8 7926922)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 14244513) (Row.mul hb.h5 36374339))) (Row.sum (Row.sum (Row.mul ht 33333333) (Row.mul h56 2969126)) (Row.sum (Row.mul h31 517) (Row.mul h8 10197)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h11 3)) (Row.sum (Row.mul h10 3) (Row.sum (Row.mul h56 1) (Row.mul h8 5)))) (by decide +kernel)
            · rcases miss51 hc h with h51 | h51 | h51 | h51
              · rcases miss59 hc h with h59 | h59 | h59 | h59
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000) (Row.sum (Row.mul hb.h3 35271) (Row.mul hb.h5 171270))) (Row.sum (Row.mul ht 83333) (Row.sum (Row.mul h31 10257) (Row.mul h59 1)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 15304896) (Row.mul hb.h5 2211682))) (Row.sum (Row.mul ht 33333333) (Row.sum (Row.mul h51 501) (Row.mul h59 3468530)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 399776) (Row.mul hb.h5 1744219))) (Row.sum (Row.sum (Row.mul ht 833333) (Row.mul h12 16)) (Row.sum (Row.mul h31 109274) (Row.mul h59 687)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 5)) (Row.sum (Row.mul hb.h6 1) (Row.mul h59 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 39725099) (Row.mul hb.h5 259426900))) (Row.sum (Row.sum (Row.mul ht 83333333) (Row.mul h12 1584)) (Row.sum (Row.mul h31 7126337) (Row.mul h51 3428752)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 50) (Row.sum (Row.mul hb.h5 33) (Row.mul hb.h6 50))) (Row.sum (Row.mul hb.h15 37) (Row.sum (Row.mul h10 17) (Row.mul h51 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 7)) (Row.sum (Row.mul hb.h6 10) (Row.sum (Row.mul h10 3) (Row.mul h51 1)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 197361) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h56 291930) (Row.mul h31 13626)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.sum (Row.mul hb.h5 10) (Row.mul hb.h6 6))) (Row.sum (Row.mul h10 2) (Row.sum (Row.mul h56 3) (Row.mul h31 4)))) (by decide +kernel)
          · rcases miss51 hc h with h51 | h51 | h51 | h51
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4226379) (Row.mul hb.h5 8102946))) (Row.sum (Row.mul ht 8333333) (Row.sum (Row.mul h12 1457571) (Row.mul h51 127)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 4479615) (Row.mul hb.h5 31307074))) (Row.sum (Row.sum (Row.mul ht 8333333) (Row.mul h54 104)) (Row.sum (Row.mul h12 873632) (Row.mul h51 484005)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 50) (Row.sum (Row.mul hb.h5 33) (Row.mul hb.h6 50))) (Row.sum (Row.mul hb.h15 37) (Row.sum (Row.mul h10 17) (Row.mul h51 1)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h5 3)) (Row.sum (Row.mul hb.h6 5) (Row.sum (Row.mul h10 2) (Row.mul h51 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 147933) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h10 24313) (Row.mul h12 459)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2) (Row.mul hb.h3 3)) (Row.sum (Row.mul hb.h11 1) (Row.sum (Row.mul h56 5) (Row.mul h12 5)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 147264) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h10 24203) (Row.mul h56 282)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 7) (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 9))) (Row.sum (Row.mul hb.h11 3) (Row.sum (Row.mul h10 2) (Row.mul h56 1)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 403203) (Row.mul hb.h5 882650))) (Row.sum (Row.mul ht 833333) (Row.sum (Row.mul h5 14) (Row.mul h54 127655)))) (by decide +kernel)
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
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 184545) (Row.mul hb.h5 1921739)) (Row.sum (Row.mul hb.h9 31043) (Row.sum (Row.mul ht 5000000) (Row.mul h12 56)))) (by decide +kernel)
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
