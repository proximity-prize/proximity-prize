import ProximityPrize.SubmissionLower.Sky082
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
theorem cover_cubic {v : Profile} (hc : v.Condition) (hs : v.cubic) : Covered v false := by
  by_contra h
  have hb := base v hc
  have ht := cubic_row v hs
  have hx := Row.bounded hc
  rcases miss5 hc h with h5 | h5 | h5 | h5
  · rcases miss11 hc h with h11 | h11 | h11 | h11
    · rcases miss23 hc h with h23 | h23 | h23 | h23
      · rcases miss4 hc h with h4 | h4 | h4 | h4
        · rcases miss6 hc h with h6 | h6 | h6 | h6
          · rcases miss17 hc h with h17 | h17 | h17 | h17
            · rcases miss10 hc h with h10 | h10 | h10 | h10
              · rcases miss13 hc h with h13 | h13 | h13 | h13
                · rcases miss3 hc h with h3 | h3 | h3 | h3
                  · rcases miss44 hc h with h44 | h44 | h44 | h44
                    · rcases miss16 hc h with h16 | h16 | h16 | h16
                      · rcases miss49 hc h with h49 | h49 | h49 | h49
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 24020357) (Row.mul hb.h9 82101599))) (Row.sum (Row.mul ht 85796802) (Row.sum (Row.mul h16 1498) (Row.mul h49 905)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 2447076) (Row.mul hb.h9 5758821))) (Row.sum (Row.mul ht 13482358) (Row.sum (Row.mul h16 201) (Row.mul h49 447712)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 841525) (Row.mul hb.h9 3906514))) (Row.sum (Row.sum (Row.mul ht 4686971) (Row.mul h3 44)) (Row.sum (Row.mul h16 98) (Row.mul h49 2231)))) (by decide +kernel)
                        · exact Row.reject hx (Row.mul h49 1) (by decide +kernel)
                      · rcases miss19 hc h with h19 | h19 | h19 | h19
                        · rcases miss45 hc h with h45 | h45 | h45 | h45
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1143219) (Row.mul hb.h9 3971634))) (Row.sum (Row.mul ht 4556732) (Row.sum (Row.mul h19 76) (Row.mul h45 45)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11370485) (Row.mul hb.h9 26998495))) (Row.sum (Row.mul ht 71003011) (Row.sum (Row.mul h19 1009) (Row.mul h45 2205953)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4800743) (Row.mul ht 15398514))) (Row.sum (Row.sum (Row.mul h3 34) (Row.mul h16 362321)) (Row.sum (Row.mul h19 197) (Row.mul h45 5224)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h16 1) (Row.mul h45 5)) (by decide +kernel)
                        · rcases miss46 hc h with h46 | h46 | h46 | h46
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1262513) (Row.mul hb.h9 4067762))) (Row.sum (Row.mul ht 4364475) (Row.sum (Row.mul h46 46) (Row.mul h42 64)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12416673) (Row.mul hb.h9 41213505))) (Row.sum (Row.mul ht 42572990) (Row.sum (Row.mul h46 465) (Row.mul h47 631)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 23248953) (Row.mul ht 78502094))) (Row.sum (Row.mul h17 303) (Row.sum (Row.mul h34 625) (Row.mul h47 2100678)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9552346) (Row.mul ht 30895308))) (Row.sum (Row.sum (Row.mul h17 157) (Row.mul h42 921075)) (Row.sum (Row.mul h34 216) (Row.mul h47 8044)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 45898230) (Row.mul ht 158203540))) (Row.sum (Row.mul h46 108) (Row.sum (Row.mul h34 4489960) (Row.mul h47 1603)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 49307638) (Row.mul ht 151384723))) (Row.sum (Row.mul h17 1844) (Row.sum (Row.mul h46 223) (Row.mul h47 3579302)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 22948170) (Row.mul ht 79103660))) (Row.sum (Row.sum (Row.mul h17 948) (Row.mul h46 68)) (Row.sum (Row.mul h34 2102097) (Row.mul h47 15776)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 5030924) (Row.mul ht 14938152))) (Row.sum (Row.sum (Row.mul h17 187) (Row.mul h19 512412)) (Row.sum (Row.mul h46 16) (Row.mul h34 5043)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul hb.h3 9) (Row.sum (Row.mul h42 6) (Row.mul h34 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 382388) (Row.mul hb.h9 2160577))) (Row.sum (Row.sum (Row.mul ht 7892056) (Row.mul h17 96)) (Row.sum (Row.mul h19 295154) (Row.mul h42 2351)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h42 1)) (by decide +kernel)
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 50759374) (Row.mul hb.h9 113524551))) (Row.sum (Row.mul ht 272950897) (Row.sum (Row.mul h46 9259826) (Row.mul h47 3389)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 98742240) (Row.mul ht 302515519))) (Row.sum (Row.mul h17 3689) (Row.sum (Row.mul h44 466) (Row.mul h47 7145856)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11826100) (Row.mul hb.h9 27511424))) (Row.sum (Row.sum (Row.mul ht 69977152) (Row.mul h17 1009)) (Row.sum (Row.mul h46 2248197) (Row.mul h47 15088)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 392549) (Row.mul hb.h9 2133303))) (Row.sum (Row.sum (Row.mul ht 7938983) (Row.mul h17 96)) (Row.sum (Row.mul h19 299579) (Row.mul h46 3114)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h46 5)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 801728) (Row.mul hb.h9 1337073))) (Row.sum (Row.sum (Row.mul ht 9224558) (Row.mul h17 97)) (Row.sum (Row.mul h16 302920) (Row.mul h19 13318)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul h16 6) (Row.mul h19 8)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 258453) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h17 3) (Row.sum (Row.mul h3 19) (Row.mul h16 6157)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 9) (Row.sum (Row.mul hb.h5 10) (Row.mul h16 4))) (by decide +kernel)
                    · rcases miss47 hc h with h47 | h47 | h47 | h47
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 50759374) (Row.mul hb.h9 113524551))) (Row.sum (Row.mul ht 272950897) (Row.sum (Row.mul h44 9259826) (Row.mul h47 3389)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 215339630) (Row.mul ht 819320741))) (Row.sum (Row.mul h17 9836) (Row.sum (Row.mul h44 5479502) (Row.mul h47 17903090)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 23573064) (Row.mul hb.h9 55112222))) (Row.sum (Row.sum (Row.mul ht 139775557) (Row.mul h17 2017)) (Row.sum (Row.mul h44 4478724) (Row.mul h47 21337)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h47 2)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 314950) (Row.mul hb.h9 1515347))) (Row.sum (Row.sum (Row.mul ht 1969307) (Row.mul h17 39)) (Row.sum (Row.mul h3 17) (Row.mul h44 840)))) (by decide +kernel)
                    · exact Row.reject hx (Row.mul h44 1) (by decide +kernel)
                  · rcases miss2 hc h with h2 | h2 | h2 | h2
                    · rcases miss19 hc h with h19 | h19 | h19 | h19
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 3271637) (Row.mul hb.h9 6711584))) (Row.sum (Row.sum (Row.mul ht 11576831) (Row.mul h3 486064)) (Row.sum (Row.mul h2 12) (Row.mul h19 193)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 6678722) (Row.mul hb.h9 13561748))) (Row.sum (Row.sum (Row.mul ht 22876505) (Row.mul h17 401)) (Row.sum (Row.mul h3 959912) (Row.mul h19 29516)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 4006187) (Row.mul ht 4487626))) (Row.sum (Row.sum (Row.mul h4 42) (Row.mul h3 15081)) (Row.sum (Row.mul h2 149) (Row.mul h19 12522)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h15 1) (Row.mul h19 2))) (by decide +kernel)
                    · rcases miss18 hc h with h18 | h18 | h18 | h18
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 6890118) (Row.mul hb.h9 13666136))) (Row.sum (Row.mul ht 22667728) (Row.sum (Row.mul h3 987445) (Row.mul h18 385)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 6672709) (Row.mul hb.h9 13547515))) (Row.sum (Row.sum (Row.mul ht 22904971) (Row.mul h17 401)) (Row.sum (Row.mul h3 959820) (Row.mul h18 29271)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 109340) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h2 165577) (Row.mul h18 4629)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.sum (Row.mul h2 4) (Row.mul h18 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 12074) (Row.mul hb.h5 100000)) (Row.sum (Row.mul h4 1) (Row.mul h2 57))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 2)) (Row.sum (Row.mul hb.h15 10) (Row.mul h2 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 284942) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h4 21) (Row.sum (Row.mul h17 3) (Row.mul h3 4609)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h4 5) (Row.mul h3 3)) (by decide +kernel)
                · rcases miss46 hc h with h46 | h46 | h46 | h46
                  · rcases miss47 hc h with h47 | h47 | h47 | h47
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12416673) (Row.mul hb.h9 41213505))) (Row.sum (Row.mul ht 42572990) (Row.sum (Row.mul h46 465) (Row.mul h47 631)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 49307638) (Row.mul ht 151384723))) (Row.sum (Row.mul h17 1844) (Row.sum (Row.mul h46 223) (Row.mul h47 3579302)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1907512) (Row.mul hb.h9 3486786))) (Row.sum (Row.sum (Row.mul ht 5526428) (Row.mul h17 101)) (Row.sum (Row.mul h13 329653) (Row.mul h47 4624)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                  · rcases miss47 hc h with h47 | h47 | h47 | h47
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 50759374) (Row.mul hb.h9 113524551))) (Row.sum (Row.mul ht 272950897) (Row.sum (Row.mul h46 9259826) (Row.mul h47 3389)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 215339630) (Row.mul ht 819320741))) (Row.sum (Row.mul h17 9836) (Row.sum (Row.mul h46 5479502) (Row.mul h47 17903090)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1907512) (Row.mul hb.h9 3486786))) (Row.sum (Row.sum (Row.mul ht 5526428) (Row.mul h17 101)) (Row.sum (Row.mul h13 329653) (Row.mul h47 4624)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.mul h47 3)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1892963) (Row.mul hb.h9 3490159))) (Row.sum (Row.sum (Row.mul ht 5519681) (Row.mul h17 101)) (Row.sum (Row.mul h13 326884) (Row.mul h46 2338)))) (by decide +kernel)
                  · exact Row.reject hx (Row.mul h46 1) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 217831) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h4 14) (Row.sum (Row.mul h6 3) (Row.mul h13 1391)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul ht 1) (Row.mul h13 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 3378147) (Row.mul hb.h9 6725564))) (Row.sum (Row.mul ht 11548872) (Row.sum (Row.mul h17 201) (Row.mul h10 598615)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 54570) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h4 4) (Row.sum (Row.mul h6 1) (Row.mul h10 228)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 2) (Row.sum (Row.mul ht 1) (Row.mul h10 1)))) (by decide +kernel)
            · rcases miss39 hc h with h39 | h39 | h39 | h39
              · rcases miss44 hc h with h44 | h44 | h44 | h44
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11348098) (Row.mul hb.h9 39730175))) (Row.sum (Row.mul ht 45539650) (Row.sum (Row.mul h44 467) (Row.mul h19 763)))) (by decide +kernel)
                  · rcases miss29 hc h with h29 | h29 | h29 | h29
                    · rcases miss40 hc h with h40 | h40 | h40 | h40
                      · rcases miss45 hc h with h45 | h45 | h45 | h45
                        · rcases miss26 hc h with h26 | h26 | h26 | h26
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12416673) (Row.mul hb.h9 41213505))) (Row.sum (Row.mul ht 42572990) (Row.sum (Row.mul h45 465) (Row.mul h47 631)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 25493298) (Row.mul ht 74013405))) (Row.sum (Row.mul h45 108) (Row.sum (Row.mul h26 889) (Row.mul h47 1894643)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 4922290) (Row.mul hb.h9 16682687))) (Row.sum (Row.sum (Row.mul ht 16634626) (Row.mul h45 187)) (Row.sum (Row.mul h26 289) (Row.mul h47 3382)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.sum (Row.mul hb.h4 1) (Row.mul h47 1))) (by decide +kernel)
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1262513) (Row.mul hb.h9 4067762))) (Row.sum (Row.mul ht 4364475) (Row.sum (Row.mul h45 46) (Row.mul h42 64)))) (by decide +kernel)
                            · rcases miss36 hc h with h36 | h36 | h36 | h36
                              · rcases miss34 hc h with h34 | h34 | h34 | h34
                                · rcases miss47 hc h with h47 | h47 | h47 | h47
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12416673) (Row.mul hb.h9 41213505))) (Row.sum (Row.mul ht 42572990) (Row.sum (Row.mul h45 465) (Row.mul h47 631)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 44919851) (Row.mul ht 160160298))) (Row.sum (Row.mul h36 815) (Row.sum (Row.mul h34 968) (Row.mul h47 4446553)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 437989) (Row.mul hb.h9 5191019))) (Row.sum (Row.sum (Row.mul ht 14617962) (Row.mul h42 426045)) (Row.sum (Row.mul h34 181) (Row.mul h47 3814)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                                · rcases miss47 hc h with h47 | h47 | h47 | h47
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 45898230) (Row.mul ht 158203540))) (Row.sum (Row.mul h45 108) (Row.sum (Row.mul h34 4489960) (Row.mul h47 1603)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 22307035) (Row.mul ht 80385929))) (Row.sum (Row.sum (Row.mul h45 58) (Row.mul h36 849)) (Row.sum (Row.mul h34 54476) (Row.mul h47 2144922)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20287256) (Row.mul ht 84425487))) (Row.sum (Row.sum (Row.mul h45 3) (Row.mul h36 878)) (Row.sum (Row.mul h34 2574405) (Row.mul h47 9245)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · rcases miss24 hc h with h24 | h24 | h24 | h24
                                    · rcases miss27 hc h with h27 | h27 | h27 | h27
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 10532506) (Row.mul ht 28934987))) (Row.sum (Row.sum (Row.mul h19 1149077) (Row.mul h45 26)) (Row.sum (Row.mul h34 11773) (Row.mul h27 359)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4821880) (Row.mul ht 15356240))) (Row.sum (Row.sum (Row.mul h45 27) (Row.mul h34 1667)) (Row.sum (Row.mul h24 176) (Row.mul h27 369797)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 10344674) (Row.mul ht 29310653))) (Row.sum (Row.sum (Row.mul h19 1184684) (Row.mul h45 28)) (Row.sum (Row.mul h24 359) (Row.mul h27 47273)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h6 3)) (Row.sum (Row.mul h26 10) (Row.mul h27 9))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 10448416) (Row.mul ht 29103167))) (Row.sum (Row.sum (Row.mul h19 1129828) (Row.mul h45 28)) (Row.sum (Row.mul h34 11408) (Row.mul h25 359)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 10348944) (Row.mul ht 29302111))) (Row.sum (Row.sum (Row.mul h19 1148693) (Row.mul h45 29)) (Row.sum (Row.mul h25 359) (Row.mul h24 34524)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h6 3)) (Row.sum (Row.mul h26 10) (Row.mul h24 9))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 42978442) (Row.mul ht 164043117))) (Row.sum (Row.sum (Row.mul h45 150) (Row.mul h36 1691)) (Row.sum (Row.mul h34 3537) (Row.mul h25 4320230)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 324183) (Row.mul hb.h9 8911196))) (Row.sum (Row.sum (Row.mul ht 31934472) (Row.mul h19 1284168)) (Row.sum (Row.mul h36 347) (Row.mul h25 12932)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h4 1)) (Row.sum (Row.mul hb.h6 3) (Row.sum (Row.mul h26 10) (Row.mul h25 9)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul h26 1) (Row.sum (Row.mul h42 10) (Row.mul h34 10))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · rcases miss47 hc h with h47 | h47 | h47 | h47
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 24364853) (Row.mul ht 76270294))) (Row.sum (Row.mul h45 102) (Row.sum (Row.mul h36 2096284) (Row.mul h47 779)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9449293) (Row.mul ht 31101414))) (Row.sum (Row.mul h45 35) (Row.sum (Row.mul h43 313) (Row.mul h47 811801)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 23192014) (Row.mul ht 78615971))) (Row.sum (Row.sum (Row.mul h45 89) (Row.mul h36 2230484)) (Row.sum (Row.mul h43 783) (Row.mul h47 17566)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                                · rcases miss37 hc h with h37 | h37 | h37 | h37
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 216176386) (Row.mul ht 817647229))) (Row.sum (Row.mul h45 750) (Row.sum (Row.mul h43 20917265) (Row.mul h37 7911)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 241692988) (Row.mul ht 766614023))) (Row.sum (Row.mul h40 8419) (Row.sum (Row.mul h45 685) (Row.mul h37 23240175)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9077742) (Row.mul ht 31844516))) (Row.sum (Row.sum (Row.mul h40 333) (Row.mul h45 43)) (Row.sum (Row.mul h43 752029) (Row.mul h37 3068)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 9)) (Row.sum (Row.mul hb.h11 5) (Row.sum (Row.mul h43 7) (Row.mul h37 10)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20902051) (Row.mul ht 83195898))) (Row.sum (Row.sum (Row.mul h45 38) (Row.mul h36 2549730)) (Row.sum (Row.mul h43 7408) (Row.mul h28 873)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20116255) (Row.mul ht 84767490))) (Row.sum (Row.sum (Row.mul h29 906) (Row.mul h45 46)) (Row.sum (Row.mul h43 13202) (Row.mul h28 2760186)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 5543) (Row.mul hb.h9 856927))) (Row.sum (Row.sum (Row.mul ht 3281989) (Row.mul h19 132198)) (Row.sum (Row.mul h29 37) (Row.mul h28 763)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h26 2) (Row.sum (Row.mul h42 6) (Row.mul h43 10)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8608504) (Row.mul ht 32782991))) (Row.sum (Row.sum (Row.mul h19 1318635) (Row.mul h29 367)) (Row.sum (Row.mul h45 1) (Row.mul h36 17157)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h26 4) (Row.mul h36 4)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 18299) (Row.mul hb.h9 2130152))) (Row.sum (Row.sum (Row.mul ht 8225972) (Row.mul h19 332476)) (Row.sum (Row.mul h29 92) (Row.mul h42 2513)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 4)) (Row.sum (Row.mul h26 3) (Row.mul h42 8))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 15353) (Row.mul hb.h9 2138220))) (Row.sum (Row.sum (Row.mul ht 8212045) (Row.mul h19 331162)) (Row.sum (Row.mul h29 92) (Row.mul h26 4032)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 9) (Row.mul h26 1))) (by decide +kernel)
                        · rcases miss42 hc h with h42 | h42 | h42 | h42
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 25930758) (Row.mul hb.h9 55660521))) (Row.sum (Row.mul ht 138678959) (Row.sum (Row.mul h45 4569818) (Row.mul h42 1713)))) (by decide +kernel)
                          · rcases miss36 hc h with h36 | h36 | h36 | h36
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 50759374) (Row.mul hb.h9 113524551))) (Row.sum (Row.mul ht 272950897) (Row.sum (Row.mul h45 9259826) (Row.mul h47 3389)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 44919851) (Row.mul ht 160160298))) (Row.sum (Row.mul h36 815) (Row.sum (Row.mul h34 968) (Row.mul h47 4446553)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 437989) (Row.mul hb.h9 5191019))) (Row.sum (Row.sum (Row.mul ht 14617962) (Row.mul h42 426045)) (Row.sum (Row.mul h34 181) (Row.mul h47 3814)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 42888068) (Row.mul ht 164223865))) (Row.sum (Row.mul h45 526545) (Row.sum (Row.mul h34 4501194) (Row.mul h47 1653)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8267221) (Row.mul ht 33465558))) (Row.sum (Row.sum (Row.mul h45 111292) (Row.mul h36 351)) (Row.sum (Row.mul h34 9482) (Row.mul h47 874100)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20213483) (Row.mul ht 84573034))) (Row.sum (Row.sum (Row.mul h45 12240) (Row.mul h36 879)) (Row.sum (Row.mul h34 2575136) (Row.mul h47 9253)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h42 4) (Row.mul h47 4))) (by decide +kernel)
                              · rcases miss24 hc h with h24 | h24 | h24 | h24
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9842491) (Row.mul ht 30315017))) (Row.sum (Row.sum (Row.mul h19 1153677) (Row.mul h45 124556)) (Row.sum (Row.mul h34 11685) (Row.mul h24 373)))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 24235352) (Row.mul ht 76529296))) (Row.sum (Row.sum (Row.mul h19 2836246) (Row.mul h45 337740)) (Row.sum (Row.mul h34 28888) (Row.mul h25 934)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7733838) (Row.mul ht 34532323))) (Row.sum (Row.sum (Row.mul h45 143717) (Row.mul h36 353)) (Row.sum (Row.mul h34 742) (Row.mul h25 871201)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 324183) (Row.mul hb.h9 8911196))) (Row.sum (Row.sum (Row.mul ht 31934472) (Row.mul h19 1284168)) (Row.sum (Row.mul h36 347) (Row.mul h25 12932)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 8)) (Row.sum (Row.mul h24 3) (Row.mul h25 3))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8864285) (Row.mul ht 32271431))) (Row.sum (Row.sum (Row.mul h19 1275249) (Row.mul h45 39224)) (Row.sum (Row.mul h36 349) (Row.mul h24 31724)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h24 1))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h34 1))) (by decide +kernel)
                            · rcases miss47 hc h with h47 | h47 | h47 | h47
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 86094407) (Row.mul ht 327811186))) (Row.sum (Row.mul h45 1992684) (Row.sum (Row.mul h36 8424833) (Row.mul h47 3305)))) (by decide +kernel)
                              · rcases miss37 hc h with h37 | h37 | h37 | h37
                                · rcases miss43 hc h with h43 | h43 | h43 | h43
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9459106) (Row.mul ht 31081788))) (Row.sum (Row.mul h44 37) (Row.sum (Row.mul h47 810833) (Row.mul h43 313)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 216376208) (Row.mul ht 817247583))) (Row.sum (Row.mul h44 786) (Row.sum (Row.mul h37 7913) (Row.mul h43 20895591)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1828578) (Row.mul ht 8842844))) (Row.sum (Row.sum (Row.mul h45 41526) (Row.mul h36 221298)) (Row.sum (Row.mul h37 83) (Row.mul h43 582)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h43 1))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 24186297) (Row.mul ht 76627406))) (Row.sum (Row.mul h44 72) (Row.sum (Row.mul h40 842) (Row.mul h37 2321492)))) (by decide +kernel)
                                · rcases miss43 hc h with h43 | h43 | h43 | h43
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20841905) (Row.mul ht 83316189))) (Row.sum (Row.sum (Row.mul h45 422567) (Row.mul h36 2229358)) (Row.sum (Row.mul h37 7867) (Row.mul h43 824)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9090227) (Row.mul ht 31819546))) (Row.sum (Row.sum (Row.mul h44 45) (Row.mul h40 333)) (Row.sum (Row.mul h37 2987) (Row.mul h43 750637)))) (by decide +kernel)
                                  · rcases miss28 hc h with h28 | h28 | h28 | h28
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7918135) (Row.mul ht 34163729))) (Row.sum (Row.sum (Row.mul h45 72320) (Row.mul h36 1025288)) (Row.sum (Row.mul h43 3007) (Row.mul h28 357)))) (by decide +kernel)
                                    · rcases miss38 hc h with h38 | h38 | h38 | h38
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20037113) (Row.mul ht 84925773))) (Row.sum (Row.sum (Row.mul h45 273476) (Row.mul h43 10088)) (Row.sum (Row.mul h28 2637900) (Row.mul h38 911)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1910749) (Row.mul ht 8678502))) (Row.sum (Row.sum (Row.mul h29 93) (Row.mul h45 22247)) (Row.sum (Row.mul h43 1125) (Row.mul h38 253311)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 15945) (Row.mul hb.h9 2136598))) (Row.sum (Row.sum (Row.mul ht 8214846) (Row.mul h19 331426)) (Row.sum (Row.mul h29 92) (Row.mul h38 4004)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h4 1)) (Row.sum (Row.mul h36 4) (Row.sum (Row.mul h28 7) (Row.mul h38 10)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 5543) (Row.mul hb.h9 856927))) (Row.sum (Row.sum (Row.mul ht 3281989) (Row.mul h19 132198)) (Row.sum (Row.mul h29 37) (Row.mul h28 763)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 1)) (Row.sum (Row.mul h42 6) (Row.sum (Row.mul h36 1) (Row.mul h37 10)))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h9 827225) (Row.mul ht 3345550))) (Row.sum (Row.sum (Row.mul h45 17208) (Row.mul h36 89824)) (Row.sum (Row.mul h47 726) (Row.mul h43 33)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h9 803711) (Row.mul ht 3392577))) (Row.sum (Row.sum (Row.mul h29 37) (Row.mul h45 7083)) (Row.sum (Row.mul h47 1018) (Row.mul h43 97336)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7918135) (Row.mul ht 34163729))) (Row.sum (Row.sum (Row.mul h45 72320) (Row.mul h36 1025288)) (Row.sum (Row.mul h43 3007) (Row.mul h28 357)))) (by decide +kernel)
                                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20037113) (Row.mul ht 84925773))) (Row.sum (Row.sum (Row.mul h45 273476) (Row.mul h43 10088)) (Row.sum (Row.mul h28 2637900) (Row.mul h38 911)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1910749) (Row.mul ht 8678502))) (Row.sum (Row.sum (Row.mul h29 93) (Row.mul h45 22247)) (Row.sum (Row.mul h43 1125) (Row.mul h38 253311)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 15945) (Row.mul hb.h9 2136598))) (Row.sum (Row.sum (Row.mul ht 8214846) (Row.mul h19 331426)) (Row.sum (Row.mul h29 92) (Row.mul h38 4004)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h4 1)) (Row.sum (Row.mul h36 4) (Row.sum (Row.mul h28 7) (Row.mul h38 10)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 5543) (Row.mul hb.h9 856927))) (Row.sum (Row.sum (Row.mul ht 3281989) (Row.mul h19 132198)) (Row.sum (Row.mul h29 37) (Row.mul h28 763)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul h42 10)) (Row.sum (Row.mul h36 1) (Row.mul h47 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 2142451) (Row.mul ht 8215097))) (Row.sum (Row.sum (Row.mul h19 329803) (Row.mul h29 92)) (Row.sum (Row.mul h45 1576) (Row.mul h36 4292)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h36 1))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 18299) (Row.mul hb.h9 2130152))) (Row.sum (Row.sum (Row.mul ht 8225972) (Row.mul h19 332476)) (Row.sum (Row.mul h29 92) (Row.mul h42 2513)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h42 2)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 31077) (Row.mul hb.h9 2095154))) (Row.sum (Row.sum (Row.mul ht 8286384) (Row.mul h19 338178)) (Row.sum (Row.mul h29 92) (Row.mul h45 3434)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h45 5)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 3019292) (Row.mul hb.h9 99679095))) (Row.sum (Row.mul ht 300641810) (Row.sum (Row.mul h29 3635) (Row.mul h40 10681552)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 16342) (Row.mul hb.h9 827350))) (Row.sum (Row.sum (Row.mul ht 3333043) (Row.mul h19 137016)) (Row.sum (Row.mul h29 37) (Row.mul h40 2679)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 3) (Row.mul h40 2))) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 89008157) (Row.mul ht 321983686))) (Row.sum (Row.mul h44 462) (Row.sum (Row.mul h29 8332600) (Row.mul h41 3311)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 1621736) (Row.mul hb.h9 53710335))) (Row.sum (Row.mul ht 142579329) (Row.sum (Row.mul h30 1881) (Row.mul h41 5438196)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h7 37951) (Row.mul hb.h9 411427))) (Row.sum (Row.sum (Row.mul ht 1648682) (Row.mul h29 58445)) (Row.sum (Row.mul h30 19) (Row.mul h41 479)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h41 2)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8148503) (Row.mul ht 33702994))) (Row.sum (Row.mul h39 349) (Row.sum (Row.mul h44 5) (Row.mul h30 1130258)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 11436) (Row.mul hb.h9 846787))) (Row.sum (Row.sum (Row.mul ht 3306426) (Row.mul h39 35)) (Row.sum (Row.mul h29 126588) (Row.mul h30 2605)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul h29 1) (Row.mul h30 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 38501) (Row.mul hb.h9 892815))) (Row.sum (Row.sum (Row.mul ht 3214370) (Row.mul h39 35)) (Row.sum (Row.mul h19 143070) (Row.mul h29 2365)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h29 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 83761) (Row.mul hb.h9 3636985))) (Row.sum (Row.sum (Row.mul ht 17663210) (Row.mul h17 785966)) (Row.sum (Row.mul h39 177) (Row.mul h19 32233)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h15 6)) (Row.sum (Row.mul h17 9) (Row.mul h19 10))) (by decide +kernel)
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11370485) (Row.mul hb.h9 26998495))) (Row.sum (Row.mul ht 71003011) (Row.sum (Row.mul h44 2205953) (Row.mul h19 1009)))) (by decide +kernel)
                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                    · rcases miss42 hc h with h42 | h42 | h42 | h42
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 25930758) (Row.mul hb.h9 55660521))) (Row.sum (Row.mul ht 138678959) (Row.sum (Row.mul h44 4569818) (Row.mul h42 1713)))) (by decide +kernel)
                      · rcases miss36 hc h with h36 | h36 | h36 | h36
                        · rcases miss24 hc h with h24 | h24 | h24 | h24
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 50759374) (Row.mul hb.h9 113524551))) (Row.sum (Row.mul ht 272950897) (Row.sum (Row.mul h44 9259826) (Row.mul h47 3389)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 41379584) (Row.mul ht 167240833))) (Row.sum (Row.sum (Row.mul h44 564812) (Row.mul h36 1741)) (Row.sum (Row.mul h24 15) (Row.mul h47 4408339)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 437989) (Row.mul hb.h9 5191019))) (Row.sum (Row.sum (Row.mul ht 14617962) (Row.mul h42 426045)) (Row.sum (Row.mul h47 3814) (Row.mul h34 181)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 22471780) (Row.mul ht 80056440))) (Row.sum (Row.sum (Row.mul h44 249829) (Row.mul h24 941)) (Row.sum (Row.mul h47 19414) (Row.mul h34 2370166)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9842491) (Row.mul ht 30315017))) (Row.sum (Row.sum (Row.mul h44 124556) (Row.mul h19 1153677)) (Row.sum (Row.mul h24 373) (Row.mul h34 11685)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h34 1))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h42 4) (Row.mul h47 4))) (by decide +kernel)
                          · rcases miss25 hc h with h25 | h25 | h25 | h25
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 41616471) (Row.mul ht 166767057))) (Row.sum (Row.mul h36 253) (Row.sum (Row.mul h24 4117775) (Row.mul h34 1568)))) (by decide +kernel)
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 19340581) (Row.mul ht 86318838))) (Row.sum (Row.mul h44 656538) (Row.sum (Row.mul h24 1784600) (Row.mul h47 834)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8267221) (Row.mul ht 33465558))) (Row.sum (Row.sum (Row.mul h44 111292) (Row.mul h36 351)) (Row.sum (Row.mul h34 9482) (Row.mul h47 874100)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20213483) (Row.mul ht 84573034))) (Row.sum (Row.sum (Row.mul h44 12240) (Row.mul h36 879)) (Row.sum (Row.mul h34 2575136) (Row.mul h47 9253)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 24235352) (Row.mul ht 76529296))) (Row.sum (Row.sum (Row.mul h44 337740) (Row.mul h19 2836246)) (Row.sum (Row.mul h25 934) (Row.mul h34 28888)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 10) (Row.sum (Row.mul h24 1) (Row.mul h34 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7744746) (Row.mul ht 34510509))) (Row.sum (Row.mul h44 143195) (Row.sum (Row.mul h36 353) (Row.mul h25 870242)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 324183) (Row.mul hb.h9 8911196))) (Row.sum (Row.sum (Row.mul ht 31934472) (Row.mul h19 1284168)) (Row.sum (Row.mul h36 347) (Row.mul h25 12932)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 8)) (Row.sum (Row.mul h24 3) (Row.mul h25 3))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8864285) (Row.mul ht 32271431))) (Row.sum (Row.sum (Row.mul h44 39224) (Row.mul h19 1275249)) (Row.sum (Row.mul h36 349) (Row.mul h24 31724)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h24 1))) (by decide +kernel)
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 86094407) (Row.mul ht 327811186))) (Row.sum (Row.mul h44 1992684) (Row.sum (Row.mul h36 8424833) (Row.mul h47 3305)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21162245) (Row.mul ht 82675510))) (Row.sum (Row.mul h44 422888) (Row.sum (Row.mul h47 2042392) (Row.mul h43 823)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 86308679) (Row.mul ht 327382641))) (Row.sum (Row.mul h44 886938) (Row.sum (Row.mul h38 3619) (Row.mul h43 9128845)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7918135) (Row.mul ht 34163729))) (Row.sum (Row.sum (Row.mul h44 72320) (Row.mul h36 1025288)) (Row.sum (Row.mul h43 3007) (Row.mul h28 357)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20037113) (Row.mul ht 84925773))) (Row.sum (Row.sum (Row.mul h44 273476) (Row.mul h38 911)) (Row.sum (Row.mul h43 10088) (Row.mul h28 2637900)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h7 7986) (Row.mul hb.h9 223064))) (Row.sum (Row.sum (Row.mul ht 797882) (Row.mul h19 32073)) (Row.sum (Row.mul h38 9) (Row.mul h28 165)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h9 827225) (Row.mul ht 3345550))) (Row.sum (Row.sum (Row.mul h44 17208) (Row.mul h36 89824)) (Row.sum (Row.mul h47 726) (Row.mul h43 33)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4265914) (Row.mul ht 16468172))) (Row.sum (Row.sum (Row.mul h44 46653) (Row.mul h38 181)) (Row.sum (Row.mul h47 3458) (Row.mul h43 461454)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7918135) (Row.mul ht 34163729))) (Row.sum (Row.sum (Row.mul h44 72320) (Row.mul h36 1025288)) (Row.sum (Row.mul h43 3007) (Row.mul h28 357)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20037113) (Row.mul ht 84925773))) (Row.sum (Row.sum (Row.mul h44 273476) (Row.mul h38 911)) (Row.sum (Row.mul h43 10088) (Row.mul h28 2637900)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h7 7986) (Row.mul hb.h9 223064))) (Row.sum (Row.sum (Row.mul ht 797882) (Row.mul h19 32073)) (Row.sum (Row.mul h38 9) (Row.mul h28 165)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul h42 10)) (Row.sum (Row.mul h36 1) (Row.mul h47 10))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 22533576) (Row.mul ht 79932849))) (Row.sum (Row.sum (Row.mul h44 82173) (Row.mul h19 3135612)) (Row.sum (Row.mul h38 901) (Row.mul h36 36236)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h36 1))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 334842) (Row.mul hb.h9 8880622))) (Row.sum (Row.sum (Row.mul ht 31987625) (Row.mul h19 1289772)) (Row.sum (Row.mul h38 359) (Row.mul h42 8681)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h42 2)) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 86094407) (Row.mul ht 327811186))) (Row.sum (Row.mul h44 1992684) (Row.sum (Row.mul h38 8424833) (Row.mul h47 3305)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21162245) (Row.mul ht 82675510))) (Row.sum (Row.mul h44 422888) (Row.sum (Row.mul h47 2042392) (Row.mul h43 823)))) (by decide +kernel)
                            · rcases miss35 hc h with h35 | h35 | h35 | h35
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 1633396) (Row.mul hb.h9 26387039))) (Row.sum (Row.mul ht 72225922) (Row.sum (Row.mul h43 2054614) (Row.mul h35 874)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 6517625) (Row.mul ht 36964749))) (Row.sum (Row.mul h44 223789) (Row.sum (Row.mul h41 357) (Row.mul h35 693829)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 18608123) (Row.mul ht 87783754))) (Row.sum (Row.sum (Row.mul h44 593908) (Row.mul h41 884)) (Row.sum (Row.mul h43 1797348) (Row.mul h35 8323)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h38 1) (Row.mul h47 5)) (Row.sum (Row.mul h43 5) (Row.mul h35 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7084102) (Row.mul ht 35831796))) (Row.sum (Row.sum (Row.mul h44 254653) (Row.mul h38 754065)) (Row.sum (Row.mul h41 355) (Row.mul h43 3216)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 2)) (Row.sum (Row.mul h38 2) (Row.sum (Row.mul h47 3) (Row.mul h43 9)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7018309) (Row.mul ht 35963382))) (Row.sum (Row.sum (Row.mul h44 257783) (Row.mul h38 760499)) (Row.sum (Row.mul h41 355) (Row.mul h47 8558)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h47 2)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 1621736) (Row.mul hb.h9 53710335))) (Row.sum (Row.mul ht 142579329) (Row.sum (Row.mul h30 1881) (Row.mul h41 5438196)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 189612) (Row.mul hb.h9 4330250))) (Row.sum (Row.sum (Row.mul ht 16197292) (Row.mul h19 670952)) (Row.sum (Row.mul h30 191) (Row.mul h41 10943)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h41 2)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 200513365) (Row.mul ht 848973270))) (Row.sum (Row.mul h39 8781) (Row.sum (Row.mul h44 511915) (Row.mul h30 28315251)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 34390) (Row.mul hb.h9 875641))) (Row.sum (Row.sum (Row.mul ht 3248717) (Row.mul h39 35)) (Row.sum (Row.mul h19 146250) (Row.mul h30 5989)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul h38 1) (Row.mul h30 5))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 437429) (Row.mul hb.h9 9147123))) (Row.sum (Row.sum (Row.mul ht 31705754) (Row.mul h39 349)) (Row.sum (Row.mul h19 1390158) (Row.mul h38 15463)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h38 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 83761) (Row.mul hb.h9 3636985))) (Row.sum (Row.sum (Row.mul ht 17663210) (Row.mul h17 785966)) (Row.sum (Row.mul h39 177) (Row.mul h19 32233)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h15 6)) (Row.sum (Row.mul h17 9) (Row.mul h19 10))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 15227) (Row.mul hb.h9 832746))) (Row.sum (Row.sum (Row.mul ht 3334508) (Row.mul h17 140333)) (Row.sum (Row.mul h39 35) (Row.mul h44 1322)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h10 10)) (Row.sum (Row.mul h17 3) (Row.mul h44 8))) (by decide +kernel)
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h7 3982246) (Row.mul hb.h9 17282360))) (Row.sum (Row.mul ht 87448596) (Row.sum (Row.mul h39 2425973) (Row.mul h15 1029)))) (by decide +kernel)
                · rcases miss57 hc h with h57 | h57 | h57 | h57
                  · rcases miss55 hc h with h55 | h55 | h55 | h55
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 30023) (Row.mul hb.h9 6566473))) (Row.sum (Row.mul ht 36844537) (Row.sum (Row.mul h39 1053828) (Row.mul h55 309)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 42795) (Row.mul hb.h9 382749))) (Row.sum (Row.sum (Row.mul ht 1734503) (Row.mul h15 6913)) (Row.sum (Row.mul h57 19) (Row.mul h55 47681)))) (by decide +kernel)
                    · rcases miss9 hc h with h9 | h9 | h9 | h9
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1636228) (Row.mul ht 9227544))) (Row.sum (Row.sum (Row.mul h15 301960) (Row.mul h57 61)) (Row.sum (Row.mul h55 675) (Row.mul h9 40)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 51228) (Row.mul hb.h9 394507))) (Row.sum (Row.sum (Row.mul ht 1710986) (Row.mul h57 19)) (Row.sum (Row.mul h55 3) (Row.mul h9 61234)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 147215) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h15 227743) (Row.mul h9 3311)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h39 2)) (Row.sum (Row.mul h15 6) (Row.mul h9 10))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h39 5)) (Row.sum (Row.mul h15 1) (Row.mul h55 8))) (by decide +kernel)
                  · rcases miss22 hc h with h22 | h22 | h22 | h22
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 5054) (Row.mul hb.h9 1654621))) (Row.sum (Row.sum (Row.mul ht 9186966) (Row.mul h15 25284)) (Row.sum (Row.mul h57 239427) (Row.mul h22 108)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 33815) (Row.mul hb.h9 1740751))) (Row.sum (Row.sum (Row.mul ht 9018498) (Row.mul h23 116)) (Row.sum (Row.mul h57 244866) (Row.mul h22 30454)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 159773) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h15 241950) (Row.mul h22 7896)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 3) (Row.sum (Row.mul h15 2) (Row.mul h22 3)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h9 624266) (Row.mul ht 3751469))) (Row.sum (Row.sum (Row.mul h23 46) (Row.mul h6 1)) (Row.sum (Row.mul h15 122549) (Row.mul h57 2323)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 9)) (Row.sum (Row.mul hb.h11 5) (Row.sum (Row.mul h17 6) (Row.mul h57 6)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 562348) (Row.mul hb.h5 3850944))) (Row.sum (Row.sum (Row.mul hb.h9 1250000) (Row.mul h6 27)) (Row.sum (Row.mul h17 280437) (Row.mul h15 7206)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 2) (Row.mul h15 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 189557) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h17 287057) (Row.mul h39 9191)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 3) (Row.mul h39 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 130196) (Row.mul hb.h5 1000000)) (Row.sum (Row.mul h4 9) (Row.sum (Row.mul h6 2) (Row.mul h17 1280)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h3 4) (Row.sum (Row.mul hb.h5 10) (Row.mul h17 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 1013342) (Row.mul hb.h9 6483606))) (Row.sum (Row.mul ht 37032788) (Row.sum (Row.mul h23 471) (Row.mul h6 1360958)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 79239) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h4 5) (Row.mul h6 1605)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 6)) (Row.sum (Row.mul hb.h5 7) (Row.sum (Row.mul hb.h11 5) (Row.mul h6 2)))) (by decide +kernel)
        · rcases miss39 hc h with h39 | h39 | h39 | h39
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 22467529) (Row.mul hb.h9 31807377))) (Row.sum (Row.mul ht 61385245) (Row.sum (Row.mul h4 2889952) (Row.mul h39 919)))) (by decide +kernel)
          · rcases miss15 hc h with h15 | h15 | h15 | h15
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 18911932) (Row.mul ht 87176137))) (Row.sum (Row.mul h4 329152) (Row.sum (Row.mul h39 2261066) (Row.mul h15 1049)))) (by decide +kernel)
            · rcases miss55 hc h with h55 | h55 | h55 | h55
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 6578409) (Row.mul ht 36843182))) (Row.sum (Row.mul h4 2436) (Row.sum (Row.mul h39 1052638) (Row.mul h55 309)))) (by decide +kernel)
              · rcases miss57 hc h with h57 | h57 | h57 | h57
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 42795) (Row.mul hb.h9 382749))) (Row.sum (Row.sum (Row.mul ht 1734503) (Row.mul h15 6913)) (Row.sum (Row.mul h55 47681) (Row.mul h57 19)))) (by decide +kernel)
                · rcases miss22 hc h with h22 | h22 | h22 | h22
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1656661) (Row.mul ht 9186677))) (Row.sum (Row.sum (Row.mul h4 412) (Row.mul h15 24955)) (Row.sum (Row.mul h57 239514) (Row.mul h22 108)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 33815) (Row.mul hb.h9 1740751))) (Row.sum (Row.sum (Row.mul ht 9018498) (Row.mul h23 116)) (Row.sum (Row.mul h57 244866) (Row.mul h22 30454)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 156714) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h15 242438) (Row.mul h22 7885)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 2)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h15 1) (Row.mul h22 1)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1554390) (Row.mul ht 9391220))) (Row.sum (Row.sum (Row.mul h23 117) (Row.mul h4 1749)) (Row.sum (Row.mul h15 305708) (Row.mul h57 5749)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h4 1)) (Row.sum (Row.mul h55 2) (Row.mul h57 2))) (by decide +kernel)
              · rcases miss21 hc h with h21 | h21 | h21 | h21
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 194153) (Row.mul hb.h9 6143395))) (Row.sum (Row.sum (Row.mul ht 37713209) (Row.mul h15 1204733)) (Row.sum (Row.mul h55 3039) (Row.mul h21 449)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 320531) (Row.mul hb.h9 3933152))) (Row.sum (Row.sum (Row.mul ht 17133697) (Row.mul h23 231)) (Row.sum (Row.mul h55 1723) (Row.mul h21 694824)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 82) (Row.mul hb.h5 2500)) (Row.sum (Row.mul h15 127) (Row.mul h21 6))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 2)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h15 1) (Row.mul h21 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h4 1)) (Row.sum (Row.mul h39 1) (Row.mul h55 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 598123) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h23 3) (Row.sum (Row.mul h4 84118) (Row.mul h15 2805)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h15 1) (Row.mul h15 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1604534) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h23 8) (Row.sum (Row.mul h4 225657) (Row.mul h39 7874)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 1)) (Row.sum (Row.mul h4 1) (Row.mul h39 2))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 45303) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 53208) (Row.sum (Row.mul h11 1) (Row.mul h4 37)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 6) (Row.sum (Row.mul ht 6) (Row.mul h4 1)))) (by decide +kernel)
      · rcases miss12 hc h with h12 | h12 | h12 | h12
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 863423) (Row.mul hb.h9 7433914))) (Row.sum (Row.mul ht 35132172) (Row.sum (Row.mul h23 1222591) (Row.mul h58 409)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 8716437) (Row.mul hb.h9 18550185))) (Row.sum (Row.mul ht 87899630) (Row.sum (Row.mul h58 2971404) (Row.mul h59 783)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 192554) (Row.mul hb.h9 497615))) (Row.sum (Row.mul ht 1504770) (Row.sum (Row.mul h14 23) (Row.mul h59 79811)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 1529816) (Row.mul hb.h9 4174709))) (Row.sum (Row.sum (Row.mul ht 16650581) (Row.mul h14 231)) (Row.sum (Row.mul h58 608684) (Row.mul h59 2817)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h58 1) (Row.mul h59 2)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 32) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 2))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h23 1) (Row.mul h58 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 4375458) (Row.mul hb.h9 5018857))) (Row.sum (Row.mul ht 39962287) (Row.sum (Row.mul h12 503) (Row.mul h14 1527743)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 155630) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 1)) (Row.sum (Row.mul h23 2) (Row.mul h14 2))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 694853) (Row.mul hb.h9 126144))) (Row.sum (Row.mul ht 12247712) (Row.sum (Row.mul h5 118) (Row.mul h12 446525)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 16) (Row.mul hb.h5 1000)) (Row.sum (Row.mul hb.h6 16) (Row.sum (Row.mul h23 48) (Row.mul h12 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 3)) (Row.sum (Row.mul h23 1) (Row.mul h12 1))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 46234) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 54302) (Row.sum (Row.mul h11 1) (Row.mul h23 110)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul ht 1) (Row.mul h23 1)))) (by decide +kernel)
    · rcases miss12 hc h with h12 | h12 | h12 | h12
      · rcases miss31 hc h with h31 | h31 | h31 | h31
        · rcases miss23 hc h with h23 | h23 | h23 | h23
          · rcases miss57 hc h with h57 | h57 | h57 | h57
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2184805) (Row.mul hb.h9 3157421))) (Row.sum (Row.mul ht 6185159) (Row.sum (Row.mul h11 292860) (Row.mul h57 98)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 1496295) (Row.mul hb.h9 7803110))) (Row.sum (Row.sum (Row.mul ht 34393779) (Row.mul h11 206703)) (Row.sum (Row.mul h23 467) (Row.mul h57 886943)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 205479) (Row.mul hb.h9 304780))) (Row.sum (Row.sum (Row.mul ht 640440) (Row.mul h11 29854)) (Row.sum (Row.mul h23 12) (Row.mul h57 379)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h5 4))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h11 1) (Row.mul h57 1)))) (by decide +kernel)
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 863423) (Row.mul hb.h9 7433914))) (Row.sum (Row.mul ht 35132172) (Row.sum (Row.mul h23 1222591) (Row.mul h58 409)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 8716437) (Row.mul hb.h9 18550185))) (Row.sum (Row.mul ht 87899630) (Row.sum (Row.mul h58 2971404) (Row.mul h59 783)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1296385) (Row.mul hb.h9 2339234))) (Row.sum (Row.mul ht 7821533) (Row.sum (Row.mul h31 101) (Row.mul h59 411974)))) (by decide +kernel)
              · rcases miss14 hc h with h14 | h14 | h14 | h14
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 1529816) (Row.mul hb.h9 4174709))) (Row.sum (Row.sum (Row.mul ht 16650581) (Row.mul h58 608684)) (Row.sum (Row.mul h59 2817) (Row.mul h14 231)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 934460) (Row.mul hb.h9 1310421))) (Row.sum (Row.sum (Row.mul ht 9879158) (Row.mul h31 104)) (Row.sum (Row.mul h59 1218) (Row.mul h14 373388)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 155630) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h11 2)) (Row.sum (Row.mul h23 5) (Row.sum (Row.mul h58 4) (Row.mul h14 10)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h58 1) (Row.mul h59 2)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 32) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 5) (Row.mul ht 5))) (Row.sum (Row.mul h11 1) (Row.sum (Row.mul h23 1) (Row.mul h58 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 138338) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h11 22736) (Row.mul h23 733)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 8) (Row.mul hb.h5 5))) (Row.sum (Row.mul hb.h6 2) (Row.sum (Row.mul h11 1) (Row.mul h23 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1304624) (Row.mul hb.h5 261768))) (Row.sum (Row.sum (Row.mul hb.h9 1856489) (Row.mul ht 8787023)) (Row.sum (Row.mul h12 124) (Row.mul h31 407129)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1377916) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 6) (Row.sum (Row.mul h11 226463) (Row.mul h31 13878)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2) (Row.mul hb.h3 7)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h11 1) (Row.mul h31 1)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 694853) (Row.mul hb.h9 126144))) (Row.sum (Row.mul ht 12247712) (Row.sum (Row.mul h5 118) (Row.mul h12 446525)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 129840) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h11 21340) (Row.mul h12 437)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5) (Row.sum (Row.mul hb.h3 7) (Row.mul hb.h5 10))) (Row.sum (Row.mul hb.h11 2) (Row.sum (Row.mul h11 1) (Row.mul h12 1)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000) (Row.sum (Row.mul hb.h3 5754) (Row.mul hb.h4 198))) (Row.sum (Row.sum (Row.mul hb.h5 5556) (Row.mul hb.h6 5556)) (Row.sum (Row.mul hb.h7 16667) (Row.mul h11 2)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 15) (Row.mul hb.h4 13))) (Row.sum (Row.mul hb.h7 6) (Row.sum (Row.mul hb.h10 1) (Row.mul h11 1)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000) (Row.sum (Row.mul hb.h3 8646) (Row.mul hb.h9 11473))) (Row.sum (Row.mul hb.h12 32) (Row.sum (Row.mul ht 2055) (Row.mul h5 2055)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000) (Row.sum (Row.mul hb.h3 4238) (Row.mul hb.h5 3447))) (Row.sum (Row.sum (Row.mul hb.h6 5819) (Row.mul hb.h7 15085)) (Row.sum (Row.mul hb.h8 791) (Row.mul h5 2)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 20) (Row.mul hb.h4 16))) (Row.sum (Row.sum (Row.mul hb.h7 2) (Row.mul hb.h10 5)) (Row.sum (Row.mul ht 2) (Row.mul h5 1)))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
