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
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 23657489) (Row.mul hb.h9 82089279))) (Row.sum (Row.mul ht 85821441) (Row.sum (Row.mul h16 1607) (Row.mul h49 956)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 48633299) (Row.mul hb.h9 115287487))) (Row.sum (Row.mul ht 269425027) (Row.sum (Row.mul h16 4281) (Row.mul h49 8899140)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 101714) (Row.mul hb.h5 1000000)) (Row.sum (Row.mul h3 7) (Row.sum (Row.mul h16 1) (Row.mul h49 1152)))) (by decide +kernel)
                        · exact Row.reject hx (Row.mul h49 1) (by decide +kernel)
                      · rcases miss19 hc h with h19 | h19 | h19 | h19
                        · rcases miss45 hc h with h45 | h45 | h45 | h45
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 2255304) (Row.mul hb.h9 7950895))) (Row.sum (Row.mul ht 9098211) (Row.sum (Row.mul h19 163) (Row.mul h45 95)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 22652291) (Row.mul hb.h9 54189797))) (Row.sum (Row.mul ht 141620405) (Row.sum (Row.mul h19 2149) (Row.mul h45 4386742)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 174713) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h16 275862) (Row.sum (Row.mul h19 1) (Row.mul h45 6389)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h16 1) (Row.mul h45 5)) (by decide +kernel)
                        · rcases miss46 hc h with h46 | h46 | h46 | h46
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 48219388) (Row.mul hb.h9 160776892))) (Row.sum (Row.sum (Row.mul ht 178446217) (Row.mul h19 371705)) (Row.sum (Row.mul h46 1885) (Row.mul h42 2779)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 132828717) (Row.mul hb.h9 416368332))) (Row.sum (Row.sum (Row.mul ht 417263336) (Row.mul h46 4403)) (Row.sum (Row.mul h34 4860) (Row.mul h47 2597)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 46731303) (Row.mul ht 156537395))) (Row.sum (Row.mul h17 663) (Row.sum (Row.mul h34 1318) (Row.mul h47 4176823)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h9 48061) (Row.mul ht 153879))) (Row.sum (Row.sum (Row.mul h17 1) (Row.mul h19 5834)) (Row.sum (Row.mul h34 1) (Row.mul h47 111)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 46155747) (Row.mul ht 157688507))) (Row.sum (Row.mul h46 112) (Row.sum (Row.mul h34 4469958) (Row.mul h47 1719)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 24770238) (Row.mul ht 75459524))) (Row.sum (Row.mul h17 983) (Row.sum (Row.mul h46 118) (Row.mul h47 1777819)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 157292) (Row.mul hb.h9 852302))) (Row.sum (Row.sum (Row.mul ht 3177426) (Row.mul h17 41)) (Row.sum (Row.mul h19 120116) (Row.mul h47 2299)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 149924) (Row.mul hb.h9 872080))) (Row.sum (Row.sum (Row.mul ht 3143397) (Row.mul h17 41)) (Row.sum (Row.mul h19 116907) (Row.mul h34 1076)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul hb.h3 9) (Row.sum (Row.mul h42 6) (Row.mul h34 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 166868) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h17 1) (Row.sum (Row.mul h19 263476) (Row.mul h42 4882)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h42 1)) (by decide +kernel)
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 126443599) (Row.mul hb.h9 285082700))) (Row.sum (Row.mul ht 679834600) (Row.sum (Row.mul h46 23004287) (Row.mul h47 9076)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 49612616) (Row.mul ht 150774768))) (Row.sum (Row.mul h17 1967) (Row.sum (Row.mul h44 248) (Row.mul h47 3548395)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 157292) (Row.mul hb.h9 852302))) (Row.sum (Row.sum (Row.mul ht 3177426) (Row.mul h17 41)) (Row.sum (Row.mul h19 120116) (Row.mul h47 2299)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 398350) (Row.mul hb.h5 3920192))) (Row.sum (Row.sum (Row.mul hb.h9 1250000) (Row.mul h17 19)) (Row.sum (Row.mul h19 300026) (Row.mul h46 5757)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h46 5)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 107810) (Row.sum (Row.mul hb.h5 2000000) (Row.mul h6 1))) (Row.sum (Row.mul h3 1) (Row.sum (Row.mul h16 141486) (Row.mul h19 12302)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul h16 6) (Row.mul h19 8)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 258453) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h17 3) (Row.sum (Row.mul h3 19) (Row.mul h16 6157)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 9) (Row.sum (Row.mul hb.h5 10) (Row.mul h16 4))) (by decide +kernel)
                    · rcases miss47 hc h with h47 | h47 | h47 | h47
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 126443599) (Row.mul hb.h9 285082700))) (Row.sum (Row.mul ht 679834600) (Row.sum (Row.mul h44 23004287) (Row.mul h47 9076)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8655834) (Row.mul ht 32688332))) (Row.sum (Row.mul h17 419) (Row.sum (Row.mul h44 217042) (Row.mul h47 713040)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 3136038) (Row.mul hb.h9 15176839))) (Row.sum (Row.sum (Row.mul ht 19646322) (Row.mul h17 417)) (Row.sum (Row.mul h3 178) (Row.mul h47 13994)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h47 2)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 215337) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h6 3) (Row.sum (Row.mul h3 14) (Row.mul h44 2240)))) (by decide +kernel)
                    · exact Row.reject hx (Row.mul h44 1) (by decide +kernel)
                  · rcases miss2 hc h with h2 | h2 | h2 | h2
                    · rcases miss19 hc h with h19 | h19 | h19 | h19
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 14849016) (Row.mul hb.h9 33808025))) (Row.sum (Row.sum (Row.mul ht 57383950) (Row.mul h3 2368194)) (Row.sum (Row.mul h2 250) (Row.mul h19 901)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 3078111) (Row.mul hb.h9 6641386))) (Row.sum (Row.sum (Row.mul ht 11717227) (Row.mul h17 213)) (Row.sum (Row.mul h3 446350) (Row.mul h19 52677)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h7 22742) (Row.mul hb.h9 801622))) (Row.sum (Row.sum (Row.mul ht 879700) (Row.mul h4 9)) (Row.sum (Row.mul h2 31) (Row.mul h19 2265)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h15 1) (Row.mul h19 2))) (by decide +kernel)
                    · rcases miss18 hc h with h18 | h18 | h18 | h18
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 16517064) (Row.mul hb.h9 33722860))) (Row.sum (Row.sum (Row.mul ht 57554281) (Row.mul h3 2380761)) (Row.sum (Row.mul h2 104287) (Row.mul h18 1021)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 30672940) (Row.mul hb.h9 66159352))) (Row.sum (Row.sum (Row.mul ht 117681297) (Row.mul h17 2131)) (Row.sum (Row.mul h3 4461758) (Row.mul h18 522520)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 109340) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h2 165577) (Row.mul h18 4629)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.sum (Row.mul h2 4) (Row.mul h18 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 12074) (Row.mul hb.h5 100000)) (Row.sum (Row.mul h4 1) (Row.mul h2 57))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 2)) (Row.sum (Row.mul hb.h15 10) (Row.mul h2 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 284942) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h4 21) (Row.sum (Row.mul h17 3) (Row.mul h3 4609)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h4 5) (Row.mul h3 3)) (by decide +kernel)
                · rcases miss46 hc h with h46 | h46 | h46 | h46
                  · rcases miss47 hc h with h47 | h47 | h47 | h47
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 51795802) (Row.mul hb.h9 163182164))) (Row.sum (Row.sum (Row.mul ht 173635671) (Row.mul h13 1230993)) (Row.sum (Row.mul h46 1779) (Row.mul h47 2805)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 24770238) (Row.mul ht 75459524))) (Row.sum (Row.mul h17 983) (Row.sum (Row.mul h46 118) (Row.mul h47 1777819)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 756786) (Row.mul hb.h9 1396860))) (Row.sum (Row.sum (Row.mul ht 2206280) (Row.mul h17 43)) (Row.sum (Row.mul h13 130632) (Row.mul h47 1676)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                  · rcases miss47 hc h with h47 | h47 | h47 | h47
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 126443599) (Row.mul hb.h9 285082700))) (Row.sum (Row.mul ht 679834600) (Row.sum (Row.mul h46 23004287) (Row.mul h47 9076)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8655834) (Row.mul ht 32688332))) (Row.sum (Row.mul h17 419) (Row.sum (Row.mul h46 217042) (Row.mul h47 713040)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 756786) (Row.mul hb.h9 1396860))) (Row.sum (Row.sum (Row.mul ht 2206280) (Row.mul h17 43)) (Row.sum (Row.mul h13 130632) (Row.mul h47 1676)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.mul h47 3)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 501141) (Row.mul hb.h5 596575))) (Row.sum (Row.sum (Row.mul hb.h9 625000) (Row.mul h17 11)) (Row.sum (Row.mul h13 69645) (Row.mul h46 895)))) (by decide +kernel)
                  · exact Row.reject hx (Row.mul h46 1) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 217831) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h4 14) (Row.sum (Row.mul h6 3) (Row.mul h13 1391)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul ht 1) (Row.mul h13 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1680935) (Row.mul hb.h9 3367430))) (Row.sum (Row.mul ht 5765140) (Row.sum (Row.mul h17 107) (Row.mul h10 297581)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 54570) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h4 4) (Row.sum (Row.mul h6 1) (Row.mul h10 228)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 2) (Row.sum (Row.mul ht 1) (Row.mul h10 1)))) (by decide +kernel)
            · rcases miss39 hc h with h39 | h39 | h39 | h39
              · rcases miss44 hc h with h44 | h44 | h44 | h44
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 4472808) (Row.mul hb.h9 15908027))) (Row.sum (Row.mul ht 18183946) (Row.sum (Row.mul h44 198) (Row.mul h19 327)))) (by decide +kernel)
                  · rcases miss29 hc h with h29 | h29 | h29 | h29
                    · rcases miss40 hc h with h40 | h40 | h40 | h40
                      · rcases miss45 hc h with h45 | h45 | h45 | h45
                        · rcases miss26 hc h with h26 | h26 | h26 | h26
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 24370519) (Row.mul hb.h9 82942075))) (Row.sum (Row.sum (Row.mul ht 84115849) (Row.mul h45 981)) (Row.sum (Row.mul h26 646) (Row.mul h47 795)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 5121892) (Row.mul ht 14756215))) (Row.sum (Row.mul h45 23) (Row.sum (Row.mul h26 190) (Row.mul h47 376801)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 369021) (Row.mul hb.h9 2239454))) (Row.sum (Row.sum (Row.mul ht 7744327) (Row.mul h19 314386)) (Row.sum (Row.mul h26 99) (Row.mul h47 6259)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.sum (Row.mul hb.h4 1) (Row.mul h47 1))) (by decide +kernel)
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 46526638) (Row.mul hb.h9 158177960))) (Row.sum (Row.sum (Row.mul ht 183644080) (Row.mul h45 1840)) (Row.sum (Row.mul h26 553360) (Row.mul h42 2799)))) (by decide +kernel)
                            · rcases miss36 hc h with h36 | h36 | h36 | h36
                              · rcases miss34 hc h with h34 | h34 | h34 | h34
                                · rcases miss47 hc h with h47 | h47 | h47 | h47
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 52229791) (Row.mul hb.h9 166229246))) (Row.sum (Row.sum (Row.mul ht 167541507) (Row.mul h45 1806)) (Row.sum (Row.mul h34 1515) (Row.mul h47 1410)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 22557340) (Row.mul ht 79885321))) (Row.sum (Row.mul h36 450) (Row.sum (Row.mul h34 503) (Row.mul h47 2213538)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 29241) (Row.mul hb.h9 2098011))) (Row.sum (Row.sum (Row.mul ht 8282048) (Row.mul h19 338580)) (Row.sum (Row.mul h29 98) (Row.mul h47 6295)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                                · rcases miss47 hc h with h47 | h47 | h47 | h47
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 46155747) (Row.mul ht 157688507))) (Row.sum (Row.mul h45 112) (Row.sum (Row.mul h34 4469958) (Row.mul h47 1719)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 87493505) (Row.mul ht 325012991))) (Row.sum (Row.sum (Row.mul h45 173) (Row.mul h36 3680)) (Row.sum (Row.mul h34 3052831) (Row.mul h47 6107860)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 29241) (Row.mul hb.h9 2098011))) (Row.sum (Row.sum (Row.mul ht 8282048) (Row.mul h19 338580)) (Row.sum (Row.mul h29 98) (Row.mul h47 6295)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · rcases miss24 hc h with h24 | h24 | h24 | h24
                                    · rcases miss27 hc h with h27 | h27 | h27 | h27
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 120672) (Row.mul hb.h9 946092))) (Row.sum (Row.sum (Row.mul ht 3017311) (Row.mul h19 126731)) (Row.sum (Row.mul h34 1249) (Row.mul h27 39)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 120576) (Row.mul hb.h9 946349))) (Row.sum (Row.sum (Row.mul ht 3016870) (Row.mul h19 126689)) (Row.sum (Row.mul h34 1232) (Row.mul h24 39)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 120576) (Row.mul hb.h9 946349))) (Row.sum (Row.sum (Row.mul ht 3016870) (Row.mul h19 126689)) (Row.sum (Row.mul h34 1232) (Row.mul h24 39)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h6 3)) (Row.sum (Row.mul h26 10) (Row.mul h27 9))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 129895) (Row.mul hb.h9 929769))) (Row.sum (Row.sum (Row.mul ht 3043041) (Row.mul h19 125871)) (Row.sum (Row.mul h34 1228) (Row.mul h25 39)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 129895) (Row.mul hb.h9 929769))) (Row.sum (Row.sum (Row.mul ht 3043041) (Row.mul h19 125871)) (Row.sum (Row.mul h34 1228) (Row.mul h25 39)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h6 3)) (Row.sum (Row.mul h26 10) (Row.mul h24 9))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 9460) (Row.mul hb.h9 2152189))) (Row.sum (Row.sum (Row.mul ht 8188528) (Row.mul h19 329753)) (Row.sum (Row.mul h29 98) (Row.mul h34 2946)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 5751) (Row.mul hb.h9 2162348))) (Row.sum (Row.sum (Row.mul ht 8170991) (Row.mul h19 328098)) (Row.sum (Row.mul h29 98) (Row.mul h25 3535)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h4 1)) (Row.sum (Row.mul hb.h6 3) (Row.sum (Row.mul h26 10) (Row.mul h25 9)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul h26 1) (Row.sum (Row.mul h42 10) (Row.mul h34 10))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · rcases miss47 hc h with h47 | h47 | h47 | h47
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 49009111) (Row.mul ht 151981777))) (Row.sum (Row.mul h45 214) (Row.sum (Row.mul h36 4170030) (Row.mul h47 1671)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 47512803) (Row.mul ht 154974393))) (Row.sum (Row.mul h45 183) (Row.sum (Row.mul h43 1675) (Row.mul h47 4043442)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 29241) (Row.mul hb.h9 2098011))) (Row.sum (Row.sum (Row.mul ht 8282048) (Row.mul h19 338580)) (Row.sum (Row.mul h29 98) (Row.mul h47 6295)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                                · rcases miss37 hc h with h37 | h37 | h37 | h37
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43496332) (Row.mul ht 163007336))) (Row.sum (Row.mul h45 157) (Row.sum (Row.mul h43 4168896) (Row.mul h37 1691)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 243317768) (Row.mul ht 763364464))) (Row.sum (Row.mul h40 9054) (Row.sum (Row.mul h45 707) (Row.mul h37 23194732)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 8007) (Row.mul hb.h9 2156169))) (Row.sum (Row.sum (Row.mul ht 8181657) (Row.mul h19 329104)) (Row.sum (Row.mul h29 98) (Row.mul h37 2669)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 9)) (Row.sum (Row.mul hb.h11 5) (Row.sum (Row.mul h43 7) (Row.mul h37 10)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 3485) (Row.mul hb.h9 443671))) (Row.sum (Row.sum (Row.mul ht 1612657) (Row.mul h19 66025)) (Row.sum (Row.mul h43 466) (Row.mul h28 19)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 11106) (Row.mul hb.h9 2147681))) (Row.sum (Row.sum (Row.mul ht 8196309) (Row.mul h19 330487)) (Row.sum (Row.mul h29 98) (Row.mul h43 2328)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 165706) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 258830) (Row.sum (Row.mul h29 1) (Row.mul h28 3706)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h26 2) (Row.sum (Row.mul h42 6) (Row.mul h43 10)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 9110) (Row.mul hb.h9 2153148))) (Row.sum (Row.sum (Row.mul ht 8186871) (Row.mul h19 329596)) (Row.sum (Row.mul h29 98) (Row.mul h36 4113)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h26 4) (Row.mul h36 4)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 168790) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 263648) (Row.sum (Row.mul h29 1) (Row.mul h42 4883)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 4)) (Row.sum (Row.mul h26 3) (Row.mul h42 8))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 8804) (Row.mul hb.h9 2153984))) (Row.sum (Row.sum (Row.mul ht 8185429) (Row.mul h19 329460)) (Row.sum (Row.mul h29 98) (Row.mul h26 3847)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 9) (Row.mul h26 1))) (by decide +kernel)
                        · rcases miss42 hc h with h42 | h42 | h42 | h42
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 51683778) (Row.mul hb.h9 111846457))) (Row.sum (Row.mul ht 276307086) (Row.sum (Row.mul h45 9081526) (Row.mul h42 3665)))) (by decide +kernel)
                          · rcases miss36 hc h with h36 | h36 | h36 | h36
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 126443599) (Row.mul hb.h9 285082700))) (Row.sum (Row.mul ht 679834600) (Row.sum (Row.mul h45 23004287) (Row.mul h47 9076)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 22557340) (Row.mul ht 79885321))) (Row.sum (Row.mul h36 450) (Row.sum (Row.mul h34 503) (Row.mul h47 2213538)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 29241) (Row.mul hb.h9 2098011))) (Row.sum (Row.sum (Row.mul ht 8282048) (Row.mul h19 338580)) (Row.sum (Row.mul h29 98) (Row.mul h47 6295)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43184623) (Row.mul ht 163630754))) (Row.sum (Row.mul h45 512548) (Row.sum (Row.mul h34 4485455) (Row.mul h47 1771)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 82863431) (Row.mul ht 334273138))) (Row.sum (Row.sum (Row.mul h45 802470) (Row.mul h36 3765)) (Row.sum (Row.mul h34 2762011) (Row.mul h47 6402721)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 29241) (Row.mul hb.h9 2098011))) (Row.sum (Row.sum (Row.mul ht 8282048) (Row.mul h19 338580)) (Row.sum (Row.mul h29 98) (Row.mul h47 6295)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h42 4) (Row.mul h47 4))) (by decide +kernel)
                              · rcases miss24 hc h with h24 | h24 | h24 | h24
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 120576) (Row.mul hb.h9 946349))) (Row.sum (Row.sum (Row.mul ht 3016870) (Row.mul h19 126689)) (Row.sum (Row.mul h34 1232) (Row.mul h24 39)))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 129895) (Row.mul hb.h9 929769))) (Row.sum (Row.sum (Row.mul ht 3043041) (Row.mul h19 125871)) (Row.sum (Row.mul h34 1228) (Row.mul h25 39)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 9460) (Row.mul hb.h9 2152189))) (Row.sum (Row.sum (Row.mul ht 8188528) (Row.mul h19 329753)) (Row.sum (Row.mul h29 98) (Row.mul h34 2946)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 5751) (Row.mul hb.h9 2162348))) (Row.sum (Row.sum (Row.mul ht 8170991) (Row.mul h19 328098)) (Row.sum (Row.mul h29 98) (Row.mul h25 3535)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 8)) (Row.sum (Row.mul h24 3) (Row.mul h25 3))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 9460) (Row.mul hb.h9 2152189))) (Row.sum (Row.sum (Row.mul ht 8188528) (Row.mul h19 329753)) (Row.sum (Row.mul h29 98) (Row.mul h34 2946)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h24 1))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h34 1))) (by decide +kernel)
                            · rcases miss47 hc h with h47 | h47 | h47 | h47
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4334310) (Row.mul ht 16331380))) (Row.sum (Row.mul h45 98071) (Row.sum (Row.mul h36 419769) (Row.mul h47 177)))) (by decide +kernel)
                              · rcases miss37 hc h with h37 | h37 | h37 | h37
                                · rcases miss43 hc h with h43 | h43 | h43 | h43
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 95136096) (Row.mul ht 309727808))) (Row.sum (Row.mul h44 384) (Row.sum (Row.mul h47 8075986) (Row.mul h43 3351)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 87082327) (Row.mul ht 325835346))) (Row.sum (Row.mul h44 329) (Row.sum (Row.mul h37 3383) (Row.mul h43 8328075)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 11106) (Row.mul hb.h9 2147681))) (Row.sum (Row.sum (Row.mul ht 8196309) (Row.mul h19 330487)) (Row.sum (Row.mul h29 98) (Row.mul h43 2328)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h43 1))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 487012918) (Row.mul ht 1525974164))) (Row.sum (Row.mul h44 1486) (Row.sum (Row.mul h40 18113) (Row.mul h37 46333491)))) (by decide +kernel)
                                · rcases miss43 hc h with h43 | h43 | h43 | h43
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 8007) (Row.mul hb.h9 2156169))) (Row.sum (Row.sum (Row.mul ht 8181657) (Row.mul h19 329104)) (Row.sum (Row.mul h29 98) (Row.mul h37 2669)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 8007) (Row.mul hb.h9 2156169))) (Row.sum (Row.sum (Row.mul ht 8181657) (Row.mul h19 329104)) (Row.sum (Row.mul h29 98) (Row.mul h37 2669)))) (by decide +kernel)
                                  · rcases miss28 hc h with h28 | h28 | h28 | h28
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 3485) (Row.mul hb.h9 443671))) (Row.sum (Row.sum (Row.mul ht 1612657) (Row.mul h19 66025)) (Row.sum (Row.mul h43 466) (Row.mul h28 19)))) (by decide +kernel)
                                    · rcases miss38 hc h with h38 | h38 | h38 | h38
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 11106) (Row.mul hb.h9 2147681))) (Row.sum (Row.sum (Row.mul ht 8196309) (Row.mul h19 330487)) (Row.sum (Row.mul h29 98) (Row.mul h43 2328)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 11106) (Row.mul hb.h9 2147681))) (Row.sum (Row.sum (Row.mul ht 8196309) (Row.mul h19 330487)) (Row.sum (Row.mul h29 98) (Row.mul h43 2328)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 9369) (Row.mul hb.h9 2152436))) (Row.sum (Row.sum (Row.mul ht 8188100) (Row.mul h19 329712)) (Row.sum (Row.mul h29 98) (Row.mul h38 3820)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h4 1)) (Row.sum (Row.mul h36 4) (Row.sum (Row.mul h28 7) (Row.mul h38 10)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 165706) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 258830) (Row.sum (Row.mul h29 1) (Row.mul h28 3706)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 1)) (Row.sum (Row.mul h42 6) (Row.sum (Row.mul h36 1) (Row.mul h37 10)))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 29241) (Row.mul hb.h9 2098011))) (Row.sum (Row.sum (Row.mul ht 8282048) (Row.mul h19 338580)) (Row.sum (Row.mul h29 98) (Row.mul h47 6295)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 29241) (Row.mul hb.h9 2098011))) (Row.sum (Row.sum (Row.mul ht 8282048) (Row.mul h19 338580)) (Row.sum (Row.mul h29 98) (Row.mul h47 6295)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 3485) (Row.mul hb.h9 443671))) (Row.sum (Row.sum (Row.mul ht 1612657) (Row.mul h19 66025)) (Row.sum (Row.mul h43 466) (Row.mul h28 19)))) (by decide +kernel)
                                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 11106) (Row.mul hb.h9 2147681))) (Row.sum (Row.sum (Row.mul ht 8196309) (Row.mul h19 330487)) (Row.sum (Row.mul h29 98) (Row.mul h43 2328)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 11106) (Row.mul hb.h9 2147681))) (Row.sum (Row.sum (Row.mul ht 8196309) (Row.mul h19 330487)) (Row.sum (Row.mul h29 98) (Row.mul h43 2328)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 9369) (Row.mul hb.h9 2152436))) (Row.sum (Row.sum (Row.mul ht 8188100) (Row.mul h19 329712)) (Row.sum (Row.mul h29 98) (Row.mul h38 3820)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h4 1)) (Row.sum (Row.mul h36 4) (Row.sum (Row.mul h28 7) (Row.mul h38 10)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 165706) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 258830) (Row.sum (Row.mul h29 1) (Row.mul h28 3706)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul h42 10)) (Row.sum (Row.mul h36 1) (Row.mul h47 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 9110) (Row.mul hb.h9 2153148))) (Row.sum (Row.sum (Row.mul ht 8186871) (Row.mul h19 329596)) (Row.sum (Row.mul h29 98) (Row.mul h36 4113)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h36 1))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 168790) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 263648) (Row.sum (Row.mul h29 1) (Row.mul h42 4883)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h42 2)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 177688) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 277546) (Row.sum (Row.mul h29 1) (Row.mul h45 6687)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h45 5)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 3153125) (Row.mul hb.h9 100145906))) (Row.sum (Row.mul ht 299708187) (Row.sum (Row.mul h29 3879) (Row.mul h40 10628255)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 184519) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 288216) (Row.sum (Row.mul h29 1) (Row.mul h40 13062)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 3) (Row.mul h40 2))) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 224385721) (Row.mul ht 801228558))) (Row.sum (Row.mul h44 1210) (Row.sum (Row.mul h29 20772032) (Row.mul h41 8901)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 8439942) (Row.mul hb.h9 269729895))) (Row.sum (Row.mul ht 710540210) (Row.sum (Row.mul h30 10087) (Row.mul h41 27042302)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h5 199180) (Row.mul hb.h9 917138))) (Row.sum (Row.sum (Row.mul ht 3165724) (Row.mul h19 146955)) (Row.sum (Row.mul h30 41) (Row.mul h41 2593)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h41 2)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 204633224) (Row.mul ht 840733552))) (Row.sum (Row.mul h39 9376) (Row.sum (Row.mul h44 109) (Row.mul h30 28170235)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 90908) (Row.mul hb.h9 2208270))) (Row.sum (Row.sum (Row.mul ht 8083460) (Row.mul h39 94)) (Row.sum (Row.mul h19 362613) (Row.mul h30 14316)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul h29 1) (Row.mul h30 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 187408) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h19 283801) (Row.mul h29 11916)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h29 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 100696) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h17 152489) (Row.mul h19 13195)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h15 6)) (Row.sum (Row.mul h17 9) (Row.mul h19 10))) (by decide +kernel)
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 22652291) (Row.mul hb.h9 54189797))) (Row.sum (Row.mul ht 141620405) (Row.sum (Row.mul h44 4386742) (Row.mul h19 2149)))) (by decide +kernel)
                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                    · rcases miss42 hc h with h42 | h42 | h42 | h42
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 51683778) (Row.mul hb.h9 111846457))) (Row.sum (Row.mul ht 276307086) (Row.sum (Row.mul h44 9081526) (Row.mul h42 3665)))) (by decide +kernel)
                      · rcases miss36 hc h with h36 | h36 | h36 | h36
                        · rcases miss24 hc h with h24 | h24 | h24 | h24
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 126443599) (Row.mul hb.h9 285082700))) (Row.sum (Row.mul ht 679834600) (Row.sum (Row.mul h44 23004287) (Row.mul h47 9076)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 85264306) (Row.mul ht 329471388))) (Row.sum (Row.sum (Row.mul h44 1283506) (Row.mul h36 2932)) (Row.sum (Row.mul h24 885) (Row.mul h47 8616312)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 322444) (Row.mul hb.h9 2309483))) (Row.sum (Row.sum (Row.mul ht 7639200) (Row.mul h19 325935)) (Row.sum (Row.mul h24 98) (Row.mul h47 6580)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 322444) (Row.mul hb.h9 2309483))) (Row.sum (Row.sum (Row.mul ht 7639200) (Row.mul h19 325935)) (Row.sum (Row.mul h24 98) (Row.mul h47 6580)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 322444) (Row.mul hb.h9 2309483))) (Row.sum (Row.sum (Row.mul ht 7639200) (Row.mul h19 325935)) (Row.sum (Row.mul h24 98) (Row.mul h47 6580)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h34 1))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h42 4) (Row.mul h47 4))) (by decide +kernel)
                          · rcases miss25 hc h with h25 | h25 | h25 | h25
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 20918471) (Row.mul ht 83163058))) (Row.sum (Row.mul h36 151) (Row.sum (Row.mul h24 2050191) (Row.mul h34 821)))) (by decide +kernel)
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 38995282) (Row.mul ht 172009437))) (Row.sum (Row.mul h44 1296175) (Row.sum (Row.mul h24 3556606) (Row.mul h47 1787)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 82863431) (Row.mul ht 334273138))) (Row.sum (Row.sum (Row.mul h44 802470) (Row.mul h36 3765)) (Row.sum (Row.mul h34 2762011) (Row.mul h47 6402721)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 345705) (Row.mul hb.h9 2268157))) (Row.sum (Row.sum (Row.mul ht 7704408) (Row.mul h19 323860)) (Row.sum (Row.mul h25 98) (Row.mul h47 6560)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 1) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 129895) (Row.mul hb.h9 929769))) (Row.sum (Row.sum (Row.mul ht 3043041) (Row.mul h19 125871)) (Row.sum (Row.mul h25 39) (Row.mul h34 1228)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 10) (Row.sum (Row.mul h24 1) (Row.mul h34 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 38998495) (Row.mul ht 172003011))) (Row.sum (Row.mul h44 702398) (Row.sum (Row.mul h36 1893) (Row.mul h25 4331200)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 75211) (Row.mul hb.h9 2242898))) (Row.sum (Row.sum (Row.mul ht 7957795) (Row.mul h19 318902)) (Row.sum (Row.mul h36 93) (Row.mul h25 3073)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 8)) (Row.sum (Row.mul h24 3) (Row.mul h25 3))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 90932) (Row.mul hb.h9 2200071))) (Row.sum (Row.sum (Row.mul ht 8031659) (Row.mul h19 325883)) (Row.sum (Row.mul h36 93) (Row.mul h24 7784)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h24 1))) (by decide +kernel)
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4334310) (Row.mul ht 16331380))) (Row.sum (Row.mul h44 98071) (Row.sum (Row.mul h36 419769) (Row.mul h47 177)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 42625296) (Row.mul ht 164749407))) (Row.sum (Row.mul h44 829477) (Row.sum (Row.mul h47 4075220) (Row.mul h43 1759)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 86851122) (Row.mul ht 326297757))) (Row.sum (Row.mul h44 860662) (Row.sum (Row.mul h38 3891) (Row.mul h43 9084082)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 3485) (Row.mul hb.h9 443671))) (Row.sum (Row.sum (Row.mul ht 1612657) (Row.mul h19 66025)) (Row.sum (Row.mul h43 466) (Row.mul h28 19)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 153026) (Row.mul hb.h9 4477816))) (Row.sum (Row.sum (Row.mul ht 15929598) (Row.mul h19 639463)) (Row.sum (Row.mul h38 193) (Row.mul h43 3933)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 165136) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 258757) (Row.sum (Row.mul h38 1) (Row.mul h28 3704)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 249151) (Row.mul hb.h9 2166130))) (Row.sum (Row.sum (Row.mul ht 7980877) (Row.mul h19 321825)) (Row.sum (Row.mul h47 5984) (Row.mul h43 86)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 91884) (Row.mul hb.h9 2197033))) (Row.sum (Row.sum (Row.mul ht 8037022) (Row.mul h19 326558)) (Row.sum (Row.mul h38 97) (Row.mul h47 5317)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 3485) (Row.mul hb.h9 443671))) (Row.sum (Row.sum (Row.mul ht 1612657) (Row.mul h19 66025)) (Row.sum (Row.mul h43 466) (Row.mul h28 19)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 153026) (Row.mul hb.h9 4477816))) (Row.sum (Row.sum (Row.mul ht 15929598) (Row.mul h19 639463)) (Row.sum (Row.mul h38 193) (Row.mul h43 3933)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 165136) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 258757) (Row.sum (Row.mul h38 1) (Row.mul h28 3704)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul h42 10)) (Row.sum (Row.mul h36 1) (Row.mul h47 10))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 149642) (Row.mul hb.h9 4487037))) (Row.sum (Row.sum (Row.mul ht 15913696) (Row.mul h19 637960)) (Row.sum (Row.mul h38 193) (Row.mul h36 6948)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h36 1))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 168208) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h19 263571) (Row.sum (Row.mul h38 1) (Row.mul h42 4881)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h42 2)) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4334310) (Row.mul ht 16331380))) (Row.sum (Row.mul h44 98071) (Row.sum (Row.mul h38 419769) (Row.mul h47 177)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 42625296) (Row.mul ht 164749407))) (Row.sum (Row.mul h44 829477) (Row.sum (Row.mul h47 4075220) (Row.mul h43 1759)))) (by decide +kernel)
                            · rcases miss35 hc h with h35 | h35 | h35 | h35
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000000) (Row.sum (Row.mul hb.h3 67033014) (Row.mul hb.h9 1061335771))) (Row.sum (Row.mul ht 2877328457) (Row.sum (Row.mul h43 81511719) (Row.mul h35 37325)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 165254147) (Row.mul ht 919491707))) (Row.sum (Row.mul h44 5461835) (Row.sum (Row.mul h41 9576) (Row.mul h35 17346613)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 180775) (Row.mul hb.h9 730971))) (Row.sum (Row.sum (Row.mul ht 3402477) (Row.mul h19 116373)) (Row.sum (Row.mul h41 37) (Row.mul h35 981)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h38 1) (Row.mul h47 5)) (Row.sum (Row.mul h43 5) (Row.mul h35 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 181733) (Row.mul hb.h9 728393))) (Row.sum (Row.sum (Row.mul ht 3406914) (Row.mul h19 116788)) (Row.sum (Row.mul h41 37) (Row.mul h43 804)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 2)) (Row.sum (Row.mul h38 2) (Row.sum (Row.mul h47 3) (Row.mul h43 9)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 188148) (Row.mul hb.h9 711123))) (Row.sum (Row.sum (Row.mul ht 3436643) (Row.mul h19 119571)) (Row.sum (Row.mul h41 37) (Row.mul h47 2175)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h47 2)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 8439942) (Row.mul hb.h9 269729895))) (Row.sum (Row.mul ht 710540210) (Row.sum (Row.mul h30 10087) (Row.mul h41 27042302)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h5 199180) (Row.mul hb.h9 917138))) (Row.sum (Row.sum (Row.mul ht 3165724) (Row.mul h19 146955)) (Row.sum (Row.mul h30 41) (Row.mul h41 2593)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h41 2)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 403566436) (Row.mul ht 1692867127))) (Row.sum (Row.mul h39 18853) (Row.sum (Row.mul h44 899962) (Row.mul h30 56451673)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 90908) (Row.mul hb.h9 2208270))) (Row.sum (Row.sum (Row.mul ht 8083460) (Row.mul h39 94)) (Row.sum (Row.mul h19 362613) (Row.mul h30 14316)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul h38 1) (Row.mul h30 5))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 113252) (Row.mul hb.h9 2301618))) (Row.sum (Row.sum (Row.mul ht 7896764) (Row.mul h39 94)) (Row.sum (Row.mul h19 345326) (Row.mul h38 3697)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h38 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 100696) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h17 152489) (Row.mul h19 13195)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h15 6)) (Row.sum (Row.mul h17 9) (Row.mul h19 10))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 183) (Row.mul hb.h5 5000)) (Row.sum (Row.mul h17 278) (Row.mul h44 7))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h10 10)) (Row.sum (Row.mul h17 3) (Row.mul h44 8))) (by decide +kernel)
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 1569287) (Row.mul hb.h9 6966471))) (Row.sum (Row.mul ht 34890094) (Row.sum (Row.mul h39 966035) (Row.mul h15 441)))) (by decide +kernel)
                · rcases miss57 hc h with h57 | h57 | h57 | h57
                  · rcases miss55 hc h with h55 | h55 | h55 | h55
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1214) (Row.mul hb.h9 1660701))) (Row.sum (Row.sum (Row.mul ht 9178599) (Row.mul h39 255258)) (Row.sum (Row.mul h15 7676) (Row.mul h55 83)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 213609) (Row.mul hb.h9 1911645))) (Row.sum (Row.sum (Row.mul ht 8676710) (Row.mul h15 67187)) (Row.sum (Row.mul h57 104) (Row.mul h55 206346)))) (by decide +kernel)
                    · rcases miss9 hc h with h9 | h9 | h9 | h9
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 157) (Row.mul hb.h5 5000)) (Row.sum (Row.mul h15 238) (Row.mul h55 2))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 157) (Row.mul hb.h5 5000)) (Row.sum (Row.mul h15 238) (Row.mul h55 2))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h3 58984) (Row.mul hb.h5 559980))) (Row.sum (Row.sum (Row.mul hb.h9 125000) (Row.mul h6 3)) (Row.sum (Row.mul h15 32200) (Row.mul h9 399)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h39 2)) (Row.sum (Row.mul h15 6) (Row.mul h9 10))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h39 5)) (Row.sum (Row.mul h15 1) (Row.mul h55 8))) (by decide +kernel)
                  · rcases miss22 hc h with h22 | h22 | h22 | h22
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 6260) (Row.mul hb.h9 6628300))) (Row.sum (Row.sum (Row.mul ht 36738706) (Row.mul h15 244263)) (Row.sum (Row.mul h57 824154) (Row.mul h22 465)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 546127) (Row.mul hb.h9 17896033))) (Row.sum (Row.sum (Row.mul ht 89207934) (Row.mul h23 1254)) (Row.sum (Row.mul h57 2171895) (Row.mul h22 635822)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 159773) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h15 241950) (Row.mul h22 7896)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 3) (Row.sum (Row.mul h15 2) (Row.mul h22 3)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 142267) (Row.mul hb.h9 461685))) (Row.sum (Row.sum (Row.mul ht 1576631) (Row.mul h6 31)) (Row.sum (Row.mul h15 49721) (Row.mul h57 1636)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 9)) (Row.sum (Row.mul hb.h11 5) (Row.sum (Row.mul h17 6) (Row.mul h57 6)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h3 56098) (Row.mul hb.h5 382582))) (Row.sum (Row.sum (Row.mul hb.h9 125000) (Row.mul h6 3)) (Row.sum (Row.mul h17 27829) (Row.mul h15 709)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 2) (Row.mul h15 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 596649) (Row.mul hb.h5 4425950))) (Row.sum (Row.sum (Row.mul hb.h9 1250000) (Row.mul h6 31)) (Row.sum (Row.mul h17 332297) (Row.mul h39 9137)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 3) (Row.mul h39 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 130196) (Row.mul hb.h5 1000000)) (Row.sum (Row.mul h4 9) (Row.sum (Row.mul h6 2) (Row.mul h17 1280)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h3 4) (Row.sum (Row.mul hb.h5 10) (Row.mul h17 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 1033746) (Row.mul hb.h9 6571277))) (Row.sum (Row.mul ht 36857445) (Row.sum (Row.mul h23 509) (Row.mul h6 1352762)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 79239) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h4 5) (Row.mul h6 1605)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 6)) (Row.sum (Row.mul hb.h5 7) (Row.sum (Row.mul hb.h11 5) (Row.mul h6 2)))) (by decide +kernel)
        · rcases miss39 hc h with h39 | h39 | h39 | h39
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 44760035) (Row.mul hb.h9 63790162))) (Row.sum (Row.mul ht 122419677) (Row.sum (Row.mul h4 5746212) (Row.mul h39 1973)))) (by decide +kernel)
          · rcases miss15 hc h with h15 | h15 | h15 | h15
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 19023663) (Row.mul ht 86952675))) (Row.sum (Row.mul h4 324181) (Row.sum (Row.mul h39 2252467) (Row.mul h15 1123)))) (by decide +kernel)
            · rcases miss55 hc h with h55 | h55 | h55 | h55
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1214) (Row.mul hb.h9 1660701))) (Row.sum (Row.sum (Row.mul ht 9178599) (Row.mul h39 255258)) (Row.sum (Row.mul h15 7676) (Row.mul h55 83)))) (by decide +kernel)
              · rcases miss57 hc h with h57 | h57 | h57 | h57
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 213609) (Row.mul hb.h9 1911645))) (Row.sum (Row.sum (Row.mul ht 8676710) (Row.mul h15 67187)) (Row.sum (Row.mul h55 206346) (Row.mul h57 104)))) (by decide +kernel)
                · rcases miss22 hc h with h22 | h22 | h22 | h22
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 6630826) (Row.mul ht 36738347))) (Row.sum (Row.sum (Row.mul h4 511) (Row.mul h15 243866)) (Row.sum (Row.mul h57 824253) (Row.mul h22 465)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 546127) (Row.mul hb.h9 17896033))) (Row.sum (Row.sum (Row.mul ht 89207934) (Row.mul h23 1254)) (Row.sum (Row.mul h57 2171895) (Row.mul h22 635822)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 156714) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h15 242438) (Row.mul h22 7885)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 2)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h15 1) (Row.mul h22 1)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1578520) (Row.mul ht 9342961))) (Row.sum (Row.sum (Row.mul h23 126) (Row.mul h4 697)) (Row.sum (Row.mul h15 304080) (Row.mul h57 4823)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h4 1)) (Row.sum (Row.mul h55 2) (Row.mul h57 2))) (by decide +kernel)
              · rcases miss21 hc h with h21 | h21 | h21 | h21
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 154) (Row.mul hb.h5 5000)) (Row.sum (Row.mul h15 238) (Row.mul h55 2))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 170) (Row.mul hb.h5 5000)) (Row.sum (Row.mul h55 2) (Row.mul h21 262))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 82) (Row.mul hb.h5 2500)) (Row.sum (Row.mul h15 127) (Row.mul h21 6))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 2)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h15 1) (Row.mul h21 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h4 1)) (Row.sum (Row.mul h39 1) (Row.mul h55 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 149405) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h4 21012) (Row.mul h15 699)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h15 1) (Row.mul h15 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 160281) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h4 22541) (Row.mul h39 785)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 1)) (Row.sum (Row.mul h4 1) (Row.mul h39 2))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 45303) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 53208) (Row.sum (Row.mul h11 1) (Row.mul h4 37)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 6) (Row.sum (Row.mul ht 6) (Row.mul h4 1)))) (by decide +kernel)
      · rcases miss12 hc h with h12 | h12 | h12 | h12
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 91388) (Row.mul hb.h9 760062))) (Row.sum (Row.mul ht 3479876) (Row.sum (Row.mul h23 121038) (Row.mul h58 45)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 3503959) (Row.mul hb.h9 7487779))) (Row.sum (Row.mul ht 35024441) (Row.sum (Row.mul h58 1180958) (Row.mul h59 337)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 965194) (Row.mul hb.h9 2498616))) (Row.sum (Row.mul ht 7502769) (Row.sum (Row.mul h14 123) (Row.mul h59 397353)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 686831) (Row.mul hb.h9 1763748))) (Row.sum (Row.sum (Row.mul ht 8972504) (Row.mul h23 351111)) (Row.sum (Row.mul h14 126) (Row.mul h59 1949)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h58 1) (Row.mul h59 2)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 32) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 2))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h23 1) (Row.mul h58 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 4388638) (Row.mul hb.h9 5076518))) (Row.sum (Row.mul ht 39846964) (Row.sum (Row.mul h12 543) (Row.mul h14 1519814)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 155630) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 1)) (Row.sum (Row.mul h23 2) (Row.mul h14 2))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 697211) (Row.mul hb.h9 134773))) (Row.sum (Row.mul ht 12230454) (Row.sum (Row.mul h5 124) (Row.mul h12 445880)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 16) (Row.mul hb.h5 1000)) (Row.sum (Row.mul hb.h6 16) (Row.sum (Row.mul h23 48) (Row.mul h12 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 3)) (Row.sum (Row.mul h23 1) (Row.mul h12 1))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 46234) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 54302) (Row.sum (Row.mul h11 1) (Row.mul h23 110)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul ht 1) (Row.mul h23 1)))) (by decide +kernel)
    · rcases miss12 hc h with h12 | h12 | h12 | h12
      · rcases miss31 hc h with h31 | h31 | h31 | h31
        · rcases miss23 hc h with h23 | h23 | h23 | h23
          · rcases miss57 hc h with h57 | h57 | h57 | h57
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2171298) (Row.mul hb.h9 3170030))) (Row.sum (Row.mul ht 6159940) (Row.sum (Row.mul h11 289795) (Row.mul h57 107)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 15392079) (Row.mul hb.h9 44627168))) (Row.sum (Row.sum (Row.mul ht 160745665) (Row.mul h11 2170996)) (Row.sum (Row.mul h23 2537) (Row.mul h57 3365542)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2044935) (Row.mul hb.h9 3064202))) (Row.sum (Row.sum (Row.mul ht 6371596) (Row.mul h11 295845)) (Row.sum (Row.mul h23 129) (Row.mul h57 2857)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h5 4))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h11 1) (Row.mul h57 1)))) (by decide +kernel)
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 91388) (Row.mul hb.h9 760062))) (Row.sum (Row.mul ht 3479876) (Row.sum (Row.mul h23 121038) (Row.mul h58 45)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 3503959) (Row.mul hb.h9 7487779))) (Row.sum (Row.mul ht 35024441) (Row.sum (Row.mul h58 1180958) (Row.mul h59 337)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 2599218) (Row.mul hb.h9 4705308))) (Row.sum (Row.mul ht 15589385) (Row.sum (Row.mul h31 217) (Row.mul h59 820507)))) (by decide +kernel)
              · rcases miss14 hc h with h14 | h14 | h14 | h14
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 686831) (Row.mul hb.h9 1763748))) (Row.sum (Row.sum (Row.mul ht 8972504) (Row.mul h23 351111)) (Row.sum (Row.mul h59 1949) (Row.mul h14 126)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 939735) (Row.mul hb.h9 1330350))) (Row.sum (Row.sum (Row.mul ht 9839300) (Row.mul h31 111)) (Row.sum (Row.mul h59 1111) (Row.mul h14 371558)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 155630) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h11 2)) (Row.sum (Row.mul h23 5) (Row.sum (Row.mul h58 4) (Row.mul h14 10)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h58 1) (Row.mul h59 2)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 32) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 5) (Row.mul ht 5))) (Row.sum (Row.mul h11 1) (Row.sum (Row.mul h23 1) (Row.mul h58 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 138338) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h11 22736) (Row.mul h23 733)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 8) (Row.mul hb.h5 5))) (Row.sum (Row.mul hb.h6 2) (Row.sum (Row.mul h11 1) (Row.mul h23 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1322556) (Row.mul hb.h5 406060))) (Row.sum (Row.sum (Row.mul hb.h9 1900779) (Row.mul ht 8698442)) (Row.sum (Row.mul h12 134) (Row.mul h31 412552)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 550908) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h5 3) (Row.sum (Row.mul h11 90543) (Row.mul h31 5545)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2) (Row.mul hb.h3 7)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h11 1) (Row.mul h31 1)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 697211) (Row.mul hb.h9 134773))) (Row.sum (Row.mul ht 12230454) (Row.sum (Row.mul h5 124) (Row.mul h12 445880)))) (by decide +kernel)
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
