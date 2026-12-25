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
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11699003) (Row.mul hb.h9 41014699))) (Row.sum (Row.sum (Row.mul ht 42970603) (Row.mul h3 6)) (Row.sum (Row.mul h16 831) (Row.mul h49 482)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12124629) (Row.mul hb.h9 28834014))) (Row.sum (Row.mul ht 67331972) (Row.sum (Row.mul h16 1099) (Row.mul h49 2218762)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 829293) (Row.mul hb.h9 3907575))) (Row.sum (Row.sum (Row.mul ht 4684850) (Row.mul h3 46)) (Row.sum (Row.mul h16 107) (Row.mul h49 1857)))) (by decide +kernel)
                        · exact Row.reject hx (Row.mul h49 1) (by decide +kernel)
                      · rcases miss19 hc h with h19 | h19 | h19 | h19
                        · rcases miss45 hc h with h45 | h45 | h45 | h45
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11074704) (Row.mul hb.h9 39574177))) (Row.sum (Row.sum (Row.mul ht 45851647) (Row.mul h16 24166)) (Row.sum (Row.mul h19 841) (Row.mul h45 480)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11306760) (Row.mul hb.h9 27137047))) (Row.sum (Row.mul ht 70725906) (Row.sum (Row.mul h19 1103) (Row.mul h45 2187870)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 1421061) (Row.mul hb.h9 3151628))) (Row.sum (Row.sum (Row.mul ht 17630949) (Row.mul h16 533397)) (Row.sum (Row.mul h19 211) (Row.mul h45 4925)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h16 1) (Row.mul h45 5)) (by decide +kernel)
                        · rcases miss46 hc h with h46 | h46 | h46 | h46
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11485935) (Row.mul hb.h9 39561844))) (Row.sum (Row.sum (Row.mul ht 45876312) (Row.mul h19 205125)) (Row.sum (Row.mul h46 464) (Row.mul h42 724)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 53739916) (Row.mul hb.h9 166442534))) (Row.sum (Row.sum (Row.mul ht 167114932) (Row.mul h17 582)) (Row.sum (Row.mul h46 1719) (Row.mul h34 2677)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9316425) (Row.mul ht 31367149))) (Row.sum (Row.mul h17 415) (Row.sum (Row.mul h46 29) (Row.mul h34 824028)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h7 74488) (Row.mul hb.h9 437251))) (Row.sum (Row.sum (Row.mul ht 1569633) (Row.mul h17 21)) (Row.sum (Row.mul h19 58283) (Row.mul h34 521)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul hb.h3 9) (Row.sum (Row.mul h42 6) (Row.mul h34 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h7 74876) (Row.mul hb.h9 436209))) (Row.sum (Row.sum (Row.mul ht 1571425) (Row.mul h17 21)) (Row.sum (Row.mul h19 58452) (Row.mul h42 424)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h42 1)) (by decide +kernel)
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12425622) (Row.mul hb.h9 33374764))) (Row.sum (Row.sum (Row.mul ht 58250472) (Row.mul h44 198)) (Row.sum (Row.mul h46 1429457) (Row.mul h47 848)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9943636) (Row.mul ht 30112729))) (Row.sum (Row.mul h17 404) (Row.sum (Row.mul h44 51) (Row.mul h47 707534)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 2273585) (Row.mul ht 7952831))) (Row.sum (Row.sum (Row.mul h17 107) (Row.mul h19 259609)) (Row.sum (Row.mul h46 39779) (Row.mul h47 4900)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h47 1)) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h7 76706) (Row.mul hb.h9 431297))) (Row.sum (Row.sum (Row.mul ht 1579877) (Row.mul h17 21)) (Row.sum (Row.mul h19 59249) (Row.mul h46 561)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h46 5)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 776577) (Row.mul hb.h9 1396999))) (Row.sum (Row.sum (Row.mul ht 9123569) (Row.mul h17 106)) (Row.sum (Row.mul h16 296355) (Row.mul h19 11809)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul h16 6) (Row.mul h19 8)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 258453) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h17 3) (Row.sum (Row.mul h3 19) (Row.mul h16 6157)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 9) (Row.sum (Row.mul hb.h5 10) (Row.mul h16 4))) (by decide +kernel)
                    · rcases miss47 hc h with h47 | h47 | h47 | h47
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 2511881) (Row.mul hb.h9 5702770))) (Row.sum (Row.sum (Row.mul ht 13594461) (Row.mul h17 14)) (Row.sum (Row.mul h44 457588) (Row.mul h47 175)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43371546) (Row.mul ht 163256908))) (Row.sum (Row.mul h17 2151) (Row.sum (Row.mul h44 1080538) (Row.mul h47 3558460)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11660737) (Row.mul hb.h9 27731136))) (Row.sum (Row.sum (Row.mul ht 69537727) (Row.mul h17 1102)) (Row.sum (Row.mul h44 2209366) (Row.mul h47 4897)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h47 2)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 311569) (Row.mul hb.h9 1518905))) (Row.sum (Row.sum (Row.mul ht 1962189) (Row.mul h17 43)) (Row.sum (Row.mul h3 18) (Row.mul h44 683)))) (by decide +kernel)
                    · exact Row.reject hx (Row.mul h44 1) (by decide +kernel)
                  · rcases miss2 hc h with h2 | h2 | h2 | h2
                    · rcases miss19 hc h with h19 | h19 | h19 | h19
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 5674227) (Row.mul hb.h9 13566404))) (Row.sum (Row.sum (Row.mul ht 22867191) (Row.mul h3 936568)) (Row.sum (Row.mul h2 136) (Row.mul h19 347)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 5928442) (Row.mul hb.h9 13161156))) (Row.sum (Row.sum (Row.mul ht 23677688) (Row.mul h17 437)) (Row.sum (Row.mul h3 863400) (Row.mul h19 138414)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 3987365) (Row.mul ht 4525270))) (Row.sum (Row.sum (Row.mul h4 41) (Row.mul h3 22938)) (Row.sum (Row.mul h2 159) (Row.mul h19 10177)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h15 1) (Row.mul h19 2))) (by decide +kernel)
                    · rcases miss18 hc h with h18 | h18 | h18 | h18
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 16110076) (Row.mul hb.h9 33454966))) (Row.sum (Row.sum (Row.mul ht 58090068) (Row.mul h3 2330834)) (Row.sum (Row.mul h2 165968) (Row.mul h18 1047)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 14749807) (Row.mul hb.h9 32735558))) (Row.sum (Row.sum (Row.mul ht 59528884) (Row.mul h17 1093)) (Row.sum (Row.mul h3 2157324) (Row.mul h18 343280)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 109340) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h2 165577) (Row.mul h18 4629)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.sum (Row.mul h2 4) (Row.mul h18 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 12074) (Row.mul hb.h5 100000)) (Row.sum (Row.mul h4 1) (Row.mul h2 57))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 2)) (Row.sum (Row.mul hb.h15 10) (Row.mul h2 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 284942) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h4 21) (Row.sum (Row.mul h17 3) (Row.mul h3 4609)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h4 5) (Row.mul h3 3)) (by decide +kernel)
                · rcases miss46 hc h with h46 | h46 | h46 | h46
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 23402479) (Row.mul hb.h9 80227740))) (Row.sum (Row.sum (Row.mul ht 89544520) (Row.mul h17 1693)) (Row.sum (Row.mul h13 237009) (Row.mul h46 936)))) (by decide +kernel)
                  · rcases miss47 hc h with h47 | h47 | h47 | h47
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 50497204) (Row.mul hb.h9 114257348))) (Row.sum (Row.mul ht 271485305) (Row.sum (Row.mul h46 9176087) (Row.mul h47 3737)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43371546) (Row.mul ht 163256908))) (Row.sum (Row.mul h17 2151) (Row.sum (Row.mul h46 1080538) (Row.mul h47 3558460)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 188517) (Row.mul hb.h9 349449))) (Row.sum (Row.sum (Row.mul ht 551101) (Row.mul h17 11)) (Row.sum (Row.mul h13 32524) (Row.mul h47 400)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.mul h47 3)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h3 187260) (Row.mul hb.h9 349741))) (Row.sum (Row.sum (Row.mul ht 550519) (Row.mul h17 11)) (Row.sum (Row.mul h13 32285) (Row.mul h46 202)))) (by decide +kernel)
                  · exact Row.reject hx (Row.mul h46 1) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 217399) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h4 14) (Row.sum (Row.mul h6 3) (Row.mul h13 1380)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul ht 1) (Row.mul h13 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 6709504) (Row.mul hb.h9 13477848))) (Row.sum (Row.mul ht 23044305) (Row.sum (Row.mul h17 439) (Row.mul h10 1187303)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 54570) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h4 4) (Row.sum (Row.mul h6 1) (Row.mul h10 228)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 2) (Row.sum (Row.mul ht 1) (Row.mul h10 1)))) (by decide +kernel)
            · rcases miss39 hc h with h39 | h39 | h39 | h39
              · rcases miss44 hc h with h44 | h44 | h44 | h44
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 20952841) (Row.mul hb.h9 77858324))) (Row.sum (Row.sum (Row.mul ht 94283351) (Row.mul h17 263304)) (Row.sum (Row.mul h44 967) (Row.mul h19 1704)))) (by decide +kernel)
                  · rcases miss29 hc h with h29 | h29 | h29 | h29
                    · rcases miss40 hc h with h40 | h40 | h40 | h40
                      · rcases miss45 hc h with h45 | h45 | h45 | h45
                        · rcases miss26 hc h with h26 | h26 | h26 | h26
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 48036013) (Row.mul hb.h9 167055883))) (Row.sum (Row.mul ht 165888235) (Row.sum (Row.mul h45 2004) (Row.mul h26 3203)))) (by decide +kernel)
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 19310762) (Row.mul hb.h9 73695246))) (Row.sum (Row.sum (Row.mul ht 102609509) (Row.mul h45 820)) (Row.sum (Row.mul h26 906703) (Row.mul h42 1493)))) (by decide +kernel)
                            · rcases miss36 hc h with h36 | h36 | h36 | h36
                              · rcases miss34 hc h with h34 | h34 | h34 | h34
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 13854029) (Row.mul hb.h9 41884138))) (Row.sum (Row.mul ht 41231724) (Row.sum (Row.mul h45 418) (Row.mul h34 810)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 27162807) (Row.mul hb.h9 123833775))) (Row.sum (Row.sum (Row.mul ht 252332449) (Row.mul h45 1017)) (Row.sum (Row.mul h36 3435) (Row.mul h34 5061039)))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · rcases miss24 hc h with h24 | h24 | h24 | h24
                                    · rcases miss27 hc h with h27 | h27 | h27 | h27
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 600113) (Row.mul hb.h9 4739175))) (Row.sum (Row.sum (Row.mul ht 15071565) (Row.mul h19 632233)) (Row.sum (Row.mul h34 6142) (Row.mul h27 201)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 599701) (Row.mul hb.h9 4740281))) (Row.sum (Row.sum (Row.mul ht 15069662) (Row.mul h19 632052)) (Row.sum (Row.mul h34 6065) (Row.mul h24 201)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 599701) (Row.mul hb.h9 4740281))) (Row.sum (Row.sum (Row.mul ht 15069662) (Row.mul h19 632052)) (Row.sum (Row.mul h34 6065) (Row.mul h24 201)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h6 3)) (Row.sum (Row.mul h26 10) (Row.mul h27 9))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 644473) (Row.mul hb.h9 4660626))) (Row.sum (Row.sum (Row.mul ht 15195393) (Row.mul h19 628122)) (Row.sum (Row.mul h34 6047) (Row.mul h25 201)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 337176) (Row.mul hb.h9 2290220))) (Row.sum (Row.sum (Row.mul ht 7666678) (Row.mul h19 320604)) (Row.sum (Row.mul h25 101) (Row.mul h24 9194)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h6 3)) (Row.sum (Row.mul h26 10) (Row.mul h24 9))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 303175) (Row.mul hb.h9 8963837))) (Row.sum (Row.sum (Row.mul ht 31844944) (Row.mul h19 1277441)) (Row.sum (Row.mul h36 383) (Row.mul h34 10005)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 2943) (Row.mul hb.h9 2169086))) (Row.sum (Row.sum (Row.mul ht 8159621) (Row.mul h19 327380)) (Row.sum (Row.mul h29 101) (Row.mul h25 3460)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h4 1)) (Row.sum (Row.mul hb.h6 3) (Row.sum (Row.mul h26 10) (Row.mul h25 9)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul h26 1) (Row.sum (Row.mul h42 10) (Row.mul h34 10))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 116022555) (Row.mul hb.h9 396726473))) (Row.sum (Row.sum (Row.mul ht 456547054) (Row.mul h45 4683)) (Row.sum (Row.mul h36 1938566) (Row.mul h43 7119)))) (by decide +kernel)
                                · rcases miss37 hc h with h37 | h37 | h37 | h37
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43610260) (Row.mul ht 162779480))) (Row.sum (Row.mul h45 160) (Row.sum (Row.mul h43 4162587) (Row.mul h37 1739)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 244032097) (Row.mul ht 761935806))) (Row.sum (Row.mul h40 9336) (Row.sum (Row.mul h45 715) (Row.mul h37 23175523)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4298481) (Row.mul ht 16403039))) (Row.sum (Row.sum (Row.mul h29 199) (Row.mul h45 7)) (Row.sum (Row.mul h43 477552) (Row.mul h37 1817)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 9)) (Row.sum (Row.mul hb.h11 5) (Row.sum (Row.mul h43 7) (Row.mul h37 10)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 37166) (Row.mul hb.h9 4446397))) (Row.sum (Row.sum (Row.mul ht 16107206) (Row.mul h19 658425)) (Row.sum (Row.mul h43 4568) (Row.mul h28 193)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 217453) (Row.mul hb.h9 1811511))) (Row.sum (Row.sum (Row.mul ht 8713889) (Row.mul h29 101)) (Row.sum (Row.mul h43 1265) (Row.mul h28 293877)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 4535) (Row.mul hb.h9 2164724))) (Row.sum (Row.sum (Row.mul ht 8167150) (Row.mul h19 328091)) (Row.sum (Row.mul h29 101) (Row.mul h28 1782)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h26 2) (Row.sum (Row.mul h42 6) (Row.mul h43 10)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 6230) (Row.mul hb.h9 2160082))) (Row.sum (Row.sum (Row.mul ht 8175163) (Row.mul h19 328847)) (Row.sum (Row.mul h29 101) (Row.mul h36 4026)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h26 4) (Row.mul h36 4)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 8681) (Row.mul hb.h9 2153369))) (Row.sum (Row.sum (Row.mul ht 8186752) (Row.mul h19 329941)) (Row.sum (Row.mul h29 101) (Row.mul h42 2347)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 4)) (Row.sum (Row.mul h26 3) (Row.mul h42 8))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 5931) (Row.mul hb.h9 2160900))) (Row.sum (Row.sum (Row.mul ht 8173751) (Row.mul h19 328714)) (Row.sum (Row.mul h29 101) (Row.mul h26 3765)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 9) (Row.mul h26 1))) (by decide +kernel)
                        · rcases miss42 hc h with h42 | h42 | h42 | h42
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 5160555) (Row.mul hb.h9 11207770))) (Row.sum (Row.mul ht 27584461) (Row.sum (Row.mul h45 905595) (Row.mul h42 377)))) (by decide +kernel)
                          · rcases miss36 hc h with h36 | h36 | h36 | h36
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12729359) (Row.mul hb.h9 28743887))) (Row.sum (Row.sum (Row.mul ht 67512226) (Row.mul h45 2268600)) (Row.sum (Row.mul h34 54) (Row.mul h47 885)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 2260009) (Row.mul ht 7979983))) (Row.sum (Row.mul h36 47) (Row.sum (Row.mul h34 51) (Row.mul h47 220924)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 1118411) (Row.mul hb.h9 10703732))) (Row.sum (Row.sum (Row.mul ht 28592536) (Row.mul h19 1049936)) (Row.sum (Row.mul h34 397) (Row.mul h47 19940)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h47 1))) (by decide +kernel)
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4630771) (Row.mul ht 15738458))) (Row.sum (Row.mul h44 12) (Row.sum (Row.mul h34 445708) (Row.mul h47 177)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 41473973) (Row.mul ht 167052055))) (Row.sum (Row.sum (Row.mul h45 332629) (Row.mul h36 1939)) (Row.sum (Row.mul h34 1970418) (Row.mul h47 2684633)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8908674) (Row.mul ht 32182651))) (Row.sum (Row.sum (Row.mul h19 1270750) (Row.mul h45 37158)) (Row.sum (Row.mul h36 385) (Row.mul h47 20679)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h42 4) (Row.mul h47 4))) (by decide +kernel)
                              · rcases miss24 hc h with h24 | h24 | h24 | h24
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 2473031) (Row.mul ht 7553939))) (Row.sum (Row.sum (Row.mul h19 286617) (Row.mul h45 30598)) (Row.sum (Row.mul h34 2771) (Row.mul h24 102)))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h9 976137) (Row.mul ht 3047725))) (Row.sum (Row.sum (Row.mul h19 112955) (Row.mul h45 13168)) (Row.sum (Row.mul h34 1097) (Row.mul h25 41)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9064647) (Row.mul ht 31870705))) (Row.sum (Row.sum (Row.mul h19 1248101) (Row.mul h45 30580)) (Row.sum (Row.mul h36 385) (Row.mul h34 9736)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 2943) (Row.mul hb.h9 2169086))) (Row.sum (Row.sum (Row.mul ht 8159621) (Row.mul h19 327380)) (Row.sum (Row.mul h29 101) (Row.mul h25 3460)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 8)) (Row.sum (Row.mul h24 3) (Row.mul h25 3))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 87988) (Row.mul hb.h9 2207737))) (Row.sum (Row.sum (Row.mul ht 8018534) (Row.mul h19 324776)) (Row.sum (Row.mul h36 96) (Row.mul h24 7604)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h24 1))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h34 1))) (by decide +kernel)
                            · rcases miss47 hc h with h47 | h47 | h47 | h47
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 24600667) (Row.mul ht 75798666))) (Row.sum (Row.mul h44 115) (Row.sum (Row.mul h36 2076394) (Row.mul h47 861)))) (by decide +kernel)
                              · rcases miss37 hc h with h37 | h37 | h37 | h37
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 79119888) (Row.mul ht 341760225))) (Row.sum (Row.sum (Row.mul h44 142) (Row.mul h45 1015930)) (Row.sum (Row.mul h47 8054120) (Row.mul h37 3575)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 48845802) (Row.mul ht 152308396))) (Row.sum (Row.mul h44 151) (Row.sum (Row.mul h40 1868) (Row.mul h37 4629268)))) (by decide +kernel)
                                · rcases miss43 hc h with h43 | h43 | h43 | h43
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4217270) (Row.mul ht 16565461))) (Row.sum (Row.sum (Row.mul h45 81913) (Row.mul h36 443832)) (Row.sum (Row.mul h37 1190) (Row.mul h43 181)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8204674) (Row.mul ht 33590653))) (Row.sum (Row.sum (Row.mul h29 405) (Row.mul h45 62741)) (Row.sum (Row.mul h37 3721) (Row.mul h43 960050)))) (by decide +kernel)
                                  · rcases miss28 hc h with h28 | h28 | h28 | h28
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 37166) (Row.mul hb.h9 4446397))) (Row.sum (Row.sum (Row.mul ht 16107206) (Row.mul h19 658425)) (Row.sum (Row.mul h43 4568) (Row.mul h28 193)))) (by decide +kernel)
                                    · rcases miss38 hc h with h38 | h38 | h38 | h38
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 217453) (Row.mul hb.h9 1811511))) (Row.sum (Row.sum (Row.mul ht 8713889) (Row.mul h29 101)) (Row.sum (Row.mul h43 1265) (Row.mul h28 293877)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 224030) (Row.mul hb.h9 1843747))) (Row.sum (Row.sum (Row.mul ht 8644483) (Row.mul h29 101)) (Row.sum (Row.mul h43 1042) (Row.mul h38 268572)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 6484) (Row.mul hb.h9 2159385))) (Row.sum (Row.sum (Row.mul ht 8176366) (Row.mul h19 328961)) (Row.sum (Row.mul h29 101) (Row.mul h38 3739)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h4 1)) (Row.sum (Row.mul h36 4) (Row.sum (Row.mul h28 7) (Row.mul h38 10)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 4535) (Row.mul hb.h9 2164724))) (Row.sum (Row.sum (Row.mul ht 8167150) (Row.mul h19 328091)) (Row.sum (Row.mul h29 101) (Row.mul h28 1782)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 1)) (Row.sum (Row.mul h42 6) (Row.sum (Row.mul h36 1) (Row.mul h37 10)))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h9 226113) (Row.mul ht 797773))) (Row.sum (Row.sum (Row.mul h19 29637) (Row.mul h45 2476)) (Row.sum (Row.mul h47 538) (Row.mul h43 9)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 344947) (Row.mul hb.h9 3939653))) (Row.sum (Row.sum (Row.mul ht 16861985) (Row.mul h29 201)) (Row.sum (Row.mul h47 4534) (Row.mul h43 508136)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 37166) (Row.mul hb.h9 4446397))) (Row.sum (Row.sum (Row.mul ht 16107206) (Row.mul h19 658425)) (Row.sum (Row.mul h43 4568) (Row.mul h28 193)))) (by decide +kernel)
                                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 217453) (Row.mul hb.h9 1811511))) (Row.sum (Row.sum (Row.mul ht 8713889) (Row.mul h29 101)) (Row.sum (Row.mul h43 1265) (Row.mul h28 293877)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 224030) (Row.mul hb.h9 1843747))) (Row.sum (Row.sum (Row.mul ht 8644483) (Row.mul h29 101)) (Row.sum (Row.mul h43 1042) (Row.mul h38 268572)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 6484) (Row.mul hb.h9 2159385))) (Row.sum (Row.sum (Row.mul ht 8176366) (Row.mul h19 328961)) (Row.sum (Row.mul h29 101) (Row.mul h38 3739)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h4 1)) (Row.sum (Row.mul h36 4) (Row.sum (Row.mul h28 7) (Row.mul h38 10)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 4535) (Row.mul hb.h9 2164724))) (Row.sum (Row.sum (Row.mul ht 8167150) (Row.mul h19 328091)) (Row.sum (Row.mul h29 101) (Row.mul h28 1782)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul h42 10)) (Row.sum (Row.mul h36 1) (Row.mul h47 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 6230) (Row.mul hb.h9 2160082))) (Row.sum (Row.sum (Row.mul ht 8175163) (Row.mul h19 328847)) (Row.sum (Row.mul h29 101) (Row.mul h36 4026)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h36 1))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 8681) (Row.mul hb.h9 2153369))) (Row.sum (Row.sum (Row.mul ht 8186752) (Row.mul h19 329941)) (Row.sum (Row.mul h29 101) (Row.mul h42 2347)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h42 2)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 20608) (Row.mul hb.h9 2120702))) (Row.sum (Row.sum (Row.mul ht 8243140) (Row.mul h19 335263)) (Row.sum (Row.mul h29 101) (Row.mul h45 3207)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h45 5)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 1605915) (Row.mul hb.h9 50175338))) (Row.sum (Row.mul ht 149649324) (Row.sum (Row.mul h29 1993) (Row.mul h40 5302438)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 29733) (Row.mul hb.h9 2095710))) (Row.sum (Row.sum (Row.mul ht 8286281) (Row.mul h19 339336)) (Row.sum (Row.mul h29 101) (Row.mul h40 6254)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 3) (Row.mul h40 2))) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 90082126) (Row.mul ht 319835749))) (Row.sum (Row.mul h44 493) (Row.sum (Row.mul h29 8298656) (Row.mul h41 3671)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 858631) (Row.mul hb.h9 27025051))) (Row.sum (Row.mul ht 70949899) (Row.sum (Row.mul h30 1039) (Row.mul h41 2697661)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h7 35691) (Row.mul hb.h9 416696))) (Row.sum (Row.sum (Row.mul ht 1639840) (Row.mul h29 57946)) (Row.sum (Row.mul h30 21) (Row.mul h41 423)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h41 2)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 82014876) (Row.mul ht 335970248))) (Row.sum (Row.mul h39 3865) (Row.sum (Row.mul h44 42) (Row.mul h30 11252976)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 36390) (Row.mul hb.h9 2145489))) (Row.sum (Row.sum (Row.mul ht 8209022) (Row.mul h39 97)) (Row.sum (Row.mul h29 312707) (Row.mul h30 5666)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul h29 1) (Row.mul h30 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 102708) (Row.mul hb.h9 2256934))) (Row.sum (Row.sum (Row.mul ht 7986132) (Row.mul h39 97)) (Row.sum (Row.mul h19 353838) (Row.mul h29 5538)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h29 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 9953) (Row.mul hb.h9 744709))) (Row.sum (Row.sum (Row.mul ht 3503116) (Row.mul h17 154922)) (Row.sum (Row.mul h39 39) (Row.mul h19 6041)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h15 6)) (Row.sum (Row.mul h17 9) (Row.mul h19 10))) (by decide +kernel)
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11306760) (Row.mul hb.h9 27137047))) (Row.sum (Row.mul ht 70725906) (Row.sum (Row.mul h44 2187870) (Row.mul h19 1103)))) (by decide +kernel)
                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                    · rcases miss42 hc h with h42 | h42 | h42 | h42
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 5160555) (Row.mul hb.h9 11207770))) (Row.sum (Row.mul ht 27584461) (Row.sum (Row.mul h44 905595) (Row.mul h42 377)))) (by decide +kernel)
                      · rcases miss36 hc h with h36 | h36 | h36 | h36
                        · rcases miss24 hc h with h24 | h24 | h24 | h24
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 48699514) (Row.mul hb.h9 113466102))) (Row.sum (Row.sum (Row.mul ht 273067796) (Row.mul h44 8907813)) (Row.sum (Row.mul h42 303201) (Row.mul h47 3733)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8629300) (Row.mul ht 32741401))) (Row.sum (Row.sum (Row.mul h44 134818) (Row.mul h36 268)) (Row.sum (Row.mul h24 127) (Row.mul h47 853327)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h9 971610) (Row.mul ht 3056781))) (Row.sum (Row.sum (Row.mul h44 13006) (Row.mul h19 117206)) (Row.sum (Row.mul h24 41) (Row.mul h47 2355)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h9 971610) (Row.mul ht 3056781))) (Row.sum (Row.sum (Row.mul h44 13006) (Row.mul h19 117206)) (Row.sum (Row.mul h24 41) (Row.mul h47 2355)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 2473031) (Row.mul ht 7553939))) (Row.sum (Row.sum (Row.mul h44 30598) (Row.mul h19 286617)) (Row.sum (Row.mul h24 102) (Row.mul h34 2771)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h34 1))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h42 4) (Row.mul h47 4))) (by decide +kernel)
                          · rcases miss25 hc h with h25 | h25 | h25 | h25
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 1349830) (Row.mul hb.h9 44013064))) (Row.sum (Row.mul ht 161973873) (Row.sum (Row.mul h24 3914152) (Row.mul h34 2007)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 36308723) (Row.mul ht 177382554))) (Row.sum (Row.mul h44 884199) (Row.sum (Row.mul h36 1961) (Row.mul h24 4038101)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h9 976137) (Row.mul ht 3047725))) (Row.sum (Row.sum (Row.mul h44 13168) (Row.mul h19 112955)) (Row.sum (Row.mul h25 41) (Row.mul h34 1097)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 10) (Row.sum (Row.mul h24 1) (Row.mul h34 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 39119866) (Row.mul ht 171760268))) (Row.sum (Row.mul h44 696402) (Row.sum (Row.mul h36 1949) (Row.mul h25 4322360)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 72633) (Row.mul hb.h9 2249571))) (Row.sum (Row.sum (Row.mul ht 7946383) (Row.mul h19 317956)) (Row.sum (Row.mul h36 96) (Row.mul h25 3002)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 8)) (Row.sum (Row.mul h24 3) (Row.mul h25 3))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 87988) (Row.mul hb.h9 2207737))) (Row.sum (Row.sum (Row.mul ht 8018534) (Row.mul h19 324776)) (Row.sum (Row.mul h36 96) (Row.mul h24 7604)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h24 1))) (by decide +kernel)
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21736805) (Row.mul ht 81526389))) (Row.sum (Row.mul h44 486906) (Row.sum (Row.mul h36 2095599) (Row.mul h47 911)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 85515052) (Row.mul ht 328969896))) (Row.sum (Row.mul h44 1644623) (Row.sum (Row.mul h47 8142031) (Row.mul h43 3617)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21772906) (Row.mul ht 81454188))) (Row.sum (Row.mul h44 212253) (Row.sum (Row.mul h38 1003) (Row.mul h43 2266059)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 37166) (Row.mul hb.h9 4446397))) (Row.sum (Row.sum (Row.mul ht 16107206) (Row.mul h19 658425)) (Row.sum (Row.mul h43 4568) (Row.mul h28 193)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h7 2758227) (Row.mul hb.h9 19151291))) (Row.sum (Row.sum (Row.mul ht 84628747) (Row.mul h38 996)) (Row.sum (Row.mul h43 9235) (Row.mul h28 2839723)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000) (Row.sum (Row.mul hb.h7 705) (Row.mul hb.h9 22550))) (Row.sum (Row.sum (Row.mul ht 79371) (Row.mul h19 3173)) (Row.sum (Row.mul h38 1) (Row.mul h28 15)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h9 226113) (Row.mul ht 797773))) (Row.sum (Row.sum (Row.mul h44 2476) (Row.mul h19 29637)) (Row.sum (Row.mul h47 538) (Row.mul h43 9)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 917431) (Row.mul hb.h9 8297923))) (Row.sum (Row.sum (Row.mul ht 32716080) (Row.mul h38 397)) (Row.sum (Row.mul h47 5596) (Row.mul h43 979044)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 37166) (Row.mul hb.h9 4446397))) (Row.sum (Row.sum (Row.mul ht 16107206) (Row.mul h19 658425)) (Row.sum (Row.mul h43 4568) (Row.mul h28 193)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h7 2758227) (Row.mul hb.h9 19151291))) (Row.sum (Row.sum (Row.mul ht 84628747) (Row.mul h38 996)) (Row.sum (Row.mul h43 9235) (Row.mul h28 2839723)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000) (Row.sum (Row.mul hb.h7 705) (Row.mul hb.h9 22550))) (Row.sum (Row.sum (Row.mul ht 79371) (Row.mul h19 3173)) (Row.sum (Row.mul h38 1) (Row.mul h28 15)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul h42 10)) (Row.sum (Row.mul h36 1) (Row.mul h47 10))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 143775) (Row.mul hb.h9 4502260))) (Row.sum (Row.sum (Row.mul ht 15887648) (Row.mul h19 635785)) (Row.sum (Row.mul h38 199) (Row.mul h36 6727)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h36 1))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 147886) (Row.mul hb.h9 4491063))) (Row.sum (Row.sum (Row.mul ht 15906960) (Row.mul h19 637610)) (Row.sum (Row.mul h38 199) (Row.mul h42 3921)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h42 2)) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21736805) (Row.mul ht 81526389))) (Row.sum (Row.mul h44 486906) (Row.sum (Row.mul h38 2095599) (Row.mul h47 911)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 85515052) (Row.mul ht 328969896))) (Row.sum (Row.mul h44 1644623) (Row.sum (Row.mul h47 8142031) (Row.mul h43 3617)))) (by decide +kernel)
                            · rcases miss35 hc h with h35 | h35 | h35 | h35
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 1694448) (Row.mul hb.h9 26597631))) (Row.sum (Row.mul ht 71804738) (Row.sum (Row.mul h43 2030410) (Row.mul h35 959)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 33255398) (Row.mul ht 183489205))) (Row.sum (Row.mul h44 1080616) (Row.sum (Row.mul h41 1973) (Row.mul h35 3469400)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7583926) (Row.mul ht 34832149))) (Row.sum (Row.sum (Row.mul h44 229571) (Row.mul h41 391)) (Row.sum (Row.mul h43 718161) (Row.mul h35 2684)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h38 1) (Row.mul h47 5)) (Row.sum (Row.mul h43 5) (Row.mul h35 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h7 127801) (Row.mul hb.h9 311763))) (Row.sum (Row.sum (Row.mul ht 1780623) (Row.mul h38 47458)) (Row.sum (Row.mul h41 19) (Row.mul h43 175)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 2)) (Row.sum (Row.mul h38 2) (Row.sum (Row.mul h47 3) (Row.mul h43 9)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h7 129569) (Row.mul hb.h9 307493))) (Row.sum (Row.sum (Row.mul ht 1787838) (Row.mul h38 47944)) (Row.sum (Row.mul h41 19) (Row.mul h47 467)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h47 2)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 858631) (Row.mul hb.h9 27025051))) (Row.sum (Row.mul ht 70949899) (Row.sum (Row.mul h30 1039) (Row.mul h41 2697661)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 168604) (Row.mul hb.h9 4381165))) (Row.sum (Row.sum (Row.mul ht 16111217) (Row.mul h19 665209)) (Row.sum (Row.mul h30 211) (Row.mul h41 10324)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h41 2)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 80937998) (Row.mul ht 338124004))) (Row.sum (Row.mul h39 3885) (Row.sum (Row.mul h44 169033) (Row.mul h30 11274512)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 93089) (Row.mul hb.h9 2216749))) (Row.sum (Row.sum (Row.mul ht 8066503) (Row.mul h39 97)) (Row.sum (Row.mul h19 361280) (Row.mul h30 14025)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul h38 1) (Row.mul h30 5))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 229949) (Row.mul hb.h9 4616366))) (Row.sum (Row.sum (Row.mul ht 15767269) (Row.mul h39 193)) (Row.sum (Row.mul h19 688694) (Row.mul h38 7244)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h38 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 9953) (Row.mul hb.h9 744709))) (Row.sum (Row.sum (Row.mul ht 3503116) (Row.mul h17 154922)) (Row.sum (Row.mul h39 39) (Row.mul h19 6041)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h15 6)) (Row.sum (Row.mul h17 9) (Row.mul h19 10))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 183393) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h17 277721) (Row.mul h44 6691)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h10 10)) (Row.sum (Row.mul h17 3) (Row.mul h44 8))) (by decide +kernel)
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 779436) (Row.mul hb.h9 3495039))) (Row.sum (Row.mul ht 17425344) (Row.sum (Row.mul h39 482058) (Row.mul h15 227)))) (by decide +kernel)
                · rcases miss57 hc h with h57 | h57 | h57 | h57
                  · rcases miss55 hc h with h55 | h55 | h55 | h55
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 8920) (Row.mul hb.h9 3338179))) (Row.sum (Row.sum (Row.mul ht 18323642) (Row.mul h39 491347)) (Row.sum (Row.mul h15 35388) (Row.mul h55 171)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 213442) (Row.mul hb.h9 1910690))) (Row.sum (Row.sum (Row.mul ht 8678620) (Row.mul h15 82029)) (Row.sum (Row.mul h57 108) (Row.mul h55 191761)))) (by decide +kernel)
                    · rcases miss9 hc h with h9 | h9 | h9 | h9
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h7 36863) (Row.mul hb.h9 160236))) (Row.sum (Row.sum (Row.mul ht 901880) (Row.mul h15 28394)) (Row.sum (Row.mul h55 87) (Row.mul h9 12)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 161023) (Row.mul hb.h9 1716403))) (Row.sum (Row.sum (Row.mul ht 9067194) (Row.mul h15 297840)) (Row.sum (Row.mul h57 109) (Row.mul h55 406)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h3 58984) (Row.mul hb.h5 559980))) (Row.sum (Row.sum (Row.mul hb.h9 125000) (Row.mul h6 3)) (Row.sum (Row.mul h15 32200) (Row.mul h9 399)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h39 2)) (Row.sum (Row.mul h15 6) (Row.mul h9 10))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h39 5)) (Row.sum (Row.mul h15 1) (Row.mul h55 8))) (by decide +kernel)
                  · rcases miss22 hc h with h22 | h22 | h22 | h22
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h7 2) (Row.mul hb.h9 165816))) (Row.sum (Row.sum (Row.mul ht 918366) (Row.mul h15 7695)) (Row.sum (Row.mul h57 19122) (Row.mul h22 12)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 639027) (Row.mul hb.h9 18114246))) (Row.sum (Row.sum (Row.mul ht 88771509) (Row.mul h23 1296)) (Row.sum (Row.mul h57 2048270) (Row.mul h22 783799)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 159773) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h15 241950) (Row.mul h22 7896)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 3) (Row.sum (Row.mul h15 2) (Row.mul h22 3)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3180165) (Row.mul ht 18639670))) (Row.sum (Row.sum (Row.mul h23 260) (Row.mul h6 1)) (Row.sum (Row.mul h15 606882) (Row.mul h57 8836)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 9)) (Row.sum (Row.mul hb.h11 5) (Row.sum (Row.mul h17 6) (Row.mul h57 6)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h3 56098) (Row.mul hb.h5 382582))) (Row.sum (Row.sum (Row.mul hb.h9 125000) (Row.mul h6 3)) (Row.sum (Row.mul h17 27829) (Row.mul h15 709)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 2) (Row.mul h15 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 596649) (Row.mul hb.h5 4425950))) (Row.sum (Row.sum (Row.mul hb.h9 1250000) (Row.mul h6 31)) (Row.sum (Row.mul h17 332297) (Row.mul h39 9137)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 3) (Row.mul h39 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 130196) (Row.mul hb.h5 1000000)) (Row.sum (Row.mul h4 9) (Row.sum (Row.mul h6 2) (Row.mul h17 1280)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h3 4) (Row.sum (Row.mul hb.h5 10) (Row.mul h17 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 521433) (Row.mul hb.h9 3305233))) (Row.sum (Row.mul ht 18389534) (Row.sum (Row.mul h23 263) (Row.mul h6 674549)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 79239) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h4 5) (Row.mul h6 1605)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 6)) (Row.sum (Row.mul hb.h5 7) (Row.sum (Row.mul hb.h11 5) (Row.mul h6 2)))) (by decide +kernel)
        · rcases miss39 hc h with h39 | h39 | h39 | h39
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 22341312) (Row.mul hb.h9 31933871))) (Row.sum (Row.mul ht 61132259) (Row.sum (Row.mul h4 2865655) (Row.mul h39 1016)))) (by decide +kernel)
          · rcases miss15 hc h with h15 | h15 | h15 | h15
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 19072921) (Row.mul ht 86854158))) (Row.sum (Row.mul h4 321989) (Row.sum (Row.mul h39 2248676) (Row.mul h15 1156)))) (by decide +kernel)
            · rcases miss55 hc h with h55 | h55 | h55 | h55
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 8920) (Row.mul hb.h9 3338179))) (Row.sum (Row.sum (Row.mul ht 18323642) (Row.mul h39 491347)) (Row.sum (Row.mul h15 35388) (Row.mul h55 171)))) (by decide +kernel)
              · rcases miss57 hc h with h57 | h57 | h57 | h57
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 213442) (Row.mul hb.h9 1910690))) (Row.sum (Row.sum (Row.mul ht 8678620) (Row.mul h15 82029)) (Row.sum (Row.mul h55 191761) (Row.mul h57 108)))) (by decide +kernel)
                · rcases miss22 hc h with h22 | h22 | h22 | h22
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000) (Row.sum (Row.mul hb.h9 165817) (Row.mul ht 918366))) (Row.sum (Row.mul h15 7695) (Row.sum (Row.mul h57 19122) (Row.mul h22 12)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 639027) (Row.mul hb.h9 18114246))) (Row.sum (Row.sum (Row.mul ht 88771509) (Row.mul h23 1296)) (Row.sum (Row.mul h57 2048270) (Row.mul h22 783799)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 156714) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h15 242438) (Row.mul h22 7885)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 2)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h15 1) (Row.mul h22 1)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3178601) (Row.mul ht 18642799))) (Row.sum (Row.sum (Row.mul h23 261) (Row.mul h4 455)) (Row.sum (Row.mul h15 606705) (Row.mul h57 8817)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h4 1)) (Row.sum (Row.mul h55 2) (Row.mul h57 2))) (by decide +kernel)
              · rcases miss21 hc h with h21 | h21 | h21 | h21
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000) (Row.sum (Row.mul hb.h3 2307) (Row.mul hb.h9 62725))) (Row.sum (Row.sum (Row.mul ht 374549) (Row.mul h15 11911)) (Row.sum (Row.mul h55 25) (Row.mul h21 5)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 169858) (Row.mul hb.h9 2001081))) (Row.sum (Row.sum (Row.mul ht 8497838) (Row.mul h23 129)) (Row.sum (Row.mul h55 700) (Row.mul h21 343378)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 82) (Row.mul hb.h5 2500)) (Row.sum (Row.mul h15 127) (Row.mul h21 6))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 2)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h15 1) (Row.mul h21 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h4 1)) (Row.sum (Row.mul h39 1) (Row.mul h55 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2986977) (Row.mul hb.h5 10000000)) (Row.sum (Row.mul h23 17) (Row.sum (Row.mul h4 420080) (Row.mul h15 13961)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h15 1) (Row.mul h15 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 160204) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h4 22531) (Row.mul h39 783)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 1)) (Row.sum (Row.mul h4 1) (Row.mul h39 2))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 45303) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 53208) (Row.sum (Row.mul h11 1) (Row.mul h4 37)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 6) (Row.sum (Row.mul ht 6) (Row.mul h4 1)))) (by decide +kernel)
      · rcases miss12 hc h with h12 | h12 | h12 | h12
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 937022) (Row.mul hb.h9 7677098))) (Row.sum (Row.mul ht 34645803) (Row.sum (Row.mul h23 1204782) (Row.mul h58 469)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 8779182) (Row.mul hb.h9 18794560))) (Row.sum (Row.mul ht 87410880) (Row.sum (Row.mul h58 2943960) (Row.mul h59 869)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 386509) (Row.mul hb.h9 1001321))) (Row.sum (Row.mul ht 2997359) (Row.sum (Row.mul h14 51) (Row.mul h59 158639)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 1540946) (Row.mul hb.h9 4217030))) (Row.sum (Row.sum (Row.mul ht 16565940) (Row.mul h14 257)) (Row.sum (Row.mul h58 603955) (Row.mul h59 2294)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h58 1) (Row.mul h59 2)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 32) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 2))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h23 1) (Row.mul h58 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 4394521) (Row.mul hb.h9 5102256))) (Row.sum (Row.mul ht 39795487) (Row.sum (Row.mul h12 561) (Row.mul h14 1516274)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 155630) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 1)) (Row.sum (Row.mul h23 2) (Row.mul h14 2))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 698220) (Row.mul hb.h9 138464))) (Row.sum (Row.mul ht 12223073) (Row.sum (Row.mul h5 126) (Row.mul h12 445604)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 16) (Row.mul hb.h5 1000)) (Row.sum (Row.mul hb.h6 16) (Row.sum (Row.mul h23 48) (Row.mul h12 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 3)) (Row.sum (Row.mul h23 1) (Row.mul h12 1))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 46234) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 54302) (Row.sum (Row.mul h11 1) (Row.mul h23 110)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul ht 1) (Row.mul h23 1)))) (by decide +kernel)
    · rcases miss12 hc h with h12 | h12 | h12 | h12
      · rcases miss31 hc h with h31 | h31 | h31 | h31
        · rcases miss23 hc h with h23 | h23 | h23 | h23
          · rcases miss57 hc h with h57 | h57 | h57 | h57
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 8660651) (Row.mul hb.h9 12703027))) (Row.sum (Row.mul ht 24593947) (Row.sum (Row.mul h11 1153610) (Row.mul h57 445)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 1895694) (Row.mul hb.h9 4715600))) (Row.sum (Row.sum (Row.mul ht 15568799) (Row.mul h11 268360)) (Row.sum (Row.mul h23 263) (Row.mul h57 288373)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 4081061) (Row.mul hb.h9 6143057))) (Row.sum (Row.sum (Row.mul ht 12713885) (Row.mul h11 589284)) (Row.sum (Row.mul h23 267) (Row.mul h57 4883)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h5 4))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h11 1) (Row.mul h57 1)))) (by decide +kernel)
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 937022) (Row.mul hb.h9 7677098))) (Row.sum (Row.mul ht 34645803) (Row.sum (Row.mul h23 1204782) (Row.mul h58 469)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 8779182) (Row.mul hb.h9 18794560))) (Row.sum (Row.mul ht 87410880) (Row.sum (Row.mul h58 2943960) (Row.mul h59 869)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1301036) (Row.mul hb.h9 2358596))) (Row.sum (Row.mul ht 7782807) (Row.sum (Row.mul h31 112) (Row.mul h59 409492)))) (by decide +kernel)
              · rcases miss14 hc h with h14 | h14 | h14 | h14
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 1540946) (Row.mul hb.h9 4217030))) (Row.sum (Row.sum (Row.mul ht 16565940) (Row.mul h58 603955)) (Row.sum (Row.mul h59 2294) (Row.mul h14 257)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 188414) (Row.mul hb.h9 267835))) (Row.sum (Row.sum (Row.mul ht 1964331) (Row.mul h31 23)) (Row.sum (Row.mul h59 213) (Row.mul h14 74149)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 155630) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h11 2)) (Row.sum (Row.mul h23 5) (Row.sum (Row.mul h58 4) (Row.mul h14 10)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h58 1) (Row.mul h59 2)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 32) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 5) (Row.mul ht 5))) (Row.sum (Row.mul h11 1) (Row.sum (Row.mul h23 1) (Row.mul h58 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 138338) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h11 22736) (Row.mul h23 733)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 8) (Row.mul hb.h5 5))) (Row.sum (Row.mul hb.h6 2) (Row.sum (Row.mul h11 1) (Row.mul h23 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1330553) (Row.mul hb.h5 470410))) (Row.sum (Row.sum (Row.mul hb.h9 1920531) (Row.mul ht 8658938)) (Row.sum (Row.mul h12 138) (Row.mul h31 414970)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 550908) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h5 3) (Row.sum (Row.mul h11 90543) (Row.mul h31 5545)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2) (Row.mul hb.h3 7)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h11 1) (Row.mul h31 1)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 698220) (Row.mul hb.h9 138464))) (Row.sum (Row.mul ht 12223073) (Row.sum (Row.mul h5 126) (Row.mul h12 445604)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 129840) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h11 21340) (Row.mul h12 437)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5) (Row.sum (Row.mul hb.h3 7) (Row.mul hb.h5 10))) (Row.sum (Row.mul hb.h11 2) (Row.sum (Row.mul h11 1) (Row.mul h12 1)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000) (Row.sum (Row.mul hb.h3 5754) (Row.mul hb.h4 198))) (Row.sum (Row.sum (Row.mul hb.h5 5556) (Row.mul hb.h6 5556)) (Row.sum (Row.mul hb.h7 16667) (Row.mul h11 2)))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 15) (Row.mul hb.h4 13))) (Row.sum (Row.mul hb.h7 6) (Row.sum (Row.mul hb.h10 1) (Row.mul h11 1)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000) (Row.sum (Row.mul hb.h3 4323) (Row.mul hb.h9 5736))) (Row.sum (Row.mul hb.h12 16) (Row.sum (Row.mul ht 1027) (Row.mul h5 1027)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000) (Row.sum (Row.mul hb.h3 4238) (Row.mul hb.h5 3447))) (Row.sum (Row.sum (Row.mul hb.h6 5819) (Row.mul hb.h7 15085)) (Row.sum (Row.mul hb.h8 791) (Row.mul h5 2)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 20) (Row.mul hb.h4 16))) (Row.sum (Row.sum (Row.mul hb.h7 2) (Row.mul hb.h10 5)) (Row.sum (Row.mul ht 2) (Row.mul h5 1)))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
