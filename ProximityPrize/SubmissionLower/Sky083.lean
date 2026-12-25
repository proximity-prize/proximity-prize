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
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 22236694) (Row.mul hb.h9 81545177))) (Row.sum (Row.sum (Row.mul ht 86909646) (Row.mul h3 123)) (Row.sum (Row.mul h16 1812) (Row.mul h49 880)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 23893023) (Row.mul hb.h9 58299409))) (Row.sum (Row.sum (Row.mul ht 133401182) (Row.mul h3 26)) (Row.sum (Row.mul h16 2303) (Row.mul h49 4288663)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 1644704) (Row.mul hb.h9 7815912))) (Row.sum (Row.sum (Row.mul ht 9368177) (Row.mul h3 93)) (Row.sum (Row.mul h16 224) (Row.mul h49 3291)))) (by decide +kernel)
                        · exact Row.reject hx (Row.mul h49 1) (by decide +kernel)
                      · rcases miss19 hc h with h19 | h19 | h19 | h19
                        · rcases miss45 hc h with h45 | h45 | h45 | h45
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 9496631) (Row.mul hb.h9 37461577))) (Row.sum (Row.sum (Row.mul ht 50076846) (Row.mul h16 287097)) (Row.sum (Row.mul h19 909) (Row.mul h45 453)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11213949) (Row.mul hb.h9 29613196))) (Row.sum (Row.sum (Row.mul ht 65773608) (Row.mul h44 100)) (Row.sum (Row.mul h19 1106) (Row.mul h45 1763434)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 46408953) (Row.mul ht 157182093))) (Row.sum (Row.sum (Row.mul h44 321) (Row.mul h16 4081440)) (Row.sum (Row.mul h19 2117) (Row.mul h45 31433)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h16 1) (Row.mul h45 5)) (by decide +kernel)
                        · rcases miss46 hc h with h46 | h46 | h46 | h46
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h3 209466351) (Row.mul hb.h9 768678913))) (Row.sum (Row.sum (Row.mul ht 962642175) (Row.mul h19 8110572)) (Row.sum (Row.mul h46 8981) (Row.mul h42 15580)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 113739706) (Row.mul hb.h9 387418848))) (Row.sum (Row.sum (Row.mul ht 475162304) (Row.mul h46 3434)) (Row.sum (Row.mul h42 4270704) (Row.mul h34 8943)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 5565147) (Row.mul hb.h9 31719729))) (Row.sum (Row.sum (Row.mul ht 61560543) (Row.mul h17 987)) (Row.sum (Row.mul h46 287) (Row.mul h34 1041849)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 254189683) (Row.mul ht 741620634))) (Row.sum (Row.sum (Row.mul h17 10646) (Row.mul h46 1090)) (Row.sum (Row.mul h42 19533901) (Row.mul h34 40833)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul hb.h3 9) (Row.sum (Row.mul h42 6) (Row.mul h34 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 10159699) (Row.mul ht 29680601))) (Row.sum (Row.sum (Row.mul h17 429) (Row.mul h19 1009876)) (Row.sum (Row.mul h46 36) (Row.mul h42 6603)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 2) (Row.mul h42 1)) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h3 228260452) (Row.mul hb.h9 666643297))) (Row.sum (Row.sum (Row.mul ht 1166713406) (Row.mul h17 20739)) (Row.sum (Row.mul h44 4650) (Row.mul h46 24582409)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 25306739) (Row.mul ht 74386522))) (Row.sum (Row.sum (Row.mul h17 1073) (Row.mul h44 96)) (Row.sum (Row.mul h19 2543565) (Row.mul h46 21620)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h46 5)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4700348) (Row.mul ht 15599303))) (Row.sum (Row.sum (Row.mul h17 227) (Row.mul h3 38)) (Row.sum (Row.mul h16 395622) (Row.mul h19 19642)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul h16 6) (Row.mul h19 8)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 258453) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h17 3) (Row.sum (Row.mul h3 19) (Row.mul h16 6157)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 9) (Row.sum (Row.mul hb.h5 10) (Row.mul h16 4))) (by decide +kernel)
                    · rcases miss47 hc h with h47 | h47 | h47 | h47
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 120248342) (Row.mul hb.h9 282139550))) (Row.sum (Row.sum (Row.mul ht 685720900) (Row.mul h17 6409)) (Row.sum (Row.mul h44 22303397) (Row.mul h47 4383)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 250000000) (Row.sum (Row.mul hb.h9 10915793) (Row.mul ht 40668414))) (Row.sum (Row.sum (Row.mul h17 564) (Row.mul h3 1)) (Row.sum (Row.mul h44 264047) (Row.mul h47 884985)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 46354737) (Row.mul hb.h9 111325553))) (Row.sum (Row.sum (Row.mul ht 277348894) (Row.mul h17 4621)) (Row.sum (Row.mul h44 8768742) (Row.mul h47 6365)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h47 2)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 3096563) (Row.mul hb.h9 15208612))) (Row.sum (Row.sum (Row.mul ht 19582777) (Row.mul h17 449)) (Row.sum (Row.mul h3 183) (Row.mul h44 5941)))) (by decide +kernel)
                    · exact Row.reject hx (Row.mul h44 1) (by decide +kernel)
                  · rcases miss2 hc h with h2 | h2 | h2 | h2
                    · rcases miss19 hc h with h19 | h19 | h19 | h19
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12935533) (Row.mul hb.h9 34116284))) (Row.sum (Row.sum (Row.mul ht 56767432) (Row.mul h3 2291848)) (Row.sum (Row.mul h2 521) (Row.mul h19 794)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 137509073) (Row.mul hb.h9 323314883))) (Row.sum (Row.sum (Row.mul ht 603370233) (Row.mul h17 11437)) (Row.sum (Row.mul h3 20208367) (Row.mul h19 5013676)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 1112092) (Row.mul hb.h9 6983552))) (Row.sum (Row.sum (Row.mul ht 11032896) (Row.mul h3 433362)) (Row.sum (Row.mul h2 337) (Row.mul h19 10098)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h15 1) (Row.mul h19 2))) (by decide +kernel)
                    · rcases miss18 hc h with h18 | h18 | h18 | h18
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 30693161) (Row.mul hb.h9 65904815))) (Row.sum (Row.sum (Row.mul ht 118190369) (Row.mul h3 4474345)) (Row.sum (Row.mul h2 563355) (Row.mul h18 2189)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h3 272938873) (Row.mul hb.h9 641773082))) (Row.sum (Row.sum (Row.mul ht 1216453837) (Row.mul h17 22887)) (Row.sum (Row.mul h3 40380978) (Row.mul h18 9949358)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 109340) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h2 165577) (Row.mul h18 4629)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.sum (Row.mul h2 4) (Row.mul h18 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 12074) (Row.mul hb.h5 100000)) (Row.sum (Row.mul h4 1) (Row.mul h2 57))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 2)) (Row.sum (Row.mul hb.h15 10) (Row.mul h2 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 284942) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h4 21) (Row.sum (Row.mul h17 3) (Row.mul h3 4609)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h4 5) (Row.mul h3 3)) (by decide +kernel)
                · rcases miss46 hc h with h46 | h46 | h46 | h46
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12361370) (Row.mul hb.h9 39538556))) (Row.sum (Row.sum (Row.mul ht 45922888) (Row.mul h17 923)) (Row.sum (Row.mul h13 476517) (Row.mul h46 429)))) (by decide +kernel)
                  · rcases miss47 hc h with h47 | h47 | h47 | h47
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 50344869) (Row.mul hb.h9 114683142))) (Row.sum (Row.mul ht 270633715) (Row.sum (Row.mul h46 9127431) (Row.mul h47 3939)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21772812) (Row.mul ht 81454376))) (Row.sum (Row.mul h17 1128) (Row.sum (Row.mul h46 535865) (Row.mul h47 1772878)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 3744751) (Row.mul hb.h9 6997818))) (Row.sum (Row.sum (Row.mul ht 11004363) (Row.mul h17 231)) (Row.sum (Row.mul h13 645418) (Row.mul h47 7284)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.mul h47 3)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 3721874) (Row.mul hb.h9 7003118))) (Row.sum (Row.sum (Row.mul ht 10993765) (Row.mul h17 231)) (Row.sum (Row.mul h13 641064) (Row.mul h46 3683)))) (by decide +kernel)
                  · exact Row.reject hx (Row.mul h46 1) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 22296260) (Row.mul hb.h5 39004058))) (Row.sum (Row.sum (Row.mul hb.h9 62500000) (Row.mul h4 856)) (Row.sum (Row.mul h17 1098) (Row.mul h13 29449)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul ht 1) (Row.mul h13 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 6682683) (Row.mul hb.h9 13493164))) (Row.sum (Row.mul ht 23013672) (Row.sum (Row.mul h17 461) (Row.mul h10 1181612)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 54570) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h4 4) (Row.sum (Row.mul h6 1) (Row.mul h10 228)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 2) (Row.sum (Row.mul ht 1) (Row.mul h10 1)))) (by decide +kernel)
            · rcases miss39 hc h with h39 | h39 | h39 | h39
              · rcases miss44 hc h with h44 | h44 | h44 | h44
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 92027105) (Row.mul hb.h9 374004402))) (Row.sum (Row.sum (Row.mul ht 501991195) (Row.mul h17 3708923)) (Row.sum (Row.mul h44 4615) (Row.mul h19 9171)))) (by decide +kernel)
                  · rcases miss29 hc h with h29 | h29 | h29 | h29
                    · rcases miss40 hc h with h40 | h40 | h40 | h40
                      · rcases miss45 hc h with h45 | h45 | h45 | h45
                        · rcases miss26 hc h with h26 | h26 | h26 | h26
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 22983178) (Row.mul hb.h9 82595265))) (Row.sum (Row.sum (Row.mul ht 84809471) (Row.mul h19 173719)) (Row.sum (Row.mul h45 1015) (Row.mul h26 1704)))) (by decide +kernel)
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 6501079) (Row.mul hb.h9 32532028))) (Row.sum (Row.sum (Row.mul ht 59935945) (Row.mul h45 326)) (Row.sum (Row.mul h26 957918) (Row.mul h42 831)))) (by decide +kernel)
                            · rcases miss36 hc h with h36 | h36 | h36 | h36
                              · rcases miss34 hc h with h34 | h34 | h34 | h34
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 47844112) (Row.mul hb.h9 158127291))) (Row.sum (Row.sum (Row.mul ht 183745418) (Row.mul h45 1463)) (Row.sum (Row.mul h42 1285203) (Row.mul h34 3539)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 36996856) (Row.mul hb.h9 263426759))) (Row.sum (Row.sum (Row.mul ht 723146481) (Row.mul h45 1448)) (Row.sum (Row.mul h36 9606) (Row.mul h34 18331774)))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · rcases miss24 hc h with h24 | h24 | h24 | h24
                                    · rcases miss27 hc h with h27 | h27 | h27 | h27
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 265212970) (Row.mul ht 719574061))) (Row.sum (Row.sum (Row.mul h45 949) (Row.mul h42 21966017)) (Row.sum (Row.mul h34 81167) (Row.mul h27 10267)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 24414297) (Row.mul ht 76171406))) (Row.sum (Row.sum (Row.mul h45 151) (Row.mul h34 5439)) (Row.sum (Row.mul h24 1014) (Row.mul h27 1819794)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 52796915) (Row.mul ht 144406170))) (Row.sum (Row.sum (Row.mul h45 194) (Row.mul h42 4429333)) (Row.sum (Row.mul h24 2053) (Row.mul h27 63008)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h6 3)) (Row.sum (Row.mul h26 10) (Row.mul h27 9))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 485860559) (Row.mul ht 1528278882))) (Row.sum (Row.sum (Row.mul h45 3096) (Row.mul h34 74527)) (Row.sum (Row.mul h25 20267) (Row.mul h24 35866417)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 52294353) (Row.mul ht 145411293))) (Row.sum (Row.sum (Row.mul h19 5677823) (Row.mul h45 160)) (Row.sum (Row.mul h25 2069) (Row.mul h24 156098)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h6 3)) (Row.sum (Row.mul h26 10) (Row.mul h24 9))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43749952) (Row.mul ht 162500096))) (Row.sum (Row.sum (Row.mul h19 324061) (Row.mul h45 159)) (Row.sum (Row.mul h36 1977) (Row.mul h25 4034930)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 23265708) (Row.mul ht 78468584))) (Row.sum (Row.sum (Row.mul h19 3089627) (Row.mul h45 17)) (Row.sum (Row.mul h36 1006) (Row.mul h25 27775)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 4) (Row.mul hb.h4 1)) (Row.sum (Row.mul hb.h6 3) (Row.sum (Row.mul h26 10) (Row.mul h25 9)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul h26 1) (Row.sum (Row.mul h42 10) (Row.mul h34 10))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 16240658) (Row.mul hb.h9 70049485))) (Row.sum (Row.sum (Row.mul ht 109901029) (Row.mul h45 745)) (Row.sum (Row.mul h36 1556904) (Row.mul h43 1597)))) (by decide +kernel)
                                · rcases miss37 hc h with h37 | h37 | h37 | h37
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43824555) (Row.mul ht 162350890))) (Row.sum (Row.mul h45 165) (Row.sum (Row.mul h43 4150794) (Row.mul h37 1829)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 245384532) (Row.mul ht 759230935))) (Row.sum (Row.mul h40 9874) (Row.sum (Row.mul h45 729) (Row.mul h37 23140461)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 46259045) (Row.mul ht 157481909))) (Row.sum (Row.sum (Row.mul h40 1953) (Row.mul h45 237)) (Row.sum (Row.mul h43 3728634) (Row.mul h37 9496)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 9)) (Row.sum (Row.mul hb.h11 5) (Row.sum (Row.mul h43 7) (Row.mul h37 10)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 42230161) (Row.mul ht 165539679))) (Row.sum (Row.sum (Row.mul h45 83) (Row.mul h36 5041767)) (Row.sum (Row.mul h43 10162) (Row.mul h28 2004)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000000) (Row.sum (Row.mul hb.h9 2219941592) (Row.mul ht 8060116816))) (Row.sum (Row.sum (Row.mul h40 97722) (Row.mul h45 12761)) (Row.sum (Row.mul h43 698081) (Row.mul h28 214130576)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 540) (Row.mul hb.h9 2177577))) (Row.sum (Row.sum (Row.mul ht 8144847) (Row.mul h19 326669)) (Row.sum (Row.mul h29 106) (Row.mul h28 1709)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h26 2) (Row.sum (Row.mul h42 6) (Row.mul h43 10)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21739441) (Row.mul ht 81521118))) (Row.sum (Row.mul h19 3273456) (Row.sum (Row.mul h29 1059) (Row.mul h36 38603)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h26 4) (Row.mul h36 4)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21697721) (Row.mul ht 81604557))) (Row.sum (Row.sum (Row.mul h19 3281401) (Row.mul h29 1059)) (Row.sum (Row.mul h45 1) (Row.mul h42 22479)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 4)) (Row.sum (Row.mul h26 3) (Row.mul h42 8))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 502) (Row.mul hb.h9 2173970))) (Row.sum (Row.sum (Row.mul ht 8151683) (Row.mul h19 327303)) (Row.sum (Row.mul h29 106) (Row.mul h26 3612)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 9) (Row.mul h26 1))) (by decide +kernel)
                        · rcases miss42 hc h with h42 | h42 | h42 | h42
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 5135074) (Row.mul hb.h9 11247574))) (Row.sum (Row.sum (Row.mul ht 27504852) (Row.mul h19 2287)) (Row.sum (Row.mul h45 899073) (Row.mul h42 397)))) (by decide +kernel)
                          · rcases miss36 hc h with h36 | h36 | h36 | h36
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 28294309) (Row.mul hb.h9 73429487))) (Row.sum (Row.sum (Row.mul ht 103141027) (Row.mul h44 426)) (Row.sum (Row.mul h45 1908409) (Row.mul h34 1945)))) (by decide +kernel)
                              · rcases miss47 hc h with h47 | h47 | h47 | h47
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 23262147) (Row.mul ht 78475705))) (Row.sum (Row.mul h44 62) (Row.sum (Row.mul h34 2220123) (Row.mul h47 934)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 83108715) (Row.mul ht 333782571))) (Row.sum (Row.sum (Row.mul h45 404247) (Row.mul h36 4093)) (Row.sum (Row.mul h34 6183278) (Row.mul h47 3403355)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 15628) (Row.mul hb.h9 20609126))) (Row.sum (Row.sum (Row.mul ht 83781748) (Row.mul h36 1024)) (Row.sum (Row.mul h34 2536429) (Row.mul h47 3590)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h42 4) (Row.mul h47 4))) (by decide +kernel)
                              · rcases miss24 hc h with h24 | h24 | h24 | h24
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 484484347) (Row.mul ht 1531031306))) (Row.sum (Row.sum (Row.mul h45 8006470) (Row.mul h42 44337563)) (Row.sum (Row.mul h34 173129) (Row.mul h24 21513)))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 409353822) (Row.mul ht 1681292355))) (Row.sum (Row.sum (Row.mul h45 13167829) (Row.mul h34 99515)) (Row.sum (Row.mul h24 36389570) (Row.mul h25 21871)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7917613) (Row.mul ht 34164775))) (Row.sum (Row.sum (Row.mul h19 42852) (Row.mul h45 133034)) (Row.sum (Row.mul h36 411) (Row.mul h25 831000)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4569282) (Row.mul ht 15861437))) (Row.sum (Row.sum (Row.mul h19 619250) (Row.mul h45 13675)) (Row.sum (Row.mul h36 203) (Row.mul h25 5589)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 8)) (Row.sum (Row.mul h24 3) (Row.mul h25 3))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000000) (Row.sum (Row.mul hb.h9 900246782) (Row.mul ht 3199506436))) (Row.sum (Row.sum (Row.mul h19 125826418) (Row.mul h45 3308879)) (Row.sum (Row.mul h36 40619) (Row.mul h24 2816088)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h24 1))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h34 1))) (by decide +kernel)
                            · rcases miss47 hc h with h47 | h47 | h47 | h47
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 49439362) (Row.mul ht 151121276))) (Row.sum (Row.mul h44 240) (Row.sum (Row.mul h36 4133512) (Row.mul h47 1817)))) (by decide +kernel)
                              · rcases miss37 hc h with h37 | h37 | h37 | h37
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000000) (Row.sum (Row.mul hb.h9 757928838) (Row.mul ht 3484142324))) (Row.sum (Row.sum (Row.mul h45 15797989) (Row.mul h36 11938556)) (Row.sum (Row.mul h47 69680951) (Row.mul h37 38221)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 9823877) (Row.mul ht 30352246))) (Row.sum (Row.mul h44 31) (Row.sum (Row.mul h40 395) (Row.mul h37 924361)))) (by decide +kernel)
                                · rcases miss43 hc h with h43 | h43 | h43 | h43
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8491052) (Row.mul ht 33017897))) (Row.sum (Row.sum (Row.mul h45 160820) (Row.mul h36 885307)) (Row.sum (Row.mul h37 1935) (Row.mul h43 381)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 23169433) (Row.mul ht 78661135))) (Row.sum (Row.sum (Row.mul h44 125) (Row.mul h40 977)) (Row.sum (Row.mul h37 4489) (Row.mul h43 1859884)))) (by decide +kernel)
                                  · rcases miss28 hc h with h28 | h28 | h28 | h28
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8018698) (Row.mul ht 33962604))) (Row.sum (Row.sum (Row.mul h45 67724) (Row.mul h36 1014730)) (Row.sum (Row.mul h43 2132) (Row.mul h28 409)))) (by decide +kernel)
                                    · rcases miss38 hc h with h38 | h38 | h38 | h38
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 204249438) (Row.mul ht 841501124))) (Row.sum (Row.sum (Row.mul h45 2551039) (Row.mul h43 70608)) (Row.sum (Row.mul h28 26017487) (Row.mul h38 10671)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1944310) (Row.mul ht 8611380))) (Row.sum (Row.sum (Row.mul h29 107) (Row.mul h45 20556)) (Row.sum (Row.mul h43 888) (Row.mul h38 251359)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 1032) (Row.mul hb.h9 2172518))) (Row.sum (Row.sum (Row.mul ht 8154190) (Row.mul h19 327539)) (Row.sum (Row.mul h29 106) (Row.mul h38 3586)))) (by decide +kernel)
                                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h4 1)) (Row.sum (Row.mul h36 4) (Row.sum (Row.mul h28 7) (Row.mul h38 10)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 540) (Row.mul hb.h9 2177577))) (Row.sum (Row.sum (Row.mul ht 8144847) (Row.mul h19 326669)) (Row.sum (Row.mul h29 106) (Row.mul h28 1709)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 1)) (Row.sum (Row.mul h42 6) (Row.sum (Row.mul h36 1) (Row.mul h37 10)))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21128636) (Row.mul ht 82742728))) (Row.sum (Row.sum (Row.mul h45 406731) (Row.mul h36 2223239)) (Row.sum (Row.mul h47 11158) (Row.mul h43 953)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4092658) (Row.mul ht 16814684))) (Row.sum (Row.sum (Row.mul h29 213) (Row.mul h45 31711)) (Row.sum (Row.mul h47 3845) (Row.mul h43 482057)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8018698) (Row.mul ht 33962604))) (Row.sum (Row.sum (Row.mul h45 67724) (Row.mul h36 1014730)) (Row.sum (Row.mul h43 2132) (Row.mul h28 409)))) (by decide +kernel)
                                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 204249438) (Row.mul ht 841501124))) (Row.sum (Row.sum (Row.mul h45 2551039) (Row.mul h43 70608)) (Row.sum (Row.mul h28 26017487) (Row.mul h38 10671)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 1944310) (Row.mul ht 8611380))) (Row.sum (Row.sum (Row.mul h29 107) (Row.mul h45 20556)) (Row.sum (Row.mul h43 888) (Row.mul h38 251359)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 1032) (Row.mul hb.h9 2172518))) (Row.sum (Row.sum (Row.mul ht 8154190) (Row.mul h19 327539)) (Row.sum (Row.mul h29 106) (Row.mul h38 3586)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul hb.h4 1)) (Row.sum (Row.mul h36 4) (Row.sum (Row.mul h28 7) (Row.mul h38 10)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 540) (Row.mul hb.h9 2177577))) (Row.sum (Row.sum (Row.mul ht 8144847) (Row.mul h19 326669)) (Row.sum (Row.mul h29 106) (Row.mul h28 1709)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul h42 10)) (Row.sum (Row.mul h36 1) (Row.mul h47 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 86937766) (Row.mul ht 326124467))) (Row.sum (Row.sum (Row.mul h19 13094198) (Row.mul h29 4237)) (Row.sum (Row.mul h45 3169) (Row.mul h36 154422)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h36 1))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43355635) (Row.mul ht 163288731))) (Row.sum (Row.sum (Row.mul h19 6563553) (Row.mul h29 2119)) (Row.sum (Row.mul h45 6303) (Row.mul h42 44971)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h42 2)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 14575) (Row.mul hb.h9 2135424))) (Row.sum (Row.sum (Row.mul ht 8218220) (Row.mul h19 333584)) (Row.sum (Row.mul h29 106) (Row.mul h45 3076)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h45 5)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 332276) (Row.mul hb.h9 10073761))) (Row.sum (Row.mul ht 29852477) (Row.sum (Row.mul h29 419) (Row.mul h40 1056070)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 23324) (Row.mul hb.h9 2111460))) (Row.sum (Row.sum (Row.mul ht 8259586) (Row.mul h19 337489)) (Row.sum (Row.mul h29 106) (Row.mul h40 5999)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 3) (Row.mul h40 2))) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 45351227) (Row.mul ht 159297547))) (Row.sum (Row.mul h44 255) (Row.sum (Row.mul h29 4139970) (Row.mul h41 1941)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 8457166) (Row.mul hb.h9 270031064))) (Row.sum (Row.sum (Row.mul ht 709937872) (Row.mul h29 609837)) (Row.sum (Row.mul h30 10966) (Row.mul h41 26288786)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 171867) (Row.mul hb.h9 2098835))) (Row.sum (Row.sum (Row.mul ht 8173429) (Row.mul h29 288273)) (Row.sum (Row.mul h30 111) (Row.mul h41 1948)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h41 2)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 82398552) (Row.mul ht 335202895))) (Row.sum (Row.sum (Row.mul h39 4085) (Row.mul h44 36)) (Row.sum (Row.mul h29 308176) (Row.mul h30 10948728)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 163777) (Row.mul hb.h9 8648561))) (Row.sum (Row.sum (Row.mul ht 32702877) (Row.mul h39 409)) (Row.sum (Row.mul h29 1242036) (Row.mul h30 20686)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul h29 1) (Row.mul h30 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 106477) (Row.mul hb.h9 2271472))) (Row.sum (Row.sum (Row.mul ht 7957056) (Row.mul h39 102)) (Row.sum (Row.mul h19 351596) (Row.mul h29 5320)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h29 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h7 149570) (Row.mul hb.h9 18870478))) (Row.sum (Row.sum (Row.mul ht 87146867) (Row.mul h17 3839911)) (Row.sum (Row.mul h39 1031) (Row.mul h19 145112)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h15 6)) (Row.sum (Row.mul h17 9) (Row.mul h19 10))) (by decide +kernel)
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 11270236) (Row.mul hb.h9 27216460))) (Row.sum (Row.mul ht 70567079) (Row.sum (Row.mul h44 2177505) (Row.mul h19 1157)))) (by decide +kernel)
                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                    · rcases miss42 hc h with h42 | h42 | h42 | h42
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 5135074) (Row.mul hb.h9 11247574))) (Row.sum (Row.sum (Row.mul ht 27504852) (Row.mul h44 899073)) (Row.sum (Row.mul h19 2287) (Row.mul h42 397)))) (by decide +kernel)
                      · rcases miss36 hc h with h36 | h36 | h36 | h36
                        · rcases miss24 hc h with h24 | h24 | h24 | h24
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h3 199117132) (Row.mul hb.h9 550245365))) (Row.sum (Row.sum (Row.mul ht 1399509271) (Row.mul h44 37787250)) (Row.sum (Row.mul h42 8873620) (Row.mul h47 19569)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 220310692) (Row.mul ht 809378617))) (Row.sum (Row.sum (Row.mul h44 3664392) (Row.mul h36 5426)) (Row.sum (Row.mul h24 5070) (Row.mul h47 20960510)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 29223683) (Row.mul hb.h9 64101039))) (Row.sum (Row.sum (Row.mul ht 121797922) (Row.mul h44 3608534)) (Row.sum (Row.mul h47 7769) (Row.mul h34 2147)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 22726262) (Row.mul ht 79547475))) (Row.sum (Row.sum (Row.mul h44 240525) (Row.mul h24 1083)) (Row.sum (Row.mul h47 14846) (Row.mul h34 2342734)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 484484347) (Row.mul ht 1531031306))) (Row.sum (Row.sum (Row.mul h44 8006470) (Row.mul h42 44337563)) (Row.sum (Row.mul h24 21513) (Row.mul h34 173129)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h4 1)) (Row.sum (Row.mul h42 1) (Row.mul h34 1))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 7)) (Row.sum (Row.mul h42 4) (Row.mul h47 4))) (by decide +kernel)
                          · rcases miss25 hc h with h25 | h25 | h25 | h25
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 145895) (Row.mul hb.h9 4436722))) (Row.sum (Row.mul ht 16126556) (Row.sum (Row.mul h24 388558) (Row.mul h34 211)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 379051456) (Row.mul ht 1741897088))) (Row.sum (Row.sum (Row.mul h44 6214364) (Row.mul h36 20627)) (Row.sum (Row.mul h24 28781328) (Row.mul h34 14412692)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 409353822) (Row.mul ht 1681292355))) (Row.sum (Row.sum (Row.mul h44 13167829) (Row.mul h24 36389570)) (Row.sum (Row.mul h25 21871) (Row.mul h34 99515)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 10) (Row.sum (Row.mul h24 1) (Row.mul h34 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7917613) (Row.mul ht 34164775))) (Row.sum (Row.sum (Row.mul h44 133034) (Row.mul h19 42852)) (Row.sum (Row.mul h36 411) (Row.mul h25 831000)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4569282) (Row.mul ht 15861437))) (Row.sum (Row.sum (Row.mul h44 13675) (Row.mul h19 619250)) (Row.sum (Row.mul h36 203) (Row.mul h25 5589)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 8)) (Row.sum (Row.mul h24 3) (Row.mul h25 3))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000000) (Row.sum (Row.mul hb.h9 900246782) (Row.mul ht 3199506436))) (Row.sum (Row.sum (Row.mul h44 3308879) (Row.mul h19 125826418)) (Row.sum (Row.mul h36 40619) (Row.mul h24 2816088)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h24 1))) (by decide +kernel)
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43721427) (Row.mul ht 162557146))) (Row.sum (Row.mul h44 960718) (Row.sum (Row.mul h36 4178867) (Row.mul h47 1921)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 42997756) (Row.mul ht 164004488))) (Row.sum (Row.sum (Row.mul h44 808480) (Row.mul h36 106887)) (Row.sum (Row.mul h47 3964643) (Row.mul h43 1903)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43775207) (Row.mul ht 162449586))) (Row.sum (Row.mul h44 413394) (Row.sum (Row.mul h38 2121) (Row.mul h43 4513187)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8018698) (Row.mul ht 33962604))) (Row.sum (Row.sum (Row.mul h44 67724) (Row.mul h36 1014730)) (Row.sum (Row.mul h43 2132) (Row.mul h28 409)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 204249438) (Row.mul ht 841501124))) (Row.sum (Row.sum (Row.mul h44 2551039) (Row.mul h38 10671)) (Row.sum (Row.mul h43 70608) (Row.mul h28 26017487)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 259834) (Row.mul hb.h9 9077134))) (Row.sum (Row.sum (Row.mul ht 31650856) (Row.mul h19 1260902)) (Row.sum (Row.mul h38 421) (Row.mul h28 5583)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21128636) (Row.mul ht 82742728))) (Row.sum (Row.sum (Row.mul h44 406731) (Row.mul h36 2223239)) (Row.sum (Row.mul h47 11158) (Row.mul h43 953)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 21752856) (Row.mul ht 81494287))) (Row.sum (Row.sum (Row.mul h44 212972) (Row.mul h38 1061)) (Row.sum (Row.mul h47 9422) (Row.mul h43 2270233)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 8018698) (Row.mul ht 33962604))) (Row.sum (Row.sum (Row.mul h44 67724) (Row.mul h36 1014730)) (Row.sum (Row.mul h43 2132) (Row.mul h28 409)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 204249438) (Row.mul ht 841501124))) (Row.sum (Row.sum (Row.mul h44 2551039) (Row.mul h38 10671)) (Row.sum (Row.mul h43 70608) (Row.mul h28 26017487)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h7 259834) (Row.mul hb.h9 9077134))) (Row.sum (Row.sum (Row.mul ht 31650856) (Row.mul h19 1260902)) (Row.sum (Row.mul h38 421) (Row.mul h28 5583)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 1) (Row.sum (Row.mul h36 3) (Row.mul h28 3)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h19 2)) (Row.sum (Row.mul h42 7) (Row.sum (Row.mul h36 2) (Row.mul h43 10)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 7) (Row.mul h42 10)) (Row.sum (Row.mul h36 1) (Row.mul h47 10))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 91510114) (Row.mul ht 316979772))) (Row.sum (Row.sum (Row.mul h44 267357) (Row.mul h19 12375813)) (Row.sum (Row.mul h38 4223) (Row.mul h36 122769)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h36 1))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h9 22832738) (Row.mul ht 79334523))) (Row.sum (Row.sum (Row.mul h44 68728) (Row.mul h19 3100458)) (Row.sum (Row.mul h38 1056) (Row.mul h42 17876)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h42 2)) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43721427) (Row.mul ht 162557146))) (Row.sum (Row.mul h44 960718) (Row.sum (Row.mul h38 4178867) (Row.mul h47 1921)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 43002127) (Row.mul ht 163995745))) (Row.sum (Row.sum (Row.mul h44 808596) (Row.mul h38 60627)) (Row.sum (Row.mul h47 4007236) (Row.mul h43 1903)))) (by decide +kernel)
                            · rcases miss35 hc h with h35 | h35 | h35 | h35
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 17296552) (Row.mul hb.h9 267190761))) (Row.sum (Row.mul ht 715618478) (Row.sum (Row.mul h43 20164521) (Row.mul h35 10081)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 67289308) (Row.mul ht 365421383))) (Row.sum (Row.mul h44 2116515) (Row.sum (Row.mul h41 4165) (Row.mul h35 6939097)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h9 76659782) (Row.mul ht 346680435))) (Row.sum (Row.sum (Row.mul h44 2249096) (Row.mul h41 4123)) (Row.sum (Row.mul h43 7177073) (Row.mul h35 23069)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h38 1) (Row.mul h47 5)) (Row.sum (Row.mul h43 5) (Row.mul h35 10))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3655451) (Row.mul ht 17689098))) (Row.sum (Row.sum (Row.mul h44 120899) (Row.mul h38 376257)) (Row.sum (Row.mul h41 207) (Row.mul h43 1188)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h19 2)) (Row.sum (Row.mul h38 2) (Row.sum (Row.mul h47 3) (Row.mul h43 9)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h9 36312166) (Row.mul ht 177375668))) (Row.sum (Row.sum (Row.mul h44 1220515) (Row.mul h38 3786324)) (Row.sum (Row.mul h41 2071) (Row.mul h47 31599)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h47 2)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2000000000) (Row.sum (Row.mul hb.h3 3318479) (Row.mul hb.h9 107858882))) (Row.sum (Row.sum (Row.mul ht 284282236) (Row.mul h38 229023)) (Row.sum (Row.mul h30 4387) (Row.mul h41 10516561)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h7 287959) (Row.mul hb.h9 1909883))) (Row.sum (Row.sum (Row.mul ht 8464264) (Row.mul h38 267645)) (Row.sum (Row.mul h30 111) (Row.mul h41 1949)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h3 5) (Row.mul h41 2)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000000) (Row.sum (Row.mul hb.h9 2034145575) (Row.mul ht 8431708850))) (Row.sum (Row.sum (Row.mul h39 102552) (Row.mul h44 3704162)) (Row.sum (Row.mul h38 5414615) (Row.mul h30 275695071)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h7 25190) (Row.mul hb.h9 784317))) (Row.sum (Row.sum (Row.mul ht 3412473) (Row.mul h39 41)) (Row.sum (Row.mul h38 116250) (Row.mul h30 2075)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul h38 1) (Row.mul h30 5))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 473022) (Row.mul hb.h9 9282730))) (Row.sum (Row.sum (Row.mul ht 31434540) (Row.mul h39 407)) (Row.sum (Row.mul h19 1369929) (Row.mul h38 13919)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 10) (Row.mul h38 1))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h7 149570) (Row.mul hb.h9 18870478))) (Row.sum (Row.sum (Row.mul ht 87146867) (Row.mul h17 3839911)) (Row.sum (Row.mul h39 1031) (Row.mul h19 145112)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 8) (Row.mul hb.h15 6)) (Row.sum (Row.mul h17 9) (Row.mul h19 10))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 19601) (Row.mul hb.h9 849089))) (Row.sum (Row.sum (Row.mul ht 3301822) (Row.mul h17 138026)) (Row.sum (Row.mul h39 41) (Row.mul h44 1189)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h10 10)) (Row.sum (Row.mul h17 3) (Row.mul h44 8))) (by decide +kernel)
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h7 3847749) (Row.mul hb.h9 17587260))) (Row.sum (Row.mul ht 86939668) (Row.sum (Row.mul h39 2401173) (Row.mul h15 1196)))) (by decide +kernel)
                · rcases miss57 hc h with h57 | h57 | h57 | h57
                  · rcases miss55 hc h with h55 | h55 | h55 | h55
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 42561) (Row.mul hb.h9 6740248))) (Row.sum (Row.sum (Row.mul ht 36519503) (Row.mul h39 909700)) (Row.sum (Row.mul h15 147075) (Row.mul h55 361)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 213116) (Row.mul hb.h9 1908826))) (Row.sum (Row.sum (Row.mul ht 8682348) (Row.mul h15 111014)) (Row.sum (Row.mul h57 116) (Row.mul h55 163279)))) (by decide +kernel)
                    · rcases miss9 hc h with h9 | h9 | h9 | h9
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h7 3612678) (Row.mul hb.h9 16183852))) (Row.sum (Row.sum (Row.mul ht 89922788) (Row.mul h15 2829759)) (Row.sum (Row.mul h55 8242) (Row.mul h9 1258)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 24400441) (Row.mul hb.h9 195471104))) (Row.sum (Row.sum (Row.mul ht 859057792) (Row.mul h15 8164009)) (Row.sum (Row.mul h57 11591) (Row.mul h9 21545862)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 589578) (Row.mul hb.h5 5593266))) (Row.sum (Row.sum (Row.mul hb.h9 1250000) (Row.mul h6 31)) (Row.sum (Row.mul h15 321589) (Row.mul h9 3977)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 9) (Row.mul h39 2)) (Row.sum (Row.mul h15 6) (Row.mul h9 10))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h39 5)) (Row.sum (Row.mul h15 1) (Row.mul h55 8))) (by decide +kernel)
                  · rcases miss22 hc h with h22 | h22 | h22 | h22
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1958) (Row.mul hb.h9 1660222))) (Row.sum (Row.sum (Row.mul ht 9179555) (Row.mul h15 107201)) (Row.sum (Row.mul h57 162886) (Row.mul h22 127)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 8174315) (Row.mul hb.h9 185333002))) (Row.sum (Row.sum (Row.mul ht 879333996) (Row.mul h23 13758)) (Row.sum (Row.mul h57 18108622) (Row.mul h22 10679744)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 159773) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h6 1) (Row.sum (Row.mul h15 241950) (Row.mul h22 7896)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul hb.h6 3) (Row.sum (Row.mul h15 2) (Row.mul h22 3)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 11035) (Row.mul hb.h9 3226596))) (Row.sum (Row.sum (Row.mul ht 18546807) (Row.mul h23 277)) (Row.sum (Row.mul h15 602523) (Row.mul h57 7228)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 9)) (Row.sum (Row.mul hb.h11 5) (Row.sum (Row.mul h17 6) (Row.mul h57 6)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 169863) (Row.mul hb.h9 530579))) (Row.sum (Row.sum (Row.mul ht 1438841) (Row.mul h6 33)) (Row.sum (Row.mul h17 56024) (Row.mul h15 803)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 2) (Row.mul h15 1))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 596649) (Row.mul hb.h5 4425950))) (Row.sum (Row.sum (Row.mul hb.h9 1250000) (Row.mul h6 31)) (Row.sum (Row.mul h17 332297) (Row.mul h39 9137)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 3) (Row.mul h39 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 130196) (Row.mul hb.h5 1000000)) (Row.sum (Row.mul h4 9) (Row.sum (Row.mul h6 2) (Row.mul h17 1280)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h3 4) (Row.sum (Row.mul hb.h5 10) (Row.mul h17 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 1060393) (Row.mul hb.h9 6685773))) (Row.sum (Row.mul ht 36628453) (Row.sum (Row.mul h23 559) (Row.mul h6 1342058)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 79239) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h4 5) (Row.mul h6 1605)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.mul hb.h3 6)) (Row.sum (Row.mul hb.h5 7) (Row.sum (Row.mul hb.h11 5) (Row.mul h6 2)))) (by decide +kernel)
        · rcases miss39 hc h with h39 | h39 | h39 | h39
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 22267639) (Row.mul hb.h9 32007705))) (Row.sum (Row.mul ht 60984589) (Row.sum (Row.mul h4 2851473) (Row.mul h39 1073)))) (by decide +kernel)
          · rcases miss15 hc h with h15 | h15 | h15 | h15
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h9 7666567) (Row.mul ht 34666867))) (Row.sum (Row.mul h4 127132) (Row.sum (Row.mul h39 896592) (Row.mul h15 487)))) (by decide +kernel)
            · rcases miss55 hc h with h55 | h55 | h55 | h55
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 42561) (Row.mul hb.h9 6740248))) (Row.sum (Row.sum (Row.mul ht 36519503) (Row.mul h39 909700)) (Row.sum (Row.mul h15 147075) (Row.mul h55 361)))) (by decide +kernel)
              · rcases miss57 hc h with h57 | h57 | h57 | h57
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 213116) (Row.mul hb.h9 1908826))) (Row.sum (Row.sum (Row.mul ht 8682348) (Row.mul h15 111014)) (Row.sum (Row.mul h55 163279) (Row.mul h57 116)))) (by decide +kernel)
                · rcases miss22 hc h with h22 | h22 | h22 | h22
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1958) (Row.mul hb.h9 1660222))) (Row.sum (Row.sum (Row.mul ht 9179555) (Row.mul h15 107201)) (Row.sum (Row.mul h57 162886) (Row.mul h22 127)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h3 8174315) (Row.mul hb.h9 185333002))) (Row.sum (Row.sum (Row.mul ht 879333996) (Row.mul h23 13758)) (Row.sum (Row.mul h57 18108622) (Row.mul h22 10679744)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 156714) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h15 242438) (Row.mul h22 7885)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 2)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h15 1) (Row.mul h22 1)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 11035) (Row.mul hb.h9 3226596))) (Row.sum (Row.sum (Row.mul ht 18546807) (Row.mul h23 277)) (Row.sum (Row.mul h15 602523) (Row.mul h57 7228)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h4 1)) (Row.sum (Row.mul h55 2) (Row.mul h57 2))) (by decide +kernel)
              · rcases miss21 hc h with h21 | h21 | h21 | h21
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h3 126077) (Row.mul hb.h9 3174097))) (Row.sum (Row.sum (Row.mul ht 18651807) (Row.mul h15 591559)) (Row.sum (Row.mul h55 1106) (Row.mul h21 263)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000) (Row.sum (Row.mul hb.h3 3511052) (Row.mul hb.h9 40431255))) (Row.sum (Row.sum (Row.mul ht 169137490) (Row.mul h23 2743)) (Row.sum (Row.mul h55 12075) (Row.mul h21 6819659)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 82) (Row.mul hb.h5 2500)) (Row.sum (Row.mul h15 127) (Row.mul h21 6))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 3) (Row.mul hb.h4 2)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h15 1) (Row.mul h21 1)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul h4 1)) (Row.sum (Row.mul h39 1) (Row.mul h55 2))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h3 132138) (Row.mul hb.h5 175597))) (Row.sum (Row.sum (Row.mul hb.h9 125000) (Row.mul h23 3)) (Row.sum (Row.mul h4 14504) (Row.mul h15 275)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h15 1) (Row.mul h15 1))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20000000) (Row.sum (Row.mul hb.h3 2762979) (Row.mul hb.h5 3620918))) (Row.sum (Row.sum (Row.mul hb.h9 2500000) (Row.mul h23 61)) (Row.sum (Row.mul h4 306992) (Row.mul h39 6334)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 1)) (Row.sum (Row.mul h4 1) (Row.mul h39 2))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 45303) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 53208) (Row.sum (Row.mul h11 1) (Row.mul h4 37)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 6) (Row.mul hb.h4 10)) (Row.sum (Row.mul hb.h15 6) (Row.sum (Row.mul ht 6) (Row.mul h4 1)))) (by decide +kernel)
      · rcases miss12 hc h with h12 | h12 | h12 | h12
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 250000000) (Row.sum (Row.mul hb.h3 1228213) (Row.mul hb.h9 9784496))) (Row.sum (Row.mul ht 42931008) (Row.sum (Row.mul h23 1492202) (Row.mul h58 633)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 25000000) (Row.sum (Row.mul hb.h3 440800) (Row.mul hb.h9 946898))) (Row.sum (Row.mul ht 4356204) (Row.sum (Row.mul h58 146393) (Row.mul h59 46)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h3 193667) (Row.mul hb.h9 502452))) (Row.sum (Row.mul ht 1495095) (Row.sum (Row.mul h14 27) (Row.mul h59 79030)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 7737473) (Row.mul hb.h9 21209649))) (Row.sum (Row.sum (Row.mul ht 82580703) (Row.mul h14 1359)) (Row.sum (Row.mul h58 3005859) (Row.mul h59 9929)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h58 1) (Row.mul h59 2)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 32) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 2) (Row.mul hb.h5 2))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h23 1) (Row.mul h58 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1101453) (Row.mul hb.h9 1287914))) (Row.sum (Row.mul ht 9924173) (Row.sum (Row.mul h12 149) (Row.mul h14 377370)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 155630) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 1)) (Row.sum (Row.mul h23 2) (Row.mul h14 2))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 700086) (Row.mul hb.h9 145287))) (Row.sum (Row.mul ht 12209427) (Row.sum (Row.mul h5 131) (Row.mul h12 445094)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 16) (Row.mul hb.h5 1000)) (Row.sum (Row.mul hb.h6 16) (Row.sum (Row.mul h23 48) (Row.mul h12 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h5 3)) (Row.sum (Row.mul h23 1) (Row.mul h12 1))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 46234) (Row.mul hb.h5 100000)) (Row.sum (Row.mul hb.h7 54302) (Row.sum (Row.mul h11 1) (Row.mul h23 110)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.mul hb.h4 9)) (Row.sum (Row.mul hb.h15 3) (Row.sum (Row.mul ht 1) (Row.mul h23 1)))) (by decide +kernel)
    · rcases miss12 hc h with h12 | h12 | h12 | h12
      · rcases miss31 hc h with h31 | h31 | h31 | h31
        · rcases miss23 hc h with h23 | h23 | h23 | h23
          · rcases miss57 hc h with h57 | h57 | h57 | h57
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 200000000) (Row.sum (Row.mul hb.h3 8612805) (Row.mul hb.h9 12747691))) (Row.sum (Row.mul ht 24504618) (Row.sum (Row.mul h11 1142753) (Row.mul h57 477)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 12928987) (Row.mul hb.h9 26025726))) (Row.sum (Row.sum (Row.mul ht 72948549) (Row.mul h11 1837955)) (Row.sum (Row.mul h23 1403) (Row.mul h57 975503)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 2032071) (Row.mul hb.h9 3085601))) (Row.sum (Row.sum (Row.mul ht 6328798) (Row.mul h11 292333)) (Row.sum (Row.mul h23 142) (Row.mul h57 1643)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10) (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h5 4))) (Row.sum (Row.mul ht 3) (Row.sum (Row.mul h11 1) (Row.mul h57 1)))) (by decide +kernel)
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 250000000) (Row.sum (Row.mul hb.h3 1228213) (Row.mul hb.h9 9784496))) (Row.sum (Row.mul ht 42931008) (Row.sum (Row.mul h23 1492202) (Row.mul h58 633)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 25000000) (Row.sum (Row.mul hb.h3 440800) (Row.mul hb.h9 946898))) (Row.sum (Row.mul ht 4356204) (Row.sum (Row.mul h58 146393) (Row.mul h59 46)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1303756) (Row.mul hb.h9 2369920))) (Row.sum (Row.mul ht 7760161) (Row.sum (Row.mul h31 118) (Row.mul h59 408041)))) (by decide +kernel)
              · rcases miss14 hc h with h14 | h14 | h14 | h14
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500000000) (Row.sum (Row.mul hb.h3 7737473) (Row.mul hb.h9 21209649))) (Row.sum (Row.sum (Row.mul ht 82580703) (Row.mul h58 3005859)) (Row.sum (Row.mul h59 9929) (Row.mul h14 1359)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 946518) (Row.mul hb.h9 1355980))) (Row.sum (Row.sum (Row.mul ht 9788041) (Row.mul h31 121)) (Row.sum (Row.mul h59 973) (Row.mul h14 369203)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 155630) (Row.mul hb.h5 5000000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 5) (Row.mul hb.h11 2)) (Row.sum (Row.mul h23 5) (Row.sum (Row.mul h58 4) (Row.mul h14 10)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1) (Row.mul hb.h5 10)) (Row.sum (Row.mul h23 1) (Row.sum (Row.mul h58 1) (Row.mul h59 2)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 32) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 20) (Row.sum (Row.mul hb.h3 5) (Row.mul ht 5))) (Row.sum (Row.mul h11 1) (Row.sum (Row.mul h23 1) (Row.mul h58 1)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 138338) (Row.mul hb.h5 500000)) (Row.sum (Row.mul h5 1) (Row.sum (Row.mul h11 22736) (Row.mul h23 733)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 10) (Row.sum (Row.mul hb.h4 8) (Row.mul hb.h5 5))) (Row.sum (Row.mul hb.h6 2) (Row.sum (Row.mul h11 1) (Row.mul h23 1)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 1345889) (Row.mul hb.h5 593811))) (Row.sum (Row.sum (Row.mul hb.h9 1958409) (Row.mul ht 8583183)) (Row.sum (Row.mul h12 146) (Row.mul h31 419608)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 550908) (Row.mul hb.h5 2000000)) (Row.sum (Row.mul h5 3) (Row.sum (Row.mul h11 90543) (Row.mul h31 5545)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2) (Row.mul hb.h3 7)) (Row.sum (Row.mul hb.h5 10) (Row.sum (Row.mul h11 1) (Row.mul h31 1)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h3 700086) (Row.mul hb.h9 145287))) (Row.sum (Row.mul ht 12209427) (Row.sum (Row.mul h5 131) (Row.mul h12 445094)))) (by decide +kernel)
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
