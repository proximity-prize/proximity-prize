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
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 815451768) (Row.mul ht 869096464))) (Row.sum (Row.mul h3 1230) (Row.sum (Row.mul h16 18120) (Row.mul h49 8801)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 582994088) (Row.mul ht 1334011824))) (Row.sum (Row.mul h3 258) (Row.sum (Row.mul h16 23030) (Row.mul h49 42886629)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 7815912) (Row.mul ht 9368177))) (Row.sum (Row.mul h3 93) (Row.sum (Row.mul h16 224) (Row.mul h49 3291)))) (by decide +kernel)
                        · exact Row.reject hx (Row.mul h49 1) (by decide +kernel)
                      · rcases miss19 hc h with h19 | h19 | h19 | h19
                        · rcases miss45 hc h with h45 | h45 | h45 | h45
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 749231536) (Row.mul ht 1001536928))) (Row.sum (Row.mul h16 5741945) (Row.sum (Row.mul h19 18181) (Row.mul h45 9064)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.mul hb.h9 272164604)) (Row.sum (Row.mul ht 705670792) (Row.sum (Row.mul h19 11567) (Row.mul h45 21775053)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 464089534) (Row.mul ht 1571820931))) (Row.sum (Row.sum (Row.mul h44 3213) (Row.mul h16 40814401)) (Row.sum (Row.mul h19 21170) (Row.mul h45 314330)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h16 81) (Row.mul h45 500)) (by decide +kernel)
                        · rcases miss46 hc h with h46 | h46 | h46 | h46
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · rcases miss45 hc h with h45 | h45 | h45 | h45
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 775111822) (Row.mul ht 949776356))) (Row.sum (Row.mul h19 7017381) (Row.sum (Row.mul h42 15508) (Row.mul h45 9165)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 562378689) (Row.mul ht 1375242622))) (Row.sum (Row.mul h19 114370) (Row.sum (Row.mul h42 19842) (Row.mul h45 44953662)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 485099742) (Row.mul ht 1529800516))) (Row.sum (Row.sum (Row.mul h19 56463046) (Row.mul h46 1209)) (Row.sum (Row.mul h42 18654) (Row.mul h45 484788)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h19 81) (Row.mul h45 500)) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 774837696) (Row.mul ht 950324609))) (Row.sum (Row.mul h46 6867) (Row.sum (Row.mul h42 8541409) (Row.mul h34 17886)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 634394575) (Row.mul ht 1231210851))) (Row.sum (Row.mul h17 19741) (Row.sum (Row.mul h46 5738) (Row.mul h34 20836981)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 508379366) (Row.mul ht 1483241268))) (Row.sum (Row.sum (Row.mul h17 21292) (Row.mul h46 2179)) (Row.sum (Row.mul h42 39067803) (Row.mul h34 81666)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 599) (Row.mul h34 1000)) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 507984974) (Row.mul ht 1484030053))) (Row.sum (Row.sum (Row.mul h17 21459) (Row.mul h19 50493818)) (Row.sum (Row.mul h46 1782) (Row.mul h42 330165)))) (by decide +kernel)
                            · exact Row.reject hx (Row.mul h42 1) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 666643297) (Row.mul ht 1166713406))) (Row.sum (Row.mul h17 20739) (Row.sum (Row.mul h44 4650) (Row.mul h46 24582409)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 506134783) (Row.mul ht 1487730435))) (Row.sum (Row.sum (Row.mul h17 21465) (Row.mul h44 1916)) (Row.sum (Row.mul h19 50871293) (Row.mul h46 432403)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h19 81) (Row.mul h46 500)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4700348) (Row.mul ht 15599303))) (Row.sum (Row.sum (Row.mul h17 227) (Row.mul h3 38)) (Row.sum (Row.mul h16 395622) (Row.mul h19 19642)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h16 630) (Row.mul h19 801))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 5000000) (Row.mul h17 7)) (Row.sum (Row.mul h3 47) (Row.mul h16 15393))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.mul h16 381)) (by decide +kernel)
                    · rcases miss47 hc h with h47 | h47 | h47 | h47
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 564279100) (Row.mul ht 1371441800))) (Row.sum (Row.mul h17 12818) (Row.sum (Row.mul h44 44606795) (Row.mul h47 8766)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 436631722) (Row.mul ht 1626736557))) (Row.sum (Row.sum (Row.mul h17 22555) (Row.mul h3 43)) (Row.sum (Row.mul h44 10561888) (Row.mul h47 35399406)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 556627766) (Row.mul ht 1386744468))) (Row.sum (Row.mul h17 23104) (Row.sum (Row.mul h44 43843711) (Row.mul h47 31827)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul h44 69) (Row.mul h47 1000)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000000) (Row.sum (Row.mul hb.h9 3802153) (Row.mul ht 4895694))) (Row.sum (Row.mul h17 112) (Row.sum (Row.mul h3 46) (Row.mul h44 1485)))) (by decide +kernel)
                    · exact Row.reject hx (Row.mul h44 1) (by decide +kernel)
                  · rcases miss2 hc h with h2 | h2 | h2 | h2
                    · rcases miss19 hc h with h19 | h19 | h19 | h19
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 682325679) (Row.mul ht 1135348643))) (Row.sum (Row.mul h3 45836954) (Row.sum (Row.mul h2 10412) (Row.mul h19 15877)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 646629767) (Row.mul ht 1206740467))) (Row.sum (Row.mul h17 22873) (Row.sum (Row.mul h3 40416733) (Row.mul h19 10027352)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 6983552) (Row.mul ht 11032896))) (Row.sum (Row.mul h3 433362) (Row.sum (Row.mul h2 337) (Row.mul h19 10098)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.mul h19 173)) (by decide +kernel)
                    · rcases miss18 hc h with h18 | h18 | h18 | h18
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 659048154) (Row.mul ht 1181903692))) (Row.sum (Row.mul h3 44743450) (Row.sum (Row.mul h2 5633549) (Row.mul h18 21890)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 641773082) (Row.mul ht 1216453837))) (Row.sum (Row.mul h17 22887) (Row.sum (Row.mul h3 40380978) (Row.mul h18 9949358)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h2 828) (Row.mul h18 23))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul h3 139) (Row.sum (Row.mul h2 431) (Row.mul h18 500))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h5 100000) (Row.sum (Row.mul h4 1) (Row.mul h2 57))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h5 200) (Row.mul h2 159)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 10000000) (Row.mul h4 103)) (Row.sum (Row.mul h17 14) (Row.mul h3 23047))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h4 1000) (Row.mul h3 439)) (by decide +kernel)
                · rcases miss46 hc h with h46 | h46 | h46 | h46
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 790771117) (Row.mul ht 918457767))) (Row.sum (Row.mul h17 18460) (Row.sum (Row.mul h13 9530345) (Row.mul h46 8580)))) (by decide +kernel)
                  · rcases miss47 hc h with h47 | h47 | h47 | h47
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h9 573415711)) (Row.sum (Row.mul ht 1353168577) (Row.sum (Row.mul h46 45637153) (Row.mul h47 19693)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 435456244) (Row.mul ht 1629087511))) (Row.sum (Row.mul h17 22558) (Row.sum (Row.mul h46 10717304) (Row.mul h47 35457555)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 6997818) (Row.mul ht 11004363))) (Row.sum (Row.mul h17 231) (Row.sum (Row.mul h13 645418) (Row.mul h47 7284)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul h13 531) (Row.sum (Row.mul h46 256) (Row.mul h47 1000))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 7003118) (Row.mul ht 10993765))) (Row.sum (Row.mul h17 231) (Row.sum (Row.mul h13 641064) (Row.mul h46 3683)))) (by decide +kernel)
                  · exact Row.reject hx (Row.mul h46 1) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h5 780081151) (Row.mul hb.h9 1250000000))) (Row.sum (Row.mul h4 17125) (Row.sum (Row.mul h17 21969) (Row.mul h13 588972)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul hb.h4 1000) (Row.mul h13 757)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.mul hb.h9 674658)) (Row.sum (Row.mul ht 1150684) (Row.sum (Row.mul h17 23) (Row.mul h10 59081)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1000000) (Row.mul h4 7)) (Row.sum (Row.mul h6 2) (Row.mul h10 456))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.mul hb.h4 1000) (Row.mul h10 757)) (by decide +kernel)
            · rcases miss39 hc h with h39 | h39 | h39 | h39
              · rcases miss44 hc h with h44 | h44 | h44 | h44
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 748008805) (Row.mul ht 1003982390))) (Row.sum (Row.mul h17 7417846) (Row.sum (Row.mul h44 9229) (Row.mul h19 18342)))) (by decide +kernel)
                  · rcases miss29 hc h with h29 | h29 | h29 | h29
                    · rcases miss40 hc h with h40 | h40 | h40 | h40
                      · rcases miss45 hc h with h45 | h45 | h45 | h45
                        · rcases miss26 hc h with h26 | h26 | h26 | h26
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 825952646) (Row.mul ht 848094708))) (Row.sum (Row.mul h19 1737188) (Row.sum (Row.mul h45 10150) (Row.mul h26 17041)))) (by decide +kernel)
                          · rcases miss42 hc h with h42 | h42 | h42 | h42
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 650640554) (Row.mul ht 1198718893))) (Row.sum (Row.mul h45 6513) (Row.sum (Row.mul h26 19158361) (Row.mul h42 16620)))) (by decide +kernel)
                            · rcases miss36 hc h with h36 | h36 | h36 | h36
                              · rcases miss34 hc h with h34 | h34 | h34 | h34
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 790636455) (Row.mul ht 918727090))) (Row.sum (Row.mul h45 7316) (Row.sum (Row.mul h42 6426016) (Row.mul h34 17693)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 526853519) (Row.mul ht 1446292963))) (Row.sum (Row.mul h45 2895) (Row.sum (Row.mul h36 19211) (Row.mul h34 36663548)))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · rcases miss24 hc h with h24 | h24 | h24 | h24
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000000) (Row.sum (Row.mul hb.h9 53047527705) (Row.mul ht 143904944591))) (Row.sum (Row.sum (Row.mul h45 189672) (Row.mul h42 4392477889)) (Row.sum (Row.mul h34 15715878) (Row.mul h24 2053438)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 485860559) (Row.mul ht 1528278882))) (Row.sum (Row.sum (Row.mul h45 3096) (Row.mul h34 74527)) (Row.sum (Row.mul h25 20267) (Row.mul h24 35866417)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 522943534) (Row.mul ht 1454112933))) (Row.sum (Row.sum (Row.mul h19 56778234) (Row.mul h45 1598)) (Row.sum (Row.mul h25 20690) (Row.mul h24 1560981)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.mul h26 1) (Row.mul h24 1)) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 437499519) (Row.mul ht 1625000962))) (Row.sum (Row.sum (Row.mul h19 3240614) (Row.mul h45 1585)) (Row.sum (Row.mul h36 19771) (Row.mul h25 40349297)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 465314163) (Row.mul ht 1569371674))) (Row.sum (Row.sum (Row.mul h19 61792544) (Row.mul h45 334)) (Row.sum (Row.mul h36 20116) (Row.mul h25 555494)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul h26 1) (Row.mul h25 1)) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul h26 65) (Row.sum (Row.mul h42 978) (Row.mul h34 1000))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 700494853) (Row.mul ht 1099010295))) (Row.sum (Row.mul h45 7450) (Row.sum (Row.mul h36 15569040) (Row.mul h43 15969)))) (by decide +kernel)
                                · rcases miss37 hc h with h37 | h37 | h37 | h37
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 438245550) (Row.mul ht 1623508900))) (Row.sum (Row.mul h45 1647) (Row.sum (Row.mul h43 41507937) (Row.mul h37 18293)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 490769065) (Row.mul ht 1518461871))) (Row.sum (Row.mul h40 19747) (Row.sum (Row.mul h45 1459) (Row.mul h37 46280921)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 462590455) (Row.mul ht 1574819090))) (Row.sum (Row.sum (Row.mul h40 19531) (Row.mul h45 2367)) (Row.sum (Row.mul h43 37286335) (Row.mul h37 94957)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul h19 68) (Row.mul h26 34)) (Row.sum (Row.mul h43 637) (Row.mul h37 1000))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 422301606) (Row.mul ht 1655396788))) (Row.sum (Row.sum (Row.mul h45 830) (Row.mul h36 50417673)) (Row.sum (Row.mul h43 101622) (Row.mul h28 20041)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000000000) (Row.sum (Row.mul hb.h9 44398831840) (Row.mul ht 161202336320))) (Row.sum (Row.sum (Row.mul h40 1954431) (Row.mul h45 255212)) (Row.sum (Row.mul h43 13961611) (Row.mul h28 4282611530)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4355153) (Row.mul ht 16289694))) (Row.sum (Row.mul h19 653337) (Row.sum (Row.mul h29 212) (Row.mul h28 3419)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul hb.h5 83) (Row.sum (Row.mul h26 417) (Row.mul h28 1000))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul h19 81) (Row.mul h26 114)) (Row.sum (Row.mul h42 306) (Row.mul h43 500))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 434788825) (Row.mul ht 1630422351))) (Row.sum (Row.sum (Row.mul h19 65469113) (Row.mul h29 21183)) (Row.sum (Row.mul h45 4) (Row.mul h36 772050)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h26 5) (Row.mul h36 8)) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 433954426) (Row.mul ht 1632091147))) (Row.sum (Row.sum (Row.mul h19 65628021) (Row.mul h29 21182)) (Row.sum (Row.mul h45 15) (Row.mul h42 449573)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul h19 438) (Row.sum (Row.mul h26 345) (Row.mul h42 1000))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 1004) (Row.mul hb.h9 4347941))) (Row.sum (Row.sum (Row.mul ht 16303366) (Row.mul h19 654606)) (Row.sum (Row.mul h29 212) (Row.mul h26 7223)))) (by decide +kernel)
                          · exact Row.reject hx (Row.mul h26 1) (by decide +kernel)
                        · rcases miss42 hc h with h42 | h42 | h42 | h42
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 562378689) (Row.mul ht 1375242622))) (Row.sum (Row.mul h19 114370) (Row.sum (Row.mul h45 44953662) (Row.mul h42 19842)))) (by decide +kernel)
                          · rcases miss36 hc h with h36 | h36 | h36 | h36
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 734294866) (Row.mul ht 1031410269))) (Row.sum (Row.mul h44 4259) (Row.sum (Row.mul h45 19084093) (Row.mul h34 19449)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h9 413391060)) (Row.sum (Row.mul ht 1673217879) (Row.sum (Row.mul h36 20476) (Row.mul h34 50570551)))) (by decide +kernel)
                              · rcases miss24 hc h with h24 | h24 | h24 | h24
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 484484347) (Row.mul ht 1531031306))) (Row.sum (Row.sum (Row.mul h45 8006470) (Row.mul h42 44337563)) (Row.sum (Row.mul h34 173129) (Row.mul h24 21513)))) (by decide +kernel)
                                · rcases miss25 hc h with h25 | h25 | h25 | h25
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 409353822) (Row.mul ht 1681292355))) (Row.sum (Row.sum (Row.mul h45 13167829) (Row.mul h34 99515)) (Row.sum (Row.mul h24 36389570) (Row.mul h25 21871)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 395880626) (Row.mul ht 1708238747))) (Row.sum (Row.sum (Row.mul h19 2142611) (Row.mul h45 6651681)) (Row.sum (Row.mul h36 20552) (Row.mul h25 41549988)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4569282) (Row.mul ht 15861437))) (Row.sum (Row.sum (Row.mul h19 619250) (Row.mul h45 13675)) (Row.sum (Row.mul h36 203) (Row.mul h25 5589)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul h24 443) (Row.mul h25 500)) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 450123391) (Row.mul ht 1599753218))) (Row.sum (Row.sum (Row.mul h19 62913209) (Row.mul h45 1654440)) (Row.sum (Row.mul h36 20309) (Row.mul h24 1408044)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.mul h42 149) (Row.mul h24 500)) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 1) (Row.mul h34 1)) (by decide +kernel)
                            · rcases miss47 hc h with h47 | h47 | h47 | h47
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 494393619) (Row.mul ht 1511212762))) (Row.sum (Row.mul h44 2398) (Row.sum (Row.mul h36 41335116) (Row.mul h47 18173)))) (by decide +kernel)
                              · rcases miss37 hc h with h37 | h37 | h37 | h37
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 378964419) (Row.mul ht 1742071162))) (Row.sum (Row.sum (Row.mul h45 7898995) (Row.mul h36 5969278)) (Row.sum (Row.mul h47 34840475) (Row.mul h37 19110)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 491193848) (Row.mul ht 1517612304))) (Row.sum (Row.mul h44 1540) (Row.sum (Row.mul h40 19753) (Row.mul h37 46218057)))) (by decide +kernel)
                                · rcases miss43 hc h with h43 | h43 | h43 | h43
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 424552582) (Row.mul ht 1650894836))) (Row.sum (Row.sum (Row.mul h45 8040993) (Row.mul h36 44265329)) (Row.sum (Row.mul h37 96765) (Row.mul h43 19049)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 400805898) (Row.mul ht 1698388204))) (Row.sum (Row.sum (Row.mul h40 20704) (Row.mul h45 10076585)) (Row.sum (Row.mul h37 108582) (Row.mul h43 37531540)))) (by decide +kernel)
                                  · rcases miss28 hc h with h28 | h28 | h28 | h28
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 400934905) (Row.mul ht 1698130190))) (Row.sum (Row.sum (Row.mul h45 3386204) (Row.mul h36 50736524)) (Row.sum (Row.mul h43 106596) (Row.mul h28 20446)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 377158657) (Row.mul ht 1745682685))) (Row.sum (Row.sum (Row.mul h40 20811) (Row.mul h45 10872785)) (Row.sum (Row.mul h43 152810) (Row.mul h28 43134622)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4355153) (Row.mul ht 16289694))) (Row.sum (Row.mul h19 653337) (Row.sum (Row.mul h29 212) (Row.mul h28 3419)))) (by decide +kernel)
                                    · exact Row.reject hx (Row.sum (Row.mul h36 103) (Row.mul h28 200)) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul h19 166) (Row.mul h42 676)) (Row.sum (Row.mul h36 173) (Row.mul h43 1000))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul h19 137) (Row.mul h42 615)) (Row.sum (Row.mul h36 52) (Row.mul h37 1000))) (by decide +kernel)
                              · rcases miss43 hc h with h43 | h43 | h43 | h43
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 422572716) (Row.mul ht 1654854567))) (Row.sum (Row.sum (Row.mul h45 8134622) (Row.mul h36 44464781)) (Row.sum (Row.mul h47 223163) (Row.mul h43 19057)))) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4092658) (Row.mul ht 16814684))) (Row.sum (Row.sum (Row.mul h29 213) (Row.mul h45 31711)) (Row.sum (Row.mul h47 3845) (Row.mul h43 482057)))) (by decide +kernel)
                                · rcases miss28 hc h with h28 | h28 | h28 | h28
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 400934905) (Row.mul ht 1698130190))) (Row.sum (Row.sum (Row.mul h45 3386204) (Row.mul h36 50736524)) (Row.sum (Row.mul h43 106596) (Row.mul h28 20446)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 377158657) (Row.mul ht 1745682685))) (Row.sum (Row.sum (Row.mul h40 20811) (Row.mul h45 10872785)) (Row.sum (Row.mul h43 152810) (Row.mul h28 43134622)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4355153) (Row.mul ht 16289694))) (Row.sum (Row.mul h19 653337) (Row.sum (Row.mul h29 212) (Row.mul h28 3419)))) (by decide +kernel)
                                  · exact Row.reject hx (Row.sum (Row.mul h36 103) (Row.mul h28 200)) (by decide +kernel)
                                · exact Row.reject hx (Row.sum (Row.sum (Row.mul h19 166) (Row.mul h42 676)) (Row.sum (Row.mul h36 173) (Row.mul h43 1000))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 907) (Row.sum (Row.mul h36 95) (Row.mul h47 1000))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 434688832) (Row.mul ht 1630622336))) (Row.sum (Row.sum (Row.mul h19 65470988) (Row.mul h29 21185)) (Row.sum (Row.mul h45 15843) (Row.mul h36 772108)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul h42 93) (Row.mul h36 500)) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4335563) (Row.mul ht 16328873))) (Row.sum (Row.sum (Row.mul h19 656355) (Row.mul h29 212)) (Row.sum (Row.mul h45 630) (Row.mul h42 4497)))) (by decide +kernel)
                          · exact Row.reject hx (Row.mul h42 1) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 29149) (Row.mul hb.h9 4270849))) (Row.sum (Row.sum (Row.mul ht 16436440) (Row.mul h19 667168)) (Row.sum (Row.mul h29 212) (Row.mul h45 6151)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul h19 81) (Row.mul h45 500)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h9 503688075)) (Row.sum (Row.mul ht 1492623851) (Row.sum (Row.mul h29 20942) (Row.mul h40 52803495)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 46647) (Row.mul hb.h9 4222921))) (Row.sum (Row.sum (Row.mul ht 16519173) (Row.mul h19 674977)) (Row.sum (Row.mul h29 212) (Row.mul h40 11998)))) (by decide +kernel)
                      · exact Row.reject hx (Row.mul h40 1) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 453512267) (Row.mul ht 1592975465))) (Row.sum (Row.mul h44 2553) (Row.sum (Row.mul h29 41399703) (Row.mul h41 19407)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 540062128) (Row.mul ht 1419875745))) (Row.sum (Row.mul h29 1219675) (Row.sum (Row.mul h30 21932) (Row.mul h41 52577572)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 343733) (Row.mul hb.h9 4197671))) (Row.sum (Row.sum (Row.mul ht 16346858) (Row.mul h29 576546)) (Row.sum (Row.mul h30 222) (Row.mul h41 3896)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul h29 9) (Row.mul h41 125)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 411992762) (Row.mul ht 1676014477))) (Row.sum (Row.sum (Row.mul h39 20424) (Row.mul h44 179)) (Row.sum (Row.mul h29 1540882) (Row.mul h30 54743639)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4324281) (Row.mul ht 16351439))) (Row.sum (Row.mul h39 204) (Row.sum (Row.mul h29 621018) (Row.mul h30 10343)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul h29 7) (Row.mul h30 50)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4542944) (Row.mul ht 15914113))) (Row.sum (Row.mul h39 204) (Row.sum (Row.mul h19 703193) (Row.mul h29 10640)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul h19 17) (Row.mul h29 500)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h7 2991390) (Row.mul hb.h9 377409559))) (Row.sum (Row.sum (Row.mul ht 1742937340) (Row.mul h17 76798212)) (Row.sum (Row.mul h39 20622) (Row.mul h19 2902231)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul h17 907) (Row.mul h19 1000)) (by decide +kernel)
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.mul hb.h9 272164604)) (Row.sum (Row.mul ht 705670792) (Row.sum (Row.mul h44 21775053) (Row.mul h19 11567)))) (by decide +kernel)
                  · rcases miss38 hc h with h38 | h38 | h38 | h38
                    · rcases miss42 hc h with h42 | h42 | h42 | h42
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 562378689) (Row.mul ht 1375242622))) (Row.sum (Row.mul h44 44953662) (Row.sum (Row.mul h19 114370) (Row.mul h42 19842)))) (by decide +kernel)
                      · rcases miss36 hc h with h36 | h36 | h36 | h36
                        · rcases miss24 hc h with h24 | h24 | h24 | h24
                          · rcases miss47 hc h with h47 | h47 | h47 | h47
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 550245365) (Row.mul ht 1399509271))) (Row.sum (Row.mul h44 37787250) (Row.sum (Row.mul h42 8873620) (Row.mul h47 19569)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 440621383) (Row.mul ht 1618757233))) (Row.sum (Row.sum (Row.mul h44 7328783) (Row.mul h36 10852)) (Row.sum (Row.mul h24 10139) (Row.mul h47 41921020)))) (by decide +kernel)
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 5000000000) (Row.sum (Row.mul hb.h9 320505195) (Row.mul ht 608989610))) (Row.sum (Row.mul h44 18042670) (Row.sum (Row.mul h47 38846) (Row.mul h34 10733)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 454525247) (Row.mul ht 1590949506))) (Row.sum (Row.sum (Row.mul h44 4810504) (Row.mul h24 21656)) (Row.sum (Row.mul h47 296918) (Row.mul h34 46854675)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 484484347) (Row.mul ht 1531031306))) (Row.sum (Row.sum (Row.mul h44 8006470) (Row.mul h42 44337563)) (Row.sum (Row.mul h24 21513) (Row.mul h34 173129)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 1) (Row.mul h34 1)) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul h42 931) (Row.mul h47 1000)) (by decide +kernel)
                          · rcases miss25 hc h with h25 | h25 | h25 | h25
                            · rcases miss34 hc h with h34 | h34 | h34 | h34
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 4436722)) (Row.sum (Row.mul ht 16126556) (Row.sum (Row.mul h24 388558) (Row.mul h34 211)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 379051456) (Row.mul ht 1741897088))) (Row.sum (Row.sum (Row.mul h44 6214364) (Row.mul h36 20627)) (Row.sum (Row.mul h24 28781328) (Row.mul h34 14412692)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 409353822) (Row.mul ht 1681292355))) (Row.sum (Row.sum (Row.mul h44 13167829) (Row.mul h24 36389570)) (Row.sum (Row.mul h25 21871) (Row.mul h34 99515)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h42 980) (Row.sum (Row.mul h24 61) (Row.mul h34 1000))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 395880626) (Row.mul ht 1708238747))) (Row.sum (Row.sum (Row.mul h44 6651681) (Row.mul h19 2142611)) (Row.sum (Row.mul h36 20552) (Row.mul h25 41549988)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4569282) (Row.mul ht 15861437))) (Row.sum (Row.sum (Row.mul h44 13675) (Row.mul h19 619250)) (Row.sum (Row.mul h36 203) (Row.mul h25 5589)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.mul h24 443) (Row.mul h25 500)) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 450123391) (Row.mul ht 1599753218))) (Row.sum (Row.sum (Row.mul h44 1654440) (Row.mul h19 62913209)) (Row.sum (Row.mul h36 20309) (Row.mul h24 1408044)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h42 149) (Row.mul h24 500)) (by decide +kernel)
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 437214268) (Row.mul ht 1625571463))) (Row.sum (Row.mul h44 9607183) (Row.sum (Row.mul h36 41788671) (Row.mul h47 19206)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 429977562) (Row.mul ht 1640044876))) (Row.sum (Row.sum (Row.mul h44 8084796) (Row.mul h36 1068869)) (Row.sum (Row.mul h47 39646429) (Row.mul h43 19026)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 437752068) (Row.mul ht 1624495864))) (Row.sum (Row.mul h44 4133940) (Row.sum (Row.mul h38 21206) (Row.mul h43 45131873)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 400934905) (Row.mul ht 1698130190))) (Row.sum (Row.sum (Row.mul h44 3386204) (Row.mul h36 50736524)) (Row.sum (Row.mul h43 106596) (Row.mul h28 20446)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 408498876) (Row.mul ht 1683002248))) (Row.sum (Row.sum (Row.mul h44 5102078) (Row.mul h38 21342)) (Row.sum (Row.mul h43 141217) (Row.mul h28 52034975)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h7 12991713) (Row.mul hb.h9 453856712))) (Row.sum (Row.sum (Row.mul ht 1582542792) (Row.mul h19 63045078)) (Row.sum (Row.mul h38 21041) (Row.mul h28 279129)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h36 103) (Row.mul h28 200)) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul h19 166) (Row.mul h42 676)) (Row.sum (Row.mul h36 173) (Row.mul h43 1000))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 422572716) (Row.mul ht 1654854567))) (Row.sum (Row.sum (Row.mul h44 8134622) (Row.mul h36 44464781)) (Row.sum (Row.mul h47 223163) (Row.mul h43 19057)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 435057125) (Row.mul ht 1629885750))) (Row.sum (Row.sum (Row.mul h44 4259445) (Row.mul h38 21219)) (Row.sum (Row.mul h47 188441) (Row.mul h43 45404660)))) (by decide +kernel)
                            · rcases miss28 hc h with h28 | h28 | h28 | h28
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 400934905) (Row.mul ht 1698130190))) (Row.sum (Row.sum (Row.mul h44 3386204) (Row.mul h36 50736524)) (Row.sum (Row.mul h43 106596) (Row.mul h28 20446)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 408498876) (Row.mul ht 1683002248))) (Row.sum (Row.sum (Row.mul h44 5102078) (Row.mul h38 21342)) (Row.sum (Row.mul h43 141217) (Row.mul h28 52034975)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h7 12991713) (Row.mul hb.h9 453856712))) (Row.sum (Row.sum (Row.mul ht 1582542792) (Row.mul h19 63045078)) (Row.sum (Row.mul h38 21041) (Row.mul h28 279129)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.mul h36 103) (Row.mul h28 200)) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul h19 166) (Row.mul h42 676)) (Row.sum (Row.mul h36 173) (Row.mul h43 1000))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h42 907) (Row.sum (Row.mul h36 95) (Row.mul h47 1000))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 457550570) (Row.mul ht 1584898861))) (Row.sum (Row.sum (Row.mul h44 1336785) (Row.mul h19 61879067)) (Row.sum (Row.mul h38 21114) (Row.mul h36 613847)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul h42 93) (Row.mul h36 500)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 456654766) (Row.mul ht 1586690468))) (Row.sum (Row.sum (Row.mul h44 1374561) (Row.mul h19 62009166)) (Row.sum (Row.mul h38 21118) (Row.mul h42 357511)))) (by decide +kernel)
                      · exact Row.reject hx (Row.mul h42 1) (by decide +kernel)
                    · rcases miss30 hc h with h30 | h30 | h30 | h30
                      · rcases miss41 hc h with h41 | h41 | h41 | h41
                        · rcases miss47 hc h with h47 | h47 | h47 | h47
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 437214268) (Row.mul ht 1625571463))) (Row.sum (Row.mul h44 9607183) (Row.sum (Row.mul h38 41788671) (Row.mul h47 19206)))) (by decide +kernel)
                          · rcases miss43 hc h with h43 | h43 | h43 | h43
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 430021275) (Row.mul ht 1639957450))) (Row.sum (Row.sum (Row.mul h44 8085956) (Row.mul h38 606271)) (Row.sum (Row.mul h47 40072356) (Row.mul h43 19026)))) (by decide +kernel)
                            · rcases miss35 hc h with h35 | h35 | h35 | h35
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h9 534381522)) (Row.sum (Row.mul ht 1431236955) (Row.sum (Row.mul h43 40329043) (Row.mul h35 20162)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 336446542) (Row.mul ht 1827106917))) (Row.sum (Row.mul h44 10582574) (Row.sum (Row.mul h41 20825) (Row.mul h35 34695486)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 383298912) (Row.mul ht 1733402176))) (Row.sum (Row.sum (Row.mul h44 11245480) (Row.mul h41 20615)) (Row.sum (Row.mul h43 35885364) (Row.mul h35 115345)))) (by decide +kernel)
                              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h38 55) (Row.mul h47 503)) (Row.sum (Row.mul h43 485) (Row.mul h35 1000))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3655451) (Row.mul ht 17689098))) (Row.sum (Row.sum (Row.mul h44 120899) (Row.mul h38 376257)) (Row.sum (Row.mul h41 207) (Row.mul h43 1188)))) (by decide +kernel)
                            · exact Row.reject hx (Row.sum (Row.sum (Row.mul h19 275) (Row.mul h38 199)) (Row.sum (Row.mul h47 393) (Row.mul h43 1000))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 363121661) (Row.mul ht 1773756678))) (Row.sum (Row.sum (Row.mul h44 12205147) (Row.mul h38 37863239)) (Row.sum (Row.mul h41 20706) (Row.mul h47 315995)))) (by decide +kernel)
                          · exact Row.reject hx (Row.sum (Row.mul h38 3) (Row.mul h47 40)) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 539294409) (Row.mul ht 1421411182))) (Row.sum (Row.mul h38 1145115) (Row.sum (Row.mul h30 21935) (Row.mul h41 52582807)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 575917) (Row.mul hb.h9 3819767))) (Row.sum (Row.sum (Row.mul ht 16928529) (Row.mul h38 535290)) (Row.sum (Row.mul h30 222) (Row.mul h41 3899)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.mul h38 3) (Row.mul h41 40)) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 406829115) (Row.mul ht 1686341770))) (Row.sum (Row.sum (Row.mul h39 20510) (Row.mul h44 740832)) (Row.sum (Row.mul h38 1082923) (Row.mul h30 55139014)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h7 125951) (Row.mul hb.h9 3921586))) (Row.sum (Row.sum (Row.mul ht 17062365) (Row.mul h39 205)) (Row.sum (Row.mul h38 581250) (Row.mul h30 10373)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul h38 29) (Row.mul h30 200)) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 464136496) (Row.mul ht 1571727009))) (Row.sum (Row.mul h39 20360) (Row.sum (Row.mul h19 68496470) (Row.mul h38 695935)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul h19 1) (Row.mul h38 20)) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h7 2991390) (Row.mul hb.h9 377409559))) (Row.sum (Row.sum (Row.mul ht 1742937340) (Row.mul h17 76798212)) (Row.sum (Row.mul h39 20622) (Row.mul h19 2902231)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul h17 907) (Row.mul h19 1000)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 4245445) (Row.mul ht 16509110))) (Row.sum (Row.mul h17 690129) (Row.sum (Row.mul h39 205) (Row.mul h44 5945)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 500) (Row.mul hb.h10 500)) (Row.sum (Row.mul h17 137) (Row.mul h44 404))) (by decide +kernel)
              · rcases miss15 hc h with h15 | h15 | h15 | h15
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h7 76954981) (Row.mul hb.h9 351745200))) (Row.sum (Row.mul ht 1738793363) (Row.sum (Row.mul h39 48023458) (Row.mul h15 23920)))) (by decide +kernel)
                · rcases miss57 hc h with h57 | h57 | h57 | h57
                  · rcases miss55 hc h with h55 | h55 | h55 | h55
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 337012423) (Row.mul ht 1825975154))) (Row.sum (Row.mul h39 45484997) (Row.sum (Row.mul h15 7353741) (Row.mul h55 18044)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3817652) (Row.mul ht 17364697))) (Row.sum (Row.mul h15 222028) (Row.sum (Row.mul h57 232) (Row.mul h55 326558)))) (by decide +kernel)
                    · rcases miss9 hc h with h9 | h9 | h9 | h9
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h7 72253560) (Row.mul hb.h9 323677033))) (Row.sum (Row.sum (Row.mul ht 1798455763) (Row.mul h15 56595181)) (Row.sum (Row.mul h55 164841) (Row.mul h9 25168)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 390942208) (Row.mul ht 1718115585))) (Row.sum (Row.mul h15 16328018) (Row.sum (Row.mul h57 23182) (Row.mul h9 43091725)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h5 5593266) (Row.mul hb.h9 1250000))) (Row.sum (Row.mul h6 31) (Row.sum (Row.mul h15 321589) (Row.mul h9 3977)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.mul h39 231) (Row.sum (Row.mul h15 604) (Row.mul h9 1000))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul h39 127) (Row.sum (Row.mul h15 15) (Row.mul h55 200))) (by decide +kernel)
                  · rcases miss22 hc h with h22 | h22 | h22 | h22
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3320445) (Row.mul ht 18359111))) (Row.sum (Row.mul h15 214403) (Row.sum (Row.mul h57 325772) (Row.mul h22 254)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 370666004) (Row.mul ht 1758667992))) (Row.sum (Row.mul h23 27517) (Row.sum (Row.mul h57 36217244) (Row.mul h22 21359488)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.mul hb.h5 2500) (Row.sum (Row.mul h15 121) (Row.mul h22 4))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h4 204) (Row.mul hb.h5 1000)) (Row.sum (Row.mul h15 220) (Row.mul h22 321))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3226596) (Row.mul ht 18546807))) (Row.sum (Row.mul h23 277) (Row.sum (Row.mul h15 602523) (Row.mul h57 7228)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul h17 1000) (Row.mul h57 929)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h9 530579) (Row.mul ht 1438841))) (Row.sum (Row.mul h6 33) (Row.sum (Row.mul h17 56024) (Row.mul h15 803)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul h17 193) (Row.mul h15 1000)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.sum (Row.mul hb.h5 4425950) (Row.mul hb.h9 1250000))) (Row.sum (Row.mul h6 31) (Row.sum (Row.mul h17 332297) (Row.mul h39 9137)))) (by decide +kernel)
              · exact Row.reject hx (Row.mul h39 1) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1000000) (Row.mul h4 9)) (Row.sum (Row.mul h6 2) (Row.mul h17 1280))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.mul h17 169)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h9 334288670)) (Row.sum (Row.mul ht 1831422661) (Row.sum (Row.mul h23 27949) (Row.mul h6 67102909)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul hb.h5 100000) (Row.sum (Row.mul h4 1) (Row.mul h6 321))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.mul h6 379)) (by decide +kernel)
        · rcases miss39 hc h with h39 | h39 | h39 | h39
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h9 640154108)) (Row.sum (Row.mul ht 1219691784) (Row.sum (Row.mul h4 57029466) (Row.mul h39 21457)))) (by decide +kernel)
          · rcases miss15 hc h with h15 | h15 | h15 | h15
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 383328335) (Row.mul ht 1733343331))) (Row.sum (Row.mul h4 6356591) (Row.sum (Row.mul h39 44829594) (Row.mul h15 24362)))) (by decide +kernel)
            · rcases miss55 hc h with h55 | h55 | h55 | h55
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 337012423) (Row.mul ht 1825975154))) (Row.sum (Row.mul h39 45484997) (Row.sum (Row.mul h15 7353741) (Row.mul h55 18044)))) (by decide +kernel)
              · rcases miss57 hc h with h57 | h57 | h57 | h57
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3817652) (Row.mul ht 17364697))) (Row.sum (Row.mul h15 222028) (Row.sum (Row.mul h55 326558) (Row.mul h57 232)))) (by decide +kernel)
                · rcases miss22 hc h with h22 | h22 | h22 | h22
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3320445) (Row.mul ht 18359111))) (Row.sum (Row.mul h15 214403) (Row.sum (Row.mul h57 325772) (Row.mul h22 254)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 370666004) (Row.mul ht 1758667992))) (Row.sum (Row.mul h23 27517) (Row.sum (Row.mul h57 36217244) (Row.mul h22 21359488)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h15 485) (Row.mul h22 16))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1000) (Row.mul h4 129)) (Row.sum (Row.mul h15 288) (Row.mul h22 459))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3226596) (Row.mul ht 18546807))) (Row.sum (Row.mul h23 277) (Row.sum (Row.mul h15 602523) (Row.mul h57 7228)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul h4 72) (Row.sum (Row.mul h55 101) (Row.mul h57 125))) (by decide +kernel)
              · rcases miss21 hc h with h21 | h21 | h21 | h21
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 3174097) (Row.mul ht 18651807))) (Row.sum (Row.mul h15 591559) (Row.sum (Row.mul h55 1106) (Row.mul h21 263)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 404312550) (Row.mul ht 1691374901))) (Row.sum (Row.mul h23 27429) (Row.sum (Row.mul h55 120745) (Row.mul h21 68196590)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul hb.h5 10000) (Row.sum (Row.mul h15 508) (Row.mul h21 25))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1000) (Row.mul h4 234)) (Row.sum (Row.mul h15 446) (Row.mul h21 787))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul h4 424) (Row.mul h39 256)) (Row.sum (Row.mul h15 45) (Row.mul h55 1000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1000000) (Row.sum (Row.mul hb.h5 175597) (Row.mul hb.h9 125000))) (Row.sum (Row.mul h23 3) (Row.sum (Row.mul h4 14504) (Row.mul h15 275)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul h4 11) (Row.mul h15 50)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 18104591) (Row.mul hb.h9 12500000))) (Row.sum (Row.mul h23 304) (Row.sum (Row.mul h4 1534962) (Row.mul h39 31668)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul h4 149) (Row.mul h39 250)) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 100000) (Row.mul hb.h7 53208)) (Row.sum (Row.mul h11 1) (Row.mul h4 37))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.mul ht 229) (Row.mul h4 1000)) (by decide +kernel)
      · rcases miss12 hc h with h12 | h12 | h12 | h12
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 3913798)) (Row.sum (Row.mul ht 17172403) (Row.sum (Row.mul h23 596881) (Row.mul h58 253)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 3787592)) (Row.sum (Row.mul ht 17424817) (Row.sum (Row.mul h58 585571) (Row.mul h59 184)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000) (Row.mul hb.h9 502452)) (Row.sum (Row.mul ht 1495095) (Row.sum (Row.mul h14 27) (Row.mul h59 79030)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 424192974) (Row.mul ht 1651614053))) (Row.sum (Row.mul h14 27179) (Row.sum (Row.mul h58 60117173) (Row.mul h59 198584)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 500) (Row.mul h23 56)) (Row.sum (Row.mul h58 33) (Row.mul h59 83))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 200) (Row.sum (Row.mul h23 60) (Row.mul h58 57))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 2575827)) (Row.sum (Row.mul ht 19848345) (Row.sum (Row.mul h12 298) (Row.mul h14 754740)))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 5000000) (Row.mul h5 1)) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul h23 233) (Row.mul h14 250)) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 290573)) (Row.sum (Row.mul ht 24418854) (Row.sum (Row.mul h5 261) (Row.mul h12 890187)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h23 48) (Row.mul h12 1))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h23 421) (Row.mul h12 602))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 100000) (Row.mul hb.h7 54302)) (Row.sum (Row.mul h11 1) (Row.mul h23 110))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.mul ht 69) (Row.mul h23 500)) (by decide +kernel)
    · rcases miss12 hc h with h12 | h12 | h12 | h12
      · rcases miss31 hc h with h31 | h31 | h31 | h31
        · rcases miss23 hc h with h23 | h23 | h23 | h23
          · rcases miss57 hc h with h57 | h57 | h57 | h57
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.mul hb.h9 637384553)) (Row.sum (Row.mul ht 1225230894) (Row.sum (Row.mul h11 57137673) (Row.mul h57 23856)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 520514512) (Row.mul ht 1458970977))) (Row.sum (Row.mul h11 36759095) (Row.sum (Row.mul h23 28064) (Row.mul h57 19510060)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 6171202) (Row.mul ht 12657595))) (Row.sum (Row.mul h11 584665) (Row.sum (Row.mul h23 284) (Row.mul h57 3287)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h11 123) (Row.mul h57 52))) (by decide +kernel)
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 3913798)) (Row.sum (Row.mul ht 17172403) (Row.sum (Row.mul h23 596881) (Row.mul h58 253)))) (by decide +kernel)
            · rcases miss59 hc h with h59 | h59 | h59 | h59
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 3787592)) (Row.sum (Row.mul ht 17424817) (Row.sum (Row.mul h58 585571) (Row.mul h59 184)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 4739839)) (Row.sum (Row.mul ht 15520322) (Row.sum (Row.mul h31 236) (Row.mul h59 816082)))) (by decide +kernel)
              · rcases miss14 hc h with h14 | h14 | h14 | h14
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 10000000000) (Row.sum (Row.mul hb.h9 424192974) (Row.mul ht 1651614053))) (Row.sum (Row.mul h58 60117173) (Row.sum (Row.mul h59 198584) (Row.mul h14 27179)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h9 2711959) (Row.mul ht 19576081))) (Row.sum (Row.mul h31 242) (Row.sum (Row.mul h59 1946) (Row.mul h14 738407)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 5000000) (Row.mul h5 1)) (Row.sum (Row.mul h23 230203) (Row.mul h14 5688))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.mul h23 500) (Row.sum (Row.mul h58 407) (Row.mul h14 1000))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1000) (Row.mul h11 12)) (Row.sum (Row.mul h23 105) (Row.sum (Row.mul h58 59) (Row.mul h59 153)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h23 47) (Row.mul h58 1))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 500) (Row.mul h11 69)) (Row.sum (Row.mul h23 46) (Row.mul h58 41))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1000000) (Row.mul h5 1)) (Row.sum (Row.mul h11 45472) (Row.mul h23 1466))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h11 403) (Row.mul h23 500))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.sum (Row.mul hb.h5 1187622) (Row.mul hb.h9 3916817))) (Row.sum (Row.mul ht 17166365) (Row.sum (Row.mul h12 293) (Row.mul h31 839216)))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 10000000) (Row.mul h5 14)) (Row.sum (Row.mul h11 452714) (Row.mul h31 27723))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h11 114) (Row.mul h31 81))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000000) (Row.mul hb.h9 290573)) (Row.sum (Row.mul ht 24418854) (Row.sum (Row.mul h5 261) (Row.mul h12 890187)))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.mul hb.h5 1000) (Row.sum (Row.mul h11 43) (Row.mul h12 1))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.mul hb.h5 500) (Row.sum (Row.mul h11 73) (Row.mul h12 46))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000) (Row.mul hb.h5 11111)) (Row.sum (Row.mul hb.h6 11111) (Row.sum (Row.mul hb.h7 33333) (Row.mul h11 4)))) (by decide +kernel)
    · exact Row.reject hx (Row.mul h11 1) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 100000) (Row.mul hb.h9 11473)) (Row.sum (Row.mul hb.h12 32) (Row.sum (Row.mul ht 2055) (Row.mul h5 2055)))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 50000) (Row.sum (Row.mul hb.h5 3447) (Row.mul hb.h6 5819))) (Row.sum (Row.mul hb.h7 15085) (Row.sum (Row.mul hb.h8 791) (Row.mul h5 2)))) (by decide +kernel)
  · exact Row.reject hx (Row.mul h5 1) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
