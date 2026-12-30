import ProximityPrize.SubmissionLower.RillMeter
import ProximityPrize.SubmissionLower.BevelQuartic
import ProximityPrize.SubmissionLower.Brook9x19p2q8f0
import ProximityPrize.SubmissionLower.Brook9x19p2q9f4
import ProximityPrize.SubmissionLower.Brook9x21p1q8f0
import ProximityPrize.SubmissionLower.Brook9x21p2q9f4
import ProximityPrize.SubmissionLower.RillLane
import ProximityPrize.SubmissionLower.Rill9x18p2
import ProximityPrize.SubmissionLower.Vale7x14

set_option linter.all false
set_option Elab.async false

section UnitRill9x19p1
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Rill9x19p1k0 : List Node := [⟨2053,12869441⟩,⟨2683,13076835⟩,⟨3312,13353905⟩,⟨4152,13784718⟩,⟨5621,14637804⟩,⟨6460,15164528⟩,⟨7580,15902472⟩,⟨8566,16001868⟩,⟨9129,16149730⟩,⟨9881,16426519⟩,⟨10444,16682468⟩,⟨11195,17076865⟩,⟨11946,17521349⟩,⟨12949,18177951⟩,⟨13699,18707349⟩,⟨14701,19456247⟩,⟨15703,20244340⟩,⟨17039,21344037⟩,⟨17978,22144239⟩,⟨19231,23240598⟩,⟨20108,24097722⟩,⟨22573,26630463⟩,⟨25860,30025664⟩,⟨29147,33434219⟩,⟨33531,37993647⟩,⟨41201,45992413⟩,⟨45584,50570934⟩,⟨51429,56682121⟩]
theorem card_Rill9x19p1k0 : Rill 19 9 1 84000 34286 9600 267167 995 1872535047574956610232 := by
  have hp : pageMix 19 9 84000 34286 267167 995 1582 12804883 ns_Rill9x19p1k0=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x19p1k0_0 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 0 0 :=
  rillAgree (xs:=[⟨76369,1003,2553247,1587503759202452151,12061⟩,⟨76687,1005,2604517,1602270263316341779,12061⟩,⟨76861,1005,2635279,1611199768298693922,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_1 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 1 1 :=
  rillAgree (xs:=[⟨76391,1003,2557154,1588850017414330257,12061⟩,⟨76736,1004,2615748,1605758837525227965,12061⟩,⟨76846,1004,2635279,1611420302987339578,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_2 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 2 2 :=
  rillAgree (xs:=[⟨76376,1002,2557154,1589040238689092161,12061⟩,⟨76721,1003,2615748,1605975378023428995,12061⟩,⟨76846,1004,2635279,1611640837821308258,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_3 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 3 3 :=
  rillAgree (xs:=[⟨76362,1001,2557154,1589294151610219497,12061⟩,⟨76721,1003,2615748,1606198746690154827,12061⟩,⟨76831,1003,2635279,1611861445795168004,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_4 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 4 4 :=
  rillAgree (xs:=[⟨76363,1001,2557154,1589573544744476119,12061⟩,⟨76706,1002,2615748,1606408603308019095,12061⟩,⟨76816,1002,2635279,1612082053878056186,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_5 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 5 5 :=
  rillAgree (xs:=[⟨76391,1000,2564966,1591962006897484127,12061⟩,⟨76766,1002,2626490,1609734629581311699,12061⟩,⟨76801,1001,2635279,1612302735119043011,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_6 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 6 6 :=
  rillAgree (xs:=[⟨76523,1000,2588404,1598504396303932684,13543⟩,⟨76801,1001,2635279,1612047773641558356,13543⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_7 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 7 7 :=
  rillAgree (xs:=[⟨76508,999,2588404,1599167562193399087,12061⟩,⟨76786,1000,2635279,1612744170995458136,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_8 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 8 8 :=
  rillAgree (xs:=[⟨76698,1000,2619654,1608442891906058409,12061⟩,⟨76771,999,2635279,1612964925594555686,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_9 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 9 9 :=
  rillAgree (xs:=[⟨76771,999,2635279,1613185753388173078,12061⟩]) (by decide +kernel)

theorem edge_Rill9x19p1k0 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1872535047574956610232 2490349 2635280 0 9 :=
  (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x19p1k0_0 pass_Rill9x19p1k0_1) (Coverage.stack pass_Rill9x19p1k0_2 (Coverage.stack pass_Rill9x19p1k0_3 pass_Rill9x19p1k0_4))) (Coverage.stack (Coverage.stack pass_Rill9x19p1k0_5 pass_Rill9x19p1k0_6) (Coverage.stack pass_Rill9x19p1k0_7 (Coverage.stack pass_Rill9x19p1k0_8 pass_Rill9x19p1k0_9))))
private def ns_Rill9x19p1k1 : List Node := [⟨2053,12869441⟩,⟨2683,13076835⟩,⟨3312,13353905⟩,⟨4152,13784718⟩,⟨5621,14637804⟩,⟨6460,15164528⟩,⟨7580,15902472⟩,⟨8002,15916601⟩,⟨8566,16001868⟩,⟨9129,16149730⟩,⟨9881,16426519⟩,⟨10444,16682468⟩,⟨11195,17076865⟩,⟨11946,17521349⟩,⟨12949,18177951⟩,⟨14263,19123571⟩,⟨16017,20498195⟩,⟨16601,21016527⟩,⟨18104,22524174⟩,⟨20108,24553533⟩,⟨22573,27070497⟩,⟨25860,30450217⟩,⟨29147,33847357⟩,⟨33531,38395536⟩,⟨36818,41814350⟩,⟨41201,46381034⟩,⟨45584,50954184⟩,⟨51429,57059760⟩]
theorem card_Rill9x19p1k1 : Rill 19 9 1 84000 34286 9600 267167 880 1887995746544587574301 := by
  have hp : pageMix 19 9 84000 34286 267167 880 1582 12804883 ns_Rill9x19p1k1=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x19p1k1_0 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 0 0 :=
  rillAgree (xs:=[⟨76662,981,2664810,1619498033920015221,12061⟩,⟨76938,982,2711978,1632995634546905121,12061⟩,⟨77109,983,2740279,1641089773728115385,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_1 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 1 1 :=
  rillAgree (xs:=[⟨76647,980,2664810,1619724407445560157,12061⟩,⟨76896,981,2707261,1631835751979818775,12061⟩,⟨77094,982,2740279,1641334712119683105,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_2 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 2 2 :=
  rillAgree (xs:=[⟨76629,980,2661529,1619020729612053647,12061⟩,⟨76888,981,2705825,1631651692531528355,12061⟩,⟨77078,981,2740279,1641540841900465800,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_3 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 3 3 :=
  rillAgree (xs:=[⟨76614,979,2661529,1619246522124273471,12061⟩,⟨76873,980,2705825,1631886393702739521,12061⟩,⟨77078,981,2740279,1641762650490289957,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_4 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 4 4 :=
  rillAgree (xs:=[⟨76581,978,2658247,1618541214216120816,12061⟩,⟨76821,979,2699263,1630199982985637900,12061⟩,⟨77062,980,2740279,1641953170988900295,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_5 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 5 5 :=
  rillAgree (xs:=[⟨76566,977,2658247,1618766425061839566,12061⟩,⟨76806,978,2699263,1630441422757765823,12061⟩,⟨77047,979,2740279,1642211775110640420,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_6 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 6 6 :=
  rillAgree (xs:=[⟨76548,977,2654966,1618059485852348916,12061⟩,⟨76768,978,2692291,1628692196094340759,12061⟩,⟨77047,979,2740279,1642435722439477622,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_7 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 7 7 :=
  rillAgree (xs:=[⟨76515,976,2651685,1617351497888266803,12061⟩,⟨76712,977,2684908,1626793521952757056,12061⟩,⟨77031,978,2740279,1642625288791598142,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_8 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 8 8 :=
  rillAgree (xs:=[⟨76472,975,2646763,1616124310558490575,12061⟩,⟨76648,976,2675986,1624477674749421748,12061⟩,⟨76927,977,2724206,1638221065860448721,12061⟩,⟨77016,977,2740279,1642883265613384051,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_9 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2740280 9 9 :=
  rillAgree (xs:=[⟨76912,975,2727154,1638132362083804101,16457⟩,⟨76984,975,2740279,1641885975997723029,16457⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_10 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2740280 2840280 0 9 :=
  rillAgree (xs:=[⟨77184,979,2765279,1650904427163902392,0⟩,⟨77355,980,2793404,1659077473654752909,0⟩,⟨77532,981,2822701,1667587574497241226,0⟩,⟨77240,957,2840279,1672459935431368774,0⟩]) (by decide +kernel)

theorem edge_Rill9x19p1k1 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1887995746544587574301 2635280 2840280 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x19p1k1_0 pass_Rill9x19p1k1_1) (Coverage.stack pass_Rill9x19p1k1_2 (Coverage.stack pass_Rill9x19p1k1_3 pass_Rill9x19p1k1_4))) (Coverage.stack (Coverage.stack pass_Rill9x19p1k1_5 pass_Rill9x19p1k1_6) (Coverage.stack pass_Rill9x19p1k1_7 (Coverage.stack pass_Rill9x19p1k1_8 pass_Rill9x19p1k1_9)))) pass_Rill9x19p1k1_10)
end Aster71.Bevel
end UnitRill9x19p1

section UnitRill9x19p3
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Rill9x19p3k0 : List Node := [⟨2028,12717533⟩,⟨2651,12922551⟩,⟨3273,13196550⟩,⟨4103,13622272⟩,⟨5555,14465557⟩,⟨7491,15715473⟩,⟨8477,15816073⟩,⟨9040,15965474⟩,⟨9792,16244770⟩,⟨10355,16502779⟩,⟨11106,16900027⟩,⟨11857,17347377⟩,⟨12860,18007717⟩,⟨13611,18540527⟩,⟨14613,19292872⟩,⟨15615,20084184⟩,⟨16951,21187823⟩,⟨17451,21612786⟩,⟨17827,21987652⟩,⟨20020,24217244⟩,⟨22485,26742571⟩,⟨25773,30131581⟩,⟨29061,33535882⟩,⟨33445,38090129⟩,⟨36732,41512434⟩,⟨41116,46083863⟩,⟨45499,50659937⟩,⟨51345,56769621⟩]
theorem card_Rill9x19p3k0 : Rill 19 9 3 84000 34230 6462 261263 916 1858781480283332334013 := by
  have hp : pageMix 19 9 84000 34230 261263 916 1562 12653921 ns_Rill9x19p3k0=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x19p3k0_0 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 0 0 :=
  rillAgree (xs:=[⟨75124,924,2535279,1546235677272533299,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_1 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 1 1 :=
  rillAgree (xs:=[⟨75109,923,2535279,1546442927016168236,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_2 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 2 2 :=
  rillAgree (xs:=[⟨75109,923,2535279,1546669134510722209,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_3 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 3 3 :=
  rillAgree (xs:=[⟨75104,922,2535279,1547365278194567921,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_4 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 4 4 :=
  rillAgree (xs:=[⟨75194,922,2535279,1552156990169788098,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_5 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 5 5 :=
  rillAgree (xs:=[⟨75173,921,2535279,1552048494154117907,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_6 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 6 6 :=
  rillAgree (xs:=[⟨75336,921,2535279,1560562477415623158,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_7 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 7 7 :=
  rillAgree (xs:=[⟨75246,920,2535279,1556953530371003499,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_8 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 8 8 :=
  rillAgree (xs:=[⟨75414,920,2535279,1565750158274300021,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_9 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2535280 9 9 :=
  rillAgree (xs:=[⟨75563,920,2535279,1573612199000200709,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_10 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2535280 2635280 0 9 :=
  rillAgree (xs:=[⟨75548,922,2622779,1571890444968923031,0⟩,⟨75612,922,2635279,1575174639854371951,0⟩]) (by decide +kernel)

theorem edge_Rill9x19p3k0 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1858781480283332334013 2490349 2635280 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x19p3k0_0 pass_Rill9x19p3k0_1) (Coverage.stack pass_Rill9x19p3k0_2 (Coverage.stack pass_Rill9x19p3k0_3 pass_Rill9x19p3k0_4))) (Coverage.stack (Coverage.stack pass_Rill9x19p3k0_5 pass_Rill9x19p3k0_6) (Coverage.stack pass_Rill9x19p3k0_7 (Coverage.stack pass_Rill9x19p3k0_8 pass_Rill9x19p3k0_9)))) pass_Rill9x19p3k0_10)
private def ns_Rill9x19p3k1 : List Node := [⟨2028,12717533⟩,⟨2651,12922551⟩,⟨3273,13196550⟩,⟨4103,13622272⟩,⟨5555,14465557⟩,⟨6384,14986043⟩,⟨7491,15715473⟩,⟨7913,15729759⟩,⟨8477,15816073⟩,⟨9040,15965474⟩,⟨9792,16244770⟩,⟨10355,16502779⟩,⟨11106,16900027⟩,⟨11857,17347377⟩,⟨12860,18007717⟩,⟨14320,19068476⟩,⟨14905,19616619⟩,⟨17097,21775075⟩,⟨18349,23026425⟩,⟨20020,24711109⟩,⟨22485,27218118⟩,⟨25773,30589229⟩,⟨29061,33980387⟩,⟨33445,38521729⟩,⟨36732,41936653⟩,⟨41116,46500294⟩,⟨45499,51070245⟩,⟨51345,57173543⟩]
theorem card_Rill9x19p3k1 : Rill 19 9 3 84000 34230 6462 261263 810 1877297422391828300509 := by
  have hp : pageMix 19 9 84000 34230 261263 810 1562 12653921 ns_Rill9x19p3k1=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x19p3k1_0 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 0 0 :=
  rillAgree (xs:=[⟨75382,905,2640279,1573819324280810285,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_1 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 1 1 :=
  rillAgree (xs:=[⟨75367,904,2640279,1574046664954508213,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_2 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 2 2 :=
  rillAgree (xs:=[⟨75367,904,2640279,1574274005628206141,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_3 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 3 3 :=
  rillAgree (xs:=[⟨75352,903,2640279,1574501421128096224,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_4 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 4 4 :=
  rillAgree (xs:=[⟨75337,902,2640279,1574728836627986307,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_5 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 5 5 :=
  rillAgree (xs:=[⟨75337,902,2640279,1574956326972536548,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_6 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 6 6 :=
  rillAgree (xs:=[⟨75322,901,2640279,1575183817317086789,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_7 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 7 7 :=
  rillAgree (xs:=[⟨75322,901,2640279,1575411382524771269,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_8 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 8 8 :=
  rillAgree (xs:=[⟨75307,900,2640279,1575638947732455749,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_9 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2640280 9 9 :=
  rillAgree (xs:=[⟨75292,899,2640279,1575866587821748549,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_10 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2640280 2840280 0 9 :=
  rillAgree (xs:=[⟨75637,903,2696529,1591130748113821973,0⟩,⟨76170,905,2795356,1617190685947357112,0⟩,⟨76398,905,2840279,1629098085977122617,0⟩]) (by decide +kernel)

theorem edge_Rill9x19p3k1 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1877297422391828300509 2635280 2840280 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x19p3k1_0 pass_Rill9x19p3k1_1) (Coverage.stack pass_Rill9x19p3k1_2 (Coverage.stack pass_Rill9x19p3k1_3 pass_Rill9x19p3k1_4))) (Coverage.stack (Coverage.stack pass_Rill9x19p3k1_5 pass_Rill9x19p3k1_6) (Coverage.stack pass_Rill9x19p3k1_7 (Coverage.stack pass_Rill9x19p3k1_8 pass_Rill9x19p3k1_9)))) pass_Rill9x19p3k1_10)
end Aster71.Bevel
end UnitRill9x19p3

section UnitRill9x20p3
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Rill9x20p3k0 : List Node := [⟨2064,12939370⟩,⟨2697,13147679⟩,⟨3330,13426461⟩,⟨4174,13859275⟩,⟨5651,14716910⟩,⟨6495,15246731⟩,⟨7621,15988584⟩,⟨8050,16003245⟩,⟨8624,16091012⟩,⟨9197,16243014⟩,⟨9963,16527503⟩,⟨10536,16790124⟩,⟨11301,17194845⟩,⟨12066,17650642⟩,⟨13086,18322302⟩,⟨14105,19051692⟩,⟨15465,20095972⟩,⟨16740,21132323⟩,⟨17250,21580004⟩,⟨20374,24743469⟩,⟨22883,27310354⟩,⟨26230,30756730⟩,⟨29576,34218546⟩,⟨34038,38851324⟩,⟨37384,42333628⟩,⟨41846,46984880⟩,⟨46308,51642246⟩,⟨52258,57859379⟩]
theorem card_Rill9x20p3k0 : Rill 20 9 3 84000 34839 6577 254030 908 1997867601820700024746 := by
  have hp : pageMix 20 9 84000 34839 254030 908 1590 12874508 ns_Rill9x20p3k0=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x20p3k0_0 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 0 0 :=
  rillAgree (xs:=[⟨75830,917,2692399,1643891704826249918,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_1 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 1 1 :=
  rillAgree (xs:=[⟨75815,916,2692399,1644160406640117377,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_2 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 2 2 :=
  rillAgree (xs:=[⟨75800,915,2692399,1644429112984895129,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_3 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 3 3 :=
  rillAgree (xs:=[⟨75800,915,2692399,1644697904191379713,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_4 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 4 4 :=
  rillAgree (xs:=[⟨75784,914,2692399,1644913532823132862,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_5 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 5 5 :=
  rillAgree (xs:=[⟨75779,913,2692399,1645714846861372127,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_6 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 6 6 :=
  rillAgree (xs:=[⟨75864,913,2692399,1650517385136747080,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_7 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 7 7 :=
  rillAgree (xs:=[⟨75843,912,2692399,1650469691549728779,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_8 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 8 8 :=
  rillAgree (xs:=[⟨75993,912,2692399,1658768713391984728,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_9 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2692400 9 9 :=
  rillAgree (xs:=[⟨76088,912,2692399,1664144717843748286,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_10 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2692400 2767400 0 9 :=
  rillAgree (xs:=[⟨76169,914,2767399,1667401499123074241,0⟩]) (by decide +kernel)

theorem edge_Rill9x20p3k0 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1997867601820700024746 2621420 2767400 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x20p3k0_0 pass_Rill9x20p3k0_1) (Coverage.stack pass_Rill9x20p3k0_2 (Coverage.stack pass_Rill9x20p3k0_3 pass_Rill9x20p3k0_4))) (Coverage.stack (Coverage.stack pass_Rill9x20p3k0_5 pass_Rill9x20p3k0_6) (Coverage.stack pass_Rill9x20p3k0_7 (Coverage.stack pass_Rill9x20p3k0_8 pass_Rill9x20p3k0_9)))) pass_Rill9x20p3k0_10)
private def ns_Rill9x20p3k1 : List Node := [⟨2064,12939370⟩,⟨2697,13147679⟩,⟨3330,13426461⟩,⟨4174,13859275⟩,⟨4807,14214198⟩,⟨5651,14716910⟩,⟨6495,15246731⟩,⟨7621,15988584⟩,⟨8122,16010248⟩,⟨8791,16129227⟩,⟨9460,16331129⟩,⟨10353,16702133⟩,⟨11022,17040762⟩,⟨11914,17556483⟩,⟨12806,18131508⟩,⟨13997,18972006⟩,⟨15287,20209878⟩,⟨17008,21895558⟩,⟨18729,23608262⟩,⟨21024,25920535⟩,⟨22744,27668397⟩,⟨25039,30014649⟩,⟨27334,32372731⟩,⟨30394,35530001⟩,⟨34409,39688512⟩,⟨39764,45253338⟩,⟨45118,50830705⟩,⟨52258,58281957⟩]
theorem card_Rill9x20p3k1 : Rill 20 9 3 84000 34839 6577 254030 803 2019246742173268391204 := by
  have hp : pageMix 20 9 84000 34839 254030 803 1590 12874508 ns_Rill9x20p3k1=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x20p3k1_0 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 0 0 :=
  rillAgree (xs:=[⟨76258,918,2772399,1665888255747102059,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_1 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 1 1 :=
  rillAgree (xs:=[⟨76242,917,2772399,1666136639993830755,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_2 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 2 2 :=
  rillAgree (xs:=[⟨76242,917,2772399,1666391219091236764,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_3 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 3 3 :=
  rillAgree (xs:=[⟨76226,916,2772399,1666633488450025066,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_4 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 4 4 :=
  rillAgree (xs:=[⟨76211,915,2772399,1666935759806322103,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_5 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 5 5 :=
  rillAgree (xs:=[⟨76211,915,2772399,1667193755732893345,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_6 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 6 6 :=
  rillAgree (xs:=[⟨76195,914,2772399,1667432928190685468,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_7 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 7 7 :=
  rillAgree (xs:=[⟨76179,913,2772399,1667681552383542508,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_8 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 8 8 :=
  rillAgree (xs:=[⟨76163,912,2772399,1667930256597060268,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_9 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2772400 9 9 :=
  rillAgree (xs:=[⟨76163,912,2772399,1668178960810578028,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_10 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2772400 2972400 0 9 :=
  rillAgree (xs:=[⟨76676,916,2859899,1693142120951906937,0⟩,⟨76950,898,2972399,1723847458637156465,0⟩]) (by decide +kernel)

theorem edge_Rill9x20p3k1 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 2019246742173268391204 2767400 2972400 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x20p3k1_0 pass_Rill9x20p3k1_1) (Coverage.stack pass_Rill9x20p3k1_2 (Coverage.stack pass_Rill9x20p3k1_3 pass_Rill9x20p3k1_4))) (Coverage.stack (Coverage.stack pass_Rill9x20p3k1_5 pass_Rill9x20p3k1_6) (Coverage.stack pass_Rill9x20p3k1_7 (Coverage.stack pass_Rill9x20p3k1_8 pass_Rill9x20p3k1_9)))) pass_Rill9x20p3k1_10)
end Aster71.Bevel
end UnitRill9x20p3

section UnitBrookNine
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Aster71.Swell
open Bevel
theorem lane9_19 : BrookPlan 19 9 := by
  intro r f q hr hb hq hu hf hp he
  have ht : RillLane 19 9 r 2840280 4993073 := (RillLane.join (RillLane.plain card_Rill9x19p0k0 edge_Rill9x19p0k0) (RillLane.join (RillLane.plain card_Rill9x19p0k1 edge_Rill9x19p0k1) (RillLane.plain card_Rill9x19p0k2 edge_Rill9x19p0k2)))
  refine BrookLane.join ?_ (BrookLane.lift ht)
  have h : r ≤ 3 := by omega
  interval_cases r
  · exact BrookLane.lift (RillLane.join (RillLane.trim card_Rill9x19p1k0 edge_Rill9x19p1k0) (RillLane.trim card_Rill9x19p1k1 edge_Rill9x19p1k1))
  · by_cases hsmall : q≤8
    · exact (BrookLane.join (BrookLane.short card_Brook9x19p2q8f0k0 edge_Brook9x19p2q8f0k0 hsmall) (BrookLane.short card_Brook9x19p2q8f0k1 edge_Brook9x19p2q8f0k1 hsmall))
    have hbig : 9≤q := by omega
    interval_cases q
    · have h₀ : 4≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook9x19p2q9f4k0 edge_Brook9x19p2q9f4k0) (BrookLane.both card_Brook9x19p2q9f4k1 edge_Brook9x19p2q9f4k1))
  · exact BrookLane.lift (RillLane.join (RillLane.trim card_Rill9x19p3k0 edge_Rill9x19p3k0) (RillLane.trim card_Rill9x19p3k1 edge_Rill9x19p3k1))

theorem lane9_20 : BrookPlan 20 9 := by
  intro r f q hr hb hq hu hf hp he
  have ht : RillLane 20 9 r 2972400 5171397 := (RillLane.plain card_Rill9x20p0k0 edge_Rill9x20p0k0)
  refine BrookLane.join ?_ (BrookLane.lift ht)
  have h : r ≤ 3 := by omega
  interval_cases r
  · by_cases hsmall : q≤8
    · exact (BrookLane.join (BrookLane.short card_Brook9x20p1q8f0k0 edge_Brook9x20p1q8f0k0 hsmall) (BrookLane.short card_Brook9x20p1q8f0k1 edge_Brook9x20p1q8f0k1 hsmall))
    have hbig : 9≤q := by omega
    interval_cases q
    · have h₀ : 4≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook9x20p1q9f4k0 edge_Brook9x20p1q9f4k0) (BrookLane.both card_Brook9x20p1q9f4k1 edge_Brook9x20p1q9f4k1))
  · by_cases hsmall : q≤8
    · exact (BrookLane.join (BrookLane.short card_Brook9x20p2q8f0k0 edge_Brook9x20p2q8f0k0 hsmall) (BrookLane.short card_Brook9x20p2q8f0k1 edge_Brook9x20p2q8f0k1 hsmall))
    have hbig : 9≤q := by omega
    interval_cases q
    · have h₀ : 4≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook9x20p2q9f4k0 edge_Brook9x20p2q9f4k0) (BrookLane.both card_Brook9x20p2q9f4k1 edge_Brook9x20p2q9f4k1))
  · exact BrookLane.lift (RillLane.join (RillLane.trim card_Rill9x20p3k0 edge_Rill9x20p3k0) (RillLane.trim card_Rill9x20p3k1 edge_Rill9x20p3k1))

theorem lane9_21 : BrookPlan 21 9 := by
  intro r f q hr hb hq hu hf hp he
  have ht : RillLane 21 9 r 3104520 5349721 := (RillLane.plain card_Rill9x21p0k0 edge_Rill9x21p0k0)
  refine BrookLane.join ?_ (BrookLane.lift ht)
  have h : r ≤ 3 := by omega
  interval_cases r
  · by_cases hsmall : q≤8
    · exact (BrookLane.join (BrookLane.short card_Brook9x21p1q8f0k0 edge_Brook9x21p1q8f0k0 hsmall) (BrookLane.short card_Brook9x21p1q8f0k1 edge_Brook9x21p1q8f0k1 hsmall))
    have hbig : 9≤q := by omega
    interval_cases q
    · have h₀ : 4≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook9x21p1q9f4k0 edge_Brook9x21p1q9f4k0) (BrookLane.both card_Brook9x21p1q9f4k1 edge_Brook9x21p1q9f4k1))
  · by_cases hsmall : q≤8
    · exact (BrookLane.join (BrookLane.short card_Brook9x21p2q8f0k0 edge_Brook9x21p2q8f0k0 hsmall) (BrookLane.short card_Brook9x21p2q8f0k1 edge_Brook9x21p2q8f0k1 hsmall))
    have hbig : 9≤q := by omega
    interval_cases q
    · have h₀ : 4≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook9x21p2q9f4k0 edge_Brook9x21p2q9f4k0) (BrookLane.both card_Brook9x21p2q9f4k1 edge_Brook9x21p2q9f4k1))
  · by_cases hsmall : q≤8
    · exact (BrookLane.join (BrookLane.short card_Brook9x21p3q8f0k0 edge_Brook9x21p3q8f0k0 hsmall) (BrookLane.short card_Brook9x21p3q8f0k1 edge_Brook9x21p3q8f0k1 hsmall))
    have hbig : 9≤q := by omega
    interval_cases q
    · have h₀ : 3≤f := by omega
      have h₁ : f≤4 := by omega
      interval_cases f
      · exact (BrookLane.join (BrookLane.both card_Brook9x21p3q9f3k0 edge_Brook9x21p3q9f3k0) (BrookLane.both card_Brook9x21p3q9f3k1 edge_Brook9x21p3q9f3k1))
      · exact (BrookLane.join (BrookLane.both card_Brook9x21p3q9f4k0 edge_Brook9x21p3q9f4k0) (BrookLane.both card_Brook9x21p3q9f4k1 edge_Brook9x21p3q9f4k1))

end Aster71.Swell
end UnitBrookNine
