import ProximityPrize.SubmissionLower.P16RillMeter
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16Brook9x19p2q8f0
import ProximityPrize.SubmissionLower.P16Brook9x19p2q9f4
import ProximityPrize.SubmissionLower.P16Brook9x21p1q8f0
import ProximityPrize.SubmissionLower.P16Brook9x21p2q9f4
import ProximityPrize.SubmissionLower.P16RillLane
import ProximityPrize.SubmissionLower.P16Rill9x18p2
import ProximityPrize.SubmissionLower.P16Vale7x14

set_option linter.all false
set_option Elab.async false

section UnitRill9x19p1
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Rill9x19p1k0 : List Node := [⟨2053,12734680⟩,⟨2683,12938106⟩,⟨3312,13209823⟩,⟨4152,13632236⟩,⟨5621,14468479⟩,⟨6460,14984696⟩,⟨7580,15707818⟩,⟨7647,15752820⟩,⟨8566,15835765⟩,⟨9129,15973348⟩,⟨9881,16236298⟩,⟨10444,16481823⟩,⟨11195,16862248⟩,⟨11946,17292701⟩,⟨12949,17930495⟩,⟨13699,18445789⟩,⟨14701,19175808⟩,⟨15703,19944988⟩,⟨17039,21019431⟩,⟨17978,21801864⟩,⟨19231,22874496⟩,⟨20108,23661252⟩,⟨22573,26148119⟩,⟨25860,29481825⟩,⟨29147,32828642⟩,⟨33531,37305487⟩,⟨41201,45159376⟩,⟨45584,49654969⟩,⟨51429,55655467⟩]
theorem card_Rill9x19p1k0 : Rill 19 9 1 84000 34286 9600 267167 995 1842396989895702663850 := by
  have hp : pageMix 19 9 84000 34286 267167 995 1582 12671327 ns_Rill9x19p1k0=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x19p1k0_0 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 0 0 :=
  rillAgree (xs:=[⟨76373,1003,2553247,1587708182536078455,12061⟩,⟨76691,1005,2604517,1602474613319983567,12061⟩,⟨76865,1005,2635279,1611405678721354101,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_1 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 1 1 :=
  rillAgree (xs:=[⟨76395,1003,2557154,1589053628153759895,12061⟩,⟨76740,1004,2615748,1605964537705490815,12061⟩,⟨76850,1004,2635279,1611626359380922239,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_2 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 2 2 :=
  rillAgree (xs:=[⟨76380,1002,2557154,1589243992129235300,12061⟩,⟨76725,1003,2615748,1606181222509906895,12061⟩,⟨76850,1004,2635279,1611847040222144157,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_3 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 3 3 :=
  rillAgree (xs:=[⟨76366,1001,2557154,1589499064411441280,12061⟩,⟨76725,1003,2615748,1606403739246113305,12061⟩,⟨76835,1003,2635279,1612067794239593925,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_4 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 4 4 :=
  rillAgree (xs:=[⟨76366,1001,2557154,1589726616695348066,12061⟩,⟨76710,1002,2615748,1606614736479035135,12061⟩,⟨76820,1002,2635279,1612288548402414941,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_5 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 5 5 :=
  rillAgree (xs:=[⟨76395,1000,2564966,1592167342270335343,12061⟩,⟨76770,1002,2626490,1609940108874824659,12061⟩,⟨76805,1001,2635279,1612509375759683441,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_6 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 6 6 :=
  rillAgree (xs:=[⟨76526,1000,2588404,1598657983415103392,13543⟩,⟨76805,1001,2635279,1612254331551837410,13543⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_7 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 7 7 :=
  rillAgree (xs:=[⟨76512,999,2588404,1599373617379707174,12061⟩,⟨76790,1000,2635279,1612951103977732556,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_8 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 8 8 :=
  rillAgree (xs:=[⟨76702,1000,2619654,1608648677884011294,12061⟩,⟨76774,999,2635279,1613120233764239982,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k0_9 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 9 9 :=
  rillAgree (xs:=[⟨76774,999,2635279,1613341134697820790,12061⟩]) (by decide +kernel)

theorem edge_Rill9x19p1k0 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 995 1842396989895702663850 2490349 2635280 0 9 :=
  (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x19p1k0_0 pass_Rill9x19p1k0_1) (Coverage.stack pass_Rill9x19p1k0_2 (Coverage.stack pass_Rill9x19p1k0_3 pass_Rill9x19p1k0_4))) (Coverage.stack (Coverage.stack pass_Rill9x19p1k0_5 pass_Rill9x19p1k0_6) (Coverage.stack pass_Rill9x19p1k0_7 (Coverage.stack pass_Rill9x19p1k0_8 pass_Rill9x19p1k0_9))))
private def ns_Rill9x19p1k1 : List Node := [⟨2053,12734680⟩,⟨2683,12938106⟩,⟨3312,13209823⟩,⟨4152,13632236⟩,⟨5621,14468479⟩,⟨6460,14984696⟩,⟨7580,15707818⟩,⟨7647,15752820⟩,⟨8002,15760706⟩,⟨8566,15835765⟩,⟨9129,15973348⟩,⟨9881,16236298⟩,⟨10444,16481823⟩,⟨11195,16862248⟩,⟨11946,17292701⟩,⟨12949,17930495⟩,⟨14263,18851389⟩,⟨16017,20192911⟩,⟨16601,20661739⟩,⟨18104,22116205⟩,⟨20108,24108807⟩,⟨22573,26580183⟩,⟨25860,29898688⟩,⟨29147,33234297⟩,⟨33531,37700098⟩,⟨36818,41056988⟩,⟨41201,45540958⟩,⟨45584,50031277⟩,⟨51429,56026266⟩]
theorem card_Rill9x19p1k1 : Rill 19 9 1 84000 34286 9600 267167 880 1857248703658228253201 := by
  have hp : pageMix 19 9 84000 34286 267167 880 1582 12671327 ns_Rill9x19p1k1=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x19p1k1_0 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 0 0 :=
  rillAgree (xs:=[⟨76666,981,2664810,1619704472674384551,12061⟩,⟨76942,982,2711978,1633202928100182388,12061⟩,⟨77113,983,2740279,1641297577182375581,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_1 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 1 1 :=
  rillAgree (xs:=[⟨76651,980,2664810,1619930992170851969,12061⟩,⟨76900,981,2707261,1632044233538201671,12061⟩,⟨77098,982,2740279,1641543780043772951,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_2 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 2 2 :=
  rillAgree (xs:=[⟨76633,980,2661529,1619227401315633045,12061⟩,⟨76892,981,2705825,1631859163557358874,12061⟩,⟨77082,981,2740279,1641750048895879271,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_3 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 3 3 :=
  rillAgree (xs:=[⟨76618,979,2661529,1619453339871442891,12061⟩,⟨76877,980,2705825,1632094010772160062,12061⟩,⟨77082,981,2740279,1641970888700161133,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_4 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 4 4 :=
  rillAgree (xs:=[⟨76585,978,2658247,1618748119004361243,12061⟩,⟨76825,979,2699263,1630407625044695805,12061⟩,⟨77066,980,2740279,1642162656162137777,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_5 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 5 5 :=
  rillAgree (xs:=[⟨76569,977,2658247,1618921748561958067,12061⟩,⟨76810,978,2699263,1630650309648661795,12061⟩,⟨77051,979,2740279,1642421402680621985,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_6 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 6 6 :=
  rillAgree (xs:=[⟨76551,977,2654966,1618214838132924640,12061⟩,⟨76772,978,2692291,1628900006015049632,12061⟩,⟨77051,979,2740279,1642644395732013461,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_7 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 7 7 :=
  rillAgree (xs:=[⟨76518,976,2651685,1617506952081863209,12061⟩,⟨76716,977,2684908,1627001343783423967,12061⟩,⟨77035,978,2740279,1642834288265435271,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_8 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 8 8 :=
  rillAgree (xs:=[⟨76476,975,2646763,1616331590034129746,12061⟩,⟨76651,976,2675986,1624633529147036006,12061⟩,⟨76931,977,2724206,1638429737481365420,12061⟩,⟨77019,977,2740279,1643040765856459159,12061⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_9 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2740280 9 9 :=
  rillAgree (xs:=[⟨76916,975,2727154,1638340782823446515,16457⟩,⟨76988,975,2740279,1642094636799710378,16457⟩]) (by decide +kernel)

private theorem pass_Rill9x19p1k1_10 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2740280 2840280 0 9 :=
  rillAgree (xs:=[⟨77188,979,2765279,1651115098718275655,0⟩,⟨77359,980,2793404,1659288649632674332,0⟩,⟨77536,981,2822701,1667799273511686631,0⟩,⟨77244,957,2840279,1672671932901333569,0⟩]) (by decide +kernel)

theorem edge_Rill9x19p1k1 : Coverage 19 9 84000 34286 9600 34286 1 9 267167 880 1857248703658228253201 2635280 2840280 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x19p1k1_0 pass_Rill9x19p1k1_1) (Coverage.stack pass_Rill9x19p1k1_2 (Coverage.stack pass_Rill9x19p1k1_3 pass_Rill9x19p1k1_4))) (Coverage.stack (Coverage.stack pass_Rill9x19p1k1_5 pass_Rill9x19p1k1_6) (Coverage.stack pass_Rill9x19p1k1_7 (Coverage.stack pass_Rill9x19p1k1_8 pass_Rill9x19p1k1_9)))) pass_Rill9x19p1k1_10)
end Pine71.Bevel
end UnitRill9x19p1

section UnitRill9x19p3
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Rill9x19p3k0 : List Node := [⟨2028,12584375⟩,⟨2651,12785471⟩,⟨3273,13054175⟩,⟨4103,13471596⟩,⟨5555,14298230⟩,⟨7491,15523113⟩,⟨7557,15567420⟩,⟨8477,15651720⟩,⟨9040,15790838⟩,⟨9792,16056290⟩,⟨10355,16303872⟩,⟨11106,16687143⟩,⟨11857,17120458⟩,⟨12860,17761985⟩,⟨13611,18280670⟩,⟨14613,19014132⟩,⟨15615,19786528⟩,⟨16951,20864910⟩,⟨17451,21280412⟩,⟨17827,21596609⟩,⟨20020,23778610⟩,⟨22485,26258197⟩,⟨25773,29585823⟩,⟨29061,32928464⟩,⟨33445,37400222⟩,⟨36732,40760541⟩,⟨41116,45249169⟩,⟨45499,49742360⟩,⟨51345,55741381⟩]
theorem card_Rill9x19p3k0 : Rill 19 9 3 84000 34230 6462 261263 916 1828625081779688025861 := by
  have hp : pageMix 19 9 84000 34230 261263 916 1562 12521950 ns_Rill9x19p3k0=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x19p3k0_0 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 0 0 :=
  rillAgree (xs:=[⟨75127,924,2535279,1546387000807473905,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_1 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 1 1 :=
  rillAgree (xs:=[⟨75113,923,2535279,1546645384762441905,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_2 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 2 2 :=
  rillAgree (xs:=[⟨75113,923,2535279,1546870847043374096,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_3 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 3 3 :=
  rillAgree (xs:=[⟨75104,922,2535279,1547365278194567921,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_4 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 4 4 :=
  rillAgree (xs:=[⟨75194,922,2535279,1552156990169788098,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_5 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 5 5 :=
  rillAgree (xs:=[⟨75173,921,2535279,1552048494154117907,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_6 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 6 6 :=
  rillAgree (xs:=[⟨75336,921,2535279,1560562477415623158,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_7 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 7 7 :=
  rillAgree (xs:=[⟨75246,920,2535279,1556953530371003499,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_8 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 8 8 :=
  rillAgree (xs:=[⟨75414,920,2535279,1565750158274300021,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_9 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2535280 9 9 :=
  rillAgree (xs:=[⟨75563,920,2535279,1573612199000200709,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k0_10 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2535280 2635280 0 9 :=
  rillAgree (xs:=[⟨75551,922,2622779,1572044315298966084,0⟩,⟨75616,922,2635279,1575380015428043357,0⟩]) (by decide +kernel)

theorem edge_Rill9x19p3k0 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 916 1828625081779688025861 2490349 2635280 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x19p3k0_0 pass_Rill9x19p3k0_1) (Coverage.stack pass_Rill9x19p3k0_2 (Coverage.stack pass_Rill9x19p3k0_3 pass_Rill9x19p3k0_4))) (Coverage.stack (Coverage.stack pass_Rill9x19p3k0_5 pass_Rill9x19p3k0_6) (Coverage.stack pass_Rill9x19p3k0_7 (Coverage.stack pass_Rill9x19p3k0_8 pass_Rill9x19p3k0_9)))) pass_Rill9x19p3k0_10)
private def ns_Rill9x19p3k1 : List Node := [⟨2028,12584375⟩,⟨2651,12785471⟩,⟨3273,13054175⟩,⟨4103,13471596⟩,⟨5555,14298230⟩,⟨6384,14808334⟩,⟨7491,15523113⟩,⟨7557,15567420⟩,⟨7913,15575618⟩,⟨8477,15651720⟩,⟨9040,15790838⟩,⟨9792,16056290⟩,⟨10355,16303872⟩,⟨11106,16687143⟩,⟨11857,17120458⟩,⟨12860,17761985⟩,⟨14320,18795261⟩,⟨14905,19261313⟩,⟨17097,21380674⟩,⟨18349,22609360⟩,⟨20020,24263529⟩,⟨22485,26725131⟩,⟨25773,30035182⟩,⟨29061,33364918⟩,⟨33445,37824004⟩,⟨36732,41177076⟩,⟨41116,45658058⟩,⟨45499,50145236⟩,⟨51345,56137988⟩]
theorem card_Rill9x19p3k1 : Rill 19 9 3 84000 34230 6462 261263 810 1846401571670822324992 := by
  have hp : pageMix 19 9 84000 34230 261263 810 1562 12521950 ns_Rill9x19p3k1=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x19p3k1_0 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 0 0 :=
  rillAgree (xs:=[⟨75386,905,2640279,1574023413395566073,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_1 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 1 1 :=
  rillAgree (xs:=[⟨75371,904,2640279,1574250903740116314,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_2 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 2 2 :=
  rillAgree (xs:=[⟨75371,904,2640279,1574478394084666555,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_3 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 3 3 :=
  rillAgree (xs:=[⟨75356,903,2640279,1574705959292351035,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_4 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 4 4 :=
  rillAgree (xs:=[⟨75341,902,2640279,1574933524500035515,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_5 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 5 5 :=
  rillAgree (xs:=[⟨75341,902,2640279,1575161164589328315,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_6 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 6 6 :=
  rillAgree (xs:=[⟨75325,901,2640279,1575337556557126431,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_7 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 7 7 :=
  rillAgree (xs:=[⟨75325,901,2640279,1575565196646419231,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_8 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 8 8 :=
  rillAgree (xs:=[⟨75310,900,2640279,1575792911635800511,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_9 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2640280 9 9 :=
  rillAgree (xs:=[⟨75295,899,2640279,1576020626625181791,12280⟩]) (by decide +kernel)

private theorem pass_Rill9x19p3k1_10 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2640280 2840280 0 9 :=
  rillAgree (xs:=[⟨75641,903,2696529,1591337155907642029,0⟩,⟨76174,905,2795356,1617398762268765520,0⟩,⟨76402,905,2840279,1629307856112927475,0⟩]) (by decide +kernel)

theorem edge_Rill9x19p3k1 : Coverage 19 9 84000 34230 6462 34230 3 9 261263 810 1846401571670822324992 2635280 2840280 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x19p3k1_0 pass_Rill9x19p3k1_1) (Coverage.stack pass_Rill9x19p3k1_2 (Coverage.stack pass_Rill9x19p3k1_3 pass_Rill9x19p3k1_4))) (Coverage.stack (Coverage.stack pass_Rill9x19p3k1_5 pass_Rill9x19p3k1_6) (Coverage.stack pass_Rill9x19p3k1_7 (Coverage.stack pass_Rill9x19p3k1_8 pass_Rill9x19p3k1_9)))) pass_Rill9x19p3k1_10)
end Pine71.Bevel
end UnitRill9x19p3

section UnitRill9x20p3
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Rill9x20p3k0 : List Node := [⟨2064,12803868⟩,⟨2697,13008192⟩,⟨3330,13281588⟩,⟨4174,13705963⟩,⟨5651,14546666⟩,⟨6495,15065919⟩,⟨7621,15792872⟩,⟨7688,15837280⟩,⟨8050,15846412⟩,⟨8624,15923789⟩,⟨9197,16065329⟩,⟨9963,16335720⟩,⟨10536,16587729⟩,⟨11301,16978214⟩,⟨12066,17419716⟩,⟨13086,18072247⟩,⟨14105,18782466⟩,⟨15465,19801097⟩,⟨16740,20813357⟩,⟨17250,21230927⟩,⟨20374,24295303⟩,⟨22883,26815695⟩,⟨26230,30199649⟩,⟨29576,33598763⟩,⟨34038,38147630⟩,⟨37384,41566860⟩,⟨41846,46133867⟩,⟨46308,50706876⟩,⟨52258,56811402⟩]
theorem card_Rill9x20p3k0 : Rill 20 9 3 84000 34839 6577 254030 908 1965422994265660287606 := by
  have hp : pageMix 20 9 84000 34839 254030 908 1590 12740216 ns_Rill9x20p3k0=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x20p3k0_0 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 0 0 :=
  rillAgree (xs:=[⟨75834,917,2692399,1644103899824277412,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_1 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 1 1 :=
  rillAgree (xs:=[⟨75819,916,2692399,1644372762278922014,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_2 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 2 2 :=
  rillAgree (xs:=[⟨75803,915,2692399,1644588875381721536,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_3 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 3 3 :=
  rillAgree (xs:=[⟨75803,915,2692399,1644857410685339420,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_4 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 4 4 :=
  rillAgree (xs:=[⟨75788,914,2692399,1645126367142425420,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_5 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 5 5 :=
  rillAgree (xs:=[⟨75779,913,2692399,1645714846861372127,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_6 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 6 6 :=
  rillAgree (xs:=[⟨75864,913,2692399,1650517385136747080,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_7 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 7 7 :=
  rillAgree (xs:=[⟨75843,912,2692399,1650469691549728779,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_8 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 8 8 :=
  rillAgree (xs:=[⟨75993,912,2692399,1658768713391984728,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_9 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2692400 9 9 :=
  rillAgree (xs:=[⟨76088,912,2692399,1664144717843748286,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k0_10 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2692400 2767400 0 9 :=
  rillAgree (xs:=[⟨76173,914,2767399,1667617451110295420,0⟩]) (by decide +kernel)

theorem edge_Rill9x20p3k0 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 908 1965422994265660287606 2621420 2767400 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x20p3k0_0 pass_Rill9x20p3k0_1) (Coverage.stack pass_Rill9x20p3k0_2 (Coverage.stack pass_Rill9x20p3k0_3 pass_Rill9x20p3k0_4))) (Coverage.stack (Coverage.stack pass_Rill9x20p3k0_5 pass_Rill9x20p3k0_6) (Coverage.stack pass_Rill9x20p3k0_7 (Coverage.stack pass_Rill9x20p3k0_8 pass_Rill9x20p3k0_9)))) pass_Rill9x20p3k0_10)
private def ns_Rill9x20p3k1 : List Node := [⟨2064,12803868⟩,⟨2697,13008192⟩,⟨3330,13281588⟩,⟨4174,13705963⟩,⟨4807,14053909⟩,⟨5651,14546666⟩,⟨6495,15065919⟩,⟨7621,15792872⟩,⟨7688,15837280⟩,⟨8122,15852117⟩,⟨8791,15958963⟩,⟨9460,16148616⟩,⟨10353,16503133⟩,⟨11022,16829332⟩,⟨11914,17328402⟩,⟨12806,17886710⟩,⟨13997,18704814⟩,⟨15287,19843827⟩,⟨17008,21498975⟩,⟨18729,23180657⟩,⟨21024,25451049⟩,⟨22744,27167253⟩,⟨25039,29471009⟩,⟨27334,31786380⟩,⟨30394,34886464⟩,⟨34409,38969654⟩,⟨39764,44433687⟩,⟨45118,49910035⟩,⟨52258,57226326⟩]
theorem card_Rill9x20p3k1 : Rill 20 9 3 84000 34839 6577 254030 803 1985927040610054961231 := by
  have hp : pageMix 20 9 84000 34839 254030 803 1590 12740216 ns_Rill9x20p3k1=true := by decide +kernel
  refine rillCard hp (by decide +kernel) (by decide +kernel) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Rill9x20p3k1_0 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 0 0 :=
  rillAgree (xs:=[⟨76262,918,2772399,1666102849746503127,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_1 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 1 1 :=
  rillAgree (xs:=[⟨76246,917,2772399,1666351393938009452,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_2 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 2 2 :=
  rillAgree (xs:=[⟨76246,917,2772399,1666605164567872470,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_3 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 3 3 :=
  rillAgree (xs:=[⟨76230,916,2772399,1666848562322372817,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_4 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 4 4 :=
  rillAgree (xs:=[⟨76214,915,2772399,1667097186515229857,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_5 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 5 5 :=
  rillAgree (xs:=[⟨76214,915,2772399,1667354572627846629,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_6 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 6 6 :=
  rillAgree (xs:=[⟨76199,914,2772399,1667648485576939205,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_7 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 7 7 :=
  rillAgree (xs:=[⟨76183,913,2772399,1667897269830433905,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_8 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 8 8 :=
  rillAgree (xs:=[⟨76167,912,2772399,1668146134143221765,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_9 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2772400 9 9 :=
  rillAgree (xs:=[⟨76167,912,2772399,1668394998456009625,12452⟩]) (by decide +kernel)

private theorem pass_Rill9x20p3k1_10 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2772400 2972400 0 9 :=
  rillAgree (xs:=[⟨76680,916,2859899,1693359707807676838,0⟩,⟨76954,898,2972399,1724066970409442825,0⟩]) (by decide +kernel)

theorem edge_Rill9x20p3k1 : Coverage 20 9 84000 34839 6577 34839 3 9 254030 803 1985927040610054961231 2767400 2972400 0 9 :=
  (Coverage.join (Coverage.stack (Coverage.stack (Coverage.stack pass_Rill9x20p3k1_0 pass_Rill9x20p3k1_1) (Coverage.stack pass_Rill9x20p3k1_2 (Coverage.stack pass_Rill9x20p3k1_3 pass_Rill9x20p3k1_4))) (Coverage.stack (Coverage.stack pass_Rill9x20p3k1_5 pass_Rill9x20p3k1_6) (Coverage.stack pass_Rill9x20p3k1_7 (Coverage.stack pass_Rill9x20p3k1_8 pass_Rill9x20p3k1_9)))) pass_Rill9x20p3k1_10)
end Pine71.Bevel
end UnitRill9x20p3

section UnitBrookNine
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Pine71.Swell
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

end Pine71.Swell
end UnitBrookNine
