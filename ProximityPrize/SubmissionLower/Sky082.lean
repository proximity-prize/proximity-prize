import ProximityPrize.SubmissionLower.QuartzPlans0
import ProximityPrize.SubmissionLower.QuartzPlans1
import ProximityPrize.SubmissionLower.QuartzPlans2
import ProximityPrize.SubmissionLower.QuartzPlans3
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
  rcases miss8 hc h with h8 | h8 | h8 | h8
  · rcases miss14 hc h with h14 | h14 | h14 | h14
    · rcases miss6 hc h with h6 | h6 | h6 | h6
      · rcases miss23 hc h with h23 | h23 | h23 | h23
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 9141562864007260) (Row.mul hb.h3 400389569444424)) (Row.sum (Row.mul hb.h5 911359060005476) (Row.mul hb.h9 381686826640184))) (Row.sum (Row.sum (Row.mul ht 1014678041814301) (Row.mul h6 12084480127)) (Row.mul h23 23551169850))) (by decide +kernel)
        · rcases miss2 hc h with h2 | h2 | h2 | h2
          · rcases miss34 hc h with h34 | h34 | h34 | h34
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 272153074591147196416) (Row.mul hb.h5 37159511911270154240)) (Row.sum (Row.mul ht 45358845765191172096) (Row.mul h6 266747771178212))) (Row.sum (Row.mul h23 838548273847834240) (Row.mul h34 807245091423928))) (by decide +kernel)
            · rcases miss144 hc h with h144 | h144 | h144 | h144
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2929511584463769) (Row.sum (Row.mul hb.h3 185208761298417) (Row.mul hb.h5 373283632042100))) (Row.sum (Row.sum (Row.mul ht 488251930743962) (Row.mul h6 2213621441)) (Row.sum (Row.mul h34 6767824635951) (Row.mul h144 11943608633)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2160360511267960) (Row.sum (Row.mul hb.h3 134411575776929) (Row.mul hb.h5 309585125795246))) (Row.sum (Row.sum (Row.mul ht 360060085211327) (Row.mul h6 2407750355)) (Row.sum (Row.mul h2 8613713603) (Row.mul h144 6551348700323)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 149934494174762) (Row.sum (Row.mul hb.h5 2245832591186305) (Row.mul h8 1404872259))) (Row.sum (Row.mul h6 3382833894) (Row.sum (Row.mul h34 149760547913593) (Row.mul h144 9142516734289)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 35373983813983) (Row.sum (Row.mul hb.h3 27274550819700) (Row.mul hb.h11 17686991906991))) (Row.sum (Row.mul h6 1769587215) (Row.sum (Row.mul h23 47607924369222) (Row.mul h144 38653974609226)))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 161811772018606178304) (Row.mul hb.h5 58178507337686573056)) (Row.sum (Row.mul ht 26968628669767557120) (Row.mul h23 3629906012384932864))) (Row.sum (Row.mul h2 620732693926947) (Row.mul h34 70184793400895440))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul h8 3294150834830) (Row.mul h23 707428774232345600)) (Row.mul h34 3651005807220486656)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6369022087923729) (Row.mul hb.h3 409870586589385)) (Row.sum (Row.mul hb.h5 832093001401414) (Row.mul ht 1061503681320621))) (Row.sum (Row.sum (Row.mul h8 25876509846) (Row.mul h6 5163591832)) (Row.mul h2 17616985114113))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 174633620672265) (Row.mul hb.h5 1474262738273296)) (Row.sum (Row.mul h8 2420773310) (Row.mul h6 11574492498))) (Row.mul h2 2105179850524)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 48600000000000210) (Row.mul hb.h3 2400000000000010)) (Row.sum (Row.mul hb.h5 900000000000000) (Row.mul hb.h6 6000000000000024))) (Row.sum (Row.sum (Row.mul hb.h7 12600000000000050) (Row.mul hb.h8 1800000000000007)) (Row.mul h2 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 124129024609967) (Row.mul hb.h5 957859740231644)) (Row.sum (Row.mul hb.h7 1) (Row.mul h8 1720678003))) (Row.sum (Row.mul h6 8227112618) (Row.mul h23 1213348867619))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 45900000000000210) (Row.mul hb.h3 2600000000000010)) (Row.sum (Row.mul hb.h5 500000000000000) (Row.mul hb.h6 5600000000000025))) (Row.sum (Row.sum (Row.mul hb.h7 12300000000000046) (Row.mul hb.h8 1500000000000008)) (Row.mul h23 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5779747174306221) (Row.mul hb.h3 535945239811813)) (Row.sum (Row.mul hb.h5 832983124810650) (Row.mul ht 963291195717703))) (Row.sum (Row.sum (Row.mul h8 23318795108) (Row.mul h14 2251240748)) (Row.mul h6 30143411440241))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 4787452638847459) (Row.mul hb.h3 1083251528640201)) (Row.sum (Row.mul hb.h5 1020958718032214) (Row.mul hb.h7 1595817546282483))) (Row.sum (Row.sum (Row.mul h8 6699552968) (Row.mul h14 2521162885)) (Row.mul h6 483829088091))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 58200000000000250) (Row.mul hb.h3 2300000000000011)) (Row.sum (Row.mul hb.h5 200000000000000) (Row.mul hb.h6 6900000000000029))) (Row.sum (Row.sum (Row.mul hb.h7 14800000000000058) (Row.mul hb.h8 2300000000000011)) (Row.mul h6 100000000000000))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 5240103763524493) (Row.mul hb.h3 482964268234265)) (Row.sum (Row.mul hb.h5 691071242770755) (Row.mul hb.h9 27507648210437))) (Row.sum (Row.sum (Row.mul ht 836673762973499) (Row.mul h8 21687070309)) (Row.mul h14 37384039359229))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 11044065811147378) (Row.mul hb.h3 1469400258381574)) (Row.sum (Row.mul hb.h5 994242152428767) (Row.mul hb.h7 2245756063793498))) (Row.sum (Row.sum (Row.mul hb.h8 717799603294481) (Row.mul h8 20484719066)) (Row.mul h14 535381299106))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000260) (Row.mul hb.h3 2000000000000011)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 6000000000000028))) (Row.sum (Row.sum (Row.mul hb.h7 12800000000000058) (Row.mul hb.h8 2000000000000010)) (Row.mul h14 100000000000000))) (by decide +kernel)
  · rcases miss37 hc h with h37 | h37 | h37 | h37
    · rcases miss4 hc h with h4 | h4 | h4 | h4
      · rcases miss7 hc h with h7 | h7 | h7 | h7
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss10 hc h with h10 | h10 | h10 | h10
            · rcases miss3 hc h with h3 | h3 | h3 | h3
              · rcases miss40 hc h with h40 | h40 | h40 | h40
                · rcases miss41 hc h with h41 | h41 | h41 | h41
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 273615893061143527424) (Row.mul hb.h5 30175174449717460992)) (Row.sum (Row.mul ht 45602648843523923968) (Row.mul h8 659149785724339200))) (Row.sum (Row.mul h10 887915562324516) (Row.mul h41 304355885341805))) (by decide +kernel)
                  · rcases miss145 hc h with h145 | h145 | h145 | h145
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2647912119561054) (Row.sum (Row.mul hb.h3 206311805485860) (Row.mul hb.h5 289802673810793))) (Row.sum (Row.sum (Row.mul ht 441318686593509) (Row.mul h10 7043542595)) (Row.sum (Row.mul h41 11353885710116) (Row.mul h145 4815762464)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2700321365260885) (Row.sum (Row.mul hb.h3 231498116093274) (Row.mul hb.h5 346967459242848))) (Row.sum (Row.sum (Row.mul ht 450053560876814) (Row.mul h10 8689390273)) (Row.sum (Row.mul h40 3474770440) (Row.mul h145 9570026573982)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 76482551751711) (Row.mul hb.h5 978386233124078)) (Row.sum (Row.mul h8 56924036609098) (Row.sum (Row.mul h40 365125874) (Row.mul h145 1434437852780)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 393085966326029) (Row.mul hb.h4 344207076396462)) (Row.sum (Row.mul h14 925386027) (Row.sum (Row.mul h41 57651549462553) (Row.mul h145 68108139391746)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 117673739497031385088) (Row.mul hb.h5 44802142437861998592)) (Row.sum (Row.mul ht 19612289916171919360) (Row.mul h8 3580063497471501312))) (Row.sum (Row.sum (Row.mul h10 2181437316762) (Row.mul h40 336512401112826)) (Row.mul h41 51257337283016400))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 15878997973165182976) (Row.mul ht 2887320139061235712)) (Row.sum (Row.mul h8 1039248626804321152) (Row.mul h14 265089854717733))) (Row.mul h41 2961961730444876288)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 274014919191939776512) (Row.mul hb.h5 35290777882934206464)) (Row.sum (Row.mul ht 45669153198656626688) (Row.mul h10 864766252703447))) (Row.sum (Row.mul h3 359971646212318) (Row.mul h40 968977977446477312))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 216840) (Row.mul hb.h5 85755703148562087936)) (Row.sum (Row.mul h8 5919721937217352704) (Row.mul h3 37970667161959))) (Row.mul h40 393560208942143424)) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul ht 2652950534242647552) (Row.mul h8 1113318860717013376)) (Row.sum (Row.mul h14 249722186687547) (Row.mul h40 3021277616333770240))) (by decide +kernel)
              · rcases miss11 hc h with h11 | h11 | h11 | h11
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2778029808486591) (Row.sum (Row.mul hb.h3 243133910822879) (Row.mul hb.h5 377081577119474))) (Row.sum (Row.sum (Row.mul ht 463004968081099) (Row.mul h10 7597580122)) (Row.sum (Row.mul h3 10518714624700) (Row.mul h11 5849575875)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2368436632072355) (Row.sum (Row.mul hb.h3 204755737044721) (Row.mul hb.h5 371050464604647))) (Row.sum (Row.sum (Row.mul ht 394739438678726) (Row.mul h37 90548913)) (Row.sum (Row.mul h7 10825121459) (Row.mul h11 9996826498653)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 60389679979153) (Row.mul hb.h5 1802492500217933)) (Row.sum (Row.mul h10 614603187) (Row.sum (Row.mul h3 83206208705009) (Row.mul h11 1879120757690)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 1159942363112392) (Row.sum (Row.mul hb.h4 1194524495677233) (Row.mul hb.h15 11527377521614))) (Row.sum (Row.mul ht 11527377521614) (Row.sum (Row.mul h3 50432276657061) (Row.mul h11 108069164265130)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 52536180529978) (Row.mul hb.h5 464319499076010)) (Row.sum (Row.mul h8 34147664885584) (Row.mul h14 390411094))) (Row.sum (Row.mul h10 324804764) (Row.mul h3 1175212916805))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 53700000000000230) (Row.mul hb.h3 2300000000000012)) (Row.sum (Row.mul hb.h6 6700000000000026) (Row.mul hb.h7 13500000000000054))) (Row.sum (Row.mul hb.h8 2200000000000009) (Row.mul h3 100000000000000))) (by decide +kernel)
            · rcases miss3 hc h with h3 | h3 | h3 | h3
              · rcases miss40 hc h with h40 | h40 | h40 | h40
                · rcases miss146 hc h with h146 | h146 | h146 | h146
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1138347199176223) (Row.sum (Row.mul hb.h3 109762135419353) (Row.mul hb.h5 197947103295049))) (Row.sum (Row.sum (Row.mul ht 189724533196037) (Row.mul h10 6428941332438)) (Row.sum (Row.mul h40 2743614266) (Row.mul h146 1636705634)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2249679363912615) (Row.sum (Row.mul hb.h3 279020094831308) (Row.mul hb.h5 273756082086142))) (Row.sum (Row.sum (Row.mul ht 374946560652102) (Row.mul h14 114705927)) (Row.sum (Row.mul h40 6673068615) (Row.mul h146 23678837278438)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 415187563633204) (Row.mul hb.h5 2636422464038570)) (Row.sum (Row.mul h10 123605457875534) (Row.sum (Row.mul h40 1982095506) (Row.mul h146 1928134949345)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 607883784108786) (Row.sum (Row.mul hb.h4 767178659534025) (Row.mul hb.h5 531630343475173))) (Row.sum (Row.sum (Row.mul ht 193120732755442) (Row.mul h14 7952808081)) (Row.sum (Row.mul h10 45818463277957) (Row.mul h146 87404504589694)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 217726279697222238208) (Row.mul hb.h5 39481841880846196736)) (Row.sum (Row.mul ht 36287713282870407168) (Row.mul h14 365004527135247))) (Row.sum (Row.mul h3 512899250513732) (Row.mul h40 1225766432608040192))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 262302602142146297856) (Row.mul h10 13627512564303546368)) (Row.sum (Row.mul h3 218526203305007) (Row.mul h40 815255590432647680))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 6068709074167677952) (Row.mul ht 3056020064143247872)) (Row.sum (Row.mul h8 652567826071770880) (Row.mul h14 368279430262671))) (Row.sum (Row.mul h10 1271714506500953344) (Row.mul h40 2940559976299327488))) (by decide +kernel)
              · rcases miss40 hc h with h40 | h40 | h40 | h40
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2139074136617219) (Row.sum (Row.mul hb.h3 175397569866698) (Row.mul hb.h5 387893399688699))) (Row.sum (Row.sum (Row.mul ht 356512356102869) (Row.mul h14 3586024364)) (Row.sum (Row.mul h3 12042667872577) (Row.mul h40 5039031223)))) (by decide +kernel)
                · rcases miss147 hc h with h147 | h147 | h147 | h147
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2112800537504706) (Row.sum (Row.mul hb.h3 176816670658572) (Row.mul hb.h5 386710601049977))) (Row.sum (Row.sum (Row.mul ht 352133422917451) (Row.mul h14 3662730161)) (Row.sum (Row.mul h40 11394461800615) (Row.mul h147 5123190600)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2225224029749292) (Row.sum (Row.mul hb.h3 187788514836792) (Row.mul hb.h5 400668506847549))) (Row.sum (Row.sum (Row.mul ht 370870671624882) (Row.mul h37 977431572)) (Row.sum (Row.mul h7 8410495290) (Row.mul h147 14380733818832)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 455292526818174) (Row.mul hb.h5 2605138200104198)) (Row.sum (Row.mul h37 1866626188) (Row.sum (Row.mul h10 131599386220085) (Row.mul h147 7050881229892)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 86370912487117) (Row.sum (Row.mul ht 35923483144657) (Row.mul h14 3675527488))) (Row.sum (Row.mul h10 209681199694) (Row.sum (Row.mul h40 48319540786458) (Row.mul h147 64634351012328)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 59623248941885) (Row.mul hb.h5 1670478053350847)) (Row.sum (Row.mul h37 244445738) (Row.sum (Row.mul h3 86168589456474) (Row.mul h40 5151587316594)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 65362636903779) (Row.sum (Row.mul hb.h5 26067529187175) (Row.mul ht 274607876612))) (Row.sum (Row.sum (Row.mul h14 1253056807) (Row.mul h10 3402898034550)) (Row.sum (Row.mul h3 59677909505988) (Row.mul h40 65728544094438)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 52267028914122) (Row.mul hb.h5 467269766647939)) (Row.sum (Row.mul h8 34271872884008) (Row.mul h7 213554291))) (Row.sum (Row.mul h14 479014173) (Row.mul h3 1174730880365))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 53700000000000230) (Row.mul hb.h3 2300000000000012)) (Row.sum (Row.mul hb.h6 6700000000000026) (Row.mul hb.h7 13500000000000054))) (Row.sum (Row.mul hb.h8 2200000000000009) (Row.mul h3 100000000000000))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 54232148908365) (Row.mul hb.h5 652829257989567)) (Row.sum (Row.mul hb.h7 2) (Row.mul h8 38917268368451))) (Row.sum (Row.mul h7 429493537) (Row.mul h10 491358119164))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 35100000000000164) (Row.mul hb.h3 2100000000000007)) (Row.sum (Row.mul hb.h6 4100000000000019) (Row.mul hb.h7 9700000000000038))) (Row.sum (Row.mul hb.h8 1000000000000007) (Row.mul h10 100000000000000))) (by decide +kernel)
          · rcases miss3 hc h with h3 | h3 | h3 | h3
            · rcases miss40 hc h with h40 | h40 | h40 | h40
              · rcases miss146 hc h with h146 | h146 | h146 | h146
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2245176265334222) (Row.sum (Row.mul hb.h3 278264829953063) (Row.mul hb.h5 296763508559783))) (Row.sum (Row.sum (Row.mul ht 374196044222370) (Row.mul h14 23576663345769)) (Row.sum (Row.mul h40 6653162544) (Row.mul h146 113396524)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2255968934727521) (Row.sum (Row.mul hb.h3 278148387054252) (Row.mul hb.h5 274525438588199))) (Row.sum (Row.sum (Row.mul ht 375994822454587) (Row.mul h7 557971585)) (Row.sum (Row.mul h40 6376493812) (Row.mul h146 23262931489887)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 76822036252767) (Row.mul hb.h5 960535422555917)) (Row.sum (Row.mul h8 57176706371334) (Row.sum (Row.mul h40 366746565) (Row.mul h146 991177863358)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 238296169446079) (Row.sum (Row.mul hb.h4 165330838962341) (Row.mul hb.h5 195810583258742))) (Row.sum (Row.mul h4 655126154) (Row.sum (Row.mul h14 127625853901437) (Row.mul h146 130563366782400)))) (by decide +kernel)
              · rcases miss146 hc h with h146 | h146 | h146 | h146
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2169168730264306) (Row.sum (Row.mul hb.h3 178515165468354) (Row.mul hb.h5 383538730076164))) (Row.sum (Row.sum (Row.mul ht 361528121710717) (Row.mul h3 5010194458)) (Row.sum (Row.mul h40 11345418018906) (Row.mul h146 3354308041)))) (by decide +kernel)
                · rcases miss148 hc h with h148 | h148 | h148 | h148
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2113323665731407) (Row.sum (Row.mul hb.h3 172304815198148) (Row.mul hb.h5 397906323961460))) (Row.sum (Row.sum (Row.mul ht 352220610955234) (Row.mul h3 5033529768)) (Row.sum (Row.mul h40 13441695835808) (Row.mul h148 3616666688)))) (by decide +kernel)
                  · rcases miss42 hc h with h42 | h42 | h42 | h42
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2308333794760404) (Row.sum (Row.mul hb.h3 260005613439440) (Row.mul hb.h5 372830443209348))) (Row.sum (Row.sum (Row.mul ht 384722299126734) (Row.mul h7 3686255431)) (Row.sum (Row.mul h148 18246511604760) (Row.mul h42 3634900527)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1916165388592386) (Row.sum (Row.mul hb.h3 136174383251536) (Row.mul hb.h5 451401141175924))) (Row.sum (Row.mul ht 319360898098731) (Row.sum (Row.mul h3 5223957137) (Row.mul h42 32051464634644)))) (by decide +kernel)
                    · rcases miss149 hc h with h149 | h149 | h149 | h149
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2149114805616038) (Row.sum (Row.mul hb.h3 177283611267132) (Row.mul hb.h5 370200897493209))) (Row.sum (Row.sum (Row.mul ht 358185800936006) (Row.mul h3 5060839409)) (Row.sum (Row.mul h40 10534676648798) (Row.mul h149 3753000290)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2127802014421456) (Row.sum (Row.mul hb.h3 242915817099476) (Row.mul hb.h5 392798072024526))) (Row.sum (Row.sum (Row.mul ht 354633669070242) (Row.mul h3 6238712288)) (Row.sum (Row.mul h40 8832261249951) (Row.mul h149 18140119826749)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 322556008146638) (Row.mul hb.h5 2419551934826885)) (Row.sum (Row.mul hb.h6 322556008146640) (Row.sum (Row.mul h148 107518669382213) (Row.mul h149 1018329938900)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 316380698119819) (Row.sum (Row.mul hb.h4 243105270939704) (Row.mul h4 657910386))) (Row.sum (Row.mul h146 98995702719420) (Row.sum (Row.mul h148 29172550639472) (Row.mul h149 131118250429729)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 266535795241991) (Row.sum (Row.mul hb.h5 497603104832131) (Row.mul h4 2393116966))) (Row.sum (Row.mul h40 38171627700618) (Row.sum (Row.mul h146 38021153658656) (Row.mul h42 61572407332839)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 339045393569607) (Row.mul hb.h5 2174621720253292)) (Row.sum (Row.mul hb.h6 339045393569603) (Row.sum (Row.mul h146 113015131189868) (Row.mul h148 793341699482)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 187086167433520) (Row.mul h4 1679770933)) (Row.sum (Row.mul h14 140433827097644) (Row.mul h148 124615206473524))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 55735438883493) (Row.mul hb.h5 1778935772691132)) (Row.sum (Row.mul h3 266079653) (Row.sum (Row.mul h40 82964966276959) (Row.mul h146 1294459614427)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 238296169446080) (Row.sum (Row.mul hb.h4 165330838962340) (Row.mul hb.h5 195810583258742))) (Row.sum (Row.mul h4 655126154) (Row.sum (Row.mul h14 127625853901437) (Row.mul h146 130563366782400)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 85755703148562120704) (Row.mul h8 5919721937217354752)) (Row.sum (Row.mul h3 37970667161959) (Row.mul h40 393560208942143680))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 55511) (Row.mul hb.h5 16156166214563532800)) (Row.sum (Row.mul h8 320057597478665472) (Row.mul h7 167563702211684))) (Row.sum (Row.mul h14 3302938797183651840) (Row.mul h40 3020545499767821312))) (by decide +kernel)
            · rcases miss148 hc h with h148 | h148 | h148 | h148
              · rcases miss147 hc h with h147 | h147 | h147 | h147
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2086529170535510) (Row.sum (Row.mul hb.h3 173656252668843) (Row.mul hb.h5 396938783931871))) (Row.sum (Row.sum (Row.mul ht 347754861755918) (Row.mul h3 12824104700967)) (Row.sum (Row.mul h148 3693941666) (Row.mul h147 5117477754)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1112612014874647) (Row.sum (Row.mul hb.h3 93894257418396) (Row.mul hb.h5 200334253423774))) (Row.sum (Row.sum (Row.mul ht 185435335812441) (Row.mul h37 488715786)) (Row.sum (Row.mul h7 4205247645) (Row.mul h147 7190366909416)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 59194863352744) (Row.mul hb.h5 1694400252257848)) (Row.sum (Row.mul h37 242689426) (Row.sum (Row.mul h3 85549478914618) (Row.mul h147 4600669260729)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 88674651958933) (Row.sum (Row.mul hb.h5 54232724730266) (Row.mul h8 1399826949038))) (Row.sum (Row.sum (Row.mul h14 5366797077809) (Row.mul h3 53047253561465)) (Row.sum (Row.mul h148 1836826828) (Row.mul h147 65713950822072)))) (by decide +kernel)
              · rcases miss149 hc h with h149 | h149 | h149 | h149
                · rcases miss147 hc h with h147 | h147 | h147 | h147
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2122940776675149) (Row.sum (Row.mul hb.h3 178749506832360) (Row.mul hb.h5 368632750593832))) (Row.sum (Row.sum (Row.mul ht 353823462779191) (Row.mul h3 9851206122823)) (Row.sum (Row.mul h149 3833632630) (Row.mul h147 5145839385)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2225224029749290) (Row.sum (Row.mul hb.h3 187788514836792) (Row.mul hb.h5 400668506847549))) (Row.sum (Row.sum (Row.mul ht 370870671624882) (Row.mul h37 977431572)) (Row.sum (Row.mul h7 8410495290) (Row.mul h147 14380733818832)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 59194863352746) (Row.mul hb.h5 1694400252257844)) (Row.sum (Row.mul h37 242689426) (Row.sum (Row.mul h3 85549478914618) (Row.mul h147 4600669260729)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 89612548370423) (Row.sum (Row.mul hb.h5 53946391467179) (Row.mul h8 1393956530168))) (Row.sum (Row.sum (Row.mul h14 5440752680594) (Row.mul h3 52680158686919)) (Row.sum (Row.mul h149 1753910484) (Row.mul h147 65709607067749)))) (by decide +kernel)
                · rcases miss40 hc h with h40 | h40 | h40 | h40
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2127802014421456) (Row.sum (Row.mul hb.h3 242915817099478) (Row.mul hb.h5 392798072024525))) (Row.sum (Row.sum (Row.mul ht 354633669070243) (Row.mul h3 8832261249951)) (Row.sum (Row.mul h149 18140119826749) (Row.mul h40 6238712288)))) (by decide +kernel)
                  · rcases miss150 hc h with h150 | h150 | h150 | h150
                    · rcases miss147 hc h with h147 | h147 | h147 | h147
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2127453220452998) (Row.sum (Row.mul hb.h3 184883791154112) (Row.mul hb.h5 375364487089896))) (Row.sum (Row.sum (Row.mul ht 354575536742166) (Row.mul h40 11153083633362)) (Row.sum (Row.mul h150 3707798529) (Row.mul h147 5079866568)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2225224029749292) (Row.sum (Row.mul hb.h3 187788514836792) (Row.mul hb.h5 400668506847549))) (Row.sum (Row.sum (Row.mul ht 370870671624882) (Row.mul h37 977431572)) (Row.sum (Row.mul h7 8410495290) (Row.mul h147 14380733818832)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 59194863352744) (Row.mul hb.h5 1694400252257846)) (Row.sum (Row.mul h37 242689426) (Row.sum (Row.mul h40 85549478914618) (Row.mul h147 4600669260729)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 93007245145278) (Row.sum (Row.mul hb.h5 65001523159581) (Row.mul h8 1118976152811))) (Row.sum (Row.sum (Row.mul h14 5788413209836) (Row.mul h40 53869779947421)) (Row.sum (Row.mul h150 1584423522) (Row.mul h147 65613274877968)))) (by decide +kernel)
                    · rcases miss151 hc h with h151 | h151 | h151 | h151
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2321527378377776) (Row.sum (Row.mul hb.h3 207872159610445) (Row.mul hb.h5 379805553233113))) (Row.sum (Row.sum (Row.mul ht 386921229729629) (Row.mul h40 5967522955767)) (Row.sum (Row.mul h150 2653451325896) (Row.mul h151 9997632135)))) (by decide +kernel)
                      · rcases miss147 hc h with h147 | h147 | h147 | h147
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2180538355208028) (Row.sum (Row.mul hb.h3 218851195337230) (Row.mul hb.h5 400619031102151))) (Row.sum (Row.sum (Row.mul ht 363423059201338) (Row.mul h4 1451024817)) (Row.sum (Row.mul h151 29347651747373) (Row.mul h147 5654156358)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2225224029749292) (Row.sum (Row.mul hb.h3 187788514836792) (Row.mul hb.h5 400668506847549))) (Row.sum (Row.sum (Row.mul ht 370870671624882) (Row.mul h37 977431572)) (Row.sum (Row.mul h7 8410495290) (Row.mul h147 14380733818832)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 59194863352744) (Row.mul hb.h5 1694400252257846)) (Row.sum (Row.mul h37 242689426) (Row.sum (Row.mul h40 85549478914618) (Row.mul h147 4600669260729)))) (by decide +kernel)
                        · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 104088625356661) (Row.sum (Row.mul hb.h5 136769060946837) (Row.mul h4 755903677))) (Row.sum (Row.sum (Row.mul h7 157591648) (Row.mul h14 10105711991110)) (Row.sum (Row.mul h40 57751311368176) (Row.mul h147 65060948757977)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1692458021875013) (Row.sum (Row.mul hb.h3 157069022309946) (Row.mul hb.h5 734157906995992))) (Row.sum (Row.sum (Row.mul ht 282076336979169) (Row.mul h37 4113360693)) (Row.sum (Row.mul h40 39602639401142) (Row.mul h151 536416413391)))) (by decide +kernel)
                      · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 177857563094932) (Row.sum (Row.mul hb.h11 59285854364978) (Row.mul h14 53050531259586))) (Row.sum (Row.sum (Row.mul h148 2430435081403) (Row.mul h149 10610106251917)) (Row.sum (Row.mul h40 29014366385574) (Row.mul h151 109134915965612)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 28313999450540) (Row.mul hb.h5 1758047062913146)) (Row.sum (Row.mul hb.h6 28313999450540) (Row.sum (Row.mul h40 84941998351621) (Row.mul h150 1878255409095)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 243055452436663) (Row.sum (Row.mul hb.h4 168632848606564) (Row.mul h4 668210421))) (Row.sum (Row.mul h14 107967930136749) (Row.sum (Row.mul h148 22206884400706) (Row.mul h150 133170995818844)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 59623248941897) (Row.mul hb.h5 1670478053350861)) (Row.sum (Row.mul h37 244445738) (Row.sum (Row.mul h3 86168589456472) (Row.mul h40 5151587316594)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 96092059670593) (Row.sum (Row.mul hb.h5 67450284902053) (Row.mul h4 862771689))) (Row.sum (Row.mul h14 8616134117389) (Row.sum (Row.mul h3 59583725245284) (Row.mul h40 65576384369516)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 322556008146640) (Row.mul hb.h5 2419551934826884)) (Row.sum (Row.mul hb.h6 322556008146640) (Row.sum (Row.mul h148 107518669382213) (Row.mul h149 1018329938900)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 316017971087206) (Row.sum (Row.mul hb.h4 242826553388144) (Row.mul hb.h5 11464891340480))) (Row.sum (Row.mul h4 657156099) (Row.sum (Row.mul h14 128021309849086) (Row.mul h149 130967924780336)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 335256487972558) (Row.mul hb.h5 2262072014890780)) (Row.sum (Row.mul hb.h6 335256487972556) (Row.sum (Row.mul h14 111752162657519) (Row.mul h148 784475934418)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 187086167433519) (Row.mul h4 1679770933)) (Row.sum (Row.mul h14 140433827097644) (Row.mul h148 124615206473524))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 261385578044221) (Row.mul hb.h3 51940923437964)) (Row.sum (Row.mul hb.h5 437571247622147) (Row.mul hb.h8 43564263007369))) (Row.sum (Row.sum (Row.mul h8 34450556101185) (Row.mul h7 1101365720)) (Row.mul h3 1146778943964))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 53700000000000230) (Row.mul hb.h3 2300000000000012)) (Row.sum (Row.mul hb.h6 6700000000000026) (Row.mul hb.h7 13500000000000054))) (Row.sum (Row.mul hb.h8 2200000000000009) (Row.mul h3 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 6927007705312282) (Row.mul hb.h3 1608825289788407)) (Row.sum (Row.mul hb.h5 1490587656324763) (Row.mul hb.h7 2309002568437427))) (Row.sum (Row.mul h7 12741152212) (Row.mul h14 741730532968))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000260) (Row.mul hb.h3 2000000000000011)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 6000000000000028))) (Row.sum (Row.sum (Row.mul hb.h7 12800000000000058) (Row.mul hb.h8 2000000000000010)) (Row.mul h14 100000000000000))) (by decide +kernel)
        · rcases miss5 hc h with h5 | h5 | h5 | h5
          · rcases miss11 hc h with h11 | h11 | h11 | h11
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 4470979554515371) (Row.mul hb.h3 444850323748672)) (Row.sum (Row.mul hb.h5 868772842223032) (Row.mul ht 745163259085895))) (Row.sum (Row.sum (Row.mul h4 3171775607) (Row.mul h7 46558383229212)) (Row.mul h11 15370412292))) (by decide +kernel)
            · rcases miss42 hc h with h42 | h42 | h42 | h42
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 210796076073009217536) (Row.mul hb.h5 75544489511651082240)) (Row.sum (Row.mul ht 35132679345501523968) (Row.mul h11 4571598931894588928))) (Row.mul h42 473135162804140)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 234936173947081785344) (Row.mul hb.h5 46888680631298121728)) (Row.sum (Row.mul ht 39156028991180283904) (Row.mul h4 467569958887822))) (Row.sum (Row.mul h5 503788921483610) (Row.mul h42 2354146487363142656))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 197314199721368649728) (Row.mul hb.h5 73465805709324886016)) (Row.sum (Row.mul ht 32885699953561436160) (Row.mul h5 707062511136458))) (Row.sum (Row.mul h11 4674894453377902592) (Row.mul h42 44146879908143792))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 20599869437760884736) (Row.mul h8 77045559554998640)) (Row.sum (Row.mul h7 4185559510303985152) (Row.mul h5 68747143364158))) (Row.mul h42 3064520588748005376)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 72899854452607) (Row.mul hb.h5 895058627813974)) (Row.sum (Row.mul h8 53748197774392) (Row.mul h5 437377258))) (Row.mul h11 1323579929181)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 34200000000000150) (Row.mul hb.h3 2100000000000007)) (Row.sum (Row.mul hb.h6 4100000000000018) (Row.mul hb.h7 9400000000000034))) (Row.sum (Row.mul hb.h8 1000000000000007) (Row.mul h11 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3515661901076897) (Row.mul hb.h3 316623643854208)) (Row.sum (Row.mul hb.h5 969381127080496) (Row.mul ht 585943650179483))) (Row.sum (Row.sum (Row.mul h37 5670715454) (Row.mul h4 6206894183)) (Row.mul h5 55766732450719))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 58208642137030) (Row.mul hb.h5 686148714874291)) (Row.sum (Row.mul h8 42062087156759) (Row.mul h37 238646078))) (Row.mul h5 839838695114)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38700000000000180) (Row.mul hb.h3 1800000000000007)) (Row.sum (Row.mul hb.h6 4800000000000020) (Row.mul hb.h7 9900000000000042))) (Row.sum (Row.mul hb.h8 1500000000000008) (Row.mul h5 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h1 9) (Row.mul hb.h3 75592255463963)) (Row.sum (Row.mul hb.h5 947442265040679) (Row.mul h8 54623642142624))) (Row.sum (Row.mul h37 309916099) (Row.mul h7 677591192921))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 54300000000000240) (Row.mul hb.h3 2100000000000011)) (Row.sum (Row.mul hb.h6 6700000000000028) (Row.mul hb.h7 13500000000000056))) (Row.sum (Row.mul hb.h8 2300000000000010) (Row.mul h7 100000000000000))) (by decide +kernel)
      · rcases miss3 hc h with h3 | h3 | h3 | h3
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss10 hc h with h10 | h10 | h10 | h10
            · rcases miss40 hc h with h40 | h40 | h40 | h40
              · rcases miss41 hc h with h41 | h41 | h41 | h41
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 273615893061143527424) (Row.mul hb.h5 30175174449717460992)) (Row.sum (Row.mul ht 45602648843523923968) (Row.mul h8 659149785724339200))) (Row.sum (Row.mul h10 887915562324516) (Row.mul h41 304355885341805))) (by decide +kernel)
                · rcases miss145 hc h with h145 | h145 | h145 | h145
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2647912119561054) (Row.sum (Row.mul hb.h3 206311805485860) (Row.mul hb.h5 289802673810793))) (Row.sum (Row.sum (Row.mul ht 441318686593509) (Row.mul h10 7043542595)) (Row.sum (Row.mul h41 11353885710116) (Row.mul h145 4815762464)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2700321365260885) (Row.sum (Row.mul hb.h3 231498116093273) (Row.mul hb.h5 346967459242849))) (Row.sum (Row.sum (Row.mul ht 450053560876814) (Row.mul h10 8689390273)) (Row.sum (Row.mul h40 3474770440) (Row.mul h145 9570026573982)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 76482551751711) (Row.mul hb.h5 978386233124078)) (Row.sum (Row.mul h8 56924036609098) (Row.sum (Row.mul h40 365125874) (Row.mul h145 1434437852780)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 234486590065266) (Row.sum (Row.mul hb.h4 139360891736022) (Row.mul h4 14425139050312))) (Row.sum (Row.mul h10 968121663) (Row.sum (Row.mul h41 58940551682124) (Row.mul h145 70038062829754)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 117673739497031385088) (Row.mul hb.h5 44802142437861998592)) (Row.sum (Row.mul ht 19612289916171919360) (Row.mul h8 3580063497471501312))) (Row.sum (Row.sum (Row.mul h10 2181437316762) (Row.mul h40 336512401112826)) (Row.mul h41 51257337283016400))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 15878997973165182976) (Row.mul ht 2887320139061235712)) (Row.sum (Row.mul h8 1039248626804321152) (Row.mul h14 265089854717733))) (Row.mul h41 2961961730444876288)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 274014919191939776512) (Row.mul hb.h5 35290777882934206464)) (Row.sum (Row.mul ht 45669153198656626688) (Row.mul h3 359971646212318))) (Row.sum (Row.mul h10 864766252703447) (Row.mul h40 968977977446477312))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 216840) (Row.mul hb.h5 85755703148562087936)) (Row.sum (Row.mul h8 5919721937217352704) (Row.mul h3 37970667161959))) (Row.mul h40 393560208942143424)) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul ht 2658330598914309120) (Row.mul h8 1114562830394750976)) (Row.sum (Row.mul h4 685326299826166) (Row.mul h14 249184675551526))) (Row.mul h40 3021163782418422272)) (by decide +kernel)
            · rcases miss40 hc h with h40 | h40 | h40 | h40
              · rcases miss146 hc h with h146 | h146 | h146 | h146
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1138347199176223) (Row.sum (Row.mul hb.h3 109762135419353) (Row.mul hb.h5 197947103295049))) (Row.sum (Row.sum (Row.mul ht 189724533196037) (Row.mul h10 6428941332438)) (Row.sum (Row.mul h40 2743614266) (Row.mul h146 1636705634)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2249679363912615) (Row.sum (Row.mul hb.h3 279020094831308) (Row.mul hb.h5 273756082086142))) (Row.sum (Row.sum (Row.mul ht 374946560652102) (Row.mul h14 114705927)) (Row.sum (Row.mul h40 6673068615) (Row.mul h146 23678837278438)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 415187563633204) (Row.mul hb.h5 2636422464038570)) (Row.sum (Row.mul h10 123605457875534) (Row.sum (Row.mul h40 1982095506) (Row.mul h146 1928134949345)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 1084383428108208) (Row.sum (Row.mul ht 81504506334029) (Row.mul h8 3037683003897))) (Row.sum (Row.sum (Row.mul h4 35126777486067) (Row.mul h14 4629184381)) (Row.sum (Row.mul h10 92696092629491) (Row.mul h146 95596622148226)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 217726279697222238208) (Row.mul hb.h5 39481841880846196736)) (Row.sum (Row.mul ht 36287713282870407168) (Row.mul h3 512899250513732))) (Row.sum (Row.mul h14 365004527135247) (Row.mul h40 1225766432608040192))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 262302602142146297856) (Row.mul h3 218526203305007)) (Row.sum (Row.mul h10 13627512564303546368) (Row.mul h40 815255590432647680))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h5 6068709074167669760) (Row.mul ht 3056020064143247360)) (Row.sum (Row.mul h8 652567826071771264) (Row.mul h14 368279430262672))) (Row.sum (Row.mul h10 1271714506500953088) (Row.mul h40 2940559976299327488))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 52908463572122) (Row.mul hb.h5 644913214106324)) (Row.sum (Row.mul h8 39378436628109) (Row.mul h3 252583741))) (Row.mul h10 489490333254)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 35100000000000164) (Row.mul hb.h3 2100000000000007)) (Row.sum (Row.mul hb.h6 4100000000000019) (Row.mul hb.h7 9700000000000038))) (Row.sum (Row.mul hb.h8 1000000000000007) (Row.mul h10 100000000000000))) (by decide +kernel)
          · rcases miss7 hc h with h7 | h7 | h7 | h7
            · rcases miss40 hc h with h40 | h40 | h40 | h40
              · rcases miss148 hc h with h148 | h148 | h148 | h148
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2243977184994319) (Row.sum (Row.mul hb.h3 278615371519628) (Row.mul hb.h5 296715726109340))) (Row.sum (Row.sum (Row.mul ht 373996197499053) (Row.mul h14 23701622955059)) (Row.sum (Row.mul h40 6662539884) (Row.mul h148 103745069)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2237787983046401) (Row.sum (Row.mul hb.h3 275161645792673) (Row.mul hb.h5 359598470618237))) (Row.sum (Row.sum (Row.mul ht 372964663841067) (Row.mul h4 2032245115403)) (Row.sum (Row.mul h40 6655188297) (Row.mul h148 22237382451321)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 335256487972558) (Row.mul hb.h5 2262072014890780)) (Row.sum (Row.mul hb.h6 335256487972558) (Row.sum (Row.mul h14 111752162657519) (Row.mul h148 784475934418)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 446291698153945) (Row.sum (Row.mul hb.h4 401813667278419) (Row.mul hb.h6 44478030875526))) (Row.sum (Row.mul h4 5829644823491) (Row.sum (Row.mul h14 122422541293318) (Row.mul h148 124689625391342)))) (by decide +kernel)
              · rcases miss148 hc h with h148 | h148 | h148 | h148
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2113323665731412) (Row.sum (Row.mul hb.h3 172304815198144) (Row.mul hb.h5 397906323961461))) (Row.sum (Row.sum (Row.mul ht 352220610955235) (Row.mul h3 5033529768)) (Row.sum (Row.mul h40 13441695835808) (Row.mul h148 3616666688)))) (by decide +kernel)
                · rcases miss149 hc h with h149 | h149 | h149 | h149
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2149114805616037) (Row.sum (Row.mul hb.h3 177283611267135) (Row.mul hb.h5 370200897493211))) (Row.sum (Row.sum (Row.mul ht 358185800936006) (Row.mul h3 5060839409)) (Row.sum (Row.mul h40 10534676648798) (Row.mul h149 3753000290)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2127802014421464) (Row.sum (Row.mul hb.h3 242915817099477) (Row.mul hb.h5 392798072024522))) (Row.sum (Row.sum (Row.mul ht 354633669070244) (Row.mul h3 6238712288)) (Row.sum (Row.mul h40 8832261249951) (Row.mul h149 18140119826749)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 322556008146640) (Row.mul hb.h5 2419551934826888)) (Row.sum (Row.mul hb.h6 322556008146638) (Row.sum (Row.mul h148 107518669382213) (Row.mul h149 1018329938900)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 135373749264272) (Row.sum (Row.mul hb.h4 84608593290170) (Row.mul hb.h6 50765155974103))) (Row.sum (Row.sum (Row.mul h4 13243084167157) (Row.mul h14 123847361192859)) (Row.sum (Row.mul h148 3433392191485) (Row.mul h149 132430841671571)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 335256487972557) (Row.mul hb.h5 2262072014890780)) (Row.sum (Row.mul hb.h6 335256487972558) (Row.sum (Row.mul h14 111752162657519) (Row.mul h148 784475934418)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 446291698153946) (Row.sum (Row.mul hb.h4 401813667278420) (Row.mul hb.h6 44478030875526))) (Row.sum (Row.mul h4 5829644823491) (Row.sum (Row.mul h14 122422541293318) (Row.mul h148 124689625391342)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 85755703148562120704) (Row.mul h8 5919721937217354752)) (Row.sum (Row.mul h3 37970667161959) (Row.mul h40 393560208942143680))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 111022) (Row.mul hb.h5 16156166214563526656)) (Row.sum (Row.mul h8 320057597478665984) (Row.mul h14 3302938797183652352))) (Row.sum (Row.mul h7 167563702211683) (Row.mul h40 3020545499767821824))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 220722670014775001088) (Row.mul hb.h5 44336110592861601792)) (Row.sum (Row.mul ht 36787111669129175040) (Row.mul h4 613289502464500352))) (Row.sum (Row.mul h3 632951030521562) (Row.mul h7 2588822553451724800))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 99098222058996760576) (Row.mul h8 5729051836283744256)) (Row.sum (Row.mul h3 36747658544819) (Row.mul h7 71179100482443336))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.mul h37 53210637369706) (Row.mul h14 3270531793415002624)) (Row.mul h7 3284651713572415488)) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 881448452833904) (Row.mul hb.h3 249793776578988)) (Row.sum (Row.mul hb.h5 778417354922781) (Row.mul hb.h7 293816150944639))) (Row.sum (Row.sum (Row.mul h8 39007139920452) (Row.mul h3 1192509520)) (Row.mul h14 518315164566))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 50400000000000260) (Row.mul hb.h3 2000000000000011)) (Row.sum (Row.mul hb.h5 100000000000000) (Row.mul hb.h6 6000000000000028))) (Row.sum (Row.sum (Row.mul hb.h7 12800000000000058) (Row.mul hb.h8 2000000000000010)) (Row.mul h14 100000000000000))) (by decide +kernel)
        · rcases miss11 hc h with h11 | h11 | h11 | h11
          · rcases miss7 hc h with h7 | h7 | h7 | h7
            · rcases miss14 hc h with h14 | h14 | h14 | h14
              · rcases miss147 hc h with h147 | h147 | h147 | h147
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2112800537504696) (Row.sum (Row.mul hb.h3 176816670658574) (Row.mul hb.h5 386710601049971))) (Row.sum (Row.sum (Row.mul ht 352133422917461) (Row.mul h3 11394461800615)) (Row.sum (Row.mul h14 3662730161) (Row.mul h147 5123190600)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2281067425889068) (Row.sum (Row.mul hb.h3 190920837425388) (Row.mul hb.h5 449369321348864))) (Row.sum (Row.sum (Row.mul ht 380177904314845) (Row.mul h11 8111340863)) (Row.sum (Row.mul h14 1957545317) (Row.mul h147 19512047911025)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 58443227527974) (Row.mul hb.h5 1696661779974354)) (Row.sum (Row.mul h3 85588060815741) (Row.sum (Row.mul h11 386018676) (Row.mul h147 4614326881022)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 74378560852685) (Row.sum (Row.mul hb.h5 92402564582521) (Row.mul h8 855613574120))) (Row.sum (Row.sum (Row.mul h4 5910240591128) (Row.mul h3 56465406721609)) (Row.sum (Row.mul h14 1408151474) (Row.mul h147 65278981269513)))) (by decide +kernel)
              · rcases miss148 hc h with h148 | h148 | h148 | h148
                · rcases miss151 hc h with h151 | h151 | h151 | h151
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2321276672069066) (Row.sum (Row.mul hb.h3 196619990631207) (Row.mul hb.h5 372835125788477))) (Row.sum (Row.sum (Row.mul ht 386879445344844) (Row.mul h3 6741571159653)) (Row.sum (Row.mul h148 554728804) (Row.mul h151 9718897842)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2404008152828310) (Row.sum (Row.mul hb.h3 235301973838080) (Row.mul hb.h5 369129170420909))) (Row.sum (Row.sum (Row.mul ht 400668025471385) (Row.mul h11 6259835090)) (Row.sum (Row.mul h7 3877144355) (Row.mul h151 21805529318077)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1807426017080655) (Row.sum (Row.mul hb.h3 150194876708999) (Row.mul hb.h5 707948485293726))) (Row.sum (Row.sum (Row.mul ht 301237669513444) (Row.mul h3 37222856643359)) (Row.sum (Row.mul h11 6961082465) (Row.mul h151 540183263886)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 186597853666477) (Row.sum (Row.mul hb.h11 21489795966471) (Row.mul h3 23551373519431))) (Row.sum (Row.mul h14 61605609378562) (Row.sum (Row.mul h148 2529796706) (Row.mul h151 109037801625928)))) (by decide +kernel)
                · rcases miss150 hc h with h150 | h150 | h150 | h150
                  · rcases miss147 hc h with h147 | h147 | h147 | h147
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2127453220452998) (Row.sum (Row.mul hb.h3 184883791154111) (Row.mul hb.h5 375364487089897))) (Row.sum (Row.sum (Row.mul ht 354575536742166) (Row.mul h3 11153083633362)) (Row.sum (Row.mul h150 3707798529) (Row.mul h147 5079866568)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2288609526531299) (Row.sum (Row.mul hb.h3 195272216962092) (Row.mul hb.h5 442837243309655))) (Row.sum (Row.sum (Row.mul ht 381434921088548) (Row.mul h11 8073922217)) (Row.sum (Row.mul h150 1996305968) (Row.mul h147 19307155599413)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 58443227527977) (Row.mul hb.h5 1696661779974368)) (Row.sum (Row.mul h3 85588060815740) (Row.sum (Row.mul h11 386018676) (Row.mul h147 4614326881022)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 93007245145278) (Row.sum (Row.mul hb.h5 65001523159581) (Row.mul h8 1118976152811))) (Row.sum (Row.sum (Row.mul h3 53869779947421) (Row.mul h14 5788413209836)) (Row.sum (Row.mul h150 1584423522) (Row.mul h147 65613274877968)))) (by decide +kernel)
                  · rcases miss151 hc h with h151 | h151 | h151 | h151
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2321527378377774) (Row.sum (Row.mul hb.h3 207872159610445) (Row.mul hb.h5 379805553233112))) (Row.sum (Row.sum (Row.mul ht 386921229729630) (Row.mul h3 5967522955767)) (Row.sum (Row.mul h150 2653451325896) (Row.mul h151 9997632135)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 2404008152828302) (Row.sum (Row.mul hb.h3 235301973838080) (Row.mul hb.h5 369129170420910))) (Row.sum (Row.sum (Row.mul ht 400668025471384) (Row.mul h11 6259835090)) (Row.sum (Row.mul h7 3877144355) (Row.mul h151 21805529318077)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h0 1807426017080678) (Row.sum (Row.mul hb.h3 150194876708998) (Row.mul hb.h5 707948485293717))) (Row.sum (Row.sum (Row.mul ht 301237669513446) (Row.mul h3 37222856643358)) (Row.sum (Row.mul h11 6961082465) (Row.mul h151 540183263886)))) (by decide +kernel)
                    · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 181487231650517) (Row.sum (Row.mul hb.h11 60495743883505) (Row.mul h3 28552563484840))) (Row.sum (Row.mul h14 62756155159389) (Row.sum (Row.mul h148 4044946493686) (Row.mul h151 109094586314994)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 595003059140793) (Row.mul hb.h5 2302454988209629)) (Row.sum (Row.mul h11 3930006996) (Row.sum (Row.mul h148 96817905674957) (Row.mul h150 2475229950611)))) (by decide +kernel)
                  · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 176991150442478) (Row.sum (Row.mul hb.h4 132743362831858) (Row.mul hb.h6 44247787610619))) (Row.sum (Row.mul h14 103244837758112) (Row.sum (Row.mul h148 29498525073746) (Row.mul h150 132743362831858)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 611936087383324) (Row.mul hb.h5 2175899687514920)) (Row.sum (Row.mul h11 4041849983) (Row.sum (Row.mul h14 99573219796441) (Row.mul h148 756854536401)))) (by decide +kernel)
                · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h3 446291698153946) (Row.sum (Row.mul hb.h4 401813667278420) (Row.mul hb.h6 44478030875527))) (Row.sum (Row.mul h4 5829644823491) (Row.sum (Row.mul h14 122422541293318) (Row.mul h148 124689625391342)))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.mul hb.h5 178888741535931924480) (Row.mul h3 8394108464396370944)) (Row.sum (Row.mul h11 37859049541747) (Row.mul h14 87415565675272192))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h4 14641) (Row.mul hb.h5 5500304923007610880)) (Row.sum (Row.mul h4 100513186410290768) (Row.mul h3 1608210982564663040))) (Row.mul h14 3389528008391494656)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 4210876629298103) (Row.mul hb.h3 431564617506095)) (Row.sum (Row.mul hb.h5 790789285142238) (Row.mul ht 701812771549686))) (Row.sum (Row.sum (Row.mul h4 7152686944713) (Row.mul h11 16756954638)) (Row.mul h7 42631172452495))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 38583163622583) (Row.mul hb.h5 1239510559511681)) (Row.sum (Row.mul hb.h9 2) (Row.mul h3 56503692459707))) (Row.sum (Row.mul h11 254842560) (Row.mul h7 632878446034))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 54300000000000240) (Row.mul hb.h3 2100000000000011)) (Row.sum (Row.mul hb.h6 6700000000000028) (Row.mul hb.h7 13500000000000056))) (Row.sum (Row.mul hb.h8 2300000000000010) (Row.mul h7 100000000000000))) (by decide +kernel)
          · rcases miss5 hc h with h5 | h5 | h5 | h5
            · rcases miss42 hc h with h42 | h42 | h42 | h42
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 224349917642675748864) (Row.mul hb.h5 59204153715680550912)) (Row.sum (Row.mul ht 37391652940445949952) (Row.mul h4 1062963938702573952))) (Row.sum (Row.mul h11 2920771630537761792) (Row.mul h42 507205907979565))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 213788254364112650240) (Row.mul hb.h5 40748731532207104000)) (Row.sum (Row.mul ht 35631375727352094720) (Row.mul h4 1122700274432124928))) (Row.sum (Row.mul h5 756449103474651) (Row.mul h42 2145898397561045504))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 197314199721368649728) (Row.mul hb.h5 73465805709324886016)) (Row.sum (Row.mul ht 32885699953561436160) (Row.mul h11 4674894453377902592))) (Row.sum (Row.mul h5 707062511136458) (Row.mul h42 44146879908143792))) (by decide +kernel)
              · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h4 100049) (Row.mul hb.h5 21433387704208482304)) (Row.sum (Row.mul h3 2926258176614357504) (Row.mul h11 290687898339182592))) (Row.mul h42 3061912529172640256)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 2540801007585538) (Row.mul hb.h3 240171242512792)) (Row.sum (Row.mul hb.h5 928301242882169) (Row.mul ht 423466834597589))) (Row.sum (Row.mul h37 6193101390) (Row.mul h5 65771225693807))) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 30631340672821) (Row.mul hb.h5 928956738509728)) (Row.sum (Row.mul h37 125583574) (Row.mul h3 44268963295021))) (Row.mul h5 796103008363)) (by decide +kernel)
            · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38700000000000180) (Row.mul hb.h3 1800000000000007)) (Row.sum (Row.mul hb.h6 4800000000000020) (Row.mul hb.h7 9900000000000042))) (Row.sum (Row.mul hb.h8 1500000000000008) (Row.mul h5 100000000000000))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h1 1) (Row.mul hb.h3 38627513998191)) (Row.sum (Row.mul hb.h5 1191432180992038) (Row.mul h37 158366599))) (Row.sum (Row.mul h3 55825176495819) (Row.mul h11 1237576563133))) (by decide +kernel)
          · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 34200000000000150) (Row.mul hb.h3 2100000000000007)) (Row.sum (Row.mul hb.h6 4100000000000018) (Row.mul hb.h7 9400000000000034))) (Row.sum (Row.mul hb.h8 1000000000000007) (Row.mul h11 100000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 439724651898478) (Row.mul hb.h5 407616392127659)) (Row.sum (Row.mul hb.h6 52568818010264) (Row.mul hb.h8 73287441983079))) (Row.sum (Row.sum (Row.mul h8 36851690885404) (Row.mul h37 385409762)) (Row.mul h3 1116882200777))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 53700000000000230) (Row.mul hb.h3 2300000000000012)) (Row.sum (Row.mul hb.h6 6700000000000026) (Row.mul hb.h7 13500000000000054))) (Row.sum (Row.mul hb.h8 2200000000000009) (Row.mul h3 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 1270254287403821) (Row.mul hb.h3 156120638675331)) (Row.sum (Row.mul hb.h5 448255470136010) (Row.mul hb.h6 156120638675331))) (Row.sum (Row.sum (Row.mul hb.h7 423418095801274) (Row.mul h8 22471910112360)) (Row.mul h4 2365464222354))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38100000000000130) (Row.mul hb.h3 1700000000000006)) (Row.sum (Row.mul hb.h6 5300000000000018) (Row.mul hb.h7 10300000000000032))) (Row.sum (Row.mul ht 1200000000000004) (Row.mul h4 100000000000000))) (by decide +kernel)
    · rcases miss5 hc h with h5 | h5 | h5 | h5
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3298912424246513) (Row.mul hb.h3 294938601566630)) (Row.sum (Row.mul hb.h5 641401403806270) (Row.mul ht 549818737374421))) (Row.sum (Row.sum (Row.mul h8 8320533861429) (Row.mul h37 50711849745386)) (Row.mul h5 11665785593))) (by decide +kernel)
      · rcases miss16 hc h with h16 | h16 | h16 | h16
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 2882557508909454) (Row.mul hb.h3 297364294850110)) (Row.sum (Row.mul hb.h5 643667079012390) (Row.mul hb.h12 314391413351))) (Row.sum (Row.sum (Row.mul ht 480426251484909) (Row.mul h37 64173856668134)) (Row.mul h16 6517966184))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 3696221198156680) (Row.mul hb.h3 345069124423963)) (Row.sum (Row.mul hb.h5 80000000000000) (Row.mul hb.h9 402027649769585))) (Row.sum (Row.sum (Row.mul hb.h12 1213517665131) (Row.mul ht 80000000000000)) (Row.mul h16 80000000000000))) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 15374591957226) (Row.mul hb.h5 300643934763992)) (Row.sum (Row.mul hb.h12 10416390215) (Row.mul h5 21374432721022))) (Row.mul h16 176849373391)) (by decide +kernel)
        · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 35400000000000132) (Row.mul hb.h3 1600000000000006)) (Row.sum (Row.mul hb.h6 4400000000000015) (Row.mul hb.h7 9000000000000030))) (Row.sum (Row.mul hb.h8 1400000000000005) (Row.mul h16 100000000000000))) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h3 28391023893885) (Row.mul hb.h5 681770691378214)) (Row.sum (Row.mul hb.h6 28391023893887) (Row.mul h8 42586535840829))) (Row.mul h5 840374307259)) (by decide +kernel)
      · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 38700000000000180) (Row.mul hb.h3 1800000000000007)) (Row.sum (Row.mul hb.h6 4800000000000020) (Row.mul hb.h7 9900000000000042))) (Row.sum (Row.mul hb.h8 1500000000000008) (Row.mul h5 100000000000000))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 495255427011568) (Row.mul hb.h5 171714545690888)) (Row.sum (Row.mul hb.h6 79032887040167) (Row.mul hb.h7 86052255297023))) (Row.sum (Row.sum (Row.mul hb.h8 39516443520083) (Row.mul h8 16248537631613)) (Row.mul h37 259976602106))) (by decide +kernel)
    · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 79800000000000320) (Row.mul hb.h3 1700000000000017)) (Row.sum (Row.mul hb.h6 10500000000000032) (Row.mul hb.h7 18200000000000052))) (Row.sum (Row.sum (Row.mul hb.h8 3800000000000010) (Row.mul ht 400000000000000)) (Row.mul h37 100000000000000))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 21000000000000108) (Row.mul hb.h3 1916666666666671)) (Row.sum (Row.mul hb.h5 1666666666666667) (Row.mul hb.h6 2416666666666679))) (Row.sum (Row.sum (Row.mul hb.h7 6500000000000026) (Row.mul hb.h8 250000000000004)) (Row.mul h8 1736111111111))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 30300000000000180) (Row.mul hb.h3 2500000000000008)) (Row.sum (Row.mul hb.h5 700000000000000) (Row.mul hb.h6 3500000000000022))) (Row.sum (Row.sum (Row.mul hb.h7 9100000000000042) (Row.mul hb.h8 500000000000007)) (Row.mul h8 100000000000000))) (by decide +kernel)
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
  rcases miss5 hc h with h5 | h5 | h5 | h5
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 8884802472205905) (Row.mul hb.h5 1387546178840101)) (Row.sum (Row.mul hb.h6 217131157442743) (Row.mul hb.h12 846214659815))) (Row.sum (Row.mul ht 4442401236102956) (Row.mul h5 44509725375))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 11116190476190414) (Row.mul hb.h5 800000000000000)) (Row.sum (Row.mul hb.h6 807619047619041) (Row.mul hb.h12 6984126984127))) (Row.sum (Row.mul ht 5558095238095219) (Row.mul h5 80000000000000))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 26803234501347724) (Row.mul hb.h5 2095238095238095)) (Row.sum (Row.mul hb.h6 2397124887690925) (Row.mul hb.h7 4643306379155443))) (Row.sum (Row.sum (Row.mul hb.h11 2095238095238098) (Row.mul ht 4341419586702610)) (Row.mul h5 1796945193172))) (by decide +kernel)
  · exact Row.reject hx (Row.sum (Row.sum (Row.sum (Row.mul hb.h0 20099999999999996) (Row.mul hb.h6 3299999999999999)) (Row.sum (Row.mul hb.h7 5100000000000011) (Row.mul hb.h11 299999999999998))) (Row.sum (Row.mul ht 2100000000000006) (Row.mul h5 100000000000000))) (by decide +kernel)
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
