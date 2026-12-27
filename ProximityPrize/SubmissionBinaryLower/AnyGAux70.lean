import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.ProbePrices72
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Pay73J
namespace ProximityPrize.SubmissionBinaryLower.Pay73J10
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 8000
private abbrev _R:=FQ.R
def AfT:_R:=.le (.sub xv5 xv4) (.mul (2) (.k 127))
def AfU:_R:=.le (.mul (4) (.add (.sub xv0 xv5) xv1)) (.neg (.k 1024))
def AfV:_R:=.le (.sub xv5 xv4) (.mul (2) (.k 31))
def AfW:_R:=.le (.mul (4) (.add (.sub xv0 xv5) xv1)) (.neg (.k 256))
def AfX:_R:=.le (.add xv2 xv3) xk1
def AfY:_R:=.le (.sub xv4 xv5) (.mul (2) (.k 340))
def AfZ:_R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv0))) (.add (.mul (3) (.sub xv1 xv2)) xv5)
def Af0:_R:=.le xv6 (.k 852)
def Af1:_R:=.eq (.mul (4) (.add (.sub xv6 xv3) xv7)) (.mul (6) (.k 1024))
def Af2:_R:=.le (.mul (4) (.add (.k 344) xk1)) (.sub xv0 (.mul (2) xv1))
def Af3:_R:=.le xv0 (.k 1379)
def Af4:_R:=.le xk2 (.sub (.add (.mul (3) xv1) xv0) (.mul (2) xv2))
def Af5:_R:=.le (.sub xv3 xv4) (.mul (2) (.k 127))
def Af6:_R:=.le (.mul (4) (.add (.sub xv0 xv3) xv1)) (.neg (.k 1024))
def Af7:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11345852942002396697302025785083904) (.sub xv0 xv1)) (.mul (7032060545561001744913655040103424) xv1)) (.mul (-11498592923003440257242857388360704) xv2)) (.mul (3183593467695078592076317240282480) xv3)) (.mul (6594029999350651833112608220957328) (.sub xv4 xv5))) (.mul (-9777623467045730425188925461239808) xv6)) (.mul (-105605463219297512090715010682512) (.sub xv7 xv5))) (.mul (17833074149581124610016717050437706) xv8)) (.mul (299457717765728556337247263119360) xv9)) (.mul (447147467675479896865442168179200) xv10)) (.mul (888198827067544653508296506682154) xv11)) (.mul (463602114942103367450702487840490) xv12)) (.mul (619278437858085287103533266842680) xv13)) (.mul (8800456458839780721563216007820) xv14)) (.mul (134460194604729683202381619919737) xv15)) xk0
def Af8:_R:=.le (.mul (-4) (.k 1024)) xv15
def Af9:_R:=.le (.sub xv0 (.mul (2) xv1)) (.mul (4) xk2)
def Aga:_R:=.le (.mul (-6) (.k 1024)) xv15
def Agb:_R:=.eq xv3 (.sub xv5 xv4)
def Agc:_R:=.le xv3 (.k 169)
def Agd:_R:=.le xv6 (.mul (3) (.k 1024))
def Age:_R:=.le (.sub (.mul (4) xv7) (.mul (2) (.add xv5 xv1))) xv6
def Agf:_R:=.le (.add (.k 1371) xk1) xv0
def Agg:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 685))
def Agh:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1274143165875716241897211328318789488698981726208) (.sub xv0 xv1)) (.mul (1274143165875716241897211328318789488698981726208) xv1)) (.mul (-4265196694009186284983336380302011823406233903104) xv2)) (.mul (656428261200798310581081821796721962334426317840) xv3)) (.mul (1476170085803794831910586368354283949368690633712) (.sub xv4 xv5))) (.mul (-2132598347004593142491668190151005911703116951552) xv6)) (.mul (-6423320897115200384140037985431215980367356912) (.sub xv7 xv5))) (.mul (297988373568568793144666034815220549097436543261) xv8)) (.mul (73487338245333981576322316518442636669416163840) xv9)) (.mul (132277208841601166837380169733196746004949094912) xv10)) (.mul (201333377192061601663721145148560655875524220986) xv11)) (.mul (100134730036994817465331099099059557805747547540) xv12)) (.mul (141174735077675552266931344473663668688930731482) xv13)) (.mul (2471924035835413150601515722017928824769133466) xv14)) (.mul (30079321057193024698394900337448493593296744752) xv15)) xk0
def Agi:_R:=.le (.mul (4) (.add (.sub xv0 xv3) xv1)) (.neg (.k 256))
def Agj:_R:=.le (.sub xv1 xv2) (.mul (2) (.k 32))
def Agk:_R:=.le xv0 (.add xv3 xv4)
def Agl:_R:=.eq xv2 xk0
def Agm:_R:=.le (.mul (4) (.add (.sub xv3 xv1) xv4)) (.neg (.k 256))
def Agn:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (6158175166527164904701601945538541568) (.sub xv0 xv1)) (.mul (-235676789234520096494447436333004107776) xv2)) (.mul (-2488442724890581216945764709466456696) xv3)) (.mul (120326837342150629464169482875968510584) (.sub xv4 xv5))) (.mul (-117838394617260048247223718166502053888) xv6)) (.mul (-8646617891417746121647366655004998264) (.sub xv7 xv5))) (.mul (334051747177041949322399329332628364340) xv8)) (.mul (5584010972536644167126105811048175616) xv9)) (.mul (8351667573750300651123201859838041728) xv10)) (.mul (6562826903944971392215716642412581232) xv11)) (.mul (3927375259594416398332891687184303393) xv12)) (.mul (3015318746645052780319536891072534823) xv13)) xk0
def Ago:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (157342055800228050187422318592) (.sub xv0 xv1)) (.mul (157342055800228050187422318592) xv1)) (.mul (-302225529968836953971723091968) xv2)) (.mul (-13062379834254186821135335824) xv3)) (.mul (242846172718786688900708041104) (.sub xv4 xv5))) (.mul (-229783792884532502079572705280) xv6)) (.mul (-13062379834254186821135335824) (.sub xv7 xv5))) (.mul (10577876933961377272133276743) xv8)) (.mul (11667518102208095012941873152) xv9)) (.mul (17383253126266684910900391936) xv10)) (.mul (13129607050469806478058302328) xv11)) (.mul (8529079978857113355537686198) xv12)) (.mul (5900654049915956050569720834) xv13)) xk0
def Agp:_R:=.le xv14 (.k 343)
def Agq:_R:=.le (.add (.k 343) xk1) xv14
def Agr:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (157342055800228050187422318592) (.sub xv0 xv1)) (.mul (157342055800228050187422318592) xv1)) (.mul (-302225529968836953971723091968) xv2)) (.mul (-13062379834254186821135335824) xv3)) (.mul (242846172718786688900708041104) (.sub xv4 xv5))) (.mul (-229783792884532502079572705280) xv6)) (.mul (-13062379834254186821135335824) (.sub xv7 xv5))) (.mul (10577876933961377272133276743) xv8)) (.mul (-5614472067418659020800000) xv6)) (.mul (11667518102208095012941873152) xv9)) (.mul (17383253126266684910900391936) xv10)) (.mul (-131211549104811292095439555412) xv11)) (.mul (13129607050469806478058302328) xv12)) (.mul (8529079978857113355537686198) xv13)) (.mul (5900654049915956050569720834) xv14)) xk0
def Ags:_R:=.le xv9 (.k 40920)
def Agt:_R:=.le (.mul (1024) (.add (.neg (.k 49)) xk1)) (.mul (4) (.add (.sub xv1 xv4) xv2))
def Agu:_R:=.le xv2 (.neg (.k 10247))
def Agv:_R:=.le xv5 (.k 40920)
def Agw:_R:=.le xv7 (.neg (.k 10248))
def Agx:_R:=.le (.add (.k 40920) xk1) xv9
def Agy:_R:=.le (.add (.neg (.k 10248)) xk1) xv7
def Agz:_R:=.le xv7 (.neg (.k 10247))
def AgA:_R:=.le (.add (.k 40913) xk1) xv9
def AgB:_R:=.le (.add (.neg (.k 10247)) xk1) xv7
def AgC:_R:=.le (.sub xv8 xv5) (.mul (2) (.k 357))
def AgD:_R:=.eq (.mul (4) (.add (.sub xv3 xv8) xv4)) (.mul (5) (.k 1024))
def AgE:_R:=.le (.mul (2) (.add (.k 357) xk1)) (.sub xv4 xv6)
def AgF:_R:=.eq xv1 (.sub (.add (.mul (2) xv3) xv2) xv4)
def AgG:_R:=.le (.sub xv4 xv5) (.mul (2) (.k 358))
def AgH:_R:=.eq (.mul (4) (.add (.sub xv0 xv4) xv1)) (.mul (5) (.k 1024))
def AgI:_R:=.le xv9 (.k 1295)
def AgJ:_R:=.le xv10 (.k 1379)
def AgK:_R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv3))) (.add (.mul (3) (.sub xv5 xv0)) xv2)
def AgL:_R:=.le (.mul (2) (.add (.k 340) xk1)) (.sub xv4 xv2)
def AgM:_R:=.le (.mul (2) (.add (.k 340) xk1)) (.sub xv1 xv2)
def AgN:_R:=.le (.add xv3 xv4) xv2
def AgO:_R:=.le xv1 (.k 682)
def AgP:_R:=.le (.add (.k 1379) xk1) xv10
def AgQ:_R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 345))
def AgR:_R:=.le xv1 (.k 1383)
def AgS:_R:=.le (.mul (4) (.add (.k 345) xk1)) (.sub xv1 (.mul (2) xv0))
def AgT:_R:=.le (.add (.k 1383) xk1) xv10
def AgU:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.k 1024))
def AgV:_R:=.le xv3 (.k 255)
def AgW:_R:=.le (.add (.k 255) xk1) xv3
def AgX:_R:=.le (.sub (.mul (2) xv0) (.mul (2) xv2)) xv3
def AgY:_R:=.le (.add (.add (.sub (.mul (8) xv4) (.mul (4) xv0)) xv3) xv5) (.sub (.add (.k 34) (.mul (31) xv2)) xk1)
def AgZ:_R:=.le (.add (.sub (.mul (4) xv7) (.mul (3) xv2)) xv6) (.sub (.mul (2) xv4) xv0)
def Ag0:_R:=.eq (.mul (4) (.add (.sub xv4 xv1) xv0)) (.k 1024)
def Ag1:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 1024))
def Ag2:_R:=.le (.add (.mul (-6) (.k 1024)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def Ag3:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11345852942002396697302025785083904) (.sub xv0 xv1)) (.mul (7032060545561001744913655040103424) xv1)) (.mul (-11498592923003440257242857388360704) xv2)) (.mul (3183593467695078592076317240282480) xv3)) (.mul (6594029999350651833112608220957328) (.sub xv4 xv5))) (.mul (-9777623467045730425188925461239808) xv6)) (.mul (-105605463219297512090715010682512) (.sub xv7 xv5))) (.mul (17833074149581124610016717050437706) xv8)) (.mul (-71433899282840217907056640) xv6)) (.mul (299457717765728556337247263119360) xv9)) (.mul (447147467675479896865442168179200) xv10)) (.mul (-5808350800473412938374804344456575) xv11)) (.mul (888198827067544653508296506682154) xv12)) (.mul (463602114942103367450702487840490) xv13)) (.mul (619278437858085287103533266842680) xv14)) (.mul (8800456458839780721563216007820) xv15)) (.mul (134460194604729683202381619919737) xv16)) xk0
def Ag4:_R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def Ag5:_R:=.le (.add (.mul (-6) (.k 1024)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def Ag6:_R:=.le (.mul (-12) (.k 1024)) xv15
def Ag7:_R:=.le (.mul (-6) (.k 1024)) xv16
def Ag8:_R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 1024))) xv15
def Ag9:_R:=.le xv18 (.k 1024)
def Aha:_R:=.le (.neg (.k 1024)) xv14
def Ahb:_R:=.le (.mul (-5) (.k 1024)) xv15
def Ahc:_R:=.le (.mul (-2) (.k 1024)) xv16
def Ahd:_R:=.le (.sub xv18 (.k 1024)) xv13
def Ahe:_R:=.le xv17 (.k 1024)
def Ahf:_R:=.le (.sub xv17 (.k 1024)) xv13
def Ahg:_R:=.le (.mul (2) (.k 1024)) xv15
def Ahh:_R:=.le xv18 (.mul (2) (.k 1024))
def Ahi:_R:=.le (.mul (0) (.k 1024)) xv16
def Ahj:_R:=.le (.sub xv18 (.mul (2) (.k 1024))) xv14
def Ahk:_R:=.le xv17 (.mul (2) (.k 1024))
def Ahl:_R:=.le (.sub xv17 (.mul (2) (.k 1024))) xv14
def Ahm:_R:=.le xv18 (.mul (3) (.k 1024))
def Ahn:_R:=.le (.mul (3) (.k 1024)) xv16
def Aho:_R:=.le (.mul (9) (.k 1024)) xv15
def Ahp:_R:=.le xv17 (.mul (3) (.k 1024))
def Ahq:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 255))
def Ahr:_R:=.le (.k 1024) xv14
def Ahs:_R:=.le xv0 (.k 169)
def Aht:_R:=.le xv5 (.mul (3) (.k 1024))
def Ahu:_R:=.le (.add (.sub (.mul (4) xv4) (.mul (3) xv3)) xv6) (.sub (.mul (2) xv0) xv2)
def Ahv:_R:=.le (.sub (.mul (4) xv7) (.mul (2) (.add xv1 xv3))) xv5
def Ahw:_R:=.le xv4 (.k 511)
def Ahx:_R:=.le (.add (.k 169) xk1) xv3
def Ahy:_R:=.le xv10 xk2
def Ahz:_R:=.le (.add xk2 xk1) xv10
def AhA:_R:=.le (.add xk2 xk1) xv0
def AhB:_R:=.le (.add xk3 xk1) xv17
def AhC:_R:=.le (.sub xv17 xv19) xv17
def AhD:_R:=.le (.mul (2) (.add xk2 xk1)) (.sub xv17 xv19)
def AhE:_R:=.le (.mul (2) (.add xk2 xk1)) (.sub xv0 xv1)
def AhF:_R:=.le (.mul (15) (.k 1024)) xv16
def AhG:_R:=.le (.mul (3) (.k 1024)) xv14
def AhH:_R:=.le xv17 (.sub (.mul (4) xv11) (.k 1024))
def AhI:_R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) xv19)) xv15
def AhJ:_R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) xv18)) xv16
def AhK:_R:=.le (.mul (4) (.sub (.sub (.add xv18 (.mul (2) xv11)) xv7) xv4)) xv19
def AhL:_R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) xv17)) xv15
def AhM:_R:=.le (.sub xv19 (.k 1024)) xv13
def AhN:_R:=.le (.sub xv19 (.mul (2) (.k 1024))) xv14
def AhO:_R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) xv19)) xv16
def AhP:_R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) xv17)) xv16
def AhQ:_R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) xv18)) xv15
def AhR:_R:=.le (.mul (-9) (.k 1024)) xv15
def AhS:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 460))
def AhT:_R:=.le (.mul (2) (.add (.k 460) xk1)) (.sub xv4 xv6)
def AhU:_R:=.le (.mul (-3) (.k 1024)) xv15
def AhV:_R:=.le (.mul (0) (.k 1024)) xv15
def AhW:_R:=.le xv17 xk0
def AhX:_R:=.le (.add xk0 xk1) xv17
def AhY:_R:=.le xk2 (.sub (.add (.mul (3) xv3) xv2) (.mul (2) xv1))
def AhZ:_R:=.le (.mul (-8) (.k 1024)) xv15
def Ah0:_R:=.le (.mul (-4) (.k 1024)) xv16
def Ah1:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1141665067253812704673374555884482717559751072) (.sub xv0 xv1)) (.mul (1141665067253812704673374555884482717559751072) xv1)) (.mul (-1183505341049283811400198831726836908552484464) xv2)) (.mul (221902214951127286386605159169664068267676904) xv3)) (.mul (684699094288881606645186840745916167082472880) (.sub xv4 xv5))) (.mul (-906601291563731821971301487830868589019429784) xv6)) (.mul (-281935195915677535066940426940126317567740696) (.sub xv7 xv5))) (.mul (-8838138535530245256042355823165360000) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (2041060710323006637727020763986589061205472729) xv11)) (.mul (16794580362226827381784852870326346194513920) xv12)) (.mul (113378360492500000937006308010083659072179154) xv10)) (.mul (1106202539549807730552057539877922482213) xv13)) (.mul (36800059942528572806479051438527386227501831) xv14)) (.mul (16255770338180914873776732405699724880277514) xv15)) xk0
def Ah2:_R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) xv8
def Ah3:_R:=.le (.k 2048) xv8
def Ah4:_R:=.le (.sub xv8 xv9) xv8
def Ah5:_R:=.le (.mul (3) xv16) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Ah6:_R:=.le (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv15
def Ah7:_R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg xv16)
def Ah8:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1141665067253812704673374555884482717559751072) (.sub xv0 xv1)) (.mul (1141665067253812704673374555884482717559751072) xv1)) (.mul (-1183505341049283811400198831726836908552484464) xv2)) (.mul (221902214951127286386605159169664068267676904) xv3)) (.mul (684699094288881606645186840745916167082472880) (.sub xv4 xv5))) (.mul (-906601291563731821971301487830868589019429784) xv6)) (.mul (-281935195915677535066940426940126317567740696) (.sub xv7 xv5))) (.mul (-8838138535530245256042355823165360000) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (2041060710323006637727020763986589061205472729) xv11)) (.mul (-44185327816960285122994445176656718704148480) xv6)) (.mul (16794580362226827381784852870326346194513920) xv12)) (.mul (113378360492500000937006308010083659072179154) xv10)) (.mul (-256684962814274026375129742065605279881502211) xv13)) (.mul (1106202539549807730552057539877922482213) xv14)) (.mul (36800059942528572806479051438527386227501831) xv15)) (.mul (16255770338180914873776732405699724880277514) xv16)) xk0
def Ah9:_R:=.le (.add (.mul (-12) xv17) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def Aia:_R:=.le (.add xv17 xv6) xv4
def Aib:_R:=.le (.mul (-12) xv17) xv16
def Aic:_R:=.le (.sub xv13 xv17) xv11
def Aid:_R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) xv17)) xv16
def Aie:_R:=.le (.mul (-4) xv17) xv16
def Aif:_R:=.le (.mul (5) xv17) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Aig:_R:=.le (.mul (7) xv17) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Aih:_R:=.le (.mul (4) (.sub (.sub (.add xv8 (.mul (2) xv13)) xv7) xv4)) xv17
def Aii:_R:=.le xv17 xv18
def Aij:_R:=.le (.mul (-5) xv18) xv16
def Aik:_R:=.le (.sub xv17 xv18) xv14
def Ail:_R:=.le (.k 2048) xv18
def Aim:_R:=.le (.sub (.mul (4) xv13) (.mul (2) (.add xv4 xv0))) xv17
def Ain:_R:=.le (.mul (2) xv18) xv16
def Aio:_R:=.le xv17 (.mul (2) xv18)
def Aip:_R:=.le (.sub xv17 (.mul (2) xv18)) xv15
def Aiq:_R:=.le (.mul (2) xv18) xv14
def Air:_R:=.le xv17 (.mul (3) xv18)
def Ais:_R:=.le (.mul (9) xv18) xv16
def Ait:_R:=.le (.mul (3) xv18) xv15
def Aiu:_R:=.le (.mul (4) xv18) xv14
def Aiv:_R:=.le xv17 (.sub (.mul (4) xv13) xv18)
def Aiw:_R:=.le (.mul (3) xv17) xv15
def Aix:_R:=.le (.mul (4) xv17) xv14
def Aiy:_R:=.le (.mul (9) xv17) xv16
def Aiz:_R:=.le (.sub xv8 xv9) (.mul (2) xk1)
def AiA:_R:=.le (.add (.mul (-3) xv18) (.mul (3) xv17)) xv16
def AiB:_R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv1)) (.mul (0) xv8)
def AiC:_R:=.le xv8 xv2
def AiD:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv5)) (.mul (1) xv6)
def AiE:_R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv2)) xv7) (.sub (.mul (2) xv3) xv5)
def AiF:_R:=.eq xv5 (.sub (.add (.mul (2) xv8) xv1) xv4)
def AiG:_R:=.le xv6 xv8
def AiH:_R:=.le (.mul (-9) xv17) xv16
def AiI:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) xv17)
def AiJ:_R:=.le xv4 (.k 1843)
def AiK:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) xv17)
def AiL:_R:=.le (.add (.k 1843) xk1) xv0
def AiM:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 921))
def AiN:_R:=.le (.mul (2) (.add (.k 921) xk1)) (.sub xv4 xv6)
def AiO:_R:=.le xv7 (.k 2254)
def AiP:_R:=.le xv4 (.k 1845)
def AiQ:_R:=.le (.add (.k 2254) xk1) xv7
def AiR:_R:=.le (.add (.k 1845) xk1) xv0
def AiS:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 922))
def AiT:_R:=.le (.mul (2) (.add (.k 922) xk1)) (.sub xv4 xv6)
def AiU:_R:=.le xv4 (.k 1638)
def AiV:_R:=.le xv3 (.k 1229)
def AiW:_R:=.le (.add (.k 1638) xk1) xv4
def AiX:_R:=.le (.add (.k 1229) xk1) xv3
def AiY:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 819))
def AiZ:_R:=.le (.mul (2) (.add (.k 819) xk1)) (.sub xv4 xv6)
def Ai0:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 716))
def Ai1:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) xv17)
def Ai2:_R:=.le (.mul (2) (.add (.k 716) xk1)) (.sub xv4 xv6)
def Ai3:_R:=.le xv7 (.k 2664)
def Ai4:_R:=.le xv3 (.k 1332)
def Ai5:_R:=.le (.add (.k 2664) xk1) xv0
def Ai6:_R:=.le xv4 xv1
def Ai7:_R:=.eq (.mul (4) (.add (.sub xv5 xv3) xv0)) (.mul (5) xv4)
def Ai8:_R:=.le (.add (.k 1332) xk1) xv5
def Ai9:_R:=.le xv3 (.k 1435)
def Aja:_R:=.le (.add (.k 1435) xk1) xv0
def Ajb:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 717))
def Ajc:_R:=.le (.mul (2) (.add (.k 717) xk1)) (.sub xv4 xv6)
def Ajd:_R:=.le xv3 (.k 1334)
def Aje:_R:=.le xv4 (.k 1437)
def Ajf:_R:=.le (.add (.k 1334) xk1) xv3
def Ajg:_R:=.le (.add (.k 1437) xk1) xv0
def Ajh:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 718))
def Aji:_R:=.le (.mul (2) (.add (.k 718) xk1)) (.sub xv4 xv6)
def Ajj:_R:=.le xv3 (.k 1336)
def Ajk:_R:=.le (.add (.k 1336) xk1) xv3
def Ajl:_R:=.le xv4 (.k 1439)
def Ajm:_R:=.le (.add (.k 1439) xk1) xv0
def Ajn:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 719))
def Ajo:_R:=.le (.mul (2) (.add (.k 719) xk1)) (.sub xv4 xv6)
def Ajp:_R:=.le xv7 (.k 2675)
def Ajq:_R:=.le xv3 (.k 1338)
def Ajr:_R:=.le (.add (.k 2675) xk1) xv7
def Ajs:_R:=.le (.sub xv3 xv4) (.mul (2) (.k 720))
def Ajt:_R:=.le (.add (.k 1338) xk1) xv5
def Aju:_R:=.eq (.mul (4) (.add (.sub xv5 xv3) xv0)) (.mul (5) xv6)
def Ajv:_R:=.le (.add (.k 2675) xk1) xv0
def Ajw:_R:=.le xv6 xv1
def Ajx:_R:=.le (.mul (2) (.add (.k 720) xk1)) (.sub xv4 xv6)
def Ajy:_R:=.le xv7 (.k 2679)
def Ajz:_R:=.le (.add (.k 2679) xk1) xv7
def AjA:_R:=.le xv3 (.k 1340)
def AjB:_R:=.le (.sub xv3 xv4) (.mul (2) (.k 721))
def AjC:_R:=.le (.add (.k 1340) xk1) xv5
def AjD:_R:=.le (.add (.k 2679) xk1) xv0
def AjE:_R:=.le (.mul (2) (.add (.k 721) xk1)) (.sub xv4 xv6)
def AjF:_R:=.le xv10 (.k 1519)
def AjG:_R:=.le (.mul (-8) xv17) xv16
def AjH:_R:=.le (.add (.k 1519) xk1) xv10
def AjI:_R:=.le (.sub xv1 xv0) (.mul (2) (.k 682))
def AjJ:_R:=.le (.add (.k 1365) xk1) xv1
def AjK:_R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 380))
def AjL:_R:=.le xv7 (.k 2739)
def AjM:_R:=.le (.mul (4) (.add (.k 380) xk1)) (.sub xv10 (.mul (2) xv5))
def AjN:_R:=.le xv0 (.k 1369)
def AjO:_R:=.le (.add (.k 2739) xk1) xv4
def AjP:_R:=.eq xv4 (.sub (.add (.mul (2) xv5) xv1) xv0)
def AjQ:_R:=.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv5))) (.add (.mul (3) (.sub xv1 xv2)) xv6)
def AjR:_R:=.le (.add xv2 xv3) xv6
def AjS:_R:=.le (.add (.k 1369) xk1) xv1
def AjT:_R:=.le (.sub xv1 xv0) (.mul (2) (.k 684))
def AjU:_R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 381))
def AjV:_R:=.le (.mul (2) (.add (.k 684) xk1)) (.sub xv4 xv6)
def AjW:_R:=.le (.mul (4) (.add (.k 381) xk1)) (.sub xv10 (.mul (2) xv5))
def AjX:_R:=.le xv7 (.k 2746)
def AjY:_R:=.le xv10 (.k 1528)
def AjZ:_R:=.le (.add (.k 2746) xk1) xv7
def Aj0:_R:=.le (.add (.k 1528) xk1) xv10
def Aj1:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 686))
def Aj2:_R:=.le xv10 (.k 1530)
def Aj3:_R:=.le (.mul (2) (.add (.k 686) xk1)) (.sub xv4 xv6)
def Aj4:_R:=.le (.add (.k 1530) xk1) xv10
def Aj5:_R:=.le xv4 (.k 1375)
def Aj6:_R:=.le (.add (.k 1375) xk1) xv1
def Aj7:_R:=.le (.sub xv1 xv0) (.mul (2) (.k 687))
def Aj8:_R:=.le (.mul (2) (.add (.k 687) xk1)) (.sub xv4 xv6)
def Aj9:_R:=.le xv3 (.k 2237)
def Aka:_R:=.le xv13 (.k 2066)
def Akb:_R:=.le (.add (.k 2237) xk1) xv3
def Akc:_R:=.le (.add (.k 2066) xk1) xv13
def Akd:_R:=.le xv10 (.k 1533)
def Ake:_R:=.le (.add (.k 1533) xk1) xv10
def Akf:_R:=.eq xv13 xv17
def Akg:_R:=.le xv12 (.k 17013)
def Akh:_R:=.le xv3 (.k 2218)
def Aki:_R:=.le (.add (.k 17013) xk1) xv12
def Akj:_R:=.le (.add (.k 2218) xk1) xv3
def Akk:_R:=.le xk0 (.sub (.add (.sub (.mul (2) xv2) xv3) xv1) xv0)
def Akl:_R:=.le xv2 (.k 1365)
def Akm:_R:=.le (.add (.k 2731) xk1) xv3
def Akn:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 682))
def Ako:_R:=.le (.add (.k 1365) xk1) xv0
def Akp:_R:=.le xv12 (.k 17038)
def Akq:_R:=.le xv3 (.k 2221)
def Akr:_R:=.le (.add (.k 17038) xk1) xv12
def Aks:_R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (7) xv3)
def Akt:_R:=.le xv1 (.k 1367)
def Aku:_R:=.eq xv2 (.sub (.add (.mul (2) xv4) xv5) xv1)
def Akv:_R:=.le (.add (.k 2221) xk1) xv0
def Akw:_R:=.le (.add (.k 2731) xk1) xv2
def Akx:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 683))
def Aky:_R:=.le (.add (.k 1367) xk1) xv0
def Akz:_R:=.le xv3 (.k 2224)
def AkA:_R:=.le (.add (.k 2224) xk1) xv3
def AkB:_R:=.le xv13 (.k 2054)
def AkC:_R:=.le (.mul (7) xv0) (.mul (4) (.add (.sub xv1 xv2) xv3))
def AkD:_R:=.eq xv3 (.sub (.add (.mul (2) xv4) xv5) xv2)
def AkE:_R:=.eq xv4 xv0
def AkF:_R:=.le xk0 (.sub (.add (.sub (.mul (2) xv2) xv3) xv6) xv5)
def AkG:_R:=.le (.add (.k 2054) xk1) xv4
def AkH:_R:=.le xv1 (.k 2225)
def AkI:_R:=.le (.sub xv1 xv5) (.mul (2) (.k 684))
def AkJ:_R:=.le (.add (.k 2054) xk1) xv6
def AkK:_R:=.le xv3 xv6
def AkL:_R:=.le (.add (.k 2225) xk1) xv0
def AkM:_R:=.eq xv2 (.sub (.add (.mul (2) xv6) xv4) xv1)
def AkN:_R:=.le xv12 (.k 17088)
def AkO:_R:=.le xv3 (.k 2227)
def AkP:_R:=.le (.add (.k 17088) xk1) xv12
def AkQ:_R:=.le (.add (.k 2227) xk1) xv3
def AkR:_R:=.le xv12 (.k 17090)
def AkS:_R:=.le xv7 (.k 2743)
def AkT:_R:=.le xk0 (.sub (.add (.sub (.mul (2) xv2) xv3) xv0) xv1)
def AkU:_R:=.le xv2 (.k 1371)
def AkV:_R:=.le (.add (.k 2743) xk1) xv3
def AkW:_R:=.le (.mul (2) (.add (.k 685) xk1)) (.sub xv4 xv6)
def AkX:_R:=.eq xv1 xv6
def AkY:_R:=.le xv7 (.k 2218)
def AkZ:_R:=.le (.mul (7) xv6) (.mul (4) (.add (.sub xv7 xv0) xv8))
def Ak0:_R:=.eq xv8 (.sub (.add (.mul (2) xv1) xv2) xv0)
def Ak1:_R:=.le xv1 (.k 1365)
def Ak2:_R:=.eq xv2 (.sub (.add (.mul (2) xv3) xv0) xv1)
def Ak3:_R:=.eq (.mul (4) (.add (.sub xv5 xv1) xv2)) (.mul (7) xv4)
def Ak4:_R:=.le xv4 xv3
def Ak5:_R:=.le (.add (.k 2218) xk1) xv5
def Ak6:_R:=.le xv7 (.k 2733)
def Ak7:_R:=.le (.add (.k 2733) xk1) xv7
def Ak8:_R:=.le xv13 (.k 2050)
def Ak9:_R:=.le xv2 (.sub (.add (.mul (2) xv1) xv0) (.mul (4) xv3))
def Ala:_R:=.le (.add (.k 2050) xk1) xv4
def Alb:_R:=.le xk2 (.sub (.add (.mul (3) xv6) xv3) (.mul (2) xv0))
def Alc:_R:=.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv4))) (.add (.mul (3) (.sub xv5 xv0)) xv6)
def Ald:_R:=.le xv7 (.k 2737)
def Ale:_R:=.le (.add (.k 2737) xk1) xv7
def Alf:_R:=.le xv13 (.k 2053)
def Alg:_R:=.eq xv5 xv0
def Alh:_R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv5))) (.add (.mul (3) (.sub xv7 xv4)) xv8)
def Ali:_R:=.le xk2 (.sub (.add (.mul (3) xv8) xv6) (.mul (2) xv4))
def Alj:_R:=.le (.add (.k 2053) xk1) xv5
def Alk:_R:=.eq xv3 (.sub (.add (.mul (2) xv5) xv7) xv2)
def All:_R:=.le (.add (.k 2053) xk1) xv4
def Alm:_R:=.le (.sub xv1 xv6) (.mul (2) (.k 684))
def Aln:_R:=.le xv7 (.k 2741)
def Alo:_R:=.le xv13 (.k 2056)
def Alp:_R:=.le (.add (.k 2741) xk1) xv7
def Alq:_R:=.le xv1 (.k 1371)
def Alr:_R:=.le (.add (.k 2056) xk1) xv2
def Als:_R:=.le xv3 (.sub (.add (.mul (2) xv1) xv0) (.mul (4) xv4))
def Alt:_R:=.le xk2 (.sub (.add (.mul (3) xv6) xv4) (.mul (2) xv0))
def Alu:_R:=.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv2))) (.add (.mul (3) (.sub xv5 xv0)) xv6)
def Alv:_R:=.eq xv3 (.sub (.add (.mul (2) xv2) xv5) xv1)
def Alw:_R:=.le xv7 (.k 2745)
def Alx:_R:=.le (.add (.k 2745) xk1) xv7
def Aly:_R:=.le (.mul (8) xv17) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Alz:_R:=.eq xv13 (.mul (2) xv17)
def AlA:_R:=.eq xv13 (.mul (3) xv17)
def AlB:_R:=.le (.mul (4) xv17) xv11
def AlC:_R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.k 256)
def AlD:_R:=.eq (.mul (4) (.add (.sub xv5 xv1) xv0)) (.k 256)
def AlE:_R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def AlF:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1274143165875716241897211328318789488698981726208) (.sub xv0 xv1)) (.mul (1274143165875716241897211328318789488698981726208) xv1)) (.mul (-4265196694009186284983336380302011823406233903104) xv2)) (.mul (656428261200798310581081821796721962334426317840) xv3)) (.mul (1476170085803794831910586368354283949368690633712) (.sub xv4 xv5))) (.mul (-2132598347004593142491668190151005911703116951552) xv6)) (.mul (-6423320897115200384140037985431215980367356912) (.sub xv7 xv5))) (.mul (297988373568568793144666034815220549097436543261) xv8)) (.mul (5269161013738823471952116864054944071459153255936) xv6)) (.mul (73487338245333981576322316518442636669416163840) xv9)) (.mul (132277208841601166837380169733196746004949094912) xv10)) (.mul (-1297500257561420015493455576377118000612155757080) xv11)) (.mul (201333377192061601663721145148560655875524220986) xv12)) (.mul (100134730036994817465331099099059557805747547540) xv13)) (.mul (141174735077675552266931344473663668688930731482) xv14)) (.mul (2471924035835413150601515722017928824769133466) xv15)) (.mul (30079321057193024698394900337448493593296744752) xv16)) xk0
def AlG:_R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def AlH:_R:=.le (.mul (-6) (.k 256)) xv16
def AlI:_R:=.le xv18 (.k 256)
def AlJ:_R:=.le (.mul (-2) (.k 256)) xv16
def AlK:_R:=.le xv18 (.mul (2) (.k 256))
def AlL:_R:=.le (.mul (0) (.k 256)) xv16
def AlM:_R:=.le (.sub xv18 (.mul (2) (.k 256))) xv14
def AlN:_R:=.le xv18 (.mul (3) (.k 256))
def AlO:_R:=.le (.mul (3) (.k 256)) xv16
def AlP:_R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (18) xv10)) (.mul (10) xv5)) xv9
def AlQ:_R:=.le (.mul (15) (.k 256)) xv16
def AlR:_R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) xv19)) xv15
def AlS:_R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv18)) xv16
def AlT:_R:=.le (.sub xv19 (.k 256)) xv13
def AlU:_R:=.le (.sub xv19 (.mul (2) (.k 256))) xv14
def AlV:_R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv19)) xv16
def AlW:_R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv17)) xv16
def AlX:_R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) xv18)) xv15
def AlY:_R:=.le xv17 (.sub (.mul (4) xv11) (.k 256))
def AlZ:_R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv1)) (.mul (0) (.k 256))
def Al0:_R:=.le (.k 256) xv2
def Al1:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv5)) (.mul (1) (.k 256))
def Al2:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 114))
def Al3:_R:=.eq (.mul (4) (.add (.sub xv8 xv0) xv2)) (.mul (3) (.k 256))
def Al4:_R:=.le (.mul (2) (.add (.k 114) xk1)) (.sub xv0 xv1)
def Al5:_R:=.le xv0 (.k 230)
def Al6:_R:=.le (.add xv6 xv5) xv1
def Al7:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 115))
def Al8:_R:=.eq (.mul (4) (.add (.sub xv2 xv0) xv3)) (.mul (3) (.k 256))
def Al9:_R:=.le xk4 (.sub (.mul (2) xv2) xv3)
def Ama:_R:=.eq xv3 (.sub (.add (.mul (2) xv5) xv4) xv0)
def Amb:_R:=.eq xv4 (.sub (.add (.mul (2) xv6) xv7) xv8)
def Amc:_R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv17) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def Amd:_R:=.eq xv7 (.k 256)
def Ame:_R:=.le xv6 (.k 798)
def Amf:_R:=.le (.sub xv5 xv3) (.mul (2) (.k 85))
def Amg:_R:=.eq (.mul (4) (.add (.sub xv0 xv5) xv1)) (.mul (6) (.k 256))
def Amh:_R:=.le (.sub xv3 xv6) (.mul (2) (.k 85))
def Ami:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv17)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv17))) (.mul (2) xv9)
def Amj:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv17)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def Amk:_R:=.le (.mul (-4) (.k 256)) xv16
def Aml:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (6158175166527164904701601945538541568) (.sub xv0 xv1)) (.mul (-235676789234520096494447436333004107776) xv2)) (.mul (-2488442724890581216945764709466456696) xv3)) (.mul (120326837342150629464169482875968510584) (.sub xv4 xv5))) (.mul (-117838394617260048247223718166502053888) xv6)) (.mul (-8646617891417746121647366655004998264) (.sub xv7 xv5))) (.mul (334051747177041949322399329332628364340) xv8)) (.mul (380861074520472844839726187420256673792) xv6)) (.mul (5584010972536644167126105811048175616) xv9)) (.mul (8351667573750300651123201859838041728) xv10)) (.mul (-65171302114368609786737373650856048514) xv11)) (.mul (6562826903944971392215716642412581232) xv12)) (.mul (3927375259594416398332891687184303393) xv13)) (.mul (3015318746645052780319536891072534823) xv14)) xk0
def Amm:_R:=.le (.add (.neg (.k 5126)) xk1) xv0
def Amn:_R:=.le (.sub xv4 xv1) (.mul (2) (.k 511))
def Amo:_R:=.le (.neg xv3) xv5
def Amp:_R:=.le (.mul (4) (.add (.sub xv5 xv4) xv0)) (.mul (512) (.neg (.k 49)))
def Amq:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 511))
def Amr:_R:=.le xv7 (.k 460)
def Ams:_R:=.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 512))
def Amt:_R:=.le (.add (.k 460) xk1) xv4
def Amu:_R:=.le xv0 (.k 462)
def Amv:_R:=.eq xv5 (.sub (.add (.mul (2) xv6) xv7) xv0)
def Amw:_R:=.le (.mul (2) (.add (.k 230) xk1)) (.sub xv0 xv8)
def Amx:_R:=.eq (.mul (4) (.add (.sub xv4 xv0) xv5)) (.mul (3) (.k 512))
def Amy:_R:=.le (.mul (2) (.add (.k 178) xk1)) (.sub xv4 xv5)
def Amz:_R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv6)) xv7) (.sub (.mul (2) xv8) xv1)
def AmA:_R:=.le (.add xv6 xv0) xv5
def AmB:_R:=.eq (.mul (4) (.add (.sub xv8 xv4) xv1)) (.mul (5) (.k 512))
def AmC:_R:=.le xv6 (.k 333)
def AmD:_R:=.le (.add (.sub (.mul (4) xv5) (.mul (3) xv7)) xv8) (.sub (.mul (2) xv6) xv0)
def AmE:_R:=.le (.add xv7 xv5) xv4
def AmF:_R:=.eq (.mul (4) (.add (.sub xv6 xv3) xv0)) (.mul (5) (.k 512))
def AmG:_R:=.le xv0 (.k 686)
def AmH:_R:=.le (.mul (4) (.add (.k 171) xk1)) (.sub xv0 (.mul (2) xv1))
def AmI:_R:=.le (.add (.k 686) xk1) xv0
def AmJ:_R:=.le (.add (.k 692) xk1) xv10
def AmK:_R:=.le xv6 (.k 1653)
def AmL:_R:=.eq xv8 (.k 512)
def AmM:_R:=.le (.sub xv5 xv3) (.mul (2) (.k 170))
def AmN:_R:=.eq (.mul (4) (.add (.sub xv0 xv5) xv1)) (.mul (6) (.k 512))
private abbrev _I:=Int
def AmO:_I:=0x2a6c8e706667949825bfab78
def AmP:_I:=0x1310e819000dfda922f7f402
def AmQ:_I:=0x1b8f16f01e75276461791eb6
def AmR:_I:=0x222dd0919ab0e358dc975447
def AmS:_I:=0x2bcaa531d7b5704aea32d26d2b2a
def AmT:_I:=0x16db7b396b2f267f7e8e1e3d66ea
def AmU:_I:=0x6f13cef6e0e8b28dd7bef6528c
def AmV:_I:=0x6a12052231b94cbbf85916bfb79
def AmW:_I:=0x234419d2cd982871648f35717f7e4c4dc54b583a
def AmX:_I:=0x1e88648d917e46b36b27af953438
def AmY:_I:=0x118a3253b2f207ca7e9451befef1fd0be5bb2d94
def AmZ:_I:=0x18ba7e7ae8170b08924044a407f2c03d0607f5da
def Am0:_I:=0x6ed84bd97698cd7d10379b6ff8412eec82bb9a
def Am1:_I:=0x544cdabf2c08eb469277866bbc5c6085fa1b130
def Am2:_I:=0x343242c459f7a7e2621c97dfd74607bd62d8f91d
def Am3:_I:=0x25b3250fb24729056a864000
def Am4:_I:=0x36f3d0a4ec10b3cfaa2de3967604a
def Am5:_I:=0xd4afb6fcea3c8a6b261c8bffb400
def Am6:_I:=0x6a629df73206d5e4885fb2daf10c780
def Am7:_I:=0xcdf4945693034e08b7cd1254c29f55fe8f4ca00
def Am8:_I:=0x4eff45927f4b109ab9b80fef5245170
def Am9:_I:=0x2f4628cd6bcea5a08d25d99d6c50521
def Ana:_I:=0x244bab137547b7ff229f0a37732d927
def Anb:_I:=0x13b114261f74eb1c5b1ae9000
def Anc:_I:=0x1733c596a2f29ead1d5334000
def Ane:_I:=0x34036dc0b500cc80b6ef2dec162dd2825
def Anf:_I:=0x1a671a80bdb295eb2b1e7b395f83ac4aaeb07
def Ang:_I:=0xba9b6a5e56a450bd60db30aa8294e2e6700a
def Anh:_I:=0x4a2057a2e98c891c56aa6c4e82c3800
def Ani:_I:=0x835fef95872050e0be987747817e
def Anj:_I:=0x449271ac418d737e7baa5ab834be
def Ank:_I:=0x14d3b6ce4a2ba17a9873ce2f7a4
def Anl:_I:=0x13e360f66952be633e90b443f26b
def Anm:_I:=0x382b170837db390c2384b000
def Ann:_I:=0x5b992da8b47ad41a41770ebf9ca8
def Ano:_I:=0x43370ff357db06a1d776797dc5f9800
def Anp:_I:=0xa22b86f27b864259249e6ec01c00
def Anq:_I:=0xec3b0126a49b2671bd47befd800
def Anr:_I:=0x2c4b10373edd1735537d73cf8800
def Ans:_I:=0x5158500f379fd24641e612d3c81755bf6fcd2
def Ant:_I:=0x172b83e356f05f2dc7e0aba9891853463cebd200
def Anu:_I:=0x14c88e38c63ca687730a6d24fe8c38cc58832ce
def Anv:_I:=0x13f27d9e5961481ad991f1890d325680
def Anw:_I:=0x9c0a49421f02658224cd89c442897786f
def Anx:_I:=0x4f354f823917c1c1815b71ac1e8b04e00c115
def Any:_I:=0x22fd23f1b03ecf238229191ff87bea8b3501e
def Anz:_I:=0x69cc4d7868c879542dada0547e7ae4e94fe208ae
def AnA:_I:=0x4223622ca3d81376b92e203a1e00
def AnB:_I:=0x349e96fb18d6175f7bbcf53cfcd5f723b13188bc
def AnC:_I:=0x4a2f7b70b8452119b6c0cdec17d840b71217e18e
def AnD:_I:=0xfce6903d841ac1d3b766934335152191ee51390
def AnE:_I:=0x2a0269f816e8e42526aa0bee9bbbf000
def AnF:_I:=0x9ff3b733268ea49217c9e109fe00
def AnG:_I:=0x7e476a8a43a9cb43f5f0cb417cb930df561f4
def AnH:_I:=0xa4db71eec4321b6efe89aac3620de
def AnI:_I:=0x9c96c84d0de6f7a72655c79f85d21738288aeb57
def AnJ:_I:=0xfb5006bab32ab169a47a10f64f9d1c34
def AnK:_I:=0x160bcb64369d5bd23dba0abe0a00
def AnL:_I:=0xd31ab1a589e3632f55feff96e11684f1b9482400
def AnM:_I:=0xde6106e8bca59b5503ff44eb884a800
def AnN:_I:=0xecfdd0b77de131d02d282fcdf6cf450
def AnO:_I:=0x8dd27a68436bf0e1a7718cd844f0f63
def AnP:_I:=0x6ce3013a5fd727fd67dd1ea65988b75
def AnQ:_I:=-0xb1f27cad0e2d223f9d5e5f9c
def AnR:_I:=0x89e7ebceeff148bfda0fd64bf400
def AnS:_I:=0xc0cad5fa4d9488c4a57f68d331b0d7667000
def AnT:_I:=0x741b4afd796a963c050cb546602ef0b8fbe9e800
def AnU:_I:=0x1822a962253a6325058a0825eeceac13d4cafac00
def AnV:_I:=0x80b8dcb61be210c572e02b74f9a395bf198fe400
def AnW:_I:=0x2426081eee8bd9a4df07e3a79951286335000
def AnX:_I:=0x2e67d57bd8254ff0229b18000
def AnY:_I:=0xf408f02da6df76d2c5b2387b5846013e4f676
def AnZ:_I:=0x6487900ad660839802a0737981c5e80
def An0:_I:=0x7e073de844baac6f73fe23cbd333d000
def An1:_I:=0x16d794037678c3b6d81280000
def An2:_I:=-0x711016aec2054b55c6fbfde70b5c
def An3:_I:=0x5b863a56305605f0086ae276a3de4c6efc35d9
def An4:_I:=0x12d99287d9239482b5432000
def An5:_I:=0x2e678b2d45e53d5a3aa668000
def An6:_I:=0x13ca80a784ed514c700fe7f6251a1c76a95ec3600
def An7:_I:=0x150134fc0b747212935505f74dddf800
def An8:_I:=0x698d58d2c4f1b197aaff7fcb708b4278dca41200
def An9:_I:=0x23b9f0f76982dbeba68004b7039f9180
def Aoa:_I:=0x947e8a2a7943f78722148000
def Aob:_I:=0x3eeaadd0ad11fd97d0e74000
def Aoc:_I:=0x405c6e5b0df10862b97015ba7cd1cadf8cc7f200
def Aod:_I:=0x26b3c3a9d323876957043c6ccaba503da94df800
def Aoe:_I:=0x2f1f014301980143ced6e32e2eed7549c
def Aof:_I:=0x49d2705c13707c038b266baf3800
def Aog:_I:=0x15afb3473d7955da483717275a800
def Aoh:_I:=0x1dbe39e04432f5ce84db7353f0000
def Aoi:_I:=0x185c9d5b82081cfdcc1ea770d
def Aoj:_I:=0x11292af02910211d01940a763eb9ae54cf4a18b
def Aok:_I:=0x2eb1a08d3625d6f8dd59a1860a6ec386e5e136000
def Aol:_I:=0x4773e1eed305b7d74d00096e073f2300
def Aom:_I:=0x18afc5bdc7c775305a0984fac9b59730
def Aon:_I:=0xec5ecc031b093c22c1bd40131d919a5
def Aoo:_I:=0xb57a57614a6697fbad1b33153fe3dc3
def Aop:_I:=0x13fe76e664d1d49242f93c213fc00
def Aoq:_I:=0x269ddbd03b909ea1a276736fe47de01fbade5e00
def Aor:_I:=0x45828baa04d11d8957a202fc9b48f9d2b6c37600
def Aos:_I:=0x104fb4dd5c1d6476bea8ef75f345e26b2ee3cdd91
def Aot:_I:=0xb054811e03f8ca36f6cc0b377d777d84da78b922
def Aou:_I:=0x57b2fba27eba26f478e598bafab9f13b7ca7e3e4
def Aov:_I:=0x7ba478668873372adb41573427bdc1311e27cd42
def Aow:_I:=0x22a397b3f50fc03715116092fd945ea9e8daa02
def Aox:_I:=0x1a58045bbdc2c9860dc55a01aadcde29de2875f0
def Aoy:_I:=0x316ae517465db0bd8f1c4834572d000
def Aoz:_I:=0x6b2dd2e63c8893c2f3800e250adeb480
def AoA:_I:=0x4e89021a57fd57710366254cf8e118d04
def AoB:_I:=0x350cae9e4f923e095c3bc4000
def AoC:_I:=0x2762284c3ee9d638b635d2000
def AoD:_I:=0x73d99370b2b1dbe4e7635a4fad79a05f309b1a00
def AoE:_I:=0x1758d0469b12eb7c6eacd0c3053761c372f09b000
def AoF:_I:=0x1e9a84f672a994e02efd9c176b3a50cf02af39800
def AoG:_I:=0x12d96b02083218ac807e15a6c8551b80
def AoH:_I:=0x19db7c36ccfd3da3f8e2f82e3dc00
def AoI:_I:=0x1dfdb259973abedb6475da31dfa00
def AoJ:_I:=0x236eca5918c42d3b41bd7da63c400
def AoK:_I:=-0x928cbdfb37ed332884c5fd1db050
def AoL:_I:=0x1f6a5d0362fe291f80d22415f88dd880
def AoM:_I:=0x761d8093524d9338dea3df7ec00
def AoN:_I:=0x113cfd79ddfe2917fb41fac97e800
def AoO:_I:=0x5a638e0bb9e10f410990e9f823800
def AoP:_I:=0x60656afd26ca446252bfb46998d86bb33800
def AoQ:_I:=0x787ec765faf4b24302c733a57dd9f26437e00
def AoR:_I:=0x5003a107008ae689f81a01cbe4804da2ca17d6
def AoS:_I:=0xb82994f2fcb1f661050e0aabf5dfecc321e03
def AoT:_I:=0x10171b96c37c4218ae5c056e9f3472b7e331fc800
def AoU:_I:=0x30ef1e9814582d643bface61d9d1a7418cab698b3
def AoV:_I:=0x15b8cba52181593aeb62a0eef086ce11d91d14e00
def AoW:_I:=0x210fd835a0bea5ea4e46421a67866788e8f6a2b66
def AoX:_I:=0x10718f2e77c2e74dd6ab0ca30f02dd3b275f7abac
def AoY:_I:=0x67eac71bdf2f40a53f3421b8f8bd1bfdba8fe06
def AoZ:_I:=0x4f080d1339485c9229500e0500969a7d9a7961d0
def Ao0:_I:=0x100b0814ab80e2170ad66ee5c8e93d800
def Ao1:_I:=0x6a916014f37927e2cd220016280f4000
def Ao2:_I:=0x33b6f86d99fa7b47f1c5f05c7b800
def Ao3:_I:=0x66fa4a2b4981a7045be6892a614faaff47a6500
def Ao4:_I:=0x172ed69339959a58091c4059c773943935a7767c6
def Ao5:_I:=0x37870774220b6fadcb64dba043a04733395494000
def Ao6:_I:=0x2a34f285b4daab6ddd038190
def Ao7:_I:=0x38422902273b3875568f7770d
def Ao8:_I:=-0x222dd0919ab0e358dc975447
def Ao9:_I:=0x1625881b9f6e8b9aa9beb9e7c400
def Apa:_I:=0x230f0e912b16f0ee2d9acda7e0800
def Apb:_I:=0x461e1d22562de1dc5b359b4fc1000
def Apc:_I:=0x6f29809fd163ac395fb777f23d061
def Apd:_I:=0x35b1f14ef2ce6f359ed232d12507d
def Ape:_I:=0x907c05545974b7e83cde78748673ee2f1adcc
def Apf:_I:=0xc0cacf5423b515a43821204d36832855a880
def Apg:_I:=-0x5d1b3f1387cd9e47478039f64bcab8f628b84304
def Aph:_I:=-0x11751bd3a9768dad5d680ade2e3602ae27a28c90c
def Api:_I:=-0x1d1883b61a7041764658121cf7af59ccecb994f14
def Apj:_I:=0x5bcf8ee357fcbea08cf8d44641aef26d080dac800
def Apk:_I:=0x18b5728ba32ed85ec78e241a2b96800
def Apl:_I:=-0x1489648f5292eaa1250cf60cd4c7a762
def Apm:_I:=0x172a1b62e8fbead8db1541d888dd1800
def Apn:_I:=0x310789461601dab44c5e928889a9f782
def Apo:_I:=0xca487d749d28d6b5581b7e6dc5f324b2
def App:_I:=0xb14db2d4b8d521b8257d7d443f483000
def Apq:_I:=0x19cce1a36090dcd1d87349bef877fd900
def Apr:_I:=0xe0ac5c20df6ce4308e12c00
def Aps:_I:=0xc910c5a90c26301ce2cc000
def Apt:_I:=0x2944b30967dc0137aaf1d0000
def Apu:_I:=0x96cc943ec91ca415aa19000
def Apv:_I:=0x178ff729cf6c79a36293e8000
def Apw:_I:=0x15a689494b52c638eba4b2000
def Apx:_I:=0x70562e106fb6721847096000
def Apy:_I:=0x17e90f0aebeb9e8fd95564000
def Apz:_I:=0x1953a1f37ddd9e555159c4000
def ApA:_I:=0x1d2ff96b51c6519f52df934ac
def ApB:_I:=0x27e0f24f6beb59f417255a3ff1c00
def ApC:_I:=0x135d067aaa2673a603aeb461e8c00
def ApD:_I:=0x41f85783bb170efecadfafdf2657098b89e68b400
def ApE:_I:=0x219b87f9abed8350ebbb3cbee2fcc00
def ApF:_I:=-0x66aef6cc9cde9525b940ce4027e644ea
def ApG:_I:=-0x3d9c2dadf7b8bfe36f26e2267e56f626
def ApH:_I:=0xeb9b064f07f806530a326fe6eaa34a70c
def ApI:_I:=0x4a0f513957565f910e1c8ef05d20c590
def ApJ:_I:=0x2206f0623df33c7f30751993fbfab949
def ApK:_I:=0x17a85f4da4505ac261a51400
def ApL:_I:=0xbc7fb94e7b63cd1b149f4000
def ApM:_I:=0x424f9bf5f0174f811b64b34ac
def ApN:_I:=0x83f301b6eff90f92f4d5e0000
def ApO:_I:=0x3fdf1af952ee458ae77888000
def ApP:_I:=0xa4375efe53039d8b2789f0000
def ApQ:_I:=0x3a6cfd244b420c256f70d4000
def ApR:_I:=0x771766c6fb07277e5d6f3770d
def ApS:_I:=0xc0fbb34c7a35ac0496b064000
def ApT:_I:=0xdaf539f9368b317692fe1c21d7d2
def ApU:_I:=0x7249681f17ebc07d78c697330292
def ApV:_I:=0x98a9f6c3d777618117c66dea0518
def ApW:_I:=0x22b630ad2648b7cc536bacf9cbc
def ApX:_I:=0x2125a19aaf89e7fabd9bd71be95d
def ApY:_I:=0x144570de4f70c84b2493cdd803800
def ApZ:_I:=0x3f23b54521d4e5a1faf865a0be5c986fab0fa
def Ap0:_I:=0x3f3f0ade81b125f15f4068311c6a4ba0072a98
def Ap1:_I:=0x134eede81dc84f50d13b39b7f23ef00fdd6f2f00
def Ap2:_I:=0x42cf91f929b2fa0248847910e06ac745d5561c800
def Ap3:_I:=0x651a141933fdb98ab19c2b904ef5e00709c836ec
def Ap4:_I:=0x5d48dee48b03596dd829656707d05000
def Ap5:_I:=0x5404d3f02dd1c84a4d5417dd3777e000
def Ap6:_I:=0x1d399bc191cd0c679be9fa85fb0d8c800
def Ap7:_I:=0x2c51c6409511bb4684537c03958b4cef
def Ap8:_I:=0x30fb8191e1e951ee137d0247e157bb16
def Ap9:_I:=0x17fa2d806b5d7b663c611b1cdc400
def Aqa:_I:=0xac428dae263c511d1946eab58c00
def Aqb:_I:=0x112c313389c53830e52e571f04e172
def Aqc:_I:=0x41c17d4eab6af71b7c10dd42adc00
def Aqd:_I:=0x1828be42d28e5e1e71549f958ec00
def Aqe:_I:=0x787ec5bc707cd57ae76fa183ff0e86a006000
def Aqf:_I:=0x1c99f23aef1ae1db02a166c5133577e2aed0d3d
def Aqg:_I:=0x1041124c38903fe8392abe59c6ee51c8b9
def Aqh:_I:=0x84038483b47ced97d798681edd925d7569723
def Aqi:_I:=0x3a50913d7b13593b2e447f3548ce86e803032
def Aqj:_I:=0x213ed15d3fa222d76a9de7e46b53e580
def Aqk:_I:=0x51c88b77c09bdb542854dbb88e8f6d286ab18
def Aql:_I:=0xccbb689cf45119d7b76c2dbee5ae0c702a54c
def Aqm:_I:=0xbd6b1fcf657eb0e5f0e930e23b15c94f012ee
def Aqn:_I:=0x1b1740ffd0c5e27b8b69b695d935bca8d50964
def Aqo:_I:=0x164530a8633ba8ab6d817db04ace426c9c7209800
def Aqp:_I:=-0x57498b224f50c462d3083656e70e0d66c62cbed3c
def Aqq:_I:=0xdf2e8e3a10777b18ca82438069314b6bf735b800
def Aqr:_I:=0x3f039ef4225d5637b9ff11e5e999e800
def Aqs:_I:=0x5e3f170a28fa7b5e82766c41e9a98980
def Aqt:_I:=0xab205631d0096ba07399f43db4629000
def Aqu:_I:=0xea1266844575f1767341c000
def Aqv:_I:=0x2357f2beb722b67513dddc000
def Aqw:_I:=0x2f1fee539ed8f346c527d0000
def Aqx:_I:=0x1c465bcbc5b55ec40fe4b0000
def Aqy:_I:=0x54cc81b6a9d8a69f084b2064
def Aqz:_I:=0xb1f27cad0e2d223f9d5e5f9c
def AqA:_I:=0x16e7235fb8990ef5ab1fd9f9c
def AqB:_I:=0x2502f4e572896dca3197e5015600
def AqC:_I:=0x582f2d90da756f48f6e82af8280
def AqD:_I:=0x189dacf5ff5b591602fa13571c00
def AqE:_I:=0x4276e92f0932eb417be8ebbfe8400
def AqF:_I:=0x1e212f558c8a38b7d543230d41800
def AqG:_I:=0x3bfb64b32e757db6c8ebb463bf400
def AqH:_I:=0x2cbc8315bcbdd6ceb57ee608e4400
def AqI:_I:=0x16139a949bb019585a26eddb67400
def AqJ:_I:=0x1e7231a70e356c9f9b6e212828f83
def AqK:_I:=0x19619a0c99700b0da5b6b546dcc00
def AqL:_I:=0x1e212f593df5afc05885a352b6800
def AqM:_I:=0x250dd58a9b213968753d27fb69acb
def AqN:_I:=0x11e5fb1a50ef7a6734f0bb9b0c57f
def AqO:_I:=0x144570e963b32d64ae5b4ea862800
def AqP:_I:=-0x640ca2de8055dea5dd5a6a95db6aab55eb53a
def AqQ:_I:=0x975f420186e99f6265f1094dd203d91f6df
def AqR:_I:=0x120f80aa8b2e96fd079bcf0e90ce7dc5e35b98
def AqS:_I:=0x3fe69abf91ca0500fe5286ee421982f2b653a
def AqT:_I:=0x2aa27ebff2cc661e78c7cbbc383971ed847b98
def AqU:_I:=0x3f67204250cce34cb8e1cc9cf3075d3400
def AqV:_I:=0x76d67eae539faa78537fe01f12a1079115ebc
def AqW:_I:=0x1e0e4113629bcdc29f336b20790d5cbf1cafae
def AqX:_I:=0x1213040f7745ecd26f83f1d3cca894319a800
def AqY:_I:=0x12c25e89b81019bf1980f3fc192400201c1fae
def AqZ:_I:=0x640ca2de8055dea5dd5a6a95db6aab55eb53a
def Aq0:_I:=0x22a3c55e16de10d533a4da461d1accf2307613
def Aq1:_I:=0x38e274f81977f51ad4c6083086c37f7ccbbfc6
def Aq2:_I:=0x6b13433c970ce4dcc5758e3a09025ab2fb4bd000
def Aq3:_I:=0xdeb3e693e05496b2470ee8e2ec0e983e1c745f000
def Aq4:_I:=0x337d2515a4c0d3822df3449530a7d57fa3d3280
def Aq5:_I:=0xc1154b1129d319282c50412f7675609ea657d600
def Aq6:_I:=0x276febdd5e8f2d951d08d631a46bd47b562297800
def Aq7:_I:=0xac78e452db2b835b5460d966d9d59487a7a1e618
def Aq8:_I:=0x109f48c3f153fb294383c3be65eec4800
def Aq9:_I:=0x58a6d96a5c6a90dc12bebea21fa41800
def Ara:_I:=0x15df9602f43117ade859053c396642800
def Arb:_I:=0x2a152bf0a242e5bbd6ce5c9f6588060
def Arc:_I:=0x9bdde95db445977dea35381fe59d9800
def Ard:_I:=0x10cdc3fcd5f6c1a875dd9e5f717e600
def Are:_I:=0x64d297ed03c889f2c331b63ca8f6400
def Arf:_I:=0x461ec381a2076e94fd14238e7ef33800
def Arg:_I:=0x10c3b54370212fd5bdcf5000e6cd5da76
def Arh:_I:=0xe69eb25984e5cea4acb402734cbd0800
def Ari:_I:=0x12ab2eb42cef70595d410fa4b2a4fc800
def Arj:_I:=0x1f282742cd1f6b14e4818a30119094b2
def Ark:_I:=0xdc27df77e60b4654bff886c63e0c8782
def Arl:_I:=0x197ec652e3dbaf05cd2317fb78c053800
def Arm:_I:=0x52b9aa41ae7687c4e2392000
def Arn:_I:=0x7f45ab513336bdc8713f0268
def Aro:_I:=0x52ad44d05b5f762d246b5c22
def Arp:_I:=0x3932b84b0029f8fb68e7dc06
def Arq:_I:=0x8af8b10b84a1a748f8f2a45e
def Arr:_I:=0x885e4e159eb27e38e485a0000
def Ars:_I:=0x1bd7b9e7f6bcbe695663d8000
def Art:_I:=0x3d08b1958a3c9c71a1da84000
def Aru:_I:=0x5593dc59cc31f9ef512d4000
def Arv:_I:=-0x1bd7b9e7f6bcbe695663d8000
def Arw:_I:=0xff2c5d352998dbbc53868000
def Arx:_I:=0x940bd395ca25b728c65f9405580
def Ary:_I:=0x15357c7cf76fa9f2e72943dfe3c00
def Arz:_I:=0x4ff9db969ef159756fafbd1a3b00
def ArA:_I:=0xfb8340c995cfbd5a5d0baaa63000
def ArB:_I:=0x10b0776e6711e2dcf76974b5ca400
def ArC:_I:=0xa5510e664bec55a43134184c6000
def ArD:_I:=0x1f96bcec4c745cf00b6e7ee2f298c013a8f2c8
def ArE:_I:=0x3c3f62de383e6abd73b7d0c1ff87435003000
def ArF:_I:=0x2aa27eb94ca286ab585a6d73b23e443e73b418
def ArG:_I:=0xf0dd1191befbbff6a05afbe7f76656e429c7c
def ArH:_I:=0x2438e1e1d02ed81d0421e53080e4046248384
def ArI:_I:=0x26654111cd5fb826b3c9ab6cb51b031e004138
def ArJ:_I:=0x4cca82239abf704d679356d96a36063c008270
def ArK:_I:=0xbbc2488d92b7657c61658dea152de0de490ee
def ArL:_I:=0xca5255890a8c1debc3ffde2917a09c2a28c94
def ArM:_I:=0x6e7b94a195f9b9db7b019e8d6856a2145fdcb2
def ArN:_I:=0xa4171a60fb0857f49e3f08d68344433894c4d9
def ArO:_I:=0x3c99e5f705ef529c188d837436a95d7f465670
def ArP:_I:=0x123f69c2b25c982541ea7c54a30125bea3a58a600
def ArQ:_I:=0xf4d427b3954ca70177ece0bb59d286781579cc00
def ArR:_I:=0x101b370f8fe7cdbe20369b1e0a5fc7bd7fe6e9600
def ArS:_I:=0x3b8cce59d2ea8033f6fbdcfbeb6d63e1322113200
def ArT:_I:=0x3f57e77e660b4da4b57277fdf5fbd56a6a49e82e
def ArU:_I:=0x10b31d535112d8f13f97d75e26f6aa1a7ce14ecc00
def ArV:_I:=0x649cbed8ab0b400a974ee301a489cc0e221730c00
def ArW:_I:=0xf7dffb08d6873a8d1aa4248e71b94d4a188bfa600
def ArX:_I:=0xc8fecde178a75699906d18580cfc0115edae43c00
def ArY:_I:=0x28083501154e9096d2cd6ff14605364324621a588
def ArZ:_I:=0xaf13a9b90889542cddd77f842cab124d313d98fb
def Ar0:_I:=0x4f5f00457ebf8d19212042d29cc1278
def Ar1:_I:=0x55902b18e804b5d039ccfa1eda314800
def Ar2:_I:=0x52797cc7739edac460db359b94be7800
def Ar3:_I:=0x1921e402b59820e600a81cde60717a0
def Ar4:_I:=0x5d48dee48b03596dd829656707d0500
def Ar5:_I:=0xdda11f89e70a6a262edcdc954f1a3c00
def Ar6:_I:=0x4ac0c8fbd0a03726c27eca53671f700
def Ar7:_I:=0xa809a7e05ba390949aa82fba6eefc00
def Ar8:_I:=0x49edf9e163138316f8f696705333b6100
def Ar9:_I:=0x117da9cada10a0c49887c30351770f000
def Asa:_I:=0xd25c4a84e6164bbef73c6aab7cd9a800
def Asb:_I:=0x6f94543f0b6810d1e6dab95d461039700
def Asc:_I:=0x1654369aa1f1c973481002f26243baf00
def Asd:_I:=0x1abffd23fb2510029d454fd0ccf6f800
def Ase:_I:=0xa367a2662d0ac802d53d88f586c38800
def Asf:_I:=0x97aa785e7ec7e713ccbdd088093e0000
def Asg:_I:=0x144644ea6fadab1d50a9934dddc461686
def Ash:_I:=0x1ad8bc5891ea56267e2d4fe0512913e16
def Asi:_I:=-0xb12f3b8e670e1947a4d4ff9c
def Asj:_I:=0x11abf95f5b915b3a89eeee000
def Ask:_I:=0x3267fdd5703d89a7cf797000
def Asl:_I:=0x3244316a43098c0738b3000
def Asm:_I:=0x7daa7b89a797de120dbf8000
def Asn:_I:=0x192218b52184c6039c59800
def Aso:_I:=0x3ed53dc4d3cbef0906dfc000
def Asp:_I:=0x648862d48613180e71660000
def Asq:_I:=0x72244924185c7f4965a90000
def Asr:_I:=0xaae512d8057470bc4ef4a563
def Ass:_I:=0xd41ec8320005e6f8bcbe5958
def Ast:_I:=0x89cb72b09849c4f5e75d998e
def Asu:_I:=0x5f54887d0045f44daed7c40a
def Asv:_I:=0x668971b4d012aa0a95c5fcd5
def Asw:_I:=0xa8814518a791ab246a8e1000
def Asx:_I:=0x8f25699e0ac251a8720bba2
def Asy:_I:=0x308f4651c289e2bb3faa4d1a
def Asz:_I:=0x356cee0e4ce0a47bbf16fe000
def AsA:_I:=0x40d90d7df757a72f5dcb9f9c
def AsB:_I:=0x1533206daa7629a7c212c8190
def AsC:_I:=0x6f5ee79fdaf2f9a5598f6000
def AsD:_I:=0x4a4e92401295e7f4b0000
def AsE:_I:=0x2a792a9ecd543016a58ca4000
def AsF:_I:=0xd36937fb2655f51ef2fbc000
def AsG:_I:=0xd20b8196a4df212e76746000
def AsH:_I:=0x3801134d44db8acd590c5770d
def AsI:_I:=0xb8898e231ac7b8db666ffb44b800
def AsJ:_I:=0x104d8ae1ca3f67f87c041d2549c00
def AsK:_I:=0x13af956de30ceddecfc5fa95200
def AsL:_I:=0x3136f592b7a052ad076ef274d000
def AsM:_I:=0x9d7cab6f18676ef67e2fd4a900
def AsN:_I:=0x189b7ac95bd0295683b7793a6800
def AsO:_I:=0x6e3af8f51112cb1b34a235b63200
def AsP:_I:=0x2b1879b0aafb66bbf424f2f7bc400
def AsQ:_I:=-0x235507169ca1a78ace2ebf58338cc
def AsR:_I:=0xfc0ee1d8b0566628c5a88129f400
def AsS:_I:=0xec00297b3281ee1c2f07748c0800
def AsT:_I:=0xc0236a5e37606ecd41d3a9816c0
def AsU:_I:=-0x2f455f8d39c35336ac400
def AsV:_I:=0x4abb44281764e99c93e8020ab4800
def AsW:_I:=0x21adaa3643a67b2d29eaf3f798300
def AsX:_I:=0x41808cb4364cc1283aa6b7af6bc00
def AsY:_I:=0x12e33fc7a22d20bf35c911813efb0
def AsZ:_I:=0x534eda7c1330510354825e0ce90
def As0:_I:=0xf64877790b4f2cb17c76b4b83800
def As1:_I:=0x1b8ebe3d4444b2c6cd288d6d8c80
def As2:_I:=0x1697c513551768070b64ee48bfd2b93e012000
def As3:_I:=0x8fef7d8f75cf4e90009909a32c606d5a7d2c8
def As4:_I:=0x3511f99b3ee785446a16895bf6b8751545f670
def As5:_I:=0xa87944ec426c9a55924d4f650dd955be2fb98
def As6:_I:=0xd52c79bfbdfdfe985be6faad191f39a39669f8
def As7:_I:=0x4068928b690c09e0ad36abb5984845547ad478
def As8:_I:=0x423b3bdb296aaf2de629e8ec0cca873d418858
def As9:_I:=0x4cc647199ccd0c7142a5b9bcf839603ebbfa48
def Ata:_I:=0x196b9904c161f1b5f497e5e22e874acbd2f01a
def Atb:_I:=0x8c0551f81e7e3262a1e621ee14a3abdec324e0
def Atc:_I:=0x5fff8fe9c845366377fcbef96f6c8f57252981
def Atd:_I:=0x19976d139e8a233af6ed85b7dcb5c18e054a98
def Ate:_I:=0x59823b2e0b057a34b68db7c7f39152aa8d3190
def Atf:_I:=0x12e7677cf363c6a3a490c7fa736dabf7008d60
def Atg:_I:=0x48b31885a1d52452f6597bc9d9d7012832efc6
def Ath:_I:=0x12d321d08e80e19d121166acca074b46c94613
def Ati:_I:=0x246847a14a4eec002f3add6d2b39935dafaf90
def Atj:_I:=0x5f5839a3955d5f71d280a5d380fa66cc56880
def Atk:_I:=0x2f5dba73c36d9a9727a2f7f2722f97ae2cce8
def Atl:_I:=0x2a39ae7f6df7f664a44fad12588279011f7318
def Atm:_I:=0xf548c3bfd373ed68952d82254d208f7102388
def Atn:_I:=0x4733c8dca8c4f2739c432167526e316142708
def Ato:_I:=0x360807528d03218c53af9a5a33d9250afd960
def Atp:_I:=0x4293145306cf38923d028aa8c6c5b6ce188f20
def Atq:_I:=0xeaecaa9a4a47052f71fadf71b1014341b312c8
def Atr:_I:=0x551281b04a39c4271daa560347360febd9eeb0
def Ats:_I:=0x9bd56c5c93e65db47908a26e40ebccef2209f0
def Att:_I:=0x714684c93741d151984a63ae9e3e08e59b9d580
def Atu:_I:=0x460a70d3d138c2754c0672490fa6254a58d1d1000
def Atv:_I:=0xabb09abf4d3c4335b16088d04b0bfa50a235a2600
def Atw:_I:=0x13530960ea33daf64315cf675d6a45157a241be00
def Atx:_I:=0x19be928ad26069c116f9a24a9853eabfd1e9940
def Aty:_I:=0x137c055539d8dc1efbd9c652aea3753f92fafa12
def Atz:_I:=0x6d1fbfc53dd283c8fa3d10c1dcdbb28cd51e9000
def AtA:_I:=0x24a2a7d73c5f457427c435c09f70c1a76e26c2c00
def AtB:_I:=0x23559b9baf9662d3b82ce868e4c60eb14dcd7800
def AtC:_I:=0x518e8852cc92f651b94cad4dc05d6c17ea73053d5
def AtD:_I:=0x2433fe1337d794b7884f0c38e636021dbf3078200
def AtE:_I:=0x371a6859613dbf312d1fc381573557398445b9daa
def AtF:_I:=0x1b67eea2c79a2c2c65c7bfba6e5a1b6296f477374
def AtG:_I:=0x26a365a00aa4013d64846b404c6b4c5f596c7024a
def AtH:_I:=0xad31f683c94ec1136956e2def3e5d9518c4520a
def AtI:_I:=0x83b815cab4cdef9e44dac208565056d156ca4db0
def AtJ:_I:=-0x917a928e8431474f5fb85a90d66cc1009f9fe8b64
def AtK:_I:=0x9f9d8c8fe5228fad280bbb01b06eaf721574fc0
def AtL:_I:=0x782d66701901813415032c387b86c68d85e20f48
def AtM:_I:=0x4121b729f96eaf80ff676f21b57d5d489f82748
def AtN:_I:=0x670127c9f775f9e4b57f1747edaa84de7153a8b8
def AtO:_I:=0x254bb92a3c1a632dfb54f4fb0bca767a3263f6800
def AtP:_I:=-0x10486dca7e5babe03fd9dbc86d5f575227e09d2
def AtQ:_I:=0x1ac3aefe27dcbe9bdfc46dbe98fa90fc40762050a
def AtR:_I:=0xb477b958875b9e9ebe7ccb00dd00bb9888b1da00
def AtS:_I:=0x67103204e1148fcc10745227478c1b1d3615ea00
def AtT:_I:=0x128257d160ae7a8f43cc49356be017bbbdc6dc000
def AtU:_I:=0x2504afa2c15cf51e8798926ad7c02f777b8db8000
def AtV:_I:=0xbac68234d8975be37566861829bb0e1b9784d800
def AtW:_I:=0x78189f033febb1c478684fd3d20fa2c96d264f098
def AtX:_I:=0xc01e0ead18112aa1ac3b21f9e5ed517d1e716c00
def AtY:_I:=0x17d3048868bebeeb9238a27169aec7285ff935c00
def AtZ:_I:=0xa8380d10d1a1b525e0ddf51d886d14e26de51200
def At0:_I:=0x16d050daeb34e55d939950f497811dd6d24c4ede8
def At1:_I:=0x10e92ba3e67ad10c28ee68305f2267137e7636000
def At2:_I:=0x4bd38f12e6fe4b28053520ac3b386805475629310
def At3:_I:=-0x2593bb8e412b48bf8a381815a66f17df1d255410
def At4:_I:=0x2256855975d8da3df04681c34235987686d786e00
def At5:_I:=0x7945dfef9f83051a9540240d36924e0a8c74730b0
def At6:_I:=-0x37870774220b6fadcb64dba043a04733395494000
def At7:_I:=0xc9a52fda079113e586636c7951ec800
def At8:_I:=0x866e1fe6afb60d43aeecf2fb8bf300
def At9:_I:=0x457e5228baf3c08a913fc5899a974800
def Aua:_I:=0xd20c11d8728c74b9c1523ba90aabb000
def Aub:_I:=0x2f81986837b7dd063bfb310d9b816800
def Auc:_I:=0x37e87a66a2b33dda76ea003d54409800
def Aud:_I:=0x43370ff357db06a1d776797dc5f98000
def Aue:_I:=0x370b5170b07d0d8b270381e33ca75800
def Auf:_I:=0x324b1fca50638f81396df002b46818f62
def Aug:_I:=0x7a18ccebba0790ec273b61b52ab8987e
def Auh:_I:=0x24bca12d696efd728e9dc1b5e901cc508
def Aui:_I:=0xc08460f80a0a9914820d32c56aeee200
def Auj:_I:=0x43aaa7f9182ebc39d2c85b9af8e8ff800
def Auk:_I:=-0x100b0814ab80e2170ad66ee5c8e93d800
def Aul:_I:=0xa854afc2890b96ef5b39727d9620180
def Aum:_I:=0x3f0cfff0680a570312113a3e4e7ff300
def Aun:_I:=0x3d9c2dadf7b8bfe36f26e2267e56f626
def Auo:_I:=0x292cd7f5c617041e7345d19f2a8a5a00
def Aup:_I:=0x298a998b5e075cb3b861fc0422a59f62
def Auq:_I:=0x1fc664c5018dde42d3724c000
def Aur:_I:=0x27e097cde8f8f75a8dfe4ac00
def Aus:_I:=0xcec69ff8aba5fcf51e7dc400
def Aut:_I:=0xa039227c0a24506853bcfc00
def Auu:_I:=0x5dde3c17ea2262118e0af000
def Auv:_I:=0x1e86154406a0d2329c89e9400
def Auw:_I:=0x443eb0b0b56ee87b9433d7c00
def Aux:_I:=0x2a562fad32833059d9a23ac00
def Auy:_I:=0x46afe57d6e456cea27bbb8000
def Auz:_I:=0x5c31932c79daf64540b4000
def AuA:_I:=0xb8632658f3b5ec8a8168000
def AuB:_I:=0x8a17bb790b2643734525d000
def AuC:_I:=0x3eb3e286339b0e81e21cf8000
def AuD:_I:=0x34b07d0b2318631316fb10000
def AuE:_I:=0x18485a5028602f8fed1550000
def AuF:_I:=0x12461002c52d695f13420000
def AuG:_I:=0x4315f5bdb182df4b7334b0000
def AuH:_I:=0xb12f3b8e670e1947a4d4ff9c
def AuI:_I:=0x2ea57ba992f34e1ff1a6fba2
def AuJ:_I:=0x4b559c801475e1c742ab1c000
def AuK:_I:=0x1bea2a38993b83cdcaa3fc000
def AuL:_I:=0xac4ff7333a8b2c31ff667ba2
def AuM:_I:=0x2b410b4feee164bfbdaed1000
def AuN:_I:=0x71196f2f16d57b103f92c000
def AuO:_I:=0x5ea17d3691416b0986945000
def AuP:_I:=0x90dfd3f41863595313050c000
def AuQ:_I:=-0x16e7235fb8990ef5ab1fd9f9c
def AuR:_I:=0x430de66eaa9ca3411ce5cbc00
def AuS:_I:=0xe805b7e25d7a32c3254008000
def AuT:_I:=0x13c3fe8c22609b39f6e8b4000
def AuU:_I:=0x1f2d28804c3f658affef68000
def AuV:_I:=0x75d4d461f535c06187a2c069800
def AuW:_I:=0x24cf7b76a0e70e39598e86ade200
def AuX:_I:=-0x15330440c460fe20154f3f9b52214
def AuY:_I:=0x3d86e52409139717c88d492eb800
def AuZ:_I:=0x225aa1df364b085d3f3714699800
def Au0:_I:=0xc4ed67affadac8b017d09ab8e00
def Au1:_I:=0x25d1a291af0292a6e6784f4db6c00
def Au2:_I:=0x34a9e006004c3e6c62056aa6a4c00
def Au3:_I:=0x3471e9a02604d68a74e8450e91400
def Au4:_I:=0x7b0733c227859ef11352c4075400
def Au5:_I:=0x31fc293ffc0c936da76f16531f600
def Au6:_I:=0x3134c366141522ed882c58581c00
def Au7:_I:=0xb57152b87ff8f3a1b6bc860aa800
def Au8:_I:=0x568a48f5b98d5483179903ce5cf83
def Au9:_I:=0xe0a84e111707bd38a4aece632400
def Ava:_I:=0x3ac707f6ce2e52a23fc9d2ef16800
def Avb:_I:=0x140a42e1880f3a7029f6125ab8c00
def Avc:_I:=0x20f1ac57d520e71194ba50c928000
def Avd:_I:=0xd1a6f0f3385507bacbb48da53800
def Ave:_I:=0xe784c766a1057a4a60a238c86000
def Avf:_I:=0xa84845ec0207b7aa7480a7f29c00
def Avg:_I:=0x251ba4c40d57385c4775282549c00
def Avh:_I:=0x1936cfd8c949afa4169bd5461b0de
def Avi:_I:=0x604e3c3a93629f75dfec0cf206a81
def Avj:_I:=0x1c8d0dd5391486774537322344c00
def Avk:_I:=0x85a133c16f896f295e76589c48400
def Avl:_I:=-0x91c7e17738909b077b968bca9b230
def Avm:_I:=0x6701d4990a46a037dd109fd28ad18
def Avn:_I:=0x319b84ca5bdcf174e4749daf1f6e8
def Avo:_I:=0x1e490cf66b1526c895502436bd4f8
def Avp:_I:=0x4922f6f9dee2353ce7e4381a869d0
def Avq:_I:=0x1f36e00c29fcba3c6d095a1bfb05f0
def Avr:_I:=0x137168228c6177423f7cbba6bc200
def Avs:_I:=0x1360d7182b80ba275486e2aacb800
def Avt:_I:=0x6c9356cca39cb37697fca12de9400
def Avu:_I:=0x97e12d0fb4d1141b1877272b1000
def Avv:_I:=0x3979f8d16b1e23625362b42f48a72
def Avw:_I:=0x1e0011bb5cade287561a87b097132
def Avx:_I:=0x281303f9cef5bccb7ca41673d4898
def Avy:_I:=0x91c9ffa407316a5a2b2aa34c57c
def Avz:_I:=0x8b37a6bce14334b6b5f4eddba0ed
def AvA:_I:=0x28ac28079bcfe92320f30969e40baadfb7e69
def AvB:_I:=0x5a5f144d545da01c2d93b922ff4ae4f804800
def AvC:_I:=0xb4be289aa8bb40385b277245fe95c9f009000
def AvD:_I:=0x1fa1471b10ba5e704326e732a6270356ce6000
def AvE:_I:=0x4cbd85bca944fb003a75901965f85538abeca8
def AvF:_I:=0x133191ceb6e79a6c39322449e588512a83f7f2
def AvG:_I:=0x121049ebfbc5489a8fb69f75a88bed0d15b104
def AvH:_I:=0x27ac40d80d49270fdd8a2ac4fa0d844fd8772d
def AvI:_I:=0x1892fe15679dcf21712bfcada76af427a12000
def AvJ:_I:=0x11ebc2d04c0fd2aa4bd64718100be66d569fc
def AvK:_I:=-0x2f6873fb68d8f05ef92e376bdfd8dd9ffd63a8
def AvL:_I:=0x23d24bd7dcb26ed652f208c34482cb5ebc650
def AvM:_I:=0x3c491c094250828bc169ccd78197bedb646d47
def AvN:_I:=0x30c336e4a9b0bfb8ab803b0d54caf55a2b
def AvO:_I:=0x18c0a8d8b1d76c8c786c9385c98b718603c569
def AvP:_I:=0xaef1b3b8713a0bb18acd7d9fda6b94b809096
def AvQ:_I:=0x63bc7417bee668863fd9b7ad41fbb080
def AvR:_I:=0x799bd67d8394087aea04975807b58a4d97066c
def AvS:_I:=0x63368acf24a10962507b4a2789b57a18c7a9dc
def AvT:_I:=0x12bede7461f0e816efa452e4ea9fc42e46e921
def AvU:_I:=0x35638e35e650832c332df86215b71669f6fc40
def AvV:_I:=0xffd3d08e2f1129b9299c547f00fb211eadb86a
def AvW:_I:=0x1cb0f170b3c428f919dc190d1ef6dbafc5c8ec
def AvX:_I:=-0x7e476bc96b83b0da0a7278da9bd1c1b27b874
def AvY:_I:=0x834ccc8685d0f0a43f7eb3ad00eddb0ccce8ac
def AvZ:_I:=-0x3bfc80a9ae76867d1327dd6c0a59b4492e050
def Av0:_I:=0x697e45526a9c0cb6b7de2b81f80bd02d07f8
def Av1:_I:=-0xf1636d56a1c489d8d721a634990ab768384b0
def Av2:_I:=0xaf7e12f269acb5142ae5529b572deba8a1a0
def Av3:_I:=0xccc6b05ef1fe80ce6988e7991b3abb4aac068
def Av4:_I:=0x107134e25c3195bac1a83d082261cd59d6b9c
def Av5:_I:=0x12a9d45ba46d71d50a93541bd3c35820d4eb5d
def Av6:_I:=0x1d2695a71142d15c7e0457f00b2e984d311990
def Av7:_I:=0x3bb9038af837ae765f574ef602db7bf97f3d8
def Av8:_I:=0x249cbc8d4d2811d866c2da131e1d212c7fcc8
def Av9:_I:=0x1998d60bde3fd019cd311cf3236757695580d0
def Awa:_I:=0xb745290e2c07821af2a2c0abb79e697b9c88
def Awb:_I:=0x55023ae655c97b20072c445081ad2da6bb4
def Awc:_I:=-0xf57aaf65ce2dd95295b0b5ef49b6409e685bc
def Awd:_I:=0x132cbc9d89fa9bc44265361329d8c9479aed75
def Awe:_I:=0x3d5beac43d2e9b0d785d5540afece60f2c110
def Awf:_I:=0x25ef7009b1fa459c34bff9a7b46e1d47e7a5bc
def Awg:_I:=0x543ca27621364d2ac926a7b286ecaadf17dcc
def Awh:_I:=0x217cae7f58d811a2172ebf4167271d8cfa34f8
def Awi:_I:=0x13bb28a59a9287c29e6d9fc23b7cefa2e574e2
def Awj:_I:=0x2d26c1aa5bf47978930585a46a043a6eb864fc
def Awk:_I:=0xaabaf77fce382498eeb96f4f67dde56462dcb2
def Awl:_I:=0x67d7b782c2c9ed372a87381483bcffe891c4d9
def Awm:_I:=0x5a7a8e5391e76ea2683014e64dd41336040130
def Awn:_I:=0x908d964cf5e965134467264eb1b65e49ae92c8
def Awo:_I:=0xbeb073472ababee3a5014ba701f4cd98ad100
def Awp:_I:=0xaaa75ee84c67df507e521891944a7e76633f52
def Awq:_I:=0x33f3284e30fb927ab92092c43685c151f5d318
def Awr:_I:=0x67eb501a449a327f9aee8ed2575066d6916239
def Aws:_I:=0x39841b2cc978840f1d0a189ae5848606d667d0
def Awt:_I:=0x14042f0a88f0d6c5efe196363f80ac91a3520
def Awu:_I:=0x687ac800bd3d9042154ad3cc2134f10f81db84
def Awv:_I:=0x9fc28fa31aa3ca615068f72ff4b2541e77d854
def Aww:_I:=0x366a62389ae6d20fbe19409478196b13f0f1fc
def Awx:_I:=0xd0f590017a7b20842a95a7984269e21f03b708
def Awy:_I:=0x2e06f3b85929ffe2e14ffa2100367fc586b55f8
def Awz:_I:=0x3674ad871cd58b212291f855e6d40f7b11736
def AwA:_I:=0xfd0a38d885d2f3821937399531381ab673000
def AwB:_I:=0x14e2647a29629a2a2ca2eb7c5ed21fdafb505c8
def AwC:_I:=0x675c9e3b87346b4a2454d93098315f9391a604
def AwD:_I:=0x4444800ced910c68f019ec45dd1c244b09
def AwE:_I:=0x22a752c8f8fa64c4a89801bb4d5cd222054793
def AwF:_I:=0xf4ebfb9bd1b7a9f88f1fafdfcb6369ce730d2
def AwG:_I:=0x8ba16f5471a8f8bbf2fd9abf5c605d80
def AwH:_I:=0x5cae0f8d5bc17cb71f82aea624614d18f3af480
def AwI:_I:=0x5914c2a18ceea2adb605f6c12b3909b271c82600
def AwJ:_I:=0x6d2fea47ba345df195f29ccb826c5d277add0400
def AwK:_I:=0xe8074234aa4e3b123f399d2f2010a882363115400
def AwL:_I:=0x775e2e707fae9e6602229d69001a69ce163c500
def AwM:_I:=0x45aa0316270b9c3c8603c8ab0906be75adb829200
def AwN:_I:=0x202e372d86f884315cb80add3e68e56fc663f900
def AwO:_I:=0x608aa58894e98c9416282097bb3ab04f532beb00
def AwP:_I:=0x2de7c771abfe5f50467c6a2320d779368406d6400
def AwQ:_I:=0xc9d91b8a2777a896dd3762e9974a5061da5fc0
def AwR:_I:=0x1e9a84f672a994e02efd9c176b3a50cf02af3980
def AwS:_I:=0x193b237144eef512dba6ec5d32e94a0c3b4bf80
def AwT:_I:=0x3a5e08b083af4cb714b009e78d0a74689f5983800
def AwU:_I:=0xd7cd54f436f2017276a9b369c1c6ca49d67f5200
def AwV:_I:=0x92cd5bc83d08882cb3f06b258d74f5c4a6023ca19
def AwW:_I:=0x412a62ef64840bb0c227e2ccd1946a358b573ea00
def AwX:_I:=0x632f88a0e23bf1beead2c64f3693369abae3e8232
def AwY:_I:=0x3154ad8b6748b5e9840125e92d0897b1761e70304
def AwZ:_I:=0x458c83b9acc0cf081b54c10d565abcaba0f663752
def Aw0:_I:=0xed182739abd915b67bf02a0f01c3cf78cf6c2570
def Aw1:_I:=0xf4d427b3954ca70177ece0bb59d286781579cc0
def Aw2:_I:=0x538ab25d1456d6eba7a734e72fbc0373a37b36300
def Aw3:_I:=0x10e0f4b24da3b9c145393cd188cbbd08450c5c40
def Aw4:_I:=0x1e31bea76df10620c8d2141181f60bf18ed86b8e00
def Aw5:_I:=0x231bde9b8aada761f9694bb145e299e3c76b4d000
def Aw6:_I:=0x89b5241be3629ff95032451159de8bdfb86800
def Aw7:_I:=0xcdf4945693034e08b7cd1254c29f55fe8f4ca000
def Aw8:_I:=0x15515826cf7dae068827050f4151c40c04c9f218
def Aw9:_I:=0x181e2988afe7b8a077cf9ab108e46330b38461200
def Axa:_I:=0xac7cd5d54e52c48db3888c26fc98a4d1fe69c600
def Axb:_I:=0x1ee0ea9d8a79f9dbd9f592d095f443b15e0f0705
def Axc:_I:=0x29a54597198893c2588ba4b832b835666aff6f000
def Axd:_I:=0x9412be8b0573d47a1e6249ab5f00bdddee36e000
def Axe:_I:=0x90040dc8fc1f54e666122b92259c2f461451f8
def Axf:_I:=0x70bb32aac381da3e9ea84840f34d479d576ffc30
def Axg:_I:=0x2957aa6f2b2e96648b7938870cb9214c90fd4975
def Axh:_I:=0x3e59aaaa52b5f396591f476efba4aa65098986a
def Axi:_I:=0x203044e9ed2e4a0415a555b4f3fe8ff294be6f700
def Axj:_I:=0x58fd0c77113f7732c91998126671038b27dc45000
def Axk:_I:=0x4a52298f3347198a526db9f8b6d8956d293cd3494
def Axl:_I:=-0xa918cc002542c75dedfc6c616cf3eb6c0327fa48
def Axm:_I:=0x199033d561c1fc71ae5889c3d0caaa4058fc71d4c
def Axn:_I:=0x1054c56a6375890ceacd1ef7b78bf068f67387b0c
def Axo:_I:=0x53c4fd7893086de0cd94be3efac57d23ac26a63a0
def Axp:_I:=0x8d5d03c904c803cb6c84a98a8cc85fdd4
def Axq:_I:=0x2c6f9722679a3957087788f69e46dcf0
def Axr:_I:=0x1a9776f38ca43d2a4f654a688ced2e29
def Axs:_I:=0x146a903af1f8577f837975bf30c9a25f
def Axt:_I:=0x88945692eadeaaa717335558115ee3a0
def Axu:_I:=0x46b401c5c1925cec8de1e55da1b22ca0
def Axv:_I:=0x17a73839386f20d3fccaffed76a97de0
def Axw:_I:=0x126df3b769d3c4e7da035cb1eede8820
def Axx:_I:=0xa7be9ffe2e3b8a39da16ecf747bf680
def Axy:_I:=0x3bbcfbb30fb313509b19f320bc499960
def Axz:_I:=0x7e186c9307faf2037991e6889ce2ed20
def AxA:_I:=0x4b65ac0820c862b201f8569b21546e0
def AxB:_I:=0x296ba7836d797c5ac44d659deb24f9400
def AxC:_I:=0x51dbed89504a4f840593dbfbfc78c000
def AxD:_I:=0x71db7f659d5cb358c38b2c3149e1a800
def AxE:_I:=0x1f81cf7a112eab1bdcff88f2f4ccf400
def AxF:_I:=0x43a5a46e50f61ec97f69b8aad1c62000
def AxG:_I:=0x8bed4e56d0850624c43e181a8bb87800
def AxH:_I:=0x2560647de8501b93613f6529b38fb80
def AxI:_I:=0x188ad0a83b7f2b53510feba80dc657c114
def AxJ:_I:=0x73d288ee8ceb963c476a493aac517800
def AxK:_I:=0x7b6edcb4e6e549f1c22f98e5f08bf3f0
def AxL:_I:=0x49dd9fc0f872e2cadc8b2405f93d8039
def AxM:_I:=0x38b63b4e67400f7ea6187ff6a3f734cf
def AxN:_I:=0xfd356b3a9feb9289c79eda89b66cb29
def AxO:_I:=0x3ad98ef1328ca698f499d2a672205b00
def AxP:_I:=0x2dcb11f623fda48bea6f565ebf82bd000
def AxQ:_I:=0x13d7c0115fafe346484810b4a73049e
def AxR:_I:=0xa809a7e05ba390949aa82fba6eefc000
def AxS:_I:=0x2ac8158c74025ae81ce67d0f6d18a400
def AxT:_I:=0x444fa56e7c52b3ba8ceb05d23b30f3c0
def AxU:_I:=-0x298a998b5e075cb3b861fc0422a59f62
def AxV:_I:=0x19a33a763a0d3aa458bfacbc360a3000
def AxW:_I:=0x123bf561a1cc69d6c60ea83701404970b
def AxX:_I:=0x1652b8138ba5dfaf115112cb3c16531c
def AxY:_I:=0xb6dafda7014d62b0480e77f4646c5f03
def AxZ:_I:=0x35dfa3565c62a96e0192027e16533413
def Ax0:_I:=0x1cc75368f5779ad5123786e5eb6996d00
def Ax1:_I:=0xb3b8a315524b2a256c17dfb5a178ed
def Ax2:_I:=0xbe69a5a8b26c61432fa1ee7df7d4f13
def Ax3:_I:=0xfe3326280c6ef2169b926000
def Ax4:_I:=0x2a7a3750f8a87e69aa386c000
def Ax5:_I:=0x22226e7726563943149740000
def Ax6:_I:=0xf93f43294c21b3b1cf528000
def Ax7:_I:=-0x12f9cf836b5c50051ab1ddf9c
def Ax8:_I:=0x58086fc9da3b19882ad8ec000
def Ax9:_I:=0xb0f986e8ec286e526c88c000
def Aya:_I:=0xc242d28143017c7f68aa8000
def Ayb:_I:=0x2fd85179f7cca9334fa938000
def Ayc:_I:=0x1f6a9ee269e5f784836fe0000
def Ayd:_I:=0x2723eb5c642e94de7f8910000
def Aye:_I:=0x2fe113fa34aad58d0e1832000
def Ayf:_I:=0x93828513f62b23a2012000
def Ayg:_I:=0xeee7b723eba156c2e418b000
def Ayh:_I:=0x139e29c01c893afebf4d1e000
def Ayi:_I:=0x106db2978de6b1aecc3958000
def Ayj:_I:=0x7235e411505bd292385c80000
def Ayk:_I:=0x627564be9d48978dc7868d000
def Ayl:_I:=0x7402dbf12ebd196192a004000
def Aym:_I:=0x12d99287d9239482b54320000
def Ayn:_I:=0x22fc1cbf2e367a97f53d3cb98
def Ayo:_I:=0xb99e2cb51794f568ea99a000
def Ayp:_I:=0xb8632658f3b5ec8a816800
def Ayq:_I:=0x2ec3bcc0725f18507fe71c000
def Ayr:_I:=0x3538d607742724dbaccc9178
def Ays:_I:=0x2b13fdcccea2cb0c7fd99ee88
def Ayt:_I:=-0x8329f0f146ece962d7f314000
def Ayu:_I:=0x40bf086d036283a454e31178
def Ayv:_I:=0x37d454713277079b9547f8000
def Ayw:_I:=0xf56e11755a5e0f1f30ad5000
def Ayx:_I:=0x11b5829a9383386256851541d
def Ayy:_I:=0x7342c0648b11e390a6ea0a726
def Ayz:_I:=0x14411e5bd17847ffcc7dff8cf2
def AyA:_I:=0x45f8397e5c6cf52fea7a79730
def AyB:_I:=0xea4b2f2a83627e4836a46da0c
def AyC:_I:=0x2f1e800510a276e22aa77d1a0
def AyD:_I:=0x339b1c1519efae88e59b3a955
def AyE:_I:=0x2d34fd0f4fe8de029f5ab7225
def AyF:_I:=0x54d91ce0cccf29304b7f56f0
def AyG:_I:=0x371e2de03cea4ec8c2f23d6c
def AyH:_I:=0x2621d032001bfb5245efe804
def AyI:_I:=0x445ba1233561c6b1b92ea88e
def AyJ:_I:=0x91add2f5479da831befee74e
def AyK:_I:=0x1b99c96ba9aeada39f63445e
def AyL:_I:=0x251fa28a9e50fde1c88520000
def AyM:_I:=0xa8d3ca16d36aadb7740e064
def AyN:_I:=0x48b331a66d91887c62fe5370d
def AyO:_I:=0xc9e248dd74b561b13e6308f3
def AyP:_I:=0x205091594d7c7e87b23ca6000
def AyQ:_I:=0xee7c51e264055de11fc56000
def AyR:_I:=0x117ee95821372eff21ce328b8
def AyS:_I:=0x4635dcca45d2074f2c65dc00
def AyT:_I:=0x128fd1454f287ef0e44290000
def AyU:_I:=0x8d5fcafadc8ad9d44f7770000
def AyV:_I:=0x35ce2dc0d83182c4c53410c00
def AyW:_I:=0x1b4a390c87180952b208ae000
def AyX:_I:=0x4666ad11ef99c98d2a8834000
def AyY:_I:=0x1155e1d52450788c047285000
def AyZ:_I:=0x25a0cf93fd2afc705519ac800
def Ay0:_I:=0x2fec9485517496a12eb28f70d
def Ay1:_I:=0x8197cf65f4d49d029e2d7c000
def Ay2:_I:=0x97ed079c49c184afc6b85064
def Ay3:_I:=0x22abc3aa48a0f11808e50a000
def Ay4:_I:=0xbc845e379f64f67993ea4000
def Ay5:_I:=0xb99e7703a9d507fed28e50000
def Ay6:_I:=0x16605c5ea7cc48b7fe60384000
def Ay7:_I:=0x128fd1454f287ef0e442900000
def Ay8:_I:=0x1e8680d203cfc8284169eb770d
def Ay9:_I:=0x8b36a187d1afb80eaff338000
def Aza:_I:=0x10349ef454040c608d9a2c000
def Azb:_I:=0xb6bca01bb3c61db6c0940000
def Azc:_I:=-0x97effd17ca59bd125c663e000
def Azd:_I:=0x30e1e45fe4aeed1f484d50000
def Aze:_I:=0x42aca3e6ae350ea13ee74000
def Azf:_I:=0x1b025e41e15c14a0ec00f4000
def Azg:_I:=0x1a49fb1b88685eb4617f8c000
def Azh:_I:=0x91600854b409d5b77b9a32000
def Azi:_I:=0x1a86574f27c91f04ae1de2000
def Azj:_I:=0x6f1f000e81723519b28c4e000
def Azk:_I:=0x26dd09d751d239469847d6c00
def Azl:_I:=0x31033bc7b2ef5e5e3274c5400
def Azm:_I:=0x3cd0c91fa51580c005099d000
def Azn:_I:=0x995e3f24a8448cd257e97000
def Azo:_I:=0xc8aefdbff0e542571b339800
def Azp:_I:=0x167f471361d5e4ec1f4962800
def Azq:_I:=0x89b61ae9b796bef748e12000
def Azr:_I:=0x7e2fe884285b602ea0caa000
def Azs:_I:=0x41cd02673cae78a971408c000
def Azt:_I:=0xa83fe0b035cf2ae8d6638000
def Azu:_I:=-0x1f52d6746b715fd4e0a9088f3
def Azv:_I:=0x5e27748368ce056e8b3e74000
def Azw:_I:=0x128f03f274f40f6fec093770d
def Azx:_I:=0xef40b3fb3ad6376e08234df1
def Azy:_I:=0x92c2e9653c4d184abf1174000
def Azz:_I:=-0x9cf6994aba533d48ef5648df4d70
def AzA:_I:=0x4d51d6b9b7e6fa225cf8c5307000
def AzB:_I:=0x14366d4c3f193c74301661b953400
def AzC:_I:=0x117799cac1855b6d8e7df02c3c280
def AzD:_I:=-0x44c5067783283420737e8a17835c
def AzE:_I:=0x4ebe55b78c33b77b3f17ea54800
def AzF:_I:=0x1c9754862c948326751381d7cfc00
def AzG:_I:=0xdd7751143a51740aa173430da800
def AzH:_I:=0xe86a63a54a54a520e519761ac00
def AzI:_I:=0x223543eefb701f6b7f3bcfbad6c00
def AzJ:_I:=0x6ebba88a1d28ba0550b9a186d400
def AzK:_I:=0xd3b829fe5fd69503e5f3a7de7800
def AzL:_I:=0x2a37f35d570039030918fd0e6e400
def AzM:_I:=0x167075d3d5a078d0d425a38935c00
def AzN:_I:=0x3b0ec049a926c99c6f51efbf600
def AzO:_I:=0x13d6abec8d75efe7b60e856b3500
def AzP:_I:=0xb74631de574bbbbc4d213cb88c00
def AzQ:_I:=0x4d2096c0d875b5585f87a6540de00
def AzR:_I:=0x3648db01b8d243d570312001dd000
def AzS:_I:=0xd1287a993aa3c77f9ff639621a00
def AzT:_I:=0x2cf96cc9ddd3e47d50d03e662f800
def AzU:_I:=0x1bea65e51afef90733a03c0014400
def AzV:_I:=0x49d03e2f6fe54c440be3d1928400
def AzW:_I:=0x16c365aca5adbd7814b0eb3b3400
def AzX:_I:=0xe25d281640a8089b0e24a9c6800
def AzY:_I:=0x6c6e8064335ead43691373c4c4800
def AzZ:_I:=0x55dcf601b0da18f479e7b39b18673a
def Az0:_I:=0x14c528deb2dfe98476b8c9abf89400
def Az1:_I:=0x446ca21de10b7f750def68ca9371a
def Az2:_I:=0x23b6f089b779ac2735be0f3ff0cda
def Az3:_I:=0x2fb51d1d33554e78576e025921978
def Az4:_I:=0xad8ef361bf6b96fda11a60e0fac
def Az5:_I:=0xa5bc28056db187e5b40b338b8ed1
def Az6:_I:=0xeb287982468e7e17e7c07295c0
def Az7:_I:=0x1515f25e7e6abed270813d38c1880
def Az8:_I:=0x4b4eda93c971da3645cfce4f3500
def Az9:_I:=0x125554c4d5f76402b80b469921b80
def AAa:_I:=0xe0ba891fd25593c8753eea005dc0
def AAb:_I:=0xa576aa0c3435fb86a73863b98080
def AAc:_I:=0x1309a14a6b0f78909d8dc928280c0
def AAd:_I:=0x96a5ecabbeb31b972a4faf4247800
def AAe:_I:=0x889f1200dcf35191ff8bd88f26400
def AAf:_I:=0x385430bfe17a871be99f04d3e6800
def AAg:_I:=0x581325b86f87963546e0b3497ec00
def AAh:_I:=-0xcab668bde015af117ad00b85f700
def AAi:_I:=0xad5a8a8acb26fd9a458735026a00
def AAj:_I:=0x165e418ade5eeb675abf730472200
def AAk:_I:=0x7e7d8499a05922b4fa44f9a5e400
def AAl:_I:=0x27552c721f158cd0e09556fd4a00
def AAm:_I:=0x1ed41f8f1184446be751af7166600
def AAn:_I:=0xb2f03984fa0bb4120e8c6424e00
def AAo:_I:=-0x2b56a2a5a71fb83a2d9700ab5e80
def AAp:_I:=0x194c11e9f10bc915af7396ba3a800
def AAq:_I:=0x1fce09c0811d43d8dafacd8c4f000
def AAr:_I:=0x3d61fe6e9f33db76628854c2fc400
def AAs:_I:=0x243aa55298138ef672ffcc53e0800
def AAt:_I:=0x1449417bd0cb0ecc756bfc20e6400
def AAu:_I:=0x92b1d74cbadc01c5d2982cd870800
def AAv:_I:=0x1397b0d39b204b27a1b95e1f0b800
def AAw:_I:=0x1a3cde8e927cfd3dc8093d27cfc00
def AAx:_I:=0x2f4ce137a68ed81a99474256dfc00
def AAy:_I:=0xebfdf74e8ef6be5cafc4da6f5400
def AAz:_I:=0xbefce783f9b918fb2615a0a7f8800
def AAA:_I:=0x192112da82fbee0e4c290c98fc800
def AAB:_I:=0x18ac90f95e5c70f2dfccb2e97a800
def AAC:_I:=0x242af2405d3d466c91768cb877800
def AAD:_I:=0x339d352e392ba7deffde722c0b000
def AAE:_I:=0x302592928edbd8e7461b5783a800
def AAF:_I:=0xd60eaaa0bfcc3fbc4191a24eba000
def AAG:_I:=0x1483ebd4c1c4e64e1376a5de09000
def AAH:_I:=0x33a9810b5151c2db786c0063f3000
def AAI:_I:=0x1fda9e49caa076a82adf5ce34c400
def AAJ:_I:=0x29c0ae8055c6c8bd8d2327bec2500
def AAK:_I:=0x2a62e722b6bd985e8e79a4b624000
def AAL:_I:=0x1eb1434bb037ec0fc8901dd9ef800
def AAM:_I:=0xd171839afe9537fc08df3b93c6800
def AAN:_I:=0xfe6c4cf008dde8ddac43f2315800
def AAO:_I:=0x3846a8111288ca9bb11e671ee6800
def AAP:_I:=0x2914ec554d0e86289c442a5933400
def AAQ:_I:=0x2ae7f841c6148aad9b4fc16d7f300
def AAR:_I:=-0x36f4c3a78cda7cec3e0beb8188400
def AAS:_I:=0x13e5b51661c38bfe10711dd9a7c00
def AAT:_I:=0x1c59c3af7a153b5383fc8c6a5800
def AAU:_I:=0xf1097aac6451c5beaa19186a0c00
def AAV:_I:=0x15ab51515964dfb348b0e6a04d400
def AAW:_I:=-0x288ae1bf93378969e55ccf1acb00
def AAX:_I:=-0x22f64cc12808a859fb12af6048800
def AAY:_I:=0x29a9c837be36b4458baa22c18d000
def AAZ:_I:=-0x288ae1c57be37b111dc735f05300
def AA0:_I:=0x1ed1a353578d257b090b16eb48c00
def AA1:_I:=0x49d270591f1a832feef138447400
def AA2:_I:=0x2f455f8d39c35336ac400
def AA3:_I:=0xe0605d3aad5f9f8df0ab8a98d000
def AA4:_I:=0x224ff5ca7523a93838a63b8e94c00
def AA5:_I:=0x44c5067783283420737e8a17835c
def AA6:_I:=0x285fe34211faec0dd65a27fbd1000
def AA7:_I:=0x12c7eaf180ef4f51e61e1d49dae90
def AA8:_I:=0x63db511251106e927dbc36e09fc00
def AA9:_I:=0x2f5c57f468b83b3ec05a8f2ddf0de
def ABa:_I:=0x3cf2d2ac9582d53b6190ba3dff400
def ABb:_I:=0xb8e45ca9111ccde086e6f49116a81
def ABc:_I:=0x32b295f0d8831211eef5ec0b08c00
def ABd:_I:=0x736fe69cd245d02b69ea5b970090
def ABe:_I:=0x1ecdc71d1aebea3aac2850fe2b200
def ABf:_I:=0x108c9f1ebc493e3969542a738e300
def ABg:_I:=0xa22b872d923db2e158c673176c00
def ABh:_I:=0x3e7b246ade82e46fc95b6a8e6ec
def ABi:_I:=0x572f1e3640ba7fcca40ee32f0650
def ABj:_I:=0x10f018c46843ba904429d8b83150
def ABk:_I:=0x7d6bd5bf66e6ffbe436bd10e4520
def ABl:_I:=0x33034313bf439651ce1e54d55868
def ABm:_I:=0x7a12dbc07d86de8ac9b2960729e0
def ABn:_I:=0x5a9cdb3c6cb5abe05c69f5f88a20
def ABo:_I:=0x44af2c0bcab8c8fe6f558c861da0
def ABp:_I:=0x1243fb686aa0dc2b179d837ec28e0
def ABq:_I:=0xcc0d0c4efd0e59473879535561a0
def ABr:_I:=0x42cb7d4594d3f3356d56c8942234b
def ABs:_I:=0x8708a3639316248cb83e4eb2bc00
def ABt:_I:=-0x2a12117b0081edea9d2029fca7000
def ABu:_I:=0xac55be4ff566b430898f9d99c00
def ABv:_I:=0x83fed382de080942be58fca9e800
def ABw:_I:=0x423acfc8e752b122983c4a6294c00
def ABx:_I:=0x7939779ddeb19dffb5c002d04c00
def ABy:_I:=0x4b8cff1e88b482fcd7244604fbec
def ABz:_I:=0x23715d50b6573decffdbe3838d200
def ABA:_I:=0x390e8d323826110f35efb6ad81061
def ABB:_I:=0x6bcce4bc8c0c0a5fc899f415e107d
def ABC:_I:=0x86175875d99ed24d4da1060e43400
def ABD:_I:=0x69536b0ddf9b1c79b1d64d2513800
def ABE:_I:=0xe4ce20ad4a1192ae24b173104d800
def ABF:_I:=0x526bb76439dd438ba51d2e4b29c00
def ABG:_I:=0x10c3e329db4a6af45536b501b6f9f
def ABH:_I:=0x204c7a90a72b4f3574bd4c020a400
def ABI:_I:=0xf063b78123eb59ff12d97f00f8000
def ABJ:_I:=-0x230a795208061560bf6673cc2ca14
def ABK:_I:=0x59b8fab50c24d741a9200edf6fc00
def ABL:_I:=0x13603e119740999f112f4a4720000
def ABM:_I:=0x443e9ef6aeb2a42ea329c8740b000
def ABN:_I:=0x65599d6977032844896d2a7d09061
def ABO:_I:=0x3f81d4854d2ef32a751c80465907d
def ABP:_I:=0x13f807b88a9d88a027f81056d1400
def ABQ:_I:=0x2ba86dbe5bb175388d83bb48da000
def ABR:_I:=0x62e83d644dfd135ad3364bad61000
def ABS:_I:=0xce4f136689789c615a7b9e468a14
def ABT:_I:=0x43c5f0552fd3a3cb7c24a18ce7e7ce49e7197
def ABU:_I:=0x26c54aa6ee840bae2762fed140a4fce9646398
def ABV:_I:=0x2ffa7f2fd1efc4daaaddade10ecacf1e29b98
def ABW:_I:=0x17d60dfe82b960aa6dca44ec808bbec2092a0
def ABX:_I:=0x114b26998e6b309c533480da37dc6d8944342b3
def ABY:_I:=0x4fc9f6796585206b6647c62434c95a00
def ABZ:_I:=0x1693a368475814d1c73fbbfc3cbf5da116ac5
def AB0:_I:=0x1693a864e6bfab2a19467260b921a0edac4c5
def AB1:_I:=0x44a4abc0a4408474065029d8fae6b9533d2862c
def AB2:_I:=0xa10cb34a42d63e986b0f5f5b9a86e418da419b
def AB3:_I:=0x48050738e5e36d15110aeb13613bd19b6edbb0
def AB4:_I:=0x7c772c5978f41a4ffad8f592fdfac4aa6ff618
def AB5:_I:=0x3d61fcd5610b74335c9583159b5df0620120fa
def AB6:_I:=0x2702925087c099608933627110a25de1bc
def AB7:_I:=0x13cd53e08e45f0706056dc6b07a2c138030454
def AB8:_I:=0x8bf48fc6c0fb3c8e08a4647fe1efaa2cd4078
def AB9:_I:=0x107ff5a4090fa46b27acf96808617a5a4ffa3c6
def ACa:_I:=0x3e52c316fa9551092277aade2a79b55fce8a0
def ACb:_I:=0x2ba7b6ff9a4f6bd586a4252d8541ae9b1afb9c
def ACc:_I:=0x2eaf189142f452bb7327bee87959e857fbe57c
def ACd:_I:=0x4984771b4d272090f1697d3f8e6393a7aec67c
def ACe:_I:=0xf0c555fee4c03c035e08dfc4ffe15c66b2a98
def ACf:_I:=0x5a2163aa7cf7d7352b6a95330280994f46874
def ACg:_I:=0x4a8834bfb00ef65f3d7f8b1d2d242d153f571c
def ACh:_I:=0x1d3198b45ff43ac2094cbad2e32ea9dc216cb0
def ACi:_I:=0xccbf5f0ef87626a5ec37bbdbaf7d3ce5fd94c
def ACj:_I:=0x8488ad7f93f5294147aeb91aa82756ba985c2
def ACk:_I:=0xca4751343118b0cf0fc47d3c8d9df3c870b18
def ACl:_I:=0xf0dd1837e8db33170db9446df29405f4f147c
def ACm:_I:=0x25f0e1b0cc03ee8ae9d7011ae14da47eeead28
def ACn:_I:=0xb82d576193164e2e6d58e1d991c3070b229de
def ACo:_I:=0x55cdd6b0cd50a59107e4344f39a067a80c727b7
def ACp:_I:=0x1d5be3069056639e892fd8c3bcc5a5bb77820
def ACq:_I:=0xbdbd209b851371d41dc13893553ee2e0157fc8
def ACr:_I:=0x2776514b35250f853cdb3f8476f9df45cae9c4
def ACs:_I:=0x4c42cb0e4425d521ddc7b1a68b95e06378d04e
def ACt:_I:=0xf57aaefb6b8fe2208edad166ea0365ad5be3c
def ACu:_I:=0x2a9d2e9c44670986c6c758f7f331571aaa0fe4
def ACv:_I:=0xd423c0e0a855a9765a2403e9260918ac35be4
def ACw:_I:=0xcda46b6ba7480588fd71b44bdcfe85019fa1c
def ACx:_I:=0x1bf7802498fc6369132d3834bb12254a9ddf1c
def ACy:_I:=0x36c651b16f20962d7dbf841186b364cde5f578
def ACz:_I:=-0x246ae934a3517608631b07d891bc1ef8f57008
def ACA:_I:=0x43d8bc84fe3f8ee2c1cb19b231c6329e0c4f88
def ACB:_I:=0x5b313adf6c482cc2c06d2da192745617ca9e00
def ACC:_I:=0x246ae92dfd27969542ada9900bc0f149e4a888
def ACD:_I:=0xc43d791f998c0455505d3eb16a57f8d5f1ec8
def ACE:_I:=0x3b02ae47f868de0f6e7ff621518ed836f69008
def ACF:_I:=0x10a7106d41bfeeaf2768dfcbeaf783cb614de8
def ACG:_I:=0x3d53391a16d7ccaab5e52f06641a3f25b8c20d
def ACH:_I:=-0x2e0700e316a898bf7c11221cddd22c1db39134
def ACI:_I:=0x398635d89defd34cc72fa2397d8a5bd6d0c85f
def ACJ:_I:=0xb813c04cb78bd1286917ffc20fc6b22d84330
def ACK:_I:=0xff06b0b3015c71601584ccf1850788f431c
def ACL:_I:=0xd447e66cfb9e1511a85a256fdae1d45517d9c
def ACM:_I:=0x5e6df31bc20fe5b56c6c311afdfac6b5df8cb4
def ACN:_I:=0x196a3a1ff1ef5d6c4e8dbc94d6f6ed5bb6a98a
def ACO:_I:=0x36406567367fe07278b296029551032e0f5b04
def ACP:_I:=0x4547233a23ff95af17f31691cde9afe205754c
def ACQ:_I:=0xcb55edadfdd2a83f668c608ebe68832e0a2000
def ACR:_I:=0x6594dbe34059c91b45646b81102a4c7596c880
def ACS:_I:=0x5f735028e293395034fa693cf505df6ec7ba
def ACT:_I:=0x3186e622bb35f92f4d15daee14181d3b93d2e0
def ACU:_I:=0x1d8dd4a1d55c91cb97e00057cf97a9c272138
def ACV:_I:=0x27b45b59801116269da82db21fa0942704f6c3
def ACW:_I:=0x615785d16b014f747084ff963caaf7f7a846
def ACX:_I:=0x33d1defcb044efc96ac2b4c4843db847f73f16
def ACY:_I:=0x21784b38a9c0faa03fa3db38b3577acbf76f8e
def ACZ:_I:=0x1a096a1ec745ce33f9b3a390cb8f459d30e42
def AC0:_I:=0x11b7028ec9897ee783351a3531fb6947153340
def AC1:_I:=0x5dcb9999914858221957e76c2e4b93fbc8e48
def AC2:_I:=0x6fa042d40313a1a918cfbb8cbc9c72aa1a30a
def AC3:_I:=0x2290fb996a2741ce3f78782042bb06beb890d2
def AC4:_I:=0xdbcf4c8fc12052208dd2fac807c410991f89a
def AC5:_I:=0xc95782eeb9850d2fe79ee0bfede6fd6a147a8
def AC6:_I:=0x1cd3349e868b82c17dd41f19031185ea8e2358
def AC7:_I:=0x2ce127c8a2edbaec552c819a3157d6c403ca8
def AC8:_I:=0x9adfebd906124cd21d1cc2b46c04cc1ab5c20
def AC9:_I:=0x152585900ce8d1b3261657cdbc7553370cb26c
def ADa:_I:=0x9e74c5e55ae4ed53115fdef48d10ac6a06558
def ADb:_I:=0x1d4c3bbb0ce680c2b5a85e476629513f7cc3f0
def ADc:_I:=0x22a7f5ca99b447827cca4b0a22d181c1fdb568
def ADd:_I:=0x17ad63f9ecafd61cbe1d261c4762b929e025dc
def ADe:_I:=0xd9ddfb297832b1f5b393f2c966f7d8c40993fc
def ADf:_I:=0xb7bcc67712ab10897833a93f6e91e2794bf2c0
def ADg:_I:=0x728206c6eb78c654fec3c88bd7abd09b2d682c
def ADh:_I:=0x45ea3b5f69ce0befa331867f5a39c188bf2c7c
def ADi:_I:=0x23a9d12fedaee3398ea5dc97576e2d5a20b0ca
def ADj:_I:=0x92533f19cb70c3ffde683d0bdfa8138f97838
def ADk:_I:=0x4cfdf69d97ae12d3caacd4628a75dba7b8e33a
def ADl:_I:=0x5365ed4dcc0f44aa88db3f6454e73080be03e8
def ADm:_I:=0x674950fc01d7975ea91006e6ef97ab6fcd41c
def ADn:_I:=0xb5f3f2ba6e7655ab89956f677cb318e99fcc48
def ADo:_I:=0x5407650bd3de1f3db07bcdb7c204e5fa313f9290
def ADp:_I:=0xd652bc52f2d7b3b0a08cb27dd73e9d1f27f1c72f
def ADq:_I:=0x37074bf53577032aed723f93bccbf16180c90770
def ADr:_I:=0x1563a5fe1c3f74d8e028485b94c73df4c5e1768
def ADs:_I:=0x4cf26101a6a7525798de93a85f2e10ad172e41a8
def ADt:_I:=0xfa1d17286a5c234f847fce44ac70c80633b8690
def ADu:_I:=0x998fcc297d72122d3148edc9096dec1af3d2aa0e
def ADv:_I:=0x27927d15f39865e0443e95a2ba79df4f405ba230
def ADw:_I:=0x23dc7d3cc5bf71a4b573a4c70f6f813742b40ad2
def ADx:_I:=0x1ab9e64f29c1579bf9828a9ea0ae71e580
def ADy:_I:=0xfdca879ee0fcbf0415c8707f1d2a30b8da95ce2
def ADz:_I:=0x244c2816c0b9227387caa3a2c606ffc6356f94fc
def ADA:_I:=0xd111c827978c36015f4f6395f5262f25cb9
def ADB:_I:=0x6a206d877a7ed49a4451854d9cec4388302b323
def ADC:_I:=0x2ee12b28d3242788936510a9d5ee07408405832
def ADD:_I:=0x31f9d56787ed913b594339232515a5b12c667a80
def ADE:_I:=0x50f96022614f8b35369690696cce4b7ba53a1a
def ADF:_I:=0x486d5254c5c946faa2b88d448ba4a0413c468
def ADG:_I:=0xb5cdb1e511cdf7d449a88a5ca3fc187dd30350
def ADH:_I:=0x7923de1851986feec800ad01f1cc06f299dfb0
def ADI:_I:=0x4e625e07411521c19d5af74e4d9bb7fe758
def ADJ:_I:=0xa16ae24cdd0ab3ea95e0471ee986c6b4e7c96
def ADK:_I:=0x28365f93e9efe09d6339ecd2ee5c0e134ffc96
def ADL:_I:=-0x72fb42e1e7725792384090ef3be3b85a6fc14410
def ADM:_I:=0x100ccf5c258e81ee611fa1941af78459fcde05780
def ADN:_I:=0x439440ac683d159adc4f4a03cfdc483787052480
def ADO:_I:=0x2db2441ccf04bbb6bbfb19aace61c0ae14983380
def ADP:_I:=0x10adccd4a32451b37db7460a7db8d5708cdae8280
def ADQ:_I:=0x123cff32422096801db7475b6afd212e2f490e080
def ADR:_I:=0xe6d20021722487298816e3d9064b0e62a7cde680
def ADS:_I:=0x240acd28c020940e535d7cced54248a625e09c00
def ADT:_I:=-0x64d46b09fa1dbe0134cb1dd9797d7f62e7b18904
def ADU:_I:=0x1160a2ea8134476255e880bf26d23e74adb0dd80
def ADV:_I:=0x35f3553d0dbc805c9daa6cda7071b292759fd4800
def ADW:_I:=0x1e50be73c4f9c9b7c4af80679a687bc88e0b07c00
def ADX:_I:=0x1f645e11fcd10c88c5dad37a54d19b1f648999400
def ADY:_I:=0x1c287047d61973ab31210981969bc8c1cd9779e00
def ADZ:_I:=0x55d84d5fa69e219ad8b044682585fd28511ad1300
def AD0:_I:=0x6d5eaf2e58cb17293f52e018c89aef7768f034f00
def AD1:_I:=0xebac4655d270489d41a676ca2f3f2b3ab85a4200
def AD2:_I:=0x8a49d46ae028e3d716d9a508752fa15761e67b600
def AD3:_I:=0x251bb13a193cf86f521dd2ed8590f55e7d91ae5400
def AD4:_I:=0x587f17bd332b6b87befa1de06ba076f36192ecc00
def AD5:_I:=0x2d028c86245f44ae0dedf7841774a2c0b820f60
def AD6:_I:=0x9451f9a6f9f19dc1eb834628166b78f15e013800
def AD7:_I:=0xd40c2f3dad7e1a07ae9428fd5a8c7f7161917405d
def AD8:_I:=0x5e20c7cb913082a9fc00b960bcf2d24d577e05200
def AD9:_I:=0x8f44a8e8633a244ca885c91d15f115fbf182166ba
def AEa:_I:=0x47416c7406f73fa6a23a8c17ebb71400554869294
def AEb:_I:=0x6475a1d34edd9cd2d22516da604a2cf7e88056c5a
def AEc:_I:=0x1c24eb42371ccc2cc11e1e776e088cea0d31a21a
def AEd:_I:=0x1567838a8a2e43bceb3059215ad374820480dfd30
def AEe:_I:=0x461350c82d4d3579f7e5f991c9edf4c05dd1b80a00
def AEf:_I:=-0x17a3eb03f57b353019278eb7893e78f68056c90404
def AEg:_I:=0x1150ad65d15d3ae875e63719d100f0eb077911c00
def AEh:_I:=0x14ed940bfde0b305d93c8cfc388bbcbf985bbb80
def AEi:_I:=0x4b07d5547b9df3d45a9b3e6116161eaecf3c9c380
def AEj:_I:=0xb40a3218917d12b837b7de105dd28b02e083d80
def AEk:_I:=0x98c506d8f67f1f53b3c610526aded56347f9dea00
def AEl:_I:=0xcf4f29b31164531503347762ed7b25b2fef363a00
def AEm:_I:=0xeb02f0a6534e06027ec3fe70d2b6738e8e577600
def AEn:_I:=0x3d3509ece55329c05dfb382ed674a19e055e7300
def AEo:_I:=0x121dd8cadb909d46dee47270e793a0c42281da2200
def AEp:_I:=0x11aacdcdd7cb3169dc16743472630758a6e6bc00
def AEq:_I:=0xb79f1dc6aff97d4119f1a88c835de4da101b5900
def AEr:_I:=0x34f8324c7dd5f7f8577b963e9dcb25b97a7b87b600
def AEs:_I:=-0x105dca166edf24d287918a304b52a283452863c7b4
def AEt:_I:=0x46ab37375f2cc5a77059d0d1c98c1d629b9af00
def AEu:_I:=0x6be6aa7a1b7900b93b54d9b4e0e36524eb3fa900
def AEv:_I:=0x7d917847f3443223176b4de953466c7d92266500
def AEw:_I:=0x48f58adca49b1fe4d9dc0c61704d1182c72fe46000
def AEx:_I:=0x2fbd9223cd07b9ca282de519c165a2af067e159200
def AEy:_I:=0x149d9b592a7734af9f65e6f5bbfb32fb9b180b8400
def AEz:_I:=0xf7257ece4a03f73da95c7c65b658cd97df28c0
def AEA:_I:=0x111ca8c8fc1f91dfab1c5b74f4530ee8fe1a09280
def AEB:_I:=0x2d0d8072f028b911e834dc028a92dacfaf58c300
def AEC:_I:=0x3362168fe1c8337d537d3931fe32ce2d1e4c1f80
def AED:_I:=0x12c6536139faaebae2bf2aab310c62acac5e246c0
def AEE:_I:=0x8683bdaef19e2890e4d8565f5be9aa90a8cad880
def AEF:_I:=0xe50f6df1c13e663b3373fa20dc8586af64e787c0
def AEG:_I:=-0x3b122c5b649b05dc0683f85fb6ed6dd1a072fdd2
def AEH:_I:=0x2f7fb354083c6679a87925284073ca1c5eaf1e00
def AEI:_I:=0x46ab37375f2cc5a77059d0d1c98c1d629b9af000
def AEJ:_I:=0x5a1e0d6f2d8b2d5eb10c7cf3f156964be7f008000
def AEK:_I:=0x55910bee868f297806690546e967cea1dbf9ec000
def AEL:_I:=0x4f2473d51f30ca42a14d61a31f83b49e70be09000
def AEM:_I:=-0x983c793ee81abcf1f94cad21c3abba483109f776
def AEN:_I:=0x15349d93789e21154cf8ef8c6c9603c24f31fa000
def AEO:_I:=0x43a09316cd7fb88b31df0b12115e47485d23eb200
def AEP:_I:=0x5a2befddd36e78cce3e6c40e04ccfb3096183400
def AEQ:_I:=0x74afbef6a21bf67dd3d052c0d892e9c0689440600
def AER:_I:=0xdaa315072897cf3b391d948c4bbb4095e4594a00
def AES:_I:=0x2aace897047896dd42fa70eaf19c1b32008b21c00
def AET:_I:=0x9b4d9ac6ddac951f7646c630bd10c9e023729e600
def AEU:_I:=0x344a0aba7c220665a57340e6f670007c8eec09c00
def AEV:_I:=0x1554dde4437192cec7a97f54a2565f136313f0900
def AEW:_I:=0x943893330d4613c44e47b41aaef090978ae73300
def AEX:_I:=0x18219a72a60892ba745237655fd437bac1548fe00
def AEY:_I:=0xaf6a7d435207e7be5039ccfb04125945ff711a000
def AEZ:_I:=0x36be3d481715c86fc5bf74fde903713beaf09f200
def AE0:_I:=0x21cdcb101d631b86ac0cb01efea1832cb3dbfec8a
def AE1:_I:=0xef43d4a098457214a02d9b197d6f0025e7ae100
def AE2:_I:=0x1579c9c655af5a59444f0b4124285ad04164e000
def AE3:_I:=0x3921921f35b847bd618b99351ec1bedd578c33a00
def AE4:_I:=0xe7c90ebafcf6a09183547d9c412fb0dc4fa5ce00
def AE5:_I:=0xb9a699883339fe2bcfb7ad1f83198c810afb4dae
def AE6:_I:=0x4d678753a6470ed2ae0878d99574a07b529bf000
def AE7:_I:=-0xab177c71cae9c9859beacd7b98489848cd187d2
def AE8:_I:=0x105cc6a0a4c0819ba6cf8b6f04daf2b8bb2141600
def AE9:_I:=0x1c51a1324dd07454661298eba78f823966e75600
def AFa:_I:=0x2f642c04573595a9c4643f8588f525cbf02da800
def AFb:_I:=0x27b596e73fd36d18157c5c320a12547c2e11dc600
def AFc:_I:=0x1bc383ba1105b7d6e5b26dd021d023999caa4a000
def AFd:_I:=0x24680c0537e01f35551bbd683f763d505fb0e000
def AFe:_I:=-0x248a7b60f3b121af640cc0bc7348ca128e851d400
def AFf:_I:=0x217ff572dd87a0c5e7f9b18c9c5d5b37ca4cb3c00
def AFg:_I:=-0x1e0b599c0640604d0540cb0e1ee1b1a3617883d2
def AFh:_I:=0x10486dca7e5babe03fd9dbc86d5f575227e09d2
def AFi:_I:=-0x964eee3904ad22fe28e0605699bc5f7c7495504
def AFj:_I:=0x7429934b2b30d387e5fbad30076bb31d68e10e600
def AFk:_I:=0x21760502ef340784fdb4bc7222d0bc57ee87b1000
def AFl:_I:=0x56218c6a94b5048dfa6277b7aeda98023c03cd800
def AFm:_I:=0x2bb5e3d68acdc36c53efeb4e78505522ab4275000
def AFn:_I:=0x367d63434c3cffa5a509c686674cd8d66dd9e504
def AFo:_I:=0x80c94a994d903f5b3a4a8232a650e9d58c639780
def AFp:_I:=0x4481f7a1b6150c5920c58755ca8bea2891bcc6f61
def AFq:_I:=0x5ba1f816bf3ff74540ab89e06e89ba1e663b3cc10
def AFr:_I:=0x1227c444a52d0e6f78468cd4dd768d633d0cbc248
def AFs:_I:=0x77121fa9c2d9aebc43802e6942ff740319aac8e10
def AFt:_I:=0x34db73588bcb4a883e47ef8ed15e538b36ae96284
def AFu:_I:=0x13df9f238240ed479980e850c701289fc2715fe4c0
def AFv:_I:=0x1931efe1e86bb129b1dba1ff7fe52f7bce89812140
def AFw:_I:=0x127eaf0729374b7fcf73792bf29bfa5d47d97c22a0
def AFx:_I:=0x1e691d1a621b7cec1656e14e83efed4c2ff583a00
def AFy:_I:=0x2e4961e4add7b514d3fbf624f755c42612f2e3cc2
def AFz:_I:=0x917be38d6ba88db42548fc02f5d58d966b963a2
def AFA:_I:=0x10e5102b1a0f4566b713d280f3f7120de1c149200
def AFB:_I:=0x1705620ddaddaa39c622ab4aae9d9c1f9d85abd24
def AFC:_I:=0x6ea4df1ae9cbb4cca03ce06d67393eafd84388f0
def AFD:_I:=0x5c5badb86c537b64b59f8fd20279da29c10f8fc00
def AFE:_I:=0x109b0dd1417da4f84f02ed86c862c49e15906c90a9
def AFF:_I:=0x1be503bb5d5a319139c23a1dfb571cd58ceab73ac
def AFG:_I:=0x6604f284413e293f94593b1e668d4b30326452b8
def AFH:_I:=0x1bf6363131c4f7a9f700ee115bccc3c383b141b48
def AFI:_I:=0x95db52e02306fa7732c59ba5750ffe1b117fa25c
def AFJ:_I:=0x30496e3d16e051ef7ceea5fb48c8ad2d464ae2600
def AFK:_I:=0x1611027132d76828cdb01f2e20cf8adb4acce3000
def AFL:_I:=0x88982853fd22cb7614d7ce94a6ac5f3b7e256800
def AFM:_I:=0x1d957b335393b68de07898c703811f3e9b5dca740
def AFN:_I:=0x2d119bebbc9444b75a0f71b1f5be2fd54c0dafe00
def AFO:_I:=0x1436d87af2646f8e2355ec94b055f2bf371c30800
def AFP:_I:=0x2bbf7945bd1e0943b2edf33d1d0ac62fc39348600
def AFQ:_I:=0x39a2db28c6ae6c3bab37197e4d3974abb8f50f8fb
def AFR:_I:=0x8c14e1a7a27184ea980ce4921f4c4a94b1a3a2000
def AFS:_I:=0x39ecc9b85958edf273b1ad27d6bcd02f984d8d00
def AFT:_I:=0x1d5c458e729b4e6f5730156de917645a879a0c205
def AFU:_I:=0x6a3e6ee70910572cd4557e81f5dc2768180249200
def AFV:_I:=0xee8ff11fb73ec443d4d61c4c786c84e01d56480d3
def AFW:_I:=0x3b5f81f68ec7f3e5502fb7e26f4e5563fc1c4a200
def AFX:_I:=0x4867fc266faf296f109e1871cc6c043b7e60f0400
def AFY:_I:=0x13d64e8693a596bfc8908e0fd7b70aebbefa61a0a
def AFZ:_I:=0x9ddbc4f14a82461e7336dfb6f681e56b13949a34
def AF0:_I:=0xde8e725228cf634d244269c44788c2253647a4aa
def AF1:_I:=0x2f6b3b0b88c50457b2633b9c99f3f64b5caf3ab0
def AF2:_I:=-0x345f537afc63a9081838209a8aa2080a76e7a5b24
def AF3:_I:=0x17d8e2df778a97fc9b3bec761dfcd70d6026c9000
def AF4:_I:=0x1a8de59cc26c9b9b9afa4becbb7a5117af5fda400
def AF5:_I:=0x3f92953f83c990ba2292de57933a808f2aed92400
def AF6:_I:=0x16881eb7118d8b156f634a9113ad3469b6935b200
def AF7:_I:=0x2ff5ea3e51e58a6155760a631a8ae09c4ea1918fb
def AF8:_I:=0x468a836cadb06ef578958dfc286b9a944607ff000
def AF9:_I:=-0x9d77ad6e95bea6aa00f04fb0c89c83d5b5803504
def AGa:_I:=0x23d23d4a95ed3539e8396767a69baf712d3377400
def AGb:_I:=0xed1afbbd22fc87478aa1fcd82c1fc00b56808600
def AGc:_I:=0x5e7c6f8198a76bb1dad0d454442b63a0d6fe02000
def AGd:_I:=0x21ad41d621aa2d148ec5d6a6187c69b500517cc00
def AGe:_I:=0x28e7748fac2ef81fa47b95feee50f6d5a43e64af1
def AGf:_I:=0x19c2ae039ecbf56688d437fa037f3fc56e9e80e00
def AGg:_I:=0x110e411591c6460fec0561eb04eacb857b1125400
def AGh:_I:=0xa37829c9e4b6fef0ef1d539335e68a83498daf0c
def AGi:_I:=0x2706d804671d5b3b1bfec59c637fde80
def AGj:_I:=0x1dc50d6c3fb55fe532f78a691dbc5f000
def AGk:_I:=0x681472d121ee6577e8ae66ecc857a78
def AGl:_I:=0x6537cb6bb736a14f1312cd114fdcd500
def AGm:_I:=0x62d5ca2e8cbb617b1e389068ae5a000
def AGn:_I:=-0x148003930ce5e9d5ccfacdb46fe19c62
def AGo:_I:=0xcaf0ed4af2e25c5c7e3d2a0075526000
def AGp:_I:=0xf4f3574309cb4081a4e735ef110e5000
def AGq:_I:=0x15cada2be57c032678db6963c72fe4800
def AGr:_I:=0x3db7e183370c0dc0c225545ec6340800
def AGs:_I:=-0x6b181bc1b1943a75e9e0eb28c8341026
def AGt:_I:=0xb5efb84ee76dea49eae8240927746800
def AGu:_I:=0xe93510ce81434032677e31f0de128480
def AGv:_I:=0x82a94362735375013968ca90bb600800
def AGw:_I:=0x930872e4502f1e82075329c32111c800
def AGx:_I:=0xc5e05355cb2e7ba310df440e81598800
def AGy:_I:=0x1b91958acf08d5b8615f97d4963355800
def AGz:_I:=0x2ea46f724581acb6ec14b2b383e82800
def AGA:_I:=0x32d7e0717aff5d21098c1a4b6047c000
def AGB:_I:=-0x1340ce465d69bbf712bc26ac077b2cebe
def AGC:_I:=0x2d7bee13b9db7a927aba090249dd1a00
def AGD:_I:=0x915d4edfae8b5e74a08ab5243eae9c00
def AGE:_I:=0x749b169dadc42fc94e33bec0c9c46400
def AGF:_I:=0xc44e1dc0208706870c075edb8b3e0400
def AGG:_I:=0x10cdc3fcd5f6c1a875dd9e5f717e6000
def AGH:_I:=0x1ce1a8da8fc01cd98a94e8340b1135000
def AGI:_I:=0x9d13d110eef6cd9d841ab46ddac53a80
def AGJ:_I:=0x13d8b39d7fce3fee21fa5c4613d2ea00
def AGK:_I:=-0x2016ad1ff1058e9bc9e440740c77f5892
def AGL:_I:=0x3f6b4a276be6bcdce7731d2024a9be000
def AGM:_I:=0x9ec59cebfe71ff710fd2e2309e97500
def AGN:_I:=0x2c2d112ed17e812f91e974fb4bfe9df524
def AGO:_I:=0xd07af67a30db419fb3bf509ccfc5d800
def AGP:_I:=0x11abd451e7aef721b876344c5bcfc9c80
def AGQ:_I:=0xde2df3ac06031eb32a55acd1176250b0
def AGR:_I:=0x84f552c1bf3531d38cfa740ac0a1e6cd
def AGS:_I:=0x6614d126b9d9b57d915f4cbbf3f02bdb
def AGT:_I:=0x3243c8056b3041cc015039bcc0e2f40
def AGU:_I:=0x29b2314ba35f0d1ff0bfdcec298df800
def AGV:_I:=0x3cef38038c78b8c5ffe96144d788be200
def AGW:_I:=0x26a3711a9f3fbb0f2862e607814317700
def AGX:_I:=0x7eeec872c3347e13ae967aa480c8500
def AGY:_I:=0x32694bf681e444f96198db1e547b2000
def AGZ:_I:=0xfc7d104b829071068fef86c4b2344000
def AG0:_I:=0x4f62ce75ff38ffb887e971184f4ba800
def AG1:_I:=0x14378fcc316ce0feadcea28ad48c0b800
def AG2:_I:=0x18130de464dda1dab9f0f7d0c0ef4c000
def AG3:_I:=0x251a0fa01618b72e9329dcc2b840c9800
def AG4:_I:=0xaef3445ce268ea95d877a166cf0e2f6
def AG5:_I:=0x7050283ce329c5d2d71249efa7284000
def AG6:_I:=0xad1a41d58357714e080615ac62e89800
def AG7:_I:=0x60309272d52fc160fdc70f77c0ca0800
def AG8:_I:=0x2adf92ee091f147476908a48b3553000
def AG9:_I:=0x7ef1191b219d962cca6bf453fa8df62
def AHa:_I:=0x1a928bda60cccca2cf0025d4409503800
def AHb:_I:=0x68977471402b223538b5dea779893800
def AHc:_I:=0x1558e3b286d9d82a4c0971d1b27f4c2c0
def AHd:_I:=0x116139884d1f0f23ce227e152d87d89e
def AHe:_I:=0xa046137c863ff2903171727f2a3734b2
def AHf:_I:=0xebaf4c4eac99af5e1a11e86540b5e000
def AHg:_I:=0x53963f7534b6b022a560d8b02bab4000
def AHh:_I:=0x17af2e2aec066359dabe0e9bd9134b000
def AHi:_I:=0x5b09f33e2ceabed973089e772565e782
def AHj:_I:=0x25102bd174c6448e2b5536274161c00
def AHk:_I:=0x7e3f83d1e6c8b133846b15de3098120
def AHl:_I:=0x143ce3ee2a00aa51f8976af578de56686
def AHm:_I:=0x12fb385d0789d276018159470a5d790a0
def AHn:_I:=0x1be98eb27944389c4f9a0b96c11d9bb20
def AHo:_I:=0x152cb43763456b3235e95e664a4d56080
def AHp:_I:=0x1ae21d54d79756f1d63f7838b60f1ee16
def AHq:_I:=0xc11e4be8e3fd4ea78789d3cb63a9e4e0
def AHr:_I:=0x3487b4f43f799d941c5da316751df180
def AHs:_I:=0x7d37b8f702aa145106343542d630d040
def AHt:_I:=0x3d800ab926b1bd8166f0691d4fa4d526
def AHu:_I:=0x1ed3cf68f56de011e175f551be6e2f800
def AHv:_I:=0x4550c872f299ded6e6322d49b4294c00
def AHw:_I:=0x90eeba64b570464cf89775f732e1fc00
private abbrev _L:=List FQ.C
@[reducible] def AHx:_L:=[⟨[AhA,AI],[1,1]⟩,⟨[T1,Fs],[1,1]⟩,⟨[Lj,Of],[1,1]⟩]
theorem AHy:FQ.allOk 1 AHx=true:=by decide +kernel
@[reducible] def AHz:_L:=[⟨[AJ,Pw,L2],[1,1,1]⟩,⟨[Af2,Af3,Ao],[1,1,2]⟩,⟨[Tu,Af9,P2],[1,1,2]⟩,⟨[Af9,P2,Tu],[1,2,1]⟩,⟨[Agf,P2,Agg],[1,1,1]⟩,⟨[An,AgR,AgS],[2,1,1]⟩,⟨[F1,YX,Acz],[2,1,1]⟩,⟨[AaW,Uo,P2],[1,1,2]⟩,⟨[T1,BI,AaZ],[1,1,1]⟩,⟨[E9,P2,AhA],[1,2,1]⟩,⟨[AhE,Pu,Fs],[1,1,1]⟩,⟨[AiL,P2,AiM],[1,1,1]⟩,⟨[AiR,AiS,P2],[1,1,1]⟩,⟨[Aja,P2,Ajb],[1,1,1]⟩,⟨[Ajg,P2,Ajh],[1,1,1]⟩,⟨[Ajm,P2,Ajn],[1,1,1]⟩,⟨[AJ,AjI,AjJ],[1,1,1]⟩,⟨[AJ,AjS,AjT],[1,1,1]⟩,⟨[AJ,Aj6,Aj7],[1,1,1]⟩,⟨[Akn,Ako,P2],[1,1,1]⟩,⟨[Akx,P2,Aky],[1,1,1]⟩,⟨[Ako,P2,Akn],[1,1,1]⟩,⟨[Aky,P2,Akx],[1,1,1]⟩,⟨[AmG,AmH,Ao],[1,1,2]⟩,⟨[AmI,A4,AaX],[1,2,1]⟩]
theorem AHA:FQ.allOk 2 AHz=true:=by decide +kernel
@[reducible] def AHB:_L:=[⟨[AI,P2,Af4,Dv],[1,3,1,2]⟩,⟨[AU,Wa,AK,P2],[2,1,1,3]⟩]
theorem AHC:FQ.allOk 3 AHB=true:=by decide +kernel
@[reducible] def AHD:_L:=[⟨[P1,AK,De,AhY,AU],[2,1,3,1,2]⟩,⟨[An,P2,Akk,Akl,Akm],[1,1,1,2,1]⟩,⟨[AJ,Ao,AkT,AkU,AkV],[1,1,1,2,1]⟩]
theorem AHE:FQ.allOk 4 AHD=true:=by decide +kernel
@[reducible] def AHF:_L:=[⟨[Fs,Agj,Agk,Agl,Agm],[-4,4,4,4,1]⟩]
theorem AHG:FQ.allOk 5 AHF=true:=by decide +kernel
@[reducible] def AHH:_L:=[⟨[Mx,Aw,Ts,AfT,AfU],[4,4,4,4,1]⟩,⟨[Mx,Aw,Ts,AfV,AfW],[4,4,4,4,1]⟩,⟨[MI,Ao,AfX,Aw,AfY,AfZ,AO],[4,3,3,3,6,1,5]⟩,⟨[An,AV,Av,LD,MM,AO,AbO],[3,3,3,1,4,5,6]⟩,⟨[Mx,Af5,Ay,LN,Af6],[4,4,4,4,1]⟩,⟨[Mx,AbM,Ay,LN,Agi],[4,4,4,4,1]⟩,⟨[Wp,Ab,AgF,AO,ML,AgG,AgH],[2,-6,-6,10,12,10,1]⟩,⟨[BA,Ao,ML,AdU,Ay,AgK,AgL],[3,3,4,8,3,1,2]⟩,⟨[MI,AgM,AgN,Ax,S4,AgO,Ay],[4,2,3,3,1,8,3]⟩,⟨[EE,MK,Iz,Ao,PS,Ti,AO],[3,4,3,3,6,1,5]⟩,⟨[Dm,Ai5,Ai6,Ai7,Av,Ai8,Ai9],[-5,3,10,2,5,8,13]⟩,⟨[Aks,Akt,Aku,Ay,Akv,Akw,AdH],[2,15,-7,7,8,1,14]⟩,⟨[An,Ak1,Ak2,Wi,Ak3,Ak4,Ak5],[4,8,-4,1,1,8,4]⟩,⟨[Al7,Al8,P2,Al9,A7,F6,Ama],[10,1,10,2,-6,12,-6]⟩,⟨[Amm,P2,Av,VB,Amn,Amo,Amp],[4,4,4,4,4,4,1]⟩]
theorem AHI:FQ.allOk 6 AHH=true:=by decide +kernel
@[reducible] def AHJ:_L:=[⟨[Dm,Ajs,Eb,Ajt,Aju,Av,Ajv,Ajw],[-5,13,13,8,2,5,3,10]⟩,⟨[Dm,AjB,AjC,Eb,AjD,Aju,Av,Ajw],[-5,13,8,13,3,2,5,10]⟩,⟨[AjN,Ao,AfX,AjO,AjP,AjQ,Aw,AjR],[4,1,2,2,2,1,3,1]⟩,⟨[AkC,AkD,Ay,AP,AkE,AkF,AkG,AkH],[3,4,4,8,21,8,13,12]⟩,⟨[Aks,Ax,AkI,AkJ,AkK,AO,AkL,AkM],[1,4,8,1,7,8,4,-4]⟩,⟨[AI,Akt,Ak9,Ala,Ay,Alb,Alc,Aku],[29,75,1,50,37,4,12,-1]⟩,⟨[Aks,AdH,Aku,AkL,All,Ay,AP,Alm],[1,7,-4,4,1,4,8,8]⟩,⟨[AI,Alq,Alr,Als,Ay,Alt,Alu,Alv],[29,75,50,1,37,4,12,-1]⟩,⟨[An,AV,Ir,Qq,HF,F7,Hy,Ay],[3,3,1,9,1,6,-1,5]⟩,⟨[Dm,A7,Ab,Acr,F5,VJ,Amh,AP],[-1,-5,-1,1,2,1,3,3]⟩]
theorem AHK:FQ.allOk 7 AHJ=true:=by decide +kernel
@[reducible] def AHL:_L:=[⟨[BA,LF,Af0,Ly,SF,Ao,EE,Af1],[4,4,12,12,8,12,8,-3]⟩,⟨[Dt,VF,Ay,Af0,Lw,Si,VE,RY],[4,4,12,12,12,8,8,-3]⟩,⟨[An,BX,CQ,CP,SF,Aer,AV,R9],[12,4,4,12,8,12,8,-3]⟩,⟨[Bc,Agb,AV,Agc,Agd,Av,An,VX,Age],[2,-2,8,6,1,2,16,4,1]⟩,⟨[An,Vl,YB,Ic,Agt,Agu,Bo,Agv],[155,1,6,155,10,60,30,3]⟩,⟨[Acp,AgX,AgY,Az,Bi,Vz,AgZ,Ay,Ag0],[4,1,1,2,51,43,2,1,-1]⟩,⟨[Sh,VC,Ahs,Aht,Az,Ax,Ahu,VX,Ahv],[-2,8,6,1,2,16,2,4,1]⟩,⟨[Sh,VC,Ahs,Aht,Az,Ax,VX,Ahu,Ahv],[-2,8,6,1,2,16,4,2,1]⟩,⟨[Bc,Hb,Az,Pq,LL,Av,An,AV,AlC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[Acp,Aw,AaD,Tq,Az,Bi,Vz,Vg,AlD],[4,1,1,1,2,51,43,2,-1]⟩,⟨[ED,Ek,Ax,EG,Az,EA,Aw,AlZ,Al0],[5,-1,2,6,14,2,1,1,2]⟩,⟨[An,Ao,FT,Al1,Az,FV,FO,Fz,MZ],[14,1,6,1,2,5,2,-1,2]⟩,⟨[Bc,Bt,AV,An,Az,Amr,Av,F9,Ams],[2,-6,6,14,6,10,2,12,1]⟩]
theorem AHM:FQ.allOk 8 AHL=true:=by decide +kernel
@[reducible] def AHN:_L:=[⟨[EE,Ao,Mf,AO,Az,SM,Av,VX,AgC,AgD],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[Bc,Hb,Pp,LK,Av,An,AV,Ah2,Bi,Ah3],[2,4,1,1,2,51,43,-1,1,1]⟩,⟨[ED,Ek,Ax,EG,Az,EA,Aw,AiB,AiC,Ah3],[5,-1,2,6,14,2,1,1,2,2]⟩,⟨[An,Ao,FT,AiD,Bi,FV,AiE,AiF,AiG,Wj],[14,1,6,1,2,5,2,-1,2,1]⟩,⟨[Dt,AN,AkX,Eb,Wb,AkY,AkZ,Ak0,Wj],[4,6,8,14,6,12,3,12,13]⟩,⟨[AkC,Fo,Alg,Bo,AkH,Alh,Ali,Alj,Alk],[9,28,63,4,36,12,4,39,36]⟩,⟨[Al2,SB,P2,Ay,Ax,Ve,Bi,Wl,VN,Al3],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[Al4,SB,Ve,Ax,Al5,Bi,Al3,Wl,Ay,Al6],[6,-6,2,6,16,2,1,12,14,6]⟩,⟨[Bc,An,FP,Adk,Av,F7,Cg,Amb,AN,Rv],[8,56,24,20,8,8,4,-4,24,-1]⟩,⟨[JL,Hr,Ig,AA,Amd,It,De,Ame,Amf,Amg],[1,25,42,42,50,15,20,2,5,-10]⟩,⟨[Amu,By,Amv,Amw,Cg,Ao,Aw,Amx,EL,Vx],[16,2,-6,6,6,14,2,1,12,6]⟩,⟨[An,El,Amy,Wq,Aw,Amz,AdQ,AmA,Bi,AmB],[14,-6,6,12,6,2,16,6,2,1]⟩,⟨[Dm,Fo,Ay,AmC,AmD,AA,Cf,AmE,DL,AmF],[-4,24,56,20,8,8,4,24,8,-1]⟩,⟨[JL,Bi,VH,It,AmK,Sk,AmL,De,AmM,AmN],[1,42,42,15,2,25,50,20,5,-10]⟩]
theorem AHO:FQ.allOk 9 AHN=true:=by decide +kernel
@[reducible] def AHP:_L:=[⟨[Ago,AQ,Ad,AA,Aa,An,AB,Ap,Ay,Aq,Ar,As],[1,Ax3,0x1e8458cac51e4e38d0ed42000,AmR,Ao6,Auq,Am3,Anm,Aqu,AmO,AmQ,AmP]⟩,⟨[Ago,Ae,Am,AA,An,AB,Ai,A2,Aac,WA,Ch,AP,OD],[1,Apw,An5,AmR,Apx,Am3,AoC,Anm,AmO,AmQ,AmP,0x18c101e3fa9277214f01b6000,Arq]⟩,⟨[Agn,Aa,Ae,Av,Ad,AA,Bn,Af,AB,Ay,Aq,Ar,As,AZ],[1,Ar0,Aoy,Aoy,Ar1,AnJ,Aoy,Apk,Ano,0x571b8241a237a3562645dc607ceab000,Am8,Am9,Ana,AnZ]⟩,⟨[Agn,AH,Ax,AQ,AA,Af,Ag,Aa,AB,AM,A2,Aq,Ar,As,G9],[3,AGi,AGi,Aq8,Aoe,AnM,AGj,-0x486feaf023a85d250c9ccc3b19f3f598,At7,0xd65ba5cc79112785e7001c4a15bd6900,AoG,AnN,AnO,AnP,AGj]⟩,⟨[Agn,Aa,Ad,AA,Bn,Fo,Ez,AB,Ap,Ay,Aq,Ar,As],[1,AGk,Aq9,AnJ,Anh,Anh,Anh,Ano,AnZ,Ap4,Am8,Am9,Ana]⟩,⟨[Agn,Aa,Ad,AK,AA,Bn,Ae,AB,Al,A2,Aq,Ar,As,Ak,CS],[3,0x59dc518aa9259512b60befdad0bc768,0x3f84f567a6d26ff61216a1c3bf329e00,0x113db41660e0f308298b87e967e8d2f00,Aoe,AnM,AGl,At7,0x5751bafd2b6c4799c2d2d8c297582d00,AoG,AnN,AnO,AnP,AnM,AGl]⟩,⟨[Agn,Ae,Am,Ag,AA,Bn,An,A0,AB,Ai,A2,JA,IN,Ch,Jk],[1,Aq9,Ap5,AGX,AnJ,Anh,AGX,Anh,Ano,Aol,AnZ,Am8,Am9,Ana,AxN]⟩]
theorem AHQ:WidePrice73.allOkay73 14 AHP=true:=by decide +kernel
@[reducible] def AHR:_L:=[⟨[Agn,BZ,Ae,Aa,Ag,AA,Ao,Bd,An,AB,Ap,Af,Aq,Ar,As,H6],[9,Ara,0x31ddda4bd3fbf17bca8b4b3b31cc4d800,0x48cb0543682879e8eb067446fba4c5638,0x9a239771cfd936df4a683b6bb66b1800,Axp,0x3838b313163d14dfacd42f3fc66e9000,0xfc0e7bd0897558dee7fc4797a667a000,0x2bbf2c05e8622f5bd0b20a7872cc85000,0x25cef8f8e16b33bb0932a456bf5c5800,0x388c410618964a05817a40f458ff5280,0x61eae45eb99c21ff9d940c2beffc8800,Axq,Axr,Axs,0x3b8013c2f0f984e9bf31cef1ed32ff000]⟩,⟨[Agn,B4,Az,Ak,AA,Bn,Ag,CG,A5,A2,JA,IN,Nu,Av,Ed],[1,ApE,AGw,AGv,AnJ,Anh,Arc,An7,An9,AnE,Am8,Am9,Ana,AGx,Apl]⟩,⟨[Ago,BR,AR,Ax,Ad,Bd,AA,Ak,D0,Av,Ag,Aac,WA,WS,KM],[1,ApK,Aur,Aus,Aut,Auu,AmR,Auv,Apr,Auw,Aux,AmO,AmQ,AmP,Asi]⟩,⟨[Ago,Cm,AR,Ag,Cn,Av,AA,D0,Ak,Ad,Bd,Aac,WA,WS,KM],[1,0x7e2ca6f36c57396208c5c00,0x29f52b748863d83b732528800,0x362a5f5404ab5dbb0a74c4c00,0x3b9a321f7efb1d4563ea0800,0x504aa26d2b0a1dd37f0def400,AmR,Apr,0x20d26b00497ebb0a3bb854800,0x6bae31d96ebadbc21fbd9000,0x80e5872efc68afd5b0b53800,AmO,AmQ,AmP,-0xd0ba654b4223e7a027066f9c]⟩,⟨[Ago,Cm,CG,Ae,Ax,Ag,AA,CL,A5,A2,Aac,WA,WS,Av,KM],[1,Aps,Aqv,Ax4,An1,Ax5,AmR,Aqw,Anb,Anc,AmO,AmQ,AmP,Ax6,Ax7]⟩,⟨[Ago,Cx,Ae,Ad,Ag,AA,AR,Av,Ap,A2,Aac,WA,WS,BK,KM],[1,An4,Asj,An1,0x1798b9aa0c4aa5fd2102e2000,AmR,Auy,Am3,Ask,Auz,AmO,AmQ,AmP,ApL,AnQ]⟩,⟨[Ago,B4,Ak,Ag,AA,AR,Az,AdO,A5,A2,Aac,WA,WS,CG,KM],[1,An4,0xfc5fd10850b6c05d41954000,AoB,AmR,0x36e9e86ce93a00e453a264000,Aqx,AuA,Anb,Anc,AmO,AmQ,AmP,ApL,AnQ]⟩,⟨[Ago,B4,Ak,Agp,AA,Av,Az,Ag,A5,A2,Aac,WA,WS,FI,KM],[1,An4,Auy,ApL,AmR,0x620bd544eabdc4f6f5fad4000,0x53304438aeef5fa8638714000,Apt,Anb,Anc,AmO,AmQ,AmP,An1,AnQ]⟩,⟨[Ago,Ak,BR,Ae,Az,Av,AA,Agq,A5,A2,Aac,WA,WS,CG,KM],[1,Aqx,Am3,Ax8,0x484272b9552fad8256bf98000,0x538c75cbdb693a9ea8c7c8000,AmR,0x14d89345a7ce2c1cc6aad0000,Anb,Anc,AmO,AmQ,AmP,0x127d60f4aca9b98c70026c000,-0x40d90d7df757a72f5dcb9f9c]⟩,⟨[Ago,CY,Ax,Ag,AA,Ad,CG,B3,A5,A2,Aac,WA,WS,Av,KM],[1,Apu,Apv,Apt,AmR,Ax9,Apv,Apu,AuB,Aya,AmO,AmQ,AmP,Am3,AnQ]⟩,⟨[Ago,B2,Ag,Ax,Av,AA,BZ,Az,A5,A2,Aac,WA,WS,Ak,KM],[1,An4,AoB,Arm,AuC,AmR,Asj,Ayb,Anb,Anc,AmO,AmQ,AmP,Aqv,AnQ]⟩,⟨[Ago,Cc,Ag,CG,Ax,AA,Az,Ak,Ad,A2,Aac,WA,WS,Av,KM],[1,Asl,AoB,Asm,Ask,AmR,0x241ec6bdad5b9ccb275441000,Apv,Anb,Anm,AmO,AmQ,AmP,0x4e8613a8a3186b1735bee2000,AnQ]⟩,⟨[Ago,Ca,Ax,CG,Ak,Ag,AA,Az,Av,A2,Aac,WA,WS,Ad,KM],[1,Asn,Ask,Aso,Ayc,AoB,AmR,0x2bf96e7647d51aac483039000,0x5e3b6319d80b66d97776d2000,Anm,AmO,AmQ,AmP,Anb,AnQ]⟩,⟨[Ago,Cy,Az,Ae,CG,AA,Av,B7,Ak,A5,A2,Aac,WA,WS,KM],[1,0x49c14289fb1591d1009000,0x85a08b6bfc0e2a3849adbf000,AuD,Aya,AmR,0x6af244406ea52a167d3f28000,0x128fd1454f287ef0e4429000,0x453f1f30bc5e011112b8e8000,Anb,Anc,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,CG,B6,Ax,Ak,AA,Av,Az,Ae,A5,A2,Aac,WA,WS,KM],[1,ApL,An4,An1,Apv,AmR,Ayd,0x418d0d59903c30c7980720000,AoB,Anb,Anc,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,Cy,B5,Ak,AA,A5,Ag,Az,Av,A2,Aac,WA,WS,Ax,KM],[1,Apu,Apu,Apv,AmR,Anb,Apt,0x98e5fd606bc6389cf78df000,0x1b5befc77c78580cce3f1c000,Anc,AmO,AmQ,AmP,0x229f8f985e2f0088895c74000,AnQ]⟩,⟨[Ago,Cd,Ak,Az,Av,AA,CG,Ae,A5,A2,Aac,WA,WS,Ax,KM],[1,Asl,Apv,0x457a6135dd78efb828751c000,Ayd,AmR,Asm,AoB,Anb,Anc,AmO,AmQ,AmP,An1,AnQ]⟩,⟨[Ago,Cb,Ak,CG,Az,AA,A5,Ag,Av,A2,Aac,WA,WS,Ax,KM],[1,Asn,Ayc,Aso,AuE,AmR,Anb,AoB,0x36d93acd992190a0c14100000,Anc,AmO,AmQ,AmP,An1,AnQ]⟩,⟨[Ago,Cv,Ag,Ae,Av,AA,Ak,BZ,A5,A2,Aac,WA,WS,Ax,KM],[1,An4,Aye,Arm,AuC,AmR,Aqv,Asj,Anb,Anc,AmO,AmQ,AmP,Arm,AnQ]⟩,⟨[Ago,Cu,Av,Az,AA,Ag,B7,Ak,A5,A2,Aac,WA,WS,CG,KM],[1,Ayf,0x658b5ca0d38155a86e749c000,0x4d3f123c5114c2c8ecdb7a000,AmR,AuD,AuF,0x425d9297588f295ee8b348000,Anb,Anc,AmO,AmQ,AmP,0xe4d569b1f0b398d960ee0000,AnQ]⟩,⟨[Ago,B6,Ag,DA,Az,AA,Ax,Ad,Av,A2,Aac,WA,WS,CG,KM],[1,Apu,Apt,Apu,AuB,AmR,Ayg,Anb,Ayh,Anm,AmO,AmQ,AmP,Apv,AnQ]⟩,⟨[Ago,Cu,B5,Az,Ax,AA,Ak,Ag,AR,A5,A2,Aac,WA,WS,KM],[11,0x388cb7978b6abd881fc96000,0x96cc943ec91ca415aa190000,0x280e5760ad6b9b95c12ea4000,0xfb435c26173068db48cb80000,0x177f7f641a599c4d17a809f0d,0x3d9609af1e3a627808d80e000,0x224338e0eb425f3f1e2b390000,0x123d971c40920be1abdd28a000,0xd89bdda35a061a37ea2803000,0xff397d79006cd17042933c000,0x1d2aa1ed4667362899f3c5e28,0x12f25fc514f08b150303451d2,0xd1b9f9130099e64480a77c16,-0x7a56b5b6f9bf078bbc30e1bb4]⟩,⟨[Ago,Cd,Ax,Av,Ag,AA,Ak,CG,AR,A5,A2,Aac,WA,WS,KM],[1,Asl,An1,Asp,AoB,AmR,Asq,Asm,Ayi,Anb,Anc,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,Cb,Ax,CG,Av,AA,Ak,Ag,AR,A5,A2,Aac,WA,WS,KM],[1,Asn,An1,Aso,Asp,AmR,Asq,AoB,AuE,Anb,Anc,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,Cw,Av,Az,AA,Ag,B7,Ak,A5,A2,Aac,WA,WS,CG,KM],[1,Ayf,0x67585480b1e29c77c8b820000,0x4df77562aa0878b5775ce2000,AmR,AoB,AuF,AuG,Anb,Anc,AmO,AmQ,AmP,0xdf12507f2915e9750ce2c000,AnQ]⟩,⟨[Ago,CG,B6,Az,DA,Ax,AA,Ad,Ag,Av,A2,Aac,WA,WS,KM],[1,Apv,Apu,AuB,Apu,Ayg,AmR,Anb,Apt,Ayh,Anm,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,Cw,B5,AR,Ax,AA,Ak,Ag,A5,A2,Aac,WA,WS,Az,KM],[5,0x1c465bcbc5b55ec40fe4b000,0x41f980db77fc87c97a6af000,0x9cc1b64f8103a444b5486c000,Ayj,Asr,0x13f6076a12a9ec04ae0ce0000,0x1093f69178ddb362ecd2ad4000,Ayk,Ayl,Ass,Ast,Asu,0x2f1fee539ed8f346c527d000,-0x379bc6f6146e1ab3e12d7de0c]⟩,⟨[Ago,Cd,Ag,AR,Ax,AA,Ak,CG,A5,A2,Aac,WA,WS,Av,KM],[1,Asl,AoB,Ayi,An1,AmR,Asq,Asm,Anb,Anc,AmO,AmQ,AmP,Asp,AnQ]⟩,⟨[Ago,Cb,AR,CG,Ax,AA,Ak,Ag,A5,A2,Aac,WA,WS,Av,KM],[1,Asn,AuE,Aso,An1,AmR,Asq,AoB,Anb,Anc,AmO,AmQ,AmP,Asp,AnQ]⟩,⟨[Ago,BR,AR,Ax,Ad,Bd,AA,Ak,D0,Av,Ag,Aac,WA,Xb,KS],[1,ApK,Aur,Aus,Aut,Auu,AmR,Auv,Apr,Auw,Aux,AmO,AmQ,AmP,Asi]⟩,⟨[Ago,Mg,AR,Ae,Cn,Ax,AA,Av,Ag,Cm,Aac,WA,Xb,Ad,KS],[9,0x1c158b841bed9c8611c25800,0x11a458d4290a24e0da39904000,0xb066e8c01ba2f344409336800,0x6a07d83c2568235f3b9994000,0x588fd6cb8718e41764667800,0x1339c551e7037fe1fc151f67f,0x2961df9e2938b66d6eef57e800,0x27aeee1ff706f4d391a50bb000,0x67bceb5862db9c38e451f800,0x17dd101f399a4395953bd0738,0xf807ce71121e62876d421466,0xab9828e1007deaf23ab79412,0xc80b36b271cd532c226018800,-0x4c74182f01cf035be6b833c7c]⟩,⟨[Ago,Cm,CG,Ae,Ax,Ag,AA,CL,A5,A2,Aac,WA,Xb,Av,KS],[1,Aps,Aqv,Ax4,An1,Ax5,AmR,Aqw,Anb,Anc,AmO,AmQ,AmP,Ax6,Ax7]⟩]
theorem AHS:WidePrice73.allOkay73 15 AHR=true:=by decide +kernel
@[reducible] def AHT:_L:=[⟨[Ago,Cx,Ak,Av,Ag,AA,AR,CG,A5,A2,Aac,WA,Xb,Cm,KS],[1,AuF,0x2892eafb5973c36fc2e18c000,0x330aa2225ab81aacf29340000,0x35c511c4a885f3f5e6bd2c000,AmR,0x1d64975bbbddf38dda58c4000,Ax9,Anb,Anc,AmO,AmQ,AmP,0x62570362a41cc26c00c000,-0xb006c99c20f89273815a9f9c]⟩,⟨[Ago,Cy,Ad,Ae,Cm,AA,Ax,Ag,Av,A2,Aac,WA,Xb,CG,KS],[3,Am3,0x3b133c725e5ec1551150bb000,0x406e15a43e5dfaf75cea8d000,Aps,Asv,0x38936deba3e47d163c0e95000,0x4727ff0ce0ec45815534d7000,0x46a278d53d51edcdef314e000,Asw,Arn,Aro,Arp,0x3ae7e9e8868f30187671c4000,-0x1d702384256bb77b5d13b5ed4]⟩,⟨[Ago,Cv,Ag,Ae,Av,AA,Ak,BZ,A5,A2,Aac,WA,Xb,Ax,KS],[1,An4,Aye,Arm,AuC,AmR,Aqv,Asj,Anb,Anc,AmO,AmQ,AmP,Arm,AnQ]⟩,⟨[Ago,Cu,Cm,Ae,Av,AA,Ax,Ag,A5,A2,Aac,WA,Xb,CG,KS],[5,Am3,Am3,0xd075c0b88e0db91fc2ac20000,0x733df7f79851b3d690e10000,Asr,Ayj,0x67e996b29ea67055cfa684000,Ayk,Ayl,Ass,Ast,Asu,0x9927c68fc44116a600c164000,-0x2bd3cb612cb7dde22fe389e0c]⟩,⟨[Ago,Cw,Cm,Ae,Av,AA,Ax,Ag,A5,A2,Aac,WA,Xb,CG,KS],[1,Apu,0x648862d48613180e7166000,0x297ee259e5594ead861ced000,0x3cbf89dad0bde696bab34000,AmR,An1,0x1755c7d951ef2c2d8768cb000,Anb,Anc,AmO,AmQ,AmP,Aqv,-0x9287ddcaa4472abb19ee7f9c]⟩,⟨[Ago,BR,AR,Ax,Ad,Bd,AA,Ak,D0,Av,Ag,Aac,WA,Wr,On],[1,ApK,Aur,Aus,Aut,Auu,AmR,Auv,Apr,Auw,Aux,AmO,AmQ,AmP,AuH]⟩,⟨[Ago,Cm,Ax,Ae,Cn,AR,AA,Av,Ag,A2,Aac,WA,Wr,Ad,On],[1,Aps,Ask,0x16c9232ad933934d4f1d83000,ApL,Apv,AmR,0x42be1813bb622e458474ee000,0x419b7e322d81613120fc1d000,Anm,AmO,AmQ,AmP,Anb,0x731d3ee83a613336967e9f9c]⟩,⟨[Agr,Av,Bm,AP,EB,A2,Ag,AA,Xw,MJ,Agw,A5,O6,Nc,UA],[1,AuJ,An5,AnX,Aps,AuK,Arr,AmR,AuL,ApM,Aqw,AuM,AmO,AmQ,AmP]⟩,⟨[Agr,Agx,Agy,A3,AK,AP,Ll,Ag,PC,AM,A2,O6,Nc,UA,Zi],[1,Am3,An5,Apx,An5,AnX,Aoi,Aqu,AmR,AoC,Anm,AmO,AmQ,AmP,Arq]⟩,⟨[Agr,Av,Bm,AP,EB,A2,Ag,AA,Xw,MJ,Agz,A5,O6,Nc,UA],[1,AuJ,An5,AnX,Aps,AuK,Arr,AmR,AuL,ApM,Aqw,AuM,AmO,AmQ,AmP]⟩,⟨[Agr,Bm,AP,EB,PC,Ag,A3,Ab,Agz,Ai,A5,O6,Nc,UA,Ll],[1,Ayr,AnX,Aps,AmR,Arr,Ays,Ayt,Ayu,Ayv,Ayw,AmO,AmQ,AmP,Ayx]⟩,⟨[Agr,AgA,AgB,A3,AK,AP,Ll,Ag,PC,AM,A2,O6,Nc,UA,Zi],[1,Am3,An5,Apx,An5,AnX,Aoi,Aqu,AmR,AoC,Anm,AmO,AmQ,AmP,Arq]⟩,⟨[Agr,Av,Bm,AP,EB,A2,Ag,AA,Xw,MJ,Aet,A5,O6,Nc,UA],[1,AuJ,An5,AnX,Aps,AuK,Arr,AmR,AuL,ApM,Aqw,AuM,AmO,AmQ,AmP]⟩,⟨[Agr,A3,AP,EB,Bm,Ag,Ll,Ab,Aet,Ai,A5,O6,Nc,UA,PC],[1,Ays,AnX,Aps,Ayr,Arr,Ayx,Ayt,Ayu,Ayv,Ayw,AmO,AmQ,AmP,AmR]⟩,⟨[Agr,T9,Ag,AK,A3,AP,Ll,U7,PC,AM,A2,O6,Nc,UA,Zi],[1,Am3,Aqu,An5,Apx,AnX,Aoi,An5,AmR,AoC,Anm,AmO,AmQ,AmP,Arq]⟩,⟨[Agr,Bm,AP,Xw,AK,AA,Ag,MJ,A5,A2,O6,Nc,UA,T9],[1,An5,AnX,AuI,An5,AmR,Aqu,ApM,Anb,Anc,AmO,AmQ,AmP,Am3]⟩,⟨[Agr,KM,Ag,An,AA,AP,Bm,AB,Ai,A2,O6,Nc,Ws,MJ],[1,AyM,Apw,Apx,AmR,AnX,An5,Am3,AoC,Anm,AmO,AmQ,AmP,ApM]⟩,⟨[Agr,AB,Ah,AP,LS,BJ,PC,An,Ai,A2,O6,Nc,AaG,Oa],[1,Am3,Apw,0x2e0370f35f9af5cc9fb80970d,0x160aedd1c3dd205c6e87c08f3,Aoi,AmR,Asz,AoC,Anm,AmO,AmQ,AmP,AuI]⟩,⟨[Agr,Ac,A5,AK,Ll,AP,AB,Al,A2,YH,PC,Zx,AQ,Z9],[1,Ao6,0x3cde1c39eadfbfaf161c3000,Art,Aoi,AsD,Am3,Auq,0x7509334222baf8bb39a0e000,AmQ,AmR,AmO,Aqu,AmP]⟩,⟨[Agr,Ac,AK,An,AP,Ll,AZ,AB,AN,YH,PC,Zx,AQ,Z9],[1,Ao6,Art,Auq,AsD,Aoi,Anm,Am3,An5,AmQ,AmR,AmO,An5,AmP]⟩,⟨[Agr,BE,Ah,An,AP,Ll,AB,Ai,A2,YH,PC,Zx,Ac,Z9],[1,An5,Apw,Asz,0x15a6d397dd92d8ced39962000,Aoi,Am3,AoC,Anm,AmQ,AmR,AmO,Ao6,AmP]⟩,⟨[Agr,PC,Ll,AP,N5,AB,Ai,An,Ag,A2,O6,As,NI,K1],[1,AmR,Aoi,AsD,An5,Am3,AoC,Asz,Apw,Anm,AmO,AmQ,AmP,AyM]⟩,⟨[Agn,Aa,CL,Ae,AE,Ag,AA,Bn,An,AB,Ai,A2,Aq,Ar,As,Bq],[1,-0x2c2c3c74b12aacc0c4a671b03d2f588,Anh,Aq9,Ap4,0x1132f77b8964d904c5beb5341864f500,AnJ,Anh,0x69d9d0e5e5cf69e0d87d73d638090d00,Ano,Aol,AnZ,Am8,Am9,Ana,Anh]⟩,⟨[Agn,Af,Ad,Ae,Aa,AA,Bn,An,BZ,AB,Ap,Ay,Aq,Ar,As,H6],[1,Apk,Ar2,AGm,0xb234ca740b7aee943f58d33b4b1b278,AnJ,Aoy,Aoy,Aoy,Ano,AnZ,0x50ee259eb96bed3e74625359f2051000,Am8,Am9,Ana,AGm]⟩,⟨[Agn,Cu,BZ,Ae,Aa,AA,Ao,Ag,AB,A5,A2,Aq,Ar,As,Af,H6],[133,Ao0,0x1f155fa80c49b60ca4ff76dd3543e72800,0x290b3c6dcc6b169b225a16626ba75d4000,0x76389ff1eb43f6004f026639299da0e858,0x8290937eff152e2be2736acff75c9fa704,0x5147acda0a773671cce687235f7339000,0x151f82e24c28557e27a4d757fee0711000,0x2d58b2015a30643ff43af52c60824800,0x128f9a3089d0fc416d80827314e1e69780,0x15d3410de3e6fe874d165832f6e8a3b000,0x290a9f251c21ffa0627ca04755bde4f30,0x188f7332b9025c0c6954aa0ec945baa25,0x12db4fe11bee42978cfca04eced6ad143,0x77ca7a61adcd39ad85ed11682962ca800,0x8e61e7b77217d68c802f1837571601d000]⟩,⟨[Agn,Cw,BZ,Ae,Aa,AA,Ao,Af,Ag,AB,A5,A2,Aq,Ar,As,H6],[7,0xab205631d0096ba07399f43db462900,0x1ebfcf7cf361b156d4c5a9e31669b5e00,0x23715d6f8f5e704625f171a1b951ddb00,0x611788d187dc768eb007474dfc57f3f48,0x6df302f1ae62ad9e37f5676bc2d4bc56c,0x555571a4f33ce5f159a3d90faa99ea00,0x75c397fc396a61edbf8e687203cf7200,0xcafbace732435fefa91db0fa169dad00,0x8040c343c6ea572bfd0969f5010d600,0xfa1596c3e29403718d802101195cfa80,0x12610e5c8a05e3d040ea6538642239000,0x228fae7017b0d743b14086f8b3fe3a10,0x14aeb1d9df2a68763dc08f34df6323e7,0xfe11ad8834f607f9f2594784263f011,0x6c4a768b85a5f61b89276c8f0c265f200]⟩,⟨[Agn,Ag,AR,Ax,Ad,Bd,AA,Bn,Ak,D0,Av,BR,JA,IN,Nu,Ed],[1,Axt,Axu,Axv,Axw,Axx,AnJ,Anh,Axy,Ar3,Axz,Arb,Am8,Am9,Ana,AGn]⟩,⟨[Agn,Ag,AR,Cm,Cn,Av,AA,Bn,D0,Ak,Ad,Bd,JA,IN,Nu,Ed],[3,0x1d8dcc5a1b400588f07cf8af74c68b3e0,0xe13491920ee87d5f58aaf0861d77f740,Arb,0xfe4136f0de0188878c3dbc4f4c52340,0x1be8f8a2b4e9688f9a18e9113acf3b020,Aoe,AnM,AxA,0xc57601e33c8bfae0f2f66c5a2b3d1d40,0x1fc826de1bc03110f187b789e98a4680,0x2f1f8b85147d3daf413b3620f4d4c4c0,AnN,AnO,AnP,-0x480555b54f4276f05ca400452906d6a6]⟩,⟨[Agn,Cm,CG,Ae,Ax,Ag,AA,Bn,CL,A5,A2,JA,IN,Nu,Av,Ed],[3,Ano,AGo,AGp,An0,AGq,Aoe,AnM,Aq8,Aoz,An0,AnN,AnO,AnP,AGr,AGs]⟩,⟨[Agn,Cx,Ae,Ad,Ag,AA,Bn,AR,BZ,Ap,Ay,JA,IN,Nu,BK,Ed],[1,ApE,0x23d0e59804f3218fe473c056141fb400,0x2a55595451bd3642e4a07b5064956800,0x62d4848c275077c79e72d23bfdb99c00,AnJ,Anh,0x8271f924f6c5e8ed656f2afa3579b800,0x1ba51ebe46c609e9fccfcb42f32800,AnZ,0xa5deb875a8a43b7becdec391b2f000,Am8,Am9,Ana,0x15387f398801fe26674ea58dd3c44800,Apl]⟩,⟨[Agn,B4,Ak,Ag,AA,Bn,AR,Az,A5,A2,JA,IN,Nu,CG,Ed],[1,ApE,0x1fb919b78dbc372fb0f928897ab34400,Arc,AnJ,Anh,0x62f029aae5973dd1886fa20740acc400,0x301849396a97e0b07ee387bbe0650400,An9,AnE,Am8,Am9,Ana,An7,Apl]⟩,⟨[Agn,CY,Ax,Ag,AA,Bn,Ad,CG,B3,A5,A2,JA,IN,Nu,Av,Ed],[5,Ar4,0xc6770426fe0e7f4d53c79abcc63d2400,AxB,AoA,Apm,0x8030244f22422535bbbe5fad0e32f000,Ar5,Ar6,0x32719085ed4c266484c1b7e603eae780,AxC,Aom,Aon,Aoo,0x209642ad7ff2677f00dfa6e3924c8400,ApF]⟩]
theorem AHU:WidePrice73.allOkay73 15 AHT=true:=by decide +kernel
@[reducible] def AHV:_L:=[⟨[Agn,B2,Ag,Ax,Av,AA,Bn,BZ,Az,A5,A2,JA,IN,Nu,Ak,Ed],[1,ApE,Arc,Ar7,AxD,AnJ,Anh,AxE,Ap5,An9,AnE,Am8,Am9,Ana,AxF,Apl]⟩,⟨[Agn,Cc,Ag,CG,Ax,AA,Bn,Az,Ak,Ad,A2,JA,IN,Nu,Av,Ed],[3,Ard,Ap6,AnE,AoG,Aoe,AnM,0xbf32a6d66a5a5c0d40d4260242569480,AxG,Aoz,AoG,AnN,AnO,AnP,0x1ade6e6150c6c9520bda37d12202e9100,ApG]⟩,⟨[Agn,Ca,Ag,CG,Ak,Ax,AA,Bn,Az,Av,A2,JA,IN,Nu,Ad,Ed],[3,At8,Ap6,An7,AGt,AoG,Aoe,AnM,AGu,0x201ebba053a3e5d6b0af794ef57a67100,AoG,AnN,AnO,AnP,Aoz,ApG]⟩,⟨[Agn,Cy,Ax,Az,Ag,AA,Bn,Ad,B7,Ap,Ay,JA,IN,Nu,BK,Ed],[5,0x82a94362735375013968ca90bb60080,0x23a90139b49c96382374a584896449300,0x72a2f2dd553f0ae3d30fa790ac1ee80,0x15ba85d722bc51695a2db0061224e0c00,AoA,Apm,0x124ca4f2969645a3da913d8341d474500,AxH,AoL,0xa57c7aa1edafcb07cf83391625372a00,Aom,Aon,Aoo,0x10c599d27496e8c9e686c1b096f8de200,ApF]⟩,⟨[Agn,B4,Ak,Az,AA,Bn,Ag,CG,A5,A2,JA,IN,Nu,Av,Ed],[1,ApE,AGv,AGw,AnJ,Anh,Arc,An7,An9,AnE,Am8,Am9,Ana,AGx,Apl]⟩,⟨[Agn,Cy,B6,Av,Ax,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[5,Ar4,Ar6,0x6678dbadcb5274d0158427303b9d4200,0x1eff766f5b2ee17de0fc0a576683c1f00,AoA,Apm,0x111f200943b7760f15d7f0e1e0a686d00,AGy,AoL,0x7fcbdd7791d5d86f3859a4e9ff797a00,Aom,Aon,Aoo,Ar5,ApF]⟩,⟨[Agn,CG,B3,Ax,Av,AA,Bn,Ag,Ak,A5,A2,JA,IN,Nu,Az,Ed],[1,An7,ApE,AnE,0x47d9156d8673cf339ce12042ae25b800,AnJ,Anh,Arc,AGz,An9,AnE,Am8,Am9,Ana,An7,Apl]⟩,⟨[Agn,Cy,B5,Ak,AA,Bn,A5,Ag,Az,Av,A2,JA,IN,Nu,Ax,Ed],[1,Ard,Ard,AGz,AnJ,Anh,An9,0x86dcb461a8d1256b56e0322897bfa000,0xfc0e7bd0897558dee7fc4797a667a00,AGA,AnE,Am8,Am9,Ana,Aqr,Apl]⟩,⟨[Agn,Cd,Ax,Av,Ag,AA,Bn,Ad,Cy,Ap,Ay,JA,IN,Nu,BK,Ed],[15,AxH,0x5a12db743b6662521f5b2b1ef1840b700,0x104b2156bff933bf806fd371c92642000,0x55a0487a4340c350a7b7bb6504a13ae00,ApH,At9,0x3071d841f5002005bdeedebe5fec5a100,0x117da9cada10a0c49887c30351770f00,Aqs,0x121f29d2bf0b9445d35ee71d5bd852200,ApI,Ap7,ApJ,0x26a2ae10052bb1bfa5307574bccdb0e00,AGB]⟩,⟨[Agn,Cc,Ak,Ag,AA,Bn,Av,CG,Az,A5,A2,JA,IN,Nu,Ax,Ed],[3,Ard,AxG,Ap6,Aoe,AnM,0xd78b4048935b6d9ad6a360c80a712800,AnE,Ap5,Aoz,An0,AnN,AnO,AnP,An0,ApG]⟩,⟨[Agn,Cb,Ax,Cy,Av,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[35,AxH,0xd1af696ae6e8850e5de5e6a1a8883ba00,AGC,0x2fc067f5df1a55428d02c50c5c1c07400,0x225bf0eb867ed641717cb051ace27adb1c,0xa226bfb45ee36bedfd94ccebbe0ba800,0x794fa42dc5175b7d5ab41020c5914ce00,0xc0fb16cba93dd80aa99d26d01b6756800,0xdbe88b17b4f31fdc85befc99cbe0eb80,0x3ad4b8be25f3d0d82c402c0da1cc5fc00,0xacce6830767434527642a2db83f72250,0x676979415bd40a4f34c2cc085cefb383,0x4f65863a908ce27e1bbbe6594bf3b055,0x5b1f6e18a8c80a21ad4eb8b2ce8d05800,-0x2cec8bf984a16140810c5a3c1174be266]⟩,⟨[Agn,Ca,Ak,CG,Az,AA,Bn,A5,Ag,Av,A2,JA,IN,Nu,Ax,Ed],[3,At8,AGt,An7,An0,Aoe,AnM,Aoz,Ap6,0x12b901438c12d35e523f778a541e90800,An0,AnN,AnO,AnP,An0,ApG]⟩,⟨[Agn,Cv,Ag,Ae,Av,AA,Bn,Ak,BZ,A5,A2,JA,IN,Nu,Ax,Ed],[1,ApE,AGD,Ar7,AxD,AnJ,Anh,AxF,AxE,An9,AnE,Am8,Am9,Ana,Ar7,Apl]⟩,⟨[Agn,Cu,Ax,Az,AA,Bn,Ad,B7,Ag,Ay,Ap,JA,IN,Nu,BK,Ed],[5,0x571b8241a237a3562645dc607ceab00,0x2c2ab0f21d74052b8d317809f59734600,0xd352a877a986578026e4b6fb2f87fb00,AoA,Apm,0x176741946f178835e6cf556ce92634a00,0x50ee259eb96bed3e74625359f205100,0xeec5faa020ff8a69f303ace88628b000,0x148d00edcfdd81d495746364b0f6f3400,AoL,Aom,Aon,Aoo,0x1e61e62cb5ef9a4f5c81ac1faa7d89a00,ApF]⟩,⟨[Agn,B6,Ag,DA,Az,AA,Bn,Ax,Ad,Ap,Ay,JA,IN,Nu,BK,Ed],[5,Ar6,AGy,Ar4,0x5e856e6e338c015396fe9ad8de66dc00,AoA,Apm,0x22333d4cc989752461a82b90e860ac000,0xdeb592bd55ce268952bcfa85ec99cc00,AoL,0x195301c9c683639f22d57db9c3dc3800,Aom,Aon,Aoo,Ar5,ApF]⟩,⟨[Agn,B3,Ag,CY,Az,AA,Bn,Ax,Ad,Ap,Av,JA,IN,Nu,CG,Ed],[5,Ar6,AxB,Ar4,AxC,AoA,Apm,AGE,Aua,AoL,AGF,Aom,Aon,Aoo,Ar5,ApF]⟩,⟨[Agn,Cu,B5,Az,Ax,AA,Bn,Ak,Ag,AR,A5,A2,JA,IN,Nu,Ed],[11,Are,AGG,0x2def62d28d1067ea37234bdaa565e400,AGH,0xacc704a05b2d59f8a113eba956bc0363c,0x32f63c4000909e437b952a75f9e66800,0x9568a388aa44235c230d053ae1f73800,0x6738568129ca02c31564a5778f42ba000,0x213b1ce40adf1d9149c7ed83637f24000,0x188fd5aa1889f7320278033dd27db4080,AGH,0x364f7fd4b7839b6a5fae8af4888f7fd0,0x20803c0d3a1e11de610a059c3a77386b,0x18f4059d60a14e7f67cd57061f2f54ad,-0xe1e752288c5014ec978e928d24943136]⟩,⟨[Agn,Cd,Ax,Az,Ag,AA,Bn,Ad,Cu,Ap,Ay,JA,IN,Nu,BK,Ed],[5,0x143b8967ae5afb4f9d1894d67c81440,0x23791be79088ed2f57b0e815cc17a9280,0x2249b62c73ea4087884da0a66e1ce800,0x1d263c46e8a7f15a99a5837557ed6ed00,AoA,Apm,0xd2105cdc88d54977908d9d7fdec90180,0x2ea46f724581acb6ec14b2b383e8280,AoL,0x896082c91a97b9e76c3ada83aa300,Aom,Aon,Aoo,0x11bcb04be8f6bd3d9a524f199cacbf200,ApF]⟩,⟨[Agn,Cc,Ax,Av,Ag,AA,Bn,Ak,CG,AR,A5,A2,JA,IN,Nu,Ed],[3,Ard,An0,Aub,Ap6,Aoe,AnM,Auc,AnE,Ap5,Aoz,An0,AnN,AnO,AnP,ApG]⟩,⟨[Agn,Cb,Ax,Cu,Az,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[65,0x7965386e1621e3ddae937d06eb07980,0x1e27d35adb0d800756babb6159483ecc00,AGC,0x18b2968beaf01d29ae333b45b60349e00,0x3fcf51b5677dd70bd2c2fe4e8a36e42934,0x12d236405d4caed03201457fef33a3800,0xb4f38739d5b77f4f93398b8cd03cf5c00,0x16664980c8372da5cf1dab5cba09b57800,0x19866b92c06e816998aabd51d9f33fe80,0x14937173f14ac0f14c4d7626ef22ed800,0x140ed0aa32520f374927bc0bc3e38ad70,0xc00d05c285f780dc3d69c40f88064d61,0x937366ff0c735b7c7ca6198143e922e7,0xf6637733d4beb07708e93894860ab1c00,-0x536e28863f74d92ea684a794206b17fe2]⟩,⟨[Agn,Ca,Ax,CG,Av,AA,Bn,Ak,Ag,AR,A5,A2,JA,IN,Nu,Ed],[3,At8,An0,An7,Aub,Aoe,AnM,Auc,Ap6,An0,Aoz,An0,AnN,AnO,AnP,ApG]⟩,⟨[Agn,Cw,Ax,Az,AA,Bn,Ap,B7,Ad,Ay,Ag,JA,IN,Nu,BK,Ed],[25,0x20aa50d89cd4dd404e5a32a42ed80200,0xf4a6fa58859f5083506e72742e1c32000,0x2884c57c2a73ae7dcef1019e3a41bce00,AxI,AxJ,AGI,AGJ,0x6acf0ea27a7323e969907b4d3f1b86800,0x5256921dad4e7edeba4d9150d78bbf000,0x583a2aac4ba88cc691ec1077bd7162800,AxK,AxL,AxM,0x9b5091f61e042fee2c07173a1954db000,AGK]⟩,⟨[Agn,Cw,B6,AQ,Ax,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[15,0xba91bdc91606b2dbb052cace0fa0a00,AGJ,0x7f36d3f97c6737c7e858c575d366600,0x7bf7954ff3b4c12b1bb9ddb1692370600,ApH,At9,0x29c20b838016a739bf836ef91c5cd6400,0x52b4c0a06d1a8129241ec77dc29a00800,Aqs,0x4bf9055d538a2add6880792d4b94a800,ApI,Ap7,ApJ,AGL,AGB]⟩,⟨[Agn,B3,Az,CY,Ax,AA,Bn,Ad,Ag,Ap,Av,JA,IN,Nu,CG,Ed],[5,Ar6,AxC,Ar4,AGE,AoA,Apm,Aua,AxB,AoL,AGF,Aom,Aon,Aoo,Ar5,ApF]⟩,⟨[Agn,Cw,B5,AR,Ax,AA,Bn,Ak,Ag,A5,A2,JA,IN,Nu,Av,Ed],[5,0x32694bf681e444f96198db1e547b200,0x75a05be9d9bf4b9b390f549c1a74a00,0x1164ffe0b97c6e77620268f0cc7bd1600,Aua,AoA,Apm,0x3bec381bfd07b2795cea0c4951218a00,0x30b558ed4855bf575930a189f7c13f800,0xb2a1b4d50f8e4b9a40801793121dd780,Aua,Aom,Aon,Aoo,0xca980e4e341b1cf916abedce1ee1c00,ApF]⟩,⟨[Agn,Cd,Ag,Az,Ax,AA,Bn,Ad,Cw,Ap,Ay,JA,IN,Nu,BK,Ed],[45,AGM,0x10485b223b7306b704198d0251431d3c00,0x4b613a54b7b3e5312e5328584b7b6000,0x162c93c081fc21d396b0bece2ea4ec8e00,AGN,AGO,0x77126a69485381b2d3ec10156ee499a00,0x22fb5395b4214189310f8606a2ee1e00,AGP,0x1d740bf0fc90014ae5b9d0cb1c80d400,AGQ,AGR,AGS,0xb1da6e33d3d34ea1e11cddb4a19967c00,-0x39c26ad3183d33e538347404167186c3a]⟩,⟨[Agn,Cc,Ag,AR,Ax,AA,Bn,Ak,CG,A5,A2,JA,IN,Nu,Av,Ed],[3,Ard,Ap6,Ap5,An0,Aoe,AnM,Auc,AnE,Aoz,An0,AnN,AnO,AnP,Aub,ApG]⟩,⟨[Agn,Cb,Az,Cw,Ax,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[25,0x27b1673aff9c7fdc43f4b88c27a5d40,0x3498a43ed8bca219ec762fe1fd51900,0x16bdf709dcedbd493d5d048124ee8d00,0xcf70a99135fc98a4d0b90570c8f0bb400,AxI,AxJ,0x4598bddb2ad06c0ae9db0e49d9f00fc00,0x89d7ebb60b2c2c99e6ddf726ef00ab800,AGI,0x7e9f08f0e090f21bae2b74a0d34d1800,AxK,AxL,AxM,0x69b2d0ec5e80901ad715308ae7c592000,AGK]⟩,⟨[Agn,Ca,AR,CG,Ax,AA,Bn,Ak,Ag,A5,A2,JA,IN,Nu,Av,Ed],[3,At8,An0,An7,An0,Aoe,AnM,Auc,Ap6,Aoz,An0,AnN,AnO,AnP,Aub,ApG]⟩,⟨[Agn,Ag,AR,Ax,Ad,Bd,AA,Bn,Ak,D0,Av,BR,JA,IN,Xj,Ef],[1,Axt,Axu,Axv,Axw,Axx,AnJ,Anh,Axy,Ar3,Axz,Arb,Am8,Am9,Ana,AGn]⟩,⟨[Agn,Mg,AR,Ae,Cn,Ax,AA,Bn,Av,Ag,Cm,JA,IN,Xj,Ad,Ef],[9,AGT,0x221715f11fd87b6ec5002d8a78560ca00,0x16a00b0e63506c311283391c2b851cec0,0xbd0adcdc671802a72dfd35b1bccdb800,0xfb52e81b17f148fc069120afc46ec40,Axp,AGU,0x46739b85751e932696c4d05f9369280c0,0x664333a7d62febd545e6028ebbd215a80,0xb8e3ed2d8e80fdf6db48ae8fbc4b840,Axq,Axr,Axs,0x16a608b371cb0f0be9b9159587d5483c0,-0x8ec27d6d5c2104dce95701f18c743572]⟩,⟨[Agn,Cm,CG,Ae,Ax,Ag,AA,Bn,CL,A5,A2,JA,IN,Xj,Av,Ef],[3,Ano,AGo,AGp,An0,AGq,Aoe,AnM,Aq8,Aoz,An0,AnN,AnO,AnP,AGr,AGs]⟩]
theorem AHW:WidePrice73.allOkay73 15 AHV=true:=by decide +kernel
@[reducible] def AHX:_L:=[⟨[Agn,Cx,Ak,Av,Ag,AA,Bn,AR,CG,A5,A2,JA,IN,Xj,Ef],[1,ApE,0x4e263eec56b057d2c9143ba678b51c00,0x5cda4a6991e8414630362639fc03b000,Arc,AnJ,Anh,0x348304761ca31d2e70548eea42aaec00,An7,An9,AnE,Am8,Am9,Ana,Apl]⟩,⟨[Agn,Cy,Ad,Ae,Cm,AA,Bn,Av,Ag,Ap,Ax,JA,IN,Xj,CG,Ef],[45,0x427d230fc54feca50e0f0ef997bb1200,0x7626ca09c06f01a87cbe418f160093000,0x68904ec8c987377fdc639a1c5f8406200,0x12b0323ef4280dc9b09fb294d9c7dc00,AGN,AGO,0x7ff11fd7173180990c59dcc70a7e40800,0x11dbdc3f114a3b49e1feaafdc70f41b600,AGP,0x531c6bd3b6a3e7ce5192d2b7fda9d6800,AGQ,AGR,AGS,0x6b2572a28d104ec864c684a8705363800,-0x33eb5b1f6bf0af9631028c3592631203a]⟩,⟨[Agn,Cv,Ag,Ae,Av,AA,Bn,Ak,BZ,A5,A2,JA,IN,Xj,Ax,Ef],[1,ApE,AGD,Ar7,AxD,AnJ,Anh,AxF,AxE,An9,AnE,Am8,Am9,Ana,Ar7,Apl]⟩,⟨[Agn,Cu,Cm,Ae,Ad,AA,Bn,Ax,Ag,A5,A2,JA,IN,Xj,CG,Ef],[25,0x1629b65a971aa43704afafa887e90600,0x143b8967ae5afb4f9d1894d67c814400,0x78908239635e94c9be3b2315a44245800,0x4b48d9017532bb40c80515ffbcce8e00,AxI,AxJ,AGV,0x930fca12cec8187de3584de50704b3c00,0x331dfaf27d894bec27a7b5fdf9dc6a780,AGV,AxK,AxL,AxM,0x5bd8bef3c00fe978742762c192d3ee400,-0x19c4122f8a892012e8cc91f1058f90492]⟩,⟨[Agn,Cw,Cm,Ae,Ad,AA,Bn,Ax,Ag,A5,A2,JA,IN,Xj,CG,Ef],[15,0x109f48c3f153fb294383c3be65eec480,AGM,0x4a11f6c7e906d4808b4e01f959f92af80,0xbed23df63a9ad3abdc852830bd19900,ApH,At9,AGW,0x5aa93c6397cbc574c01e99263fe04ee80,0x20bf7fa9fcb01359403b7f4362a87ed80,AGW,ApI,Ap7,ApJ,AGL,-0x1026f235c17181f9dd6d08411462385be]⟩,⟨[Agn,Ag,AR,Ax,Ad,Bd,AA,Bn,Ak,D0,Av,BR,JA,IN,Wy,EY],[1,Axt,Axu,Axv,Axw,Axx,AnJ,Anh,Axy,Ar3,Axz,Arb,Am8,Am9,Ana,0x148003930ce5e9d5ccfacdb46fe19c62]⟩,⟨[Agn,Cm,Ax,Ae,Cn,AR,AA,Bn,Av,Ag,A2,JA,IN,Wy,Ad,EY],[3,Ano,AoG,0x89c5845ccd42acbeb16727ca062f9b80,Aqr,AxG,Aoe,AnM,0x153172643d27a8b7e6324828ec58b5900,0x206df1498b6a61c623b35b6476776e480,AoG,AnN,AnO,AnP,Aoz,0x289af8b1ec444dd0dbd1dc2f3078fe26]⟩,⟨[Aml,EB,AP,A5,AM,Ah,AA,Bn,Av,Fb,A2,DV,DN,UC,Zm],[3,Ano,AG1,0x643acaaef6a366e84b6013fdae9c6080,Aq8,0x39519f6c4785982d40f87f4d8cccd5000,0x25ed9785dd77a842008527b4951d96e16,AnM,AG2,0x93169bd24205901ce51bb7999cfde686,0x12419dc3fb0cf5a208ac7367cdfb3c00,AnN,AnO,AnP,0x5779a22e7134754aec3bd0b3678717b]⟩,⟨[Aml,Av,Bm,Ah,EB,A2,Ag,AA,Bn,ZZ,EK,Aeu,A5,DV,DN,UC],[3,AG2,Aq8,AG3,Ano,0x973be3e385acceec24ca915afd716000,AG1,Aoe,AnM,0x3d0588ecde3ca5505f4b51ee6142a085,0x180d27cabe879d50b8b5cc03320daa97a,Aq8,AGu,AnN,AnO,AnP]⟩,⟨[Aml,A3,Bm,Ah,ZZ,A5,AA,Bn,AP,Amq,EK,A2,DV,DN,UC,TO],[1,Anh,0xacabad5a8a3c59266012d67f571bf800,App,0x52dde486175b8e9f6db184eb2772cd7,An9,AnJ,Anh,0x441438e94a1136f1275cf7d7dd92c000,Aq9,0x1284fd16efe76d79873c71a76248df87e,AnE,Am8,Am9,Ana,Ano]⟩,⟨[Aml,Af,Ed,Az,An,AA,Bn,Ah,Bm,AB,A2,DV,DN,Nb,AO,EK],[1,Apk,AxQ,Asd,Ar2,AnJ,Aoy,Aqt,Ar1,Ano,AnZ,Am8,Am9,Ana,Aol,Aug]⟩,⟨[Aml,AB,Af,Ah,Ex,AA,Bn,Az,Fb,An,A2,DV,DN,AaI,AO,Gq],[1,Ano,Apk,Aqt,Ar1,Apo,Aoy,AG5,Apn,AxR,AnZ,Am8,Am9,Ana,Aol,0x590b4129002744b71f950df1b2586d7]⟩,⟨[Aml,An,Ax,Az,A1,Ah,AA,Bn,Af,AB,Ac,A2,Je,Fb,Jn,Aab],[1,0x844fb6e8f220b4a8f4282b036b502e80,0x31d63a217e81d9e4934cf567d691b680,Asd,An9,Aqt,Apo,Aoy,Apk,Ano,Ar0,AnZ,Am9,Apn,Am8,Ana]⟩,⟨[Aml,Ah,N1,An,Az,Fb,AA,Bn,Eg,AB,AN,A2,DV,DN,EP,Af],[1,Aqt,Ar1,AxR,AG5,Apn,Apo,Aoy,AxQ,Ano,Aol,AnZ,Am8,Am9,Ana,Apk]⟩,⟨[Aml,Fb,Ud,Ai,AZ,Az,AB,AA,Bn,Eg,Af,Ah,AW,DV,DN,EP],[1,Apn,Ar1,AxR,AnZ,0xc2c9a50456c8a09737ed7f8b3be6b800,Ano,Apo,Aoy,AxQ,Apk,Aoy,Ap5,Am8,Am9,Ana]⟩,⟨[Aml,Kz,AN,AB,Ah,AA,Ao,DQ,Af,Fb,A2,DV,As,EQ,Av,Ei],[1,AHa,Aol,Ano,AHa,Apo,0x8aa190e5e533bdadcc645a9368529800,0xe3486a50419e4e89df23193587f6b000,0x8f43966013cc863f91cf0158507ed000,Apn,AnZ,Am8,Am9,Ana,0x334e96451a329c17311c0e5610c034800,-0x223093ccc06b67fa04d106ba60fe5562]⟩,⟨[Aml,Ah,DQ,AN,AB,Az,AA,Bn,Fb,An,A2,DV,As,EQ,HX,Ei],[1,App,Ap5,Aol,Ano,AHb,Apo,Anh,Apn,App,AnZ,Am8,Am9,Ana,Anh,0x1a051cb4487b995dfa2b99bb3215e9e]⟩]
theorem AHY:WidePrice73.allOkay73 15 AHX=true:=by decide +kernel
@[reducible] def AHZ:_L:=[⟨[Agr,PC,Bb,AP,A3,Ah,Bm,Be,Av,U7,AM,A2,O6,Nc,UA,Zi],[8,0x1116e848cd5871ac6e4baa238,Aym,0x4b4939f4b1f2d83a3367060000,0xa611ed70844226b2bcec723cc,0x3542e85f4372698a4d6dac0000,0x6172756e082073f7307a9dc34,Aym,0x17ec28bcfbe65499a7d49c0000,0xc66399dcc27b24cfcfac223cc,0x102848aca6be3f43d91e530000,0x1c158b841bed9c8611c258000,0x153647383333ca4c12dfd5bc0,0xdc78b780f3a93b230bc8f5b0,0x988740c8006fed4917bfa010,0x2d1fbb2a4048b6a6b05aaabe3]⟩,⟨[Agr,Av,Bm,AP,A3,Bb,AA,Be,Ag,Xw,A5,A2,O6,Nc,UA,MJ],[1,Ayb,0x24fac1e959537318e004d8000,0x2c0ca32add00dd5fcbf2b4000,Aqx,Am3,AmR,Am3,0x6a85d0be86e4d3149adb58000,Asx,0x102848aca6be3f43d91e53000,0x13aafa1d2a3bf2d49b569e000,AmO,AmQ,AmP,0x2f76096e16f3bafe6621934ac]⟩,⟨[Agr,Au,PC,Bb,AP,Ah,Ll,Be,TP,Av,AM,A2,O6,Nc,UA,AeI],[1,0x172fe8b939e1657141ce8a2a,AmR,AuI,0x8913d553f8561ec1297f20894,0x5d965792b96003b305fe78436,Aoi,0x177592f05911e8aeafd87178,0x22be2c42e12869d23e3ca9178,0x2204ff2c34b485cc4f217b5ae,Ayn,Anm,AmO,AmQ,AmP,Asx]⟩,⟨[Agr,Ags,Ag,A3,AM,AP,Ll,Av,Bb,PC,Be,A2,O6,Nc,UA,Zi],[1,0x93eb07a5654dcc6380136000,0x1d312b361add27547230a92000,0x86a2219d8731cfd9a5ba34000,0x4947fea4a7de8350a3904000,0x22cdf2b086ac009993f17e000,Aoi,0x1a1a3e497750f282c0fd9a8000,Ayo,AmR,Ayo,Anm,AmO,AmQ,AmP,Arq]⟩,⟨[Agr,EB,Av,A5,AP,Ah,Ll,Be,Bb,PC,AM,A2,O6,Nc,UA,Zi],[1,0xc5395f8731bd1084aac4800,0x4acf298973998275730215800,0x135aa5ac25c2add57a2e40400,0xb628a4360adcf819a62784800,0x87cc54ec9846e3884c3483000,Aoi,Ayp,Ayp,AmR,Ayq,0x45ff627fc96a7d9cc641f400,AmO,AmQ,AmP,0xfb4d557058b7cf60e37d45e]⟩,⟨[Agr,A6,Bm,AP,A5,Bb,AA,Ab,Ag,MJ,AM,A2,O6,Nc,UA,EB],[1,-0x1847a328e144f15d9fd5268d,0x178f400288513b711553be8d0,0x2ce35b494a1100da489dc5973,0xa9636f6cafb10993f2afa8b2,0x1847a328e144f15d9fd5268d,AmR,-0x381ce5ffb774a2b27977b2d06,0x7525979541b13f241b5236d06,0x149f05a074ef4baed0bf6064c,Ayn,0x7632773e5f7a8561c0ab8d1a,AmO,AmQ,AmP,0x4792b4cf056128d43905dd1]⟩,⟨[Agr,Av,Ba,AP,A3,Ah,Bm,Bb,Be,Ln,A5,A2,O6,Nc,UA,EB],[2,Ayy,-0x445ba1233561c6b1b92ea88e,Ayz,AyA,AyB,AyC,Asy,Asy,-0x2d83c5531d34b3c8bd11ab526,AyD,AyE,AyF,AyG,AyH,Asx]⟩,⟨[Agr,Av,Bj,AP,A3,Ah,Bm,Bb,Be,Lp,A5,A2,O6,Nc,UA,EB],[6,0x159c8412da135aab1f4be1f572,AyI,0x3cc35b137468d7ff6579fea6d6,0xd1e8ac7b1546df8fbf6f6c590,0x2bee18d7f8a277ad8a3ed48e24,0x8d5b800f31e764a67ff6774e0,AyJ,AyJ,-0x844595e72447feef1ba2176e4,0x9ad1543f4dcf0b9ab0d1afbff,0x879ef72defba9a07de102566f,0xfe8b56a2666d7b90e27e04d0,0xa55a89a0b6beec5a48d6b844,0x726570960053f1f6d1cfb80c,0x1ad703cda2046f4f956232e6]⟩,⟨[Agr,Av,AP,A3,Ah,OH,Bm,Bb,Be,OG,A5,A2,O6,Nc,UA,EB],[2,Ayy,Ayz,AyA,AyB,AyI,AyC,Asy,Asy,0x293e0b40e9de975da17ec0c98,AyD,AyE,AyF,AyG,AyH,Asx]⟩,⟨[Agr,AG,BV,AP,Af,Au,AA,Ao,An,Be,AB,Ap,Ay,O6,Nc,UA,MJ],[1,AyK,Ars,AnX,Aoa,Aob,AmR,Aoa,Aob,Apy,Am3,Anm,Apz,AmO,AmQ,AmP,ApA]⟩,⟨[Agr,AP,Bm,CV,AM,Av,Bb,AA,Ag,AB,Be,O6,Nc,UA,AO,MJ],[3,0x82787943bce2512a6a81f8d1a,0x683a84c8a3793d76bab5fb468,0x95c83d6b3f9ded75b40c800,0x68f4563d8aa36fc7dfb7b62c8,0x77f240c00cec731aa06d95bf0,0x5d21dfcb34f8902b0cb10ae6,Asv,0x1264d4e50e014a9c988add290a,0xa9b0b8d2de30c0dd7a0ed1a,0x8bf072fcb8d9ea5fd4f4f2e6,Arn,Aro,Arp,0x22b6354b3e7410e3f4517486,0x80f69a6373d8f95367b3a06d4]⟩,⟨[Agr,AP,BV,Af,AG,Av,AZ,AA,Ao,Be,An,AB,Ay,O6,Nc,UA,MJ],[1,AnX,Ars,Aoa,AyK,Aob,Anm,AmR,Aoa,Ars,Aob,Am3,AyL,AmO,AmQ,AmP,ApA]⟩,⟨[Agr,Af,KM,AP,Av,An,AA,Ao,Be,BV,AB,Ap,Ay,O6,Nc,Ws,MJ],[1,Aoa,Aqy,AnX,Aob,Aob,AmR,Aoa,Ars,Ars,Am3,Anm,AyL,AmO,AmQ,AmP,ApA]⟩,⟨[Agr,AT,Bb,Ah,Be,AP,LS,BJ,A2,PC,Ai,O6,Nc,Np,Av,OU],[1,Aqx,Am3,Apt,Am3,AyN,AyO,Aoi,Anm,AmR,AyP,AmO,AmQ,AmP,AyQ,AsA]⟩,⟨[Agr,AT,Bb,Ah,Be,AP,LS,BJ,Ai,PC,A2,O6,Nc,Ws,Av,OZ],[1,Aqx,Am3,Apt,Am3,AyN,AyO,Aoi,AyP,AmR,Anm,AmO,AmQ,AmP,AyQ,AsA]⟩,⟨[Agr,Ac,Ag,An,Co,AA,AP,AB,Ai,A2,P9,O7,W1,Abg,MJ],[1,Ao6,Apw,Apx,Anc,AmR,AnX,Am3,AoC,Anm,0x148cfcaf9c8c25639af739488,AmQ,AmP,AmO,ApM]⟩,⟨[Agr,Ac,Ag,An,Co,AA,AP,AB,Ai,A2,Yd,Qc,MJ,Abj,Yb],[1,Ao6,Apw,Apx,Anc,AmR,AnX,Am3,AoC,Anm,AmP,0x157ad427a10b4c36d73ba214a,ApM,AmQ,AmO]⟩,⟨[Agr,Ac,Ag,An,AcS,AA,AP,AB,Ai,A2,MJ,Co,Abj,Abg,Z9],[1,Ao6,Apw,Apx,0x12d40b409aa4d2ed54dfa75d2,AmR,AnX,Am3,AoC,Anm,ApM,Anc,AmQ,AmO,AmP]⟩,⟨[Agr,A1,Ac,AP,BD,Ag,Ll,Ai,BF,AB,YH,PC,Zx,AM,AW,Z9],[1,0x1cda13fab470bb866f8cf1000,0x1430c65aecc22c8aa8e9af190,0x2a0477af33c82f7b2fd4ba400,AyS,0x79bc3873d5bf7f5e2c386000,Aoi,Asz,Apr,ApK,AmQ,AmR,AmO,0x34a86597b45d857b614c65000,0x7e28ac076cf4a493aa6398800,AmP]⟩,⟨[Agr,Ac,Ag,Co,Ll,An,AP,AB,Ai,A2,YH,PC,Zx,AcW,Z9],[1,Ao6,Apw,Anc,Aoi,Apx,AnX,Am3,AoC,Anm,AmQ,AmR,AmO,Anc,AmP]⟩,⟨[Agr,Ac,An,Co,AP,PC,AB,Ai,A2,UN,AF,Abj,Abg,Al,Ob],[3,0x7e9ed7911e900249970a84b0,0x844d58853910fadf2aab1398,0x17d8b19028f141ee7d061f29c,0x63da8acd2939e892da31538d0,Asv,AuN,0x4ec9833e5d877b6c9501818d0,Asw,Arp,0x342848c120972cf4284705398,Aro,Arn,0x275cf5a65f36073d8d9ff4730,0x164cee2e1dacb0c08fbc86549]⟩,⟨[Agr,Be,Ay,Ap,CX,AP,AA,Ao,Ag,MJ,BN,AB,Ar,Nc,Xl,KS],[1,AyT,Aoa,Anm,Aoa,0x251fecd930911077b079d0000,AmR,AyT,Aru,ApA,Arv,Am3,AmO,AmQ,AmP,Aqy]⟩,⟨[Agr,AP,BN,Be,Af,CX,AA,Ao,AB,MJ,Ap,Ay,O6,Nc,Nx,KV],[1,AsE,Arv,Apy,Aru,Aob,AmR,AsF,Am3,ApA,Anm,Apz,AmO,AmQ,AmP,Aqy]⟩,⟨[Agr,Ao,BN,Af,CX,AA,AP,AB,MJ,Be,Ap,Ay,Ar,O7,Ni,KY],[1,AsF,Arv,Aru,Aob,AmR,AsE,Am3,ApA,Apy,Anm,Apz,AmO,AmQ,AmP,Aqy]⟩,⟨[Agr,CX,BN,MJ,Au,AgE,AA,Ao,AP,A2,AB,Be,AK,O6,As,NI,K1],[1,0x7f1993140637790b4dc93000,-0x17d4cb93c12a66b21e95b9000,0x152a1cc2e6a1a230e343554ac,0x2c27a491678fd0e8251e0000,0x6af8d3703f3e786b25789000,AmR,Ax3,0x1fc6af1393cdf0d8bb66fc000,Anm,Am3,AsG,0x102194b71e60cc1be700f2000,AmO,AmQ,AmP,0x4a1a062b705267611e257864]⟩,⟨[Agr,Uu,AgI,AgJ,AP,BN,Ll,BF,PC,Bb,AN,Ar,Nc,Np,K4,AK],[203,0xca62967ef3564a1404cac094000,0x5c9c2a659292f9802a2eef0000,0x7f5576daaa29fff04e3e087000,0x1266489ac12f3290253001cc000,0x12660dae733663d34640fa3c000,0x381d8c24768936a3cd5e433e74f,0x2af7e8878b9d358b3b9a100000,0x1b1a546375aa444776ebffd44d,0x4f8950417954317c3a0d53c000,0x9f12a082f2a862f8741aa78000,0x21a414f3213422d4a5eefcf828,0x15da77306826e63c994b0b5a52,0xf1e680bd30b18251eba9e7d96,0xe526a34168270763529c2cbf4c,0x3065e4d1949e100e1b5846ac000]⟩,⟨[Agr,PA,An,N4,L3,D6,BN,Ll,BF,PC,AK,Be,Ar,Nc,Np,K4],[1,AuO,AuP,0x229fd9e6f06f131e715124000,0xf76758e86fb2ea9da31c54000,0x8d2665f40d0a42b54bcf2a000,AyU,0x1331c33513b1dd0a66b0d8770d,Am3,AmR,0x317a1b077206f6bef438d6000,0xb8e968e1835a5b2ada1ae000,AmO,AmQ,AmP,AuQ]⟩,⟨[Agr,L3,Ov,AP,PC,D6,BN,Ll,Be,BF,Ay,Bb,Ar,Nc,Np,K4],[79,0x29c24671b70b7163145c3448000,0x7041f592f45a64cd4397e5000,0xcf2d38e1493d44bb1441e4c000,0xa8c235ceebc96286c12b301e9,0x21ed0f5fa8053d60987d99f0000,0x107697e5a57c3878f0f4e950000,0x2871c45a8818f1e433e7484bd03,0x12d5aecd25a8b44710f26ebc000,Apt,0x2cac4b5dfc5fabbc21f29406000,AuP,0xd177ff4af99f6daf3a625ea08,0x881281419662727fa14607a2a,0x5e2379fb704514731ca844c9e,-0x28a554ae93420d33736abe4124]⟩,⟨[Agr,Bb,Bo,Ah,BP,BN,Ll,HO,BF,PC,AK,AN,Ar,Nc,Np,K4],[1,ApK,AuR,AyV,AyW,AyX,AsH,AyY,Apr,AmR,0x73a83d4b20b19acdca673400,AyZ,AmO,AmQ,AmP,Asi]⟩,⟨[Agr,Bb,AI,AK,BP,BN,Ll,AP,BF,PC,HO,AN,Ar,Nc,Np,K4],[1,ApK,AyV,Art,AyW,AyX,AsH,0xd3fb8add26b207c57b1bb000,Apr,AmR,AyY,AyZ,AmO,AmQ,AmP,Asi]⟩,⟨[Agr,Ll,N4,Uu,K4,BN,Aba,Ag,BF,AU,AN,Ar,Nc,Np,AP,PC],[1,Ay0,An1,Ay1,Ay2,ApL,AuO,Art,Am3,0xcde88589a29ff5c4b4df90000,Ay3,AmO,AmQ,AmP,Ay4,AmR]⟩,⟨[Agr,AN,AgP,PC,AK,Au,BN,AI,N4,Ll,Bb,BP,Ar,Nc,Np,K4],[5,AuS,0x118d7732917481d3cb1977000,Asr,0x1312b77ebb32f0e38294494000,0x12d8b39c22635cc0fd6510000,AyU,0x162c802311e83ffd9f24b9c000,0xaac459804946ff9dc7e200000,0xcea34f672448f798cc1a15341,ApL,0x317ad65607bd534133db84000,Ass,Ast,Asu,-0x1443d4375d4b643ecd4fa1e0c]⟩]
theorem AH0:WidePrice73.allOkay73 16 AHZ=true:=by decide +kernel
@[reducible] def AH1:_L:=[⟨[Agr,Uu,AgQ,PC,N4,BN,Ll,AK,BF,AU,AP,Ar,Nc,Np,AN,K4],[1,Ay1,AuO,AmR,An1,ApL,Ay0,Art,Am3,AuP,Ay4,AmO,AmQ,AmP,Ay3,Ay2]⟩,⟨[Agr,Uu,Ag,PC,N4,BN,Ll,AK,AgT,Bb,AP,Ar,Nc,Np,AN,K4],[1,0x19eb297aca90ec33b93c4c000,Apt,AmR,0x29b1268b4f9c58398d55a0000,Am3,0x1d1301fd7851021e796f6f70d,AuT,Anm,Am3,0x25b7c9f8d6485263e9d14000,AmO,AmQ,AmP,An5,0x26d3986d32ec099f87259064]⟩,⟨[Agr,Bb,PC,Ai,BN,Ll,IZ,BF,AP,Av,Bl,Ar,Nc,Np,Ah,K4],[5,0x7649dc843591c5cbe8396400,Asr,0xbc240de3f1d6ee31a9805e800,0x1d5572c7792abea57c636b000,0x1b69d1d9a405c9bf03bfe2f341,0xede39ba3dc1c58e43e20b7000,AyS,0x121605f984e9646a92fc06c00,0x41521192c20d1315440385400,0x4088c95070f7a36c11a785000,Ass,Ast,Asu,0xb6597b9a8365331bc3c7bac00,-0x375ec29c803467e663828fe0c]⟩,⟨[Agr,Cr,AP,Ag,Av,BN,Ll,BC,PC,A5,A2,Ar,Nc,Np,AeG,K4],[1,Aoa,Ay5,Ay6,Ay7,AuS,Ay8,Ay9,AmR,Anb,Anc,AmO,AmQ,AmP,Aza,-0x5c26429074f71006bdd8c1f9c]⟩,⟨[Agr,Cr,BN,BP,Be,D6,N4,Ll,PC,Ah,Ap,Ay,Ar,Nc,Np,K4],[1,An4,Aqw,0x3ad5d04ae852b23929aa7000,0x204bdea7e63d9372a1aca7000,0x389bba5891d0c87cfdba8e000,0x47774b64cd9f2dcb902e4e000,0x67e705f005a556fd0c03ab70d,AmR,0x1cbcd2eda3ff08ff002ddd000,Anm,0x327c10ca6cd37cfdaa5f8d000,AmO,AmQ,AmP,AnQ]⟩,⟨[Agr,AP,Ag,AdB,PC,BC,Ll,HO,T5,C9,A5,A2,Ar,Nc,Np,K4],[1,AsD,0x1e18ff775ba3c8e0256b94000,An5,AmR,0xf77d90f174c69c8be3778000,Aoi,An5,Am3,0x1eefb21e2e98d3917c6ef0000,Anb,Anc,AmO,AmQ,AmP,-0xaf10f013aa5e4a8d7358bf9c]⟩,⟨[Agr,Cr,BN,Ag,AK,Uv,PC,Ll,HO,AP,A5,A2,Ar,Nc,Np,K4],[1,An4,Auz,0x11b4bbdf986f8794485de8000,0x2b53f5b5f1cd14dd597c9c000,Ayq,AmR,0x19150081dafbd2ea56a00f70d,Azb,AnX,Anb,Anc,AmO,AmQ,AmP,0x91c7654bb4f3f02623e1064]⟩,⟨[Agr,Cr,BN,PC,Ab,AS,Ll,Ag,AP,Ai,A2,Ar,Nc,Np,A6,K4],[1,An4,Arw,AmR,Azc,AuU,Ao7,Azd,AnX,AoC,Anm,AmO,AmQ,AmP,Aze,AnQ]⟩,⟨[Agr,Cs,AI,PC,BP,Ll,AK,AP,BN,A5,A2,Ar,Nc,Np,CI,K4],[1,An4,AuD,AmR,0x1b5e8fd50dd5ef973141a8000,Ao7,0x5498a8bf59a91615046e6c000,0x422933fa6928539fb68140000,Auy,Anb,Anc,AmO,AmQ,AmP,Auz,AnQ]⟩,⟨[Agr,AK,PC,JM,BN,AX,Ll,AP,C9,A5,A2,Ar,Nc,Np,F3,K4],[1,0x45e30f855674603bc60978000,AmR,An4,Arw,0x2807867018772955241e5c000,Ao7,0x682417cb890c00d98f175c000,AuU,Anb,Anc,AmO,AmQ,AmP,Azf,AnQ]⟩,⟨[Agr,JN,PC,Bl,BP,Ll,AP,AX,AK,A5,A2,Ar,Nc,Np,BN,K4],[1,An4,AmR,AuA,Azg,Ao7,Azh,Azi,Azj,Anb,Anc,AmO,AmQ,AmP,AuG,AnQ]⟩,⟨[Agr,Cq,Av,AP,BN,BP,Ll,DZ,PC,A5,A2,Ar,Nc,Np,Ah,K4],[1,Am3,ApN,ApO,ApP,ApQ,ApR,An1,AmR,Anb,Anc,AmO,AmQ,AmP,ApS,AuQ]⟩,⟨[Agr,Cq,AP,PC,DZ,BN,Ll,Av,BP,A5,A2,Ar,Nc,Np,Ah,K4],[1,Am3,ApO,AmR,An1,ApP,ApR,ApN,ApQ,Anb,Anc,AmO,AmQ,AmP,ApS,AuQ]⟩,⟨[Agr,Bb,PC,Av,Ah,BN,Ll,AP,BF,AS,Be,BP,O6,Nc,Xc,OZ],[1,ApK,AmR,Azk,Azl,Azm,AsH,AuR,Apr,Azn,Azo,Azp,AmO,AmQ,AmP,AuH]⟩,⟨[Agr,Cr,BN,Ag,BC,Au,C9,Ll,PC,AP,A5,A2,O6,Nc,Xc,OZ],[1,An4,Arw,0x2e975fae39a2ead2840650000,0x10bbd698fba5b3ebe21b34000,Azf,0xe7151e75099b19f1dd434000,Ao7,AmR,0x224108463297a09dc90de4000,Anb,Anc,AmO,AmQ,AmP,Aqz]⟩,⟨[Agr,Cs,Ag,PC,Bl,AS,Ll,AP,BP,A5,A2,O6,Nc,Xc,BN,OZ],[1,An4,AoB,AmR,Azq,Azr,Ao7,Azs,Azt,Anb,Anc,AmO,AmQ,AmP,AuT,Aqz]⟩,⟨[Agr,Cq,Av,AP,BN,BP,Ll,DZ,PC,A5,A2,O6,Nc,Xc,Ah,OZ],[1,Am3,ApN,ApO,ApP,ApQ,ApR,An1,AmR,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Cq,Av,PC,DZ,AP,Ll,BN,BP,A5,A2,O6,Nc,Xc,Ah,OZ],[1,Am3,ApN,AmR,An1,ApO,ApR,ApP,ApQ,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Bb,PC,Av,Ah,BN,Ll,AP,BF,AS,Be,BP,O6,Nc,Ws,O2],[1,ApK,AmR,Azk,Azl,Azm,AsH,AuR,Apr,Azn,Azo,Azp,AmO,AmQ,AmP,AuH]⟩,⟨[Agr,Cr,BN,Ag,BC,Au,C9,Ll,PC,AP,Be,A2,O6,Nc,Ws,O2],[1,An4,Arw,0x25d6e4f29d6ef41b3f16cc000,0x151c13f6c9bfaf478492f6000,0xde1a628770e228e0499ae000,0xa111489827fb6437b5c72000,Ao7,AmR,0x2f61c05f9ce592b0b0752a000,AsG,Anm,AmO,AmQ,AmP,Aqz]⟩,⟨[Agr,Cs,AP,PC,Bl,Ag,Ll,AS,BP,A5,A2,O6,Nc,Ws,BN,O2],[1,An4,Azs,AmR,Azq,AoB,Ao7,Azr,Azt,Anb,Anc,AmO,AmQ,AmP,AuT,Aqz]⟩,⟨[Agr,Cq,BP,AP,BN,DZ,Ll,Av,PC,A5,A2,O6,Nc,Ws,Ah,O2],[1,Am3,ApQ,ApO,ApP,An1,ApR,ApN,AmR,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Cq,Av,PC,DZ,AP,Ll,BN,BP,A5,A2,O6,Nc,Ws,Ah,O2],[1,Am3,ApN,AmR,An1,ApO,ApR,ApP,ApQ,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Be,BN,CX,Ba,Zp,Ao,AP,Af,AB,Ap,Ay,O6,Nc,Ni,Ln],[1,Apy,Arv,Aob,Ao8,Aqy,AsF,AsE,Aru,Am3,Anm,Apz,AmO,AmQ,AmP,Azu]⟩,⟨[Agr,Af,Be,Ba,BN,CX,Ao,AB,Ln,AP,Ap,Ay,Ar,Nc,Ni,Q0],[1,Aru,Apy,Ao8,Arv,Aob,AsF,Am3,Azu,AsE,Anm,Apz,AmO,AmQ,AmP,Aqy]⟩,⟨[Agr,Bb,Ba,Aa6,Ah,BN,Ln,AP,BF,AS,BP,Be,O6,Nc,Ni,Xx],[63,0x3649ed6a652a2c16c83228000,-0x8694653d51187f2de493dbd79,0x9b74275d4748e51a611f5b000,0x6a5aaac7aa29e3e5888ba4a000,0x1743ea436f192eea546cb4d4000,0x1442700e919510b44cf602a4c33,0x7f31d3584fb49927d44be38000,Azv,0x158cc2c5a35146ca598483c000,0x8110bcc74675310b447bc8e000,0x2fc4855e98dfa8f07eaeb42000,0xa70b70da9337d91714a2b3288,0x6c836a5177ed4b1b3fcce8eca,0x4b1291e2703716c9f9b050c7e,0x3f092493b44594dbedb4564764]⟩,⟨[Agr,BN,Ba,Av,Ln,Au,Ag,AP,Xx,YZ,Be,Bb,O6,Nc,Ni,BP],[1,Aqx,Ao8,0x2820764dba4c6f297065ae000,Azw,0x7b7db2c3d803a09df438a000,Ax8,0x1c760eeab6e12a9a4bfb00000,AsA,Anm,AsG,Am3,AmO,AmQ,AmP,0xf969440261fb2c57ff7b4000]⟩,⟨[Agr,Cr,Av,Ag,Ba,QH,BN,BC,Ln,AP,A5,A2,O6,Nc,Ni,Xx],[1,Aoa,Ay7,Ay6,Ao8,Aza,AuS,Ay9,Ay8,Ay5,Anb,Anc,AmO,AmQ,AmP,0x5c26429074f71006bdd8c1f9c]⟩,⟨[Agr,AP,AK,Ba,C9,HQ,Adl,Ln,BN,Ap,Be,Ay,O6,Nc,Ni,Ag],[1,0xbf3b9d28524ee157e6bdd340,0x950205b979730c8b8a6f51b0,Ao8,0x113a0dd4a98030ed52179d660,Am3,Ao6,-0x4d0dffd1a5cef6f1c7023293,-0xe96beac4e3286367447654d0,Anm,0x1fd0cc80f7b2b723c65f02b30,0x310ada55a132e8111876a0190,AmO,AmQ,AmP,0x2adb6e451728397d0bceecc0]⟩,⟨[Agr,Cr,AK,Ag,Ba,Au,TH,Ln,AP,BN,A5,A2,O6,Nc,Ni,BP],[1,An4,0x290cd820c2f9451cc0ed17e70,0x13fbd974c7435754e0ed6c190,Ao8,Azb,0x2c7c9f2b438b488fe75797e70,0x1a99bee54f89081566ffbcd6d,0x2da5764a1ddeb55a9a6b414d0,Ao6,Anb,Anc,AmO,AmQ,AmP,0xc25f31ba469a95882fd6b30]⟩,⟨[Agr,Cr,Ab,Ln,Ba,AS,AP,BN,Ag,Ai,A2,O6,Nc,Ni,A6,Xx],[1,An4,Azc,Ao7,Ao8,AuU,AnX,Arw,Azd,AoC,Anm,AmO,AmQ,AmP,Aze,Aqz]⟩,⟨[Agr,Cs,Ba,Ln,Bl,BP,AP,AX,AK,A5,A2,O6,Nc,Ni,BN,Xx],[1,An4,Ao8,Ao7,AuA,Azg,Azh,Azi,Azj,Anb,Anc,AmO,AmQ,AmP,AuG,Aqz]⟩]
theorem AH2:WidePrice73.allOkay73 16 AH1=true:=by decide +kernel
@[reducible] def AH3:_L:=[⟨[Agr,Cq,Av,AP,BN,BP,DZ,Ba,Ln,A5,A2,O6,Nc,Ni,Ah,Xx],[1,Am3,ApN,ApO,ApP,ApQ,An1,Ao8,ApR,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Cq,Ba,Ln,DZ,BN,AP,Av,BP,A5,A2,O6,Nc,Ni,Ah,Xx],[1,Am3,Ao8,ApR,An1,ApP,ApO,ApN,ApQ,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Be,Bj,CX,Zj,BN,Ao,AP,Af,AB,Ap,Ay,O6,Nc,Ni,Lp],[3,0x47bb2d20c3c2dbaf8c002c000,AmR,0xbcc009720735f8c772b5c000,0xfe658523fd89f3dd18e1612c,-0x53872db7e4363b3c032b88000,0x27a3ba7f17301df5cd8f34000,0x7f6b7fdc67fc9043f0a5ec000,0x100bb950d6495edcdf387c000,AuN,Asw,0x4bfae5da7998dafff40d4c000,Arn,Aro,Arp,-0x5bd5a65428a911491431a4692]⟩,⟨[Agr,AB,Bj,Be,CX,BN,AS,Ao,AP,Lp,Ap,Ay,Ar,O7,Ni,AgU],[21,0x317b20a499fd65d71bd034000,Azx,0x175c0715ea8090ae5da3d54000,Azy,-0x208835ac3e4562330994ec8000,0x503a9e942f6eda505c1a6c000,0x12585d2ca789a30957e22e8000,0x33bc199c37ec2766817a784000,-0x20279c1c66a54821893979edfe,0x49b88e3ac94fbadfee9e27000,Azy,0x37ae7af38667f307b18b910d8,0x242bce1b27f9c3b3bfeef84ee,0x190630a0d0125cedfde57042a,0x573ad4467d7e4c656c0de0834]⟩,⟨[Agr,XB,Lp,Av,Ag,AP,BN,Bb,Be,PC,AS,BP,A2,O6,Nc,Ni],[1,AsA,Azw,Azv,0x5050949d9cbadf7e4b9562000,0x242dea16f46164a42b3e8a000,0xcd6a5734ab4eab0515d9c000,Am3,AsG,AmR,0xf6fb6587b007413be8714000,0x7deb913e89f78bba0b42a000,Anm,AmO,AmQ,AmP]⟩,⟨[Agr,Be,BN,Bb,AS,OH,BP,AP,Ap,AB,An,Ay,O6,Nc,Ni,OG],[7,0x79f22bf7320aae406aeee3e70,-0x309feca026b7e5b6a77860ffc,0x24ee5434fe3f56002163115e,0x4c52abc7e5676636c082ae064,Azx,0x17abc8b13e7a46634075709b2,0x12adc286e5aa6f3cdafb2064f0,0x1892da13986fe8f54f8a0d000,0xe2f7af38e1b2c925c848aea2,0x388f860bd7023d3058d22824,0x2901b5a8acdb5d49a63fd3b50,0x128f7e512ccd51029083db048,0xc0e9a090d53413beaa4fd6fa,0x857658af0061ef9ff4c7ac0e,0x672a3450572b692db6dbb774]⟩,⟨[Af7,Aa,AQ,Ak,Ad,AA,Bn,An,AB,Ap,Av,Aq,Ar,As,At,Au],[1,Azz,AnF,Anp,AnF,Am4,Am5,AsI,Anq,AnK,AzA,AmS,AmT,AmX,AmU,AmV]⟩,⟨[Af7,Aa,AQ,Ak,Ad,AA,Bn,An,AB,Ap,Av,Ar,As,At,Aga,MJ],[1,Azz,AnF,Anp,AnF,Am4,Am5,AsI,Anq,AnK,AzA,AmT,AmX,AmU,AmV,AmS]⟩,⟨[Af7,Af,AL,Av,AA,Bn,NY,Az,AB,A5,A2,Aq,O6,O7,Gt,Af8,Ag1],[1,AAi,AAj,AAk,Am4,AAl,AAm,AAn,Anq,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AAo]⟩,⟨[Af7,AK,Ae,NY,An,AA,Bn,BT,AB,A5,A2,Aq,O6,O7,Gt,Af8,Ag1],[1,AAp,Anp,Aop,AAq,Am4,Am5,Anp,Anq,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AsU]⟩,⟨[Af7,Bi,Ab,A2,An,AA,Ao,Af,AB,Ae,Aq,O6,O7,Gt,Af8,A5,OD],[1,Apa,AAR,AnF,AAS,Am4,AAT,AAU,Anq,AqF,AmS,AmT,AmX,AmU,AmV,AnR,Arz]⟩,⟨[Af7,Dg,NY,AA,Bn,An,A2,AB,A5,AK,Aq,O6,O7,Gt,Af8,Ag1],[1,Anp,AqF,Am4,Am5,AAV,AnF,Anq,AnR,AoJ,AmS,AmT,AmX,AmU,AmV,AAW]⟩,⟨[Af7,A2,Ab,An,AA,Bn,A0,G5,AB,A5,Ae,Aq,O6,O7,Gt,Af8,OD],[1,AnF,AAX,AAY,Am4,Am5,Anp,Aop,Anq,AnR,AqF,AmS,AmT,AmX,AmU,AmV,Arz]⟩,⟨[Af7,AZ,AN,NY,AK,AA,Bn,An,AB,Af,Aq,O6,O7,Gt,Af8,AP,Ag1],[3,AnA,AqG,Apb,Aqc,AnH,Aoh,AqH,Anr,Anp,Ani,Anj,Ann,Ank,Anl,ApY,AAZ]⟩,⟨[Af7,Y0,AP,NY,AO,AA,Bn,MH,AB,AK,Aq,O6,O7,Gt,Af8,An,Ag1],[1,AnK,Anp,Aop,AoN,Am4,Am5,Anp,Anq,AoJ,AmS,AmT,AmX,AmU,AmV,AsI,AsU]⟩,⟨[Af7,MJ,Af,AL,Av,AA,Bn,NY,Az,AB,A5,A2,O6,Nc,Gt,Aga,Ag1],[1,AmS,AAi,AAj,AAk,Am4,AAl,AAm,AAn,Anq,AnR,AnF,AmT,AmX,AmU,AmV,AAo]⟩,⟨[Af7,MJ,Ae,NY,An,AA,Bn,BT,AB,A5,A2,AK,O6,Nc,Gt,Aga,Ag1],[1,AmS,Anp,Aop,AAq,Am4,Am5,Anp,Anq,AnR,AnF,AAp,AmT,AmX,AmU,AmV,AsU]⟩,⟨[Af7,MJ,Ab,A2,An,AA,Ao,Af,AB,Ae,Bi,O6,Nc,Gt,Aga,A5,OD],[1,AmS,AAR,AnF,AAS,Am4,AAT,AAU,Anq,AqF,Apa,AmT,AmX,AmU,AmV,AnR,Arz]⟩,⟨[Af7,MJ,NY,AA,Bn,An,A2,AB,A5,AK,Dg,O6,Nc,Gt,Aga,Ag1],[1,AmS,AqF,Am4,Am5,AAV,AnF,Anq,AnR,AoJ,Anp,AmT,AmX,AmU,AmV,AAW]⟩,⟨[Af7,MJ,A2,Ab,An,AA,Bn,A0,G5,AB,A5,Ae,O6,Nc,Gt,Aga,OD],[1,AmS,AnF,AAX,AAY,Am4,Am5,Anp,Aop,Anq,AnR,AqF,AmT,AmX,AmU,AmV,Arz]⟩,⟨[Af7,MJ,AN,NY,AK,AA,Bn,An,AB,Af,AZ,O6,Nc,Gt,Aga,AP,Ag1],[3,Ani,AqG,Apb,Aqc,AnH,Aoh,AqH,Anr,Anp,AnA,Anj,Ann,Ank,Anl,ApY,AAZ]⟩,⟨[Af7,MJ,AP,NY,AO,AA,Bn,MH,AB,AK,Y0,O6,Nc,Gt,Aga,An,Ag1],[1,AmS,Anp,Aop,AoN,Am4,Am5,Anp,Anq,AoJ,AnK,AmT,AmX,AmU,AmV,AsI,AsU]⟩,⟨[Af7,Ae,Am,AA,Bn,An,AM,AB,Ai,A2,Aq,O6,Nc,Gt,Ag2,AP,Ze],[1,0x1c54854e627e6848d8c569c8bf800,Aop,Am4,Am5,0x13dea74a2f590f444c332d5bcb400,Anp,Anq,0x71a450ab645c4f268f813dd7cc00,AnK,AmS,AmT,AmX,AmU,AmV,0x1ccaa072a0bd06efc7db94482000,Arz]⟩,⟨[Ah1,Aa,AQ,Ak,Ad,Aq,An,Ar,Ap,Av,As,At,Au,Aco],[1,-0x9f350001205dcfa1a68a674f6f8da017a14e8,Ape,As2,Ape,An3,0x1c99e6f71b1479464e228f0c7b059a368852a0,AnS,Ans,0xa2d1135f675e1c6b44f224419bb7b2c9fa528,Ane,Anf,Ang,Am6]⟩,⟨[Agh,An,Aa,Ak,Ad,AA,AB,Ap,Ay,Aq,Ar,As,At,Au],[1,Aq2,ADL,AnT,AoT,Am2,Am7,Ant,AoT,AmW,AmY,AmZ,Am0,Am1]⟩,⟨[Agh,An,Aa,Ak,Ad,AA,AB,Ap,Ay,Ar,As,At,NC,MX],[1,Aq2,ADL,AnT,AoT,Am2,Am7,Ant,AoT,AmY,AmZ,Am0,Am1,AmW]⟩,⟨[Agh,A5,AdT,Gp,AK,AA,A3,Am,An,AB,A2,Aq,GC,Jw,Gt,Nt],[1,An8,AtL,AoE,Aok,Am2,AnT,AtM,AtN,Am7,AnV,AmW,AmY,AmZ,Am0,Am1]⟩,⟨[Agh,AK,Gp,AdT,AA,A5,An,AB,AM,A2,Aq,GC,Jw,Gt,Nt,Am],[1,Aok,AoE,AtL,Am2,AEH,AtN,Am7,AnT,AEI,AmW,AmY,AmZ,Am0,Am1,AtM]⟩,⟨[Agh,AL,Af,Ae,Ul,Av,AA,Ao,AB,A5,A2,Aq,GC,Jw,Gt,Nt,Ri],[3,AEJ,AtO,Atu,AEK,AEL,AnI,AtO,Aoq,An6,AnU,Anz,AnB,AnC,Anu,AnD,AEM]⟩,⟨[Agh,AK,Ae,Gp,An,AA,BT,AB,A5,A2,Aq,GC,Jw,Gt,Nt,Ri],[1,Aq6,AnT,AoT,AEN,Am2,AnT,Am7,An8,AnV,AmW,AmY,AmZ,Am0,Am1,AtP]⟩,⟨[Agh,Ci,AN,Gp,AK,AA,Ao,Af,An,AB,Aq,GC,Jw,Gt,Nt,AP,Ri],[1,Ant,AnL,AtT,AtU,Am2,Aod,Aod,Aq2,Am7,AmW,AmY,AmZ,Am0,Am1,AE6,AE7]⟩,⟨[Agh,Y0,AP,Gp,AO,AA,MH,AB,AK,Aq,GC,Jw,Gt,Nt,An,Ri],[1,Ant,AnT,AoT,AnL,Am2,AnT,Am7,Aok,AmW,AmY,AmZ,Am0,Am1,Aq2,AtP]⟩]
theorem AH4:WidePrice73.allOkay73 16 AH3=true:=by decide +kernel
@[reducible] def AH5:_L:=[⟨[Agh,Bi,Ae,A2,An,AA,Ao,Af,AB,Ab,Aq,GC,Jw,Gt,Nt,Ai,Zu],[1,AFc,AoE,Ant,AFd,Am2,AtV,AtV,Am7,AFe,AmW,AmY,AmZ,Am0,Am1,AnL,ArT]⟩,⟨[Agh,A2,XX,An,AA,Dg,Ab,AB,Ai,Aq,GC,Jw,Gt,Nt,Ri],[1,Ant,AoE,Aqq,Am2,AnT,AFf,Am7,AnL,AmW,AmY,AmZ,Am0,Am1,AFg]⟩,⟨[Agh,MX,A5,AdT,Gp,AK,AA,A3,Am,An,AB,A2,GC,Gc,Gt,NC],[1,AmW,An8,AtL,AoE,Aok,Am2,AnT,AtM,AtN,Am7,AnV,AmY,AmZ,Am0,Am1]⟩,⟨[Agh,MX,AK,Gp,AdT,AA,A5,An,AB,AM,A2,GC,Gc,Gt,NC,Am],[1,AmW,Aok,AoE,AtL,Am2,AEH,AtN,Am7,AnT,AEI,AmY,AmZ,Am0,Am1,AtM]⟩,⟨[Agh,MX,Af,Ae,Ul,Av,AA,Ao,AB,A5,A2,AL,GC,Gc,Gt,NC,Ri],[3,Anz,AtO,Atu,AEK,AEL,AnI,AtO,Aoq,An6,AnU,AEJ,AnB,AnC,Anu,AnD,AEM]⟩,⟨[Agh,MX,Ae,Gp,An,AA,BT,AB,A5,A2,AK,GC,Gc,Gt,NC,Ri],[1,AmW,AnT,AoT,AEN,Am2,AnT,Am7,An8,AnV,Aq6,AmY,AmZ,Am0,Am1,AtP]⟩,⟨[Agh,MX,AN,Gp,AK,AA,Ao,Af,An,AB,Ci,GC,Gc,Gt,NC,AP,Ri],[1,AmW,AnL,AtT,AtU,Am2,Aod,Aod,Aq2,Am7,Ant,AmY,AmZ,Am0,Am1,AE6,AE7]⟩,⟨[Agh,MX,AP,Gp,AO,AA,MH,AB,AK,Y0,GC,Gc,Gt,NC,An,Ri],[1,AmW,AnT,AoT,AnL,Am2,AnT,Am7,Aok,Ant,AmY,AmZ,Am0,Am1,Aq2,AtP]⟩,⟨[Agh,MX,Ae,A2,An,AA,Ao,Af,AB,Ab,Bi,GC,Gc,Gt,NC,Ai,Zu],[1,AmW,AoE,Ant,AFd,Am2,AtV,AtV,Am7,AFe,AFc,AmY,AmZ,Am0,Am1,AnL,ArT]⟩,⟨[Agh,MX,A2,XX,An,AA,Dg,Ab,AB,Ai,GC,Gc,Gt,NC,Ri],[1,AmW,Ant,AoE,Aqq,Am2,AnT,AFf,Am7,AnL,AmY,AmZ,Am0,Am1,AFg]⟩,⟨[Agh,Ae,Am,AA,An,A0,AB,Ai,A2,Aq,GC,Gc,Gt,AlE,AM,Ox],[1,AoE,AoT,Am2,Aqq,0x5cd9df408ae74e46889e409ff0da2d54d08e7c00,Am7,0xbbd945e89b601b39d9908af071c1c18d8decb800,Ant,AmW,AmY,AmZ,Am0,Am1,0x17416bbcee8347f57c6e74a66f54c3642b5b6c00,ArT]⟩,⟨[Aml,Fb,Bb,AP,A3,Ah,AA,Bn,Be,Av,U8,AM,A2,DV,DN,UC,Zm],[1,Apn,Ano,AGY,0x3f68d272d5cb6d9409e028ba90807d00,AGZ,Apo,Anh,Ano,AG0,Aud,AxO,AnZ,Am8,Am9,Ana,AxN]⟩,⟨[Aml,A5,Bm,Ah,Bb,A3,AA,Bn,Av,AP,ZZ,Be,A2,DV,DN,UC,EK],[1,0x1d6cc7789946534c7a4ce95339102d80,Aud,AGZ,Ano,Aue,AnJ,Anh,AG0,AGY,0xfa6d492bf8087fd963b0b6d61794d7,Ano,0x23b5407946ac5b85fa76f08ad12c8c00,Am8,Am9,Ana,0x556696a099b4328f628e60730249087e]⟩,⟨[Aml,AeD,Ag,A3,AM,Ah,AA,Bn,Av,Bb,Fb,Be,A2,DV,DN,UC,Zm],[1,AGG,0x2b0f4637e448503fae07e5d492d3d6000,0xf8403e500765bfd11a65f6d470ee9d00,0x87042fab0a8619f9300f7881da53b00,0xdae18851d6a2edb5a4344a05cf378000,Apo,Anh,0x2ef896df76dc7420af28a30020b0aa800,An7,Apn,An7,AnZ,Am8,Am9,Ana,AxN]⟩,⟨[Aml,Av,Fb,Az,A5,Ah,AA,Bn,Bb,Be,X5,A3,A2,DV,DN,UC,EB],[4,0xd311d77d204d6741b87074f8f893236a,0xc41e251858076ad1317a4a2226a7de08,0x440a576fa7ce0852889d3bc3b8a231e2,0xb932929b3ef397a781124694989bd3f3,0x38d596e8a357b5f78f0deeff388c30074,0x32921f5d274a35ad5606df9b717cc92c8,0x128815e8ba63224715aa9b13a0b0e000,AG4,AG4,0xaef3445ce268ea95d877a166cf0e2f60,0x10b21c37b0075ce255ebf29d517094850,0xa35ff8e5b60a2094bf09412ad4a165a3,0x13bfd1649fd2c426ae6e03fbd49145c0,0xbd18a335af3a968234976675b141484,0x912eac4dd51edffc8a7c28ddccb649c,0x1f4da9257f010ffb2c7616dac2f29ae]⟩,⟨[Aml,AG,BV,Ah,Af,Au,AA,Ao,Az,An,AB,Be,A2,DV,DN,UC,EK],[15,0x2cddb38eebe2404ca917ba1bb0170567,0x3021183e0282a64520834cb15abbb8800,Ar8,Ar9,Apq,ApH,Asa,Asb,Apq,Aqr,Asc,Aqs,ApI,Ap7,ApJ,Auf]⟩,⟨[Aml,Ah,Bm,CV,Au,Bb,AA,Bn,Av,AP,AB,Be,DV,DN,UC,AM,EK],[9,0x850d0c84661c4231dd261d8454194b709,0x239b83143e7d209b601256bb5da7491c4,AGT,0x5607102efb08fabf7b7a93e6e94874b,0x1ee7a209bba46ba9ed4ac8b949e9a74f,Axp,AGU,0x23e51de545fb8e43236f4a264dfa7134d,0x12d5109b6cffe4a288cd498fe6f3e5b7a,0x3c31a6ecf13c3f45bd2d801a9648171,0x293c5f887d72f08db5fc3185d79c0c44,Axq,Axr,Axs,0x2590bf7d4c1090fd4152e1e1f73d4e2b4,0x2ba2c8f110993631552f7b09eddef6ff6]⟩,⟨[Aml,Az,BV,Af,AG,Ah,AZ,AA,Ao,Be,AB,Ay,DV,DN,UC,EK],[5,AxP,Ao0,Ap4,0xef4912fa3f6156ee307e8b3e55d01cd,Ao0,AoL,AoA,Arf,Ao0,An7,Ara,Aom,Aon,Aoo,Arg]⟩,⟨[Aml,Af,Ed,Ah,Az,AA,Ao,Be,BV,AB,Ap,Ay,DV,DN,Nb,EK],[5,Ap4,Ap8,Ao0,AxP,AoA,Arf,Ao0,Ao0,An7,AoL,Ara,Aom,Aon,Aoo,Arg]⟩,⟨[Aml,AT,Bb,Ah,Az,Ex,AA,Bn,A2,Fb,Be,An,DV,DN,Gg,AO,Jr],[1,Aue,Ano,AG6,AG7,Aud,Apo,Anh,AnZ,Apn,Ano,AG8,Am8,Am9,Ana,AxO,AG9]⟩,⟨[Aml,AT,Bb,Ah,Az,Ex,AA,Bn,Be,Fb,An,A2,DV,DN,Nb,AO,E3],[1,Aue,Ano,AG6,AG7,Aud,Apo,Anh,Ano,Apn,AG8,AnZ,Am8,Am9,Ana,AxO,AG9]⟩,⟨[Aml,Af,Ac,Az,Co,AA,Bn,An,Ah,AB,A2,AcP,DW,W3,Abh,AO,EK],[1,Apk,Ar0,Asd,AxS,AnJ,Aoy,Ar2,Aqt,Ano,AnZ,0x25d821334c0da9de714afc1077f45290,Am9,Ana,Am8,Aol,Aug]⟩,⟨[Aml,Af,Ac,Az,Co,AA,Bn,An,Ah,AB,A2,Yt,AcR,EK,Abk,AO,I7],[1,Apk,Ar0,Asd,AxS,AnJ,Aoy,Ar2,Aqt,Ano,AnZ,Ana,0x27d3b2ff9d45708e14141f7596539edf,Aug,Am9,Aol,Am8]⟩,⟨[Aml,Af,Ac,Az,AcU,AA,Bn,An,Ah,AB,A2,EK,Co,Abk,Abh,AO,Aab],[1,Apk,Ar0,Asd,0x22e3bea67550bf8468789e76a12f4d6f,AnJ,Aoy,Ar2,Aqt,Ano,AnZ,Aug,AxS,Am9,Am8,Aol,Ana]⟩,⟨[Aml,A3,Ac,Az,Co,Ah,Bn,An,Fb,AB,Ax,A2,UQ,A1,Abk,Abh,EV],[1,Anh,AGk,0x1492a081125959eaeb61c6ca42115800,0xeb286f9a4af0de38aebb0833181e206,App,Anh,0x6b8cae6fd75b6173a3bb70c1f078a274,AnJ,Ano,0x12e5d5057af0d09790fcb21fd0d48a74,AnZ,Ana,An9,Am9,Am8,0x10512995b2fe50e4383ca407a8bfaacca]⟩,⟨[Aml,Aj,Av,A2,Be,Ah,Af,AA,Ao,Au,EK,BN,AB,Ar,DN,Xo,Ef],[3,0x16e588fb11fed245f537ab2f5fc15e800,0x3af3526b1f12ed66b684d091a738a2b00,AoG,Aol,AG3,0xca8258cff9c74434d649ead36985c000,Aoe,0xbc9c48616dfcea7f8609f684b1011800,0x9bd488616e9896b292230fc780b78d00,0x1337a38ce41370cf6d92a7ad172ef797a,-0xe3486a50419e4e89df23193587f6b000,At7,AnN,AnO,AnP,0x66a89dae2788386eb5fd25292005d1da]⟩,⟨[Aml,Ab0,AB,Ap,Be,Ag,AA,Ao,Eg,CX,EK,BN,Ay,DV,DN,EP,Amt],[5,Auj,An7,AoL,Ase,Ara,AoA,Ase,Ap8,Ap4,Arg,Auk,Arf,Aom,Aon,Aoo,Auj]⟩,⟨[Aml,Ao,BN,Af,Az,AA,Ah,AB,EK,Be,Ap,Ay,Ar,DW,Gf,Eh],[5,Arf,Auk,Ap4,AxP,AoA,Ao0,An7,Arg,Ao0,AoL,Ara,Aom,Aon,Aoo,Ap8]⟩,⟨[Aml,Ew,BN,Ag,Ki,Be,AA,Ao,CX,EK,AB,Ap,Ay,DV,As,EQ,Ei],[5,Auj,Auk,Ara,Auj,Ase,AoA,Ase,Ap4,Arg,An7,AoL,Arf,Aom,Aon,Aoo,Ap8]⟩,⟨[Aml,BN,BU,AB,Ao,Ai,Ag,AA,Af,BD,AZ,Av,DV,As,EQ,EK,Ei],[5,Auk,0x3dd61a0acf7e86a2f545c544886bfa800,An7,Arf,0x1a41823b0e518e97382a4775215576000,Ao0,AoA,Ap4,Ao0,AoL,Ase,Aom,Aon,Aoo,Arg,Ap8]⟩,⟨[Aml,AB,AW,An,Az,BN,HX,AA,Ai,BF,Be,Bn,DV,As,EQ,EK,Ei],[1,Arb,App,0x4b65ac0820c862b201f8569b21546e00,0xcdbaea96a3ee05eaf113cd13ff7cfe20,-0x1a4d3b766569cf956640f9e39f7503c0,0x7d2e57fabcfd1385ae220cea714ac540,AnJ,0x8f25e01d7aabc7dadf07fa5b21afb620,Ar3,0x2227d2b73e2959dd467582e91d9879e0,Anh,Am8,Am9,Ana,0x392eda6b4d1c4768023613eb5400ffe,0x100e37e9b6a1b7c31967811a192215ae]⟩,⟨[Aml,Ag,Au,EK,AS,Kh,AA,Bn,Bb,BF,BP,Av,Be,Ar,DN,Gg,Ej],[15,0xc38b4dcd53a98f7ba9aeeef1fecff08e0,0x37fb8450f554746e1bacb500393be6140,0x2c0940286aaa024afda5bfdf3cf9f6d62,0x7a49eda144311939566c1af6781c09a00,0xd9d68db6db0400d744e841ffe5fa7a500,ApH,At9,0x2773d931981eb760196176d56f2f85a0,0x178fc5c28a3e9ed7a09d9b107a6a6260,0x1680143687d2efd5014f9a4fcf8253b80,0x21bd3105d7dfffceeac43272d966bb63a0,AHc,ApI,Ap7,ApJ,-0x13380359dc178b38702b20d928e3829be]⟩]
theorem AH6:WidePrice73.allOkay73 16 AH5=true:=by decide +kernel
@[reducible] def AH7:_L:=[⟨[Aml,Av,Fb,Py,Adt,Ah,BN,Em,Bn,IW,BF,BP,AN,Ar,DN,Gg,Ej],[1,0x13adad0872f452302ce01b9e70a1b3800,AnJ,Aul,0x1ca1e66e74311a9425fd0bb3f5a9a0800,0x1ec28835be81a44baf37f372b49636800,0x2cacee831fb1fcab30d37a99be92de000,0x12e430ea76edcf3301fd04fee92a8bb4e,Anh,AnE,Ano,0xe7449111fa8e72e028a0e136de6ff800,Aum,Am8,Am9,Ana,-0x9c1233452ecbc70450562ad3f94c2162]⟩,⟨[Aml,Py,Ej,IW,BN,AA,Bn,Uc,BF,Az,Ah,AN,Ar,DN,Gg,An,Fb],[1,Aul,AHd,AnE,An7,AHe,Anh,AHf,Ano,AHg,App,Aum,Am8,Am9,Ana,AHh,AHi]⟩,⟨[Aml,Fb,Av,IW,BP,Em,Bn,Ah,BF,Adt,AN,Bb,Ar,DN,Gg,BN,Ej],[1,AnJ,0xe2be7c875b8912018441a7f94d866b70,Aum,0x84a2f215fe41a86fe92d3821487929f0,0x53f53ab72521eb71b581cf73b3f71c2e,Anh,0x1940c2f5c145e33b9a9bf253d8cce9b70,Ar3,0x115f3c2c90c6341b6302d3eb4efebae50,AxT,Arb,Am8,Am9,Ana,0x19864c041dda8b1f3592917334de77450,-0x59fcf4454ffeba4359061d61abdc87f6]⟩,⟨[Aml,Uc,Aa5,Fb,An,IW,Az,AA,Bn,BN,BF,AN,Ar,DN,Gg,Ah,Ej],[1,AHf,Aul,AHi,AHh,AnE,AHg,AHe,Anh,An7,Ano,Aum,Am8,Am9,Ana,App,AHd]⟩,⟨[Aml,An,AN,Fb,Uc,Az,Ou,AA,Bn,BN,Bb,IW,Ar,DN,Gg,Ah,Ej],[1,0x2f1303ed3e9cc4de9407f1e08fb4c800,Aol,0x396e6b4480fd3b88874d61b842692782,AGA,0x646403720aad71cb1b3e770f9d29a000,AnZ,0xc1e19b76322d75e11d2caf3e0d33f4b2,Anh,Ano,Ano,0x4b9df1f1c2d66776126548ad7eb8b000,Am8,Am9,Ana,App,0x4c6e68aaca5fde575bc474d9869109e]⟩,⟨[Aml,BN,Fb,BD,Ah,AbY,AA,Bn,AcI,BF,BP,Av,Ar,DN,Gg,Ai,Ej],[1,Ao0,0x5f74ae7adef5fb576479a5a587abcf82,0x728799b9d0c46a5097f42ecfd6a68200,0x9491b62e75cd05c92ba2aabbc56fe200,0xbb0cc97b8a9ff07c093e51b111911400,0x9bdb583fd434b61240006b50c7f14cb2,Anh,Aul,Ano,0x74bcf75829ca088f90acb26707c97600,0xd466d51d3e0c8362ccf396621e3a200,Am8,Am9,Ana,AnE,AxU]⟩,⟨[Aml,Fb,AbY,AW,Ah,Av,Be,AA,Bn,BP,Bb,BN,Ar,DN,Gg,AmJ,Ej],[1,0x228ac80657577d54b936478b8c41b382,0x98f635cf6a192f8ac4978e0f2ca3e00,0x2bbf2c05e8622f5bd0b20a7872cc8500,0xdfa93a0051f3b731fa590676489c9f00,0x58f231d2f5da92b13432e9f94215e600,0x2a96aaa75cbbfd375f5760c738c17700,0xd8c53eb45bd33414eb43c96ac35b68b2,Anh,0x1f24d90847e91e1d784bd3b0ddadbd00,Ano,Aue,Am8,Am9,Ana,AnZ,-0x7ef1191b219d962cca6bf453fa8df62]⟩,⟨[Aml,Bb,Fb,Ai,Bl,BN,AA,Bn,Av,BF,Ah,Az,Ar,DN,Gg,XP,Ej],[5,0xd269dbb32b4e7cab3207cf1cfba81e0,0x33dd1204104755a4fd390d780e328b48a,AHc,0x77f51378ee61b7998b5a69aee97fcf80,0x346b91ff6e729b3214272a0d466bd080,0x1aabf01647b601cc062d17d4eaae8d87a,Apm,0x5583dbdff95a941d64fd2b70fbfa7460,0x7da9740d8bf8a47e03489057e237620,0x2767a1edf27e6ba115fd980ab106ea1a0,0x43e734dea11cd252c050f5def01bc0460,Aom,Aon,Aoo,0x1b336132af6956aa8e5b08ce671ff8e80,-0x668011df407d912d00e604862f680dea]⟩,⟨[Aml,Be,C9,Kh,Au,BN,AA,Bn,EK,HQ,Ag,Ap,Av,Ar,DN,Gg,Ej],[3,Ap5,0x3697b96af02957f32bb19fc609b7d8800,0x92498275f66b6714ea8d1c4ecbb07a800,0x6710c48ff4b8edc65d89fec9546fe8800,-0x35b95864076cb257d6ada0811e2f8e000,Aoe,AnM,0x6241470aeab90baddf098588a28f3d97a,At7,0x6d2f72d5e052afe657633f8c136fb1000,AoG,0x87c8e7f7f0b12e0ba0e2995324c17e800,AnN,AnO,AnP,0x16771462aa496544ad82fbf6b42f1da]⟩,⟨[Aml,Cr,Ah,Av,KL,BN,Em,Bn,BC,Fb,A5,A2,Ar,DN,Gg,IW,Ej],[31,0x8cf293a2fc8021f6af19adf5dc68b400,0x171fcc38bd6d059278ba368a56292d8800,0x1a76390fb0b367d2c30045f127f6fb800,Asf,0xe0b7fbfd07ac375ea8d7715ee94e6f800,0x398384e81ed94ebdf6f99dc92315c7e72,0x8f9ea9cba48049a6e7ea31d81d5ac800,0x88a05fb729dc22247b6764a53f8cff000,0x1e6eb0d09bb22b7bcaeac80dd3a4066a4c,0x453842df5c6d8a1892980922970529e80,0x5164ad50ac633a07fae9771e4dbc21000,0x990e96cbd6a1702bc7d49edfaf65dc90,0x5b97ef0e00e060e7117955a101db9eff,0x46529b75b33af47e531423cb6f284bb9,0x7b3a81ccc7026bc0165a396e878260000,-0x572f7873379b1ece67c46de35f26344de]⟩,⟨[Aml,BN,Az,An,IW,AA,Bn,Fb,HR,Ah,A5,A2,Ar,DN,Gg,BC,Ej],[1,AHj,AHb,App,0x5655d6ad451e2c9330096b3fab8dfc00,0xc5a677fa6e900e2392b0d7a8ddc6ecb2,Anh,0x35a98ec0449aa34611c9394d71d62f82,Ano,App,An9,AnE,Am8,Am9,Ana,AHj,0x77d06cb8e187716e480fea7916509e]⟩,⟨[Aml,Cs,Fb,BP,AA,Bn,AP,AX,AK,A5,A2,Ar,DN,Gg,BN,Ej],[3,Are,Asg,Asf,Ash,AnM,0xd029a396545b289886902773a2623400,0xe9ccde0c8e68633cdf4fd42fd86c6400,0x37bbd3472fda274d4c3c66fc86978c400,Aoz,An0,AnN,AnO,AnP,0x187fbca2759fa5f03ac3a5fb232201800,ApG]⟩,⟨[Aml,Cq,Av,Az,BN,BP,AA,Bn,DZ,Fb,A5,A2,Ar,DN,Gg,Ah,Ej],[1,Ano,Arh,Ao1,Ari,Ao1,Arj,Anh,AnE,Ark,An9,AnE,Am8,Am9,Ana,Arl,AxU]⟩,⟨[Aml,Cq,Az,Fb,DZ,BN,AA,Bn,Av,BP,A5,A2,Ar,DN,Gg,Ah,Ej],[1,Ano,Ao1,Ark,AnE,Ari,Arj,Anh,Arh,Ao1,An9,AnE,Am8,Am9,Ana,Arl,AxU]⟩,⟨[Aml,Bb,Fb,Az,Ah,BN,AA,Bn,Av,BF,AS,Be,BP,DV,DN,NG,E3],[3,AHk,AHl,AHm,AHn,AHo,AHp,AnM,AHq,AxA,AHr,AxT,AHs,AnN,AnO,AnP,AHt]⟩,⟨[Aml,Cr,BN,Av,BC,Az,AA,Bn,Fb,Ah,A5,A2,DV,DN,NG,AS,E3],[3,Are,Aq9,0x1eb14102879568857cf9f193aabe3d800,AxV,Asf,Ash,AnM,Asg,0x1a053472ca8b651310d204ee744c46800,Aoz,An0,AnN,AnO,AnP,Asf,Aun]⟩,⟨[Aml,Cs,An,Fb,Bl,AS,AA,Bn,Ah,BP,A5,A2,DV,DN,NG,BN,E3],[3,Are,AxV,Asg,Auo,Auo,Ash,AnM,AHu,AHv,Aoz,An0,AnN,AnO,AnP,AHw,Aun]⟩,⟨[Aml,Cq,Av,Az,BN,BP,AA,Bn,DZ,Fb,A5,A2,DV,DN,NG,Ah,E3],[1,Ano,Arh,Ao1,Ari,Ao1,Arj,Anh,AnE,Ark,An9,AnE,Am8,Am9,Ana,Arl,Aup]⟩,⟨[Aml,Cq,Av,Fb,DZ,Az,AA,Bn,BN,BP,A5,A2,DV,DN,NG,Ah,E3],[1,Ano,Arh,Ark,AnE,Ao1,Arj,Anh,Ari,Ao1,An9,AnE,Am8,Am9,Ana,Arl,Aup]⟩,⟨[Aml,Bb,Fb,Az,Ah,BN,AA,Bn,Av,BF,AS,Be,BP,DV,DN,Nb,E4],[3,AHk,AHl,AHm,AHn,AHo,AHp,AnM,AHq,AxA,AHr,AxT,AHs,AnN,AnO,AnP,AHt]⟩,⟨[Aml,Cr,BN,Ah,BC,Az,AA,Bn,Fb,Av,AS,Be,A2,DV,DN,Nb,E4],[3,Are,Aq9,0x158df653dd5b09959c02045793d854500,0x61171c650d12f27ba5bfb62a3d495300,Asf,Ash,AnM,Asg,0xcd44886d2d3fa8fa9b9ef3828ee74c00,0x5036966fabc22f3c7fbdc71a01fedd00,Aol,AoG,AnN,AnO,AnP,Aun]⟩,⟨[Aml,Cs,Ah,Fb,Bl,An,AA,Bn,AS,BP,A5,A2,DV,DN,Nb,BN,E4],[3,Are,AHu,Asg,Auo,AxV,Ash,AnM,Auo,AHv,Aoz,An0,AnN,AnO,AnP,AHw,Aun]⟩,⟨[Aml,Cq,BP,Az,BN,DZ,AA,Bn,Av,Fb,A5,A2,DV,DN,Nb,Ah,E4],[1,Ano,Ao1,Ao1,Ari,AnE,Arj,Anh,Arh,Ark,An9,AnE,Am8,Am9,Ana,Arl,Aup]⟩,⟨[Aml,Cq,Av,Fb,DZ,Az,AA,Bn,BN,BP,A5,A2,DV,DN,Nb,Ah,E4],[1,Ano,Arh,Ark,AnE,Ao1,Arj,Anh,Ari,Ao1,An9,AnE,Am8,Am9,Ana,Arl,Aup]⟩,⟨[Aml,An,BN,Az,Ba,Au,BP,Bn,Ah,Bb,AB,Be,A2,DV,DN,Gf,En],[3,AxW,AxX,AxY,-0x2f1f014301980143ced6e32e2eed7549c,AxZ,Ap8,AnM,Ax0,Ax1,Ax2,Aol,AoG,AnN,AnO,AnP,-0x2f6220e7e47d40c7a33a45ed25f0bb436]⟩,⟨[Aml,An,Bj,Az,Au,BP,BN,Bn,Ah,Bb,AB,Be,A2,DV,DN,Gf,Eo],[3,AxW,AnJ,AxY,AxZ,Ap8,AxX,AnM,Ax0,Ax1,Ax2,Aol,AoG,AnN,AnO,AnP,-0x1fad207c394a95b108f2a4ddc0f6e9802]⟩,⟨[Aml,An,BN,Az,Au,E1,BP,Bn,Ah,Bb,AB,Be,A2,DV,DN,Gf,Gx],[3,AxW,AxX,AxY,AxZ,Aoe,Ap8,AnM,Ax0,Ax1,Ax2,Aol,AoG,AnN,AnO,AnP,0x431fa4e2e53f83d46362bef70345f9a]⟩]
theorem AH8:WidePrice73.allOkay73 16 AH7=true:=by decide +kernel
@[reducible] def AH9:_L:=[⟨[Af7,Ae,Av,Af,Mi,AA,Bn,Ie,BS,A5,A2,Aq,O6,O7,Gt,Af8,AP,OD],[3,AAr,AAs,AAt,AAu,AnH,AAv,AsV,Anr,AoH,AoI,Ani,Anj,Ann,Ank,Anl,AAw,AsW]⟩,⟨[Af7,MJ,Av,Af,Mi,AA,Bn,Ie,BS,A5,A2,Ae,O6,Nc,Gt,Aga,AP,OD],[3,Ani,AAs,AAt,AAu,AnH,AAv,AsV,Anr,AoH,AoI,AAr,Anj,Ann,Ank,Anl,AAw,AsW]⟩,⟨[Agh,Mw,Az,Av,AA,Ag,GY,A5,A2,Aq,GC,Gc,Ns,Nt,Ak,KO],[1,Ao3,ADY,ADW,Am2,Aqo,Aoc,An8,AnV,AmW,AmY,AmZ,Am0,Am1,ADX,Apg]⟩,⟨[Agh,Ae,Av,Af,Mi,AA,Ao,Ie,BS,A5,A2,Aq,GC,Jw,Gt,Nt,Ag,Zu],[3,AEO,AEP,ArR,AEQ,AnI,ArR,ArS,Aoq,An6,AnU,Anz,AnB,AnC,Anu,AnD,AER,AtQ]⟩,⟨[Agh,MX,Av,Af,Mi,AA,Ao,Ie,BS,A5,A2,Ae,GC,Gc,Gt,NC,Ag,Zu],[3,Anz,AEP,ArR,AEQ,AnI,ArR,ArS,Aoq,An6,AnU,AEO,AnB,AnC,Anu,AnD,AER,AtQ]⟩,⟨[Agr,Ac,An,Af,Au,Cj,AA,Ao,AP,Be,AB,Ap,Ay,Qf,O7,W1,Abm,MJ],[1,AsB,Aob,Aoa,Aob,AsC,AmR,Aoa,AnX,Apy,Am3,Anm,Apz,0x44f2592f748b650d33cfb488,AmQ,AmP,AmO,ApA]⟩,⟨[Agr,Ac,An,Af,Au,Cj,AA,Ao,AP,Be,AB,Ap,Ay,Yd,Qi,MJ,Abr,Yb],[1,AsB,Aob,Aoa,Aob,AsC,AmR,Aoa,AnX,Apy,Am3,Anm,Apz,AmP,0x53cfd0afbc7dd240f816414a,ApA,AmQ,AmO]⟩,⟨[Agr,Ac,An,Af,Au,Ql,AA,Ao,AP,Be,AB,Ap,Ay,MJ,Cj,Abr,Abm,Z9],[1,AsB,Aob,Aoa,Aob,0x2963423f56163da8d25695d2,AmR,Aoa,AnX,Apy,Am3,Anm,Apz,ApA,AsC,AmQ,AmO,AmP]⟩,⟨[Agr,Ac,An,Af,AF,Cj,AA,Ao,AP,Be,AB,Ap,Ay,AQ,MJ,Abr,Abm,Z9],[3,0x2ae7c02954575e22dd0d0d620,0x2ad67246a1040dcb14ec4c5d8,AyR,0x1e50d9abdb19c62d7c761517c,0xd1f2f0218e9633f595aa5e8a,Asv,AyR,0x75cc475037ede8eadd5b21d14,0x347cbc0863a58cfd656a97a28,AuN,Asw,0x123f92915940eee9804c8ee78,0x156b3923508206e58a76262ec,0x197b08e2f4319860bd1cd9254,Aro,Arn,Arp]⟩,⟨[Agr,Ac,An,Af,Au,Cj,Be,Ao,AP,PC,AB,Ap,Ay,UO,O7,Abr,Abm,Ob],[1,AsB,Aob,Aoa,Aob,AsC,Apy,Aoa,AnX,AmR,Am3,Anm,Apz,AmP,0xfcf760baa13bb5296914634,0xbbfa0e474616c11cae7d882,AmO,0x1f52d6746b715fd4e0a9088f3]⟩,⟨[Af7,AR,Ax,Ad,Bf,AA,Bn,Ak,C8,AgV,Av,Abb,Aq,O6,Nc,Np,Af8,KM],[1,0x2938e26bf376b3b63675b9aadbc00,0xc3519c396dc7cc295785a81d400,0xc689332687edc536d81b8d54800,Aof,Am4,Am5,0x18bd7f1ca4cb433265b8a0c4f9800,Anq,AuV,AzB,AqB,AmS,AmT,AmX,AmU,AmV,-0xbcb9da5c5d4a9e5ad840f497e95c]⟩,⟨[Af7,BS,AR,Av,Ad,AA,Bn,Bf,C8,AgW,Ak,Aq,O6,Nc,Np,Af8,Ay,KM],[1,Arx,0x33d1ba7f8fc9c92b3e23b9592f80,0x16869c9a9641d350d32fe00968a00,0xaca9808bc981103ec959a75c7400,Am4,Am5,AuW,AqC,AzC,0x11099f9565e3b6d05314a02c9c200,AmS,AmT,AmX,AmU,AmV,0xbef7818fb12367930a1c3b89ab00,-0x2afe3614ea4d7e0eb4fadee2a6bc]⟩,⟨[Af7,Ay,Az,Av,Ag,AA,Bn,Bh,KM,Ak,BS,Aq,O6,Nc,Np,Af8,Ad,Y6],[1,0xf5e1849b680a6d8fcc63f8115000,0x84e130a5bc97459ffa785b6e9800,0x43bc94b3b6938a82e90151c467c00,0x1c25504f4bf993e764640d6049000,Am4,Am5,Anq,AzD,Ary,Anq,AmS,AmT,AmX,AmU,AmV,AsJ,AnK]⟩,⟨[Af7,JD,AR,Ag,Ad,Av,AA,Bn,C8,Ak,Ax,Bf,Aq,O6,Nc,Np,Af8,KM],[1,0x315946874361e7b8421fdc01c80,0x1047c39a7713ec016c2048c590080,0x1617f8676fd68926d4b0eccc66e80,0x15a9506bc52137c5f9e7b2159d80,0x2e295f3640336bb569f1cbb5ddc80,Am4,Am5,AqC,0x1a16f00a57a2f0886f877fc905f80,0x2f45c8a3a3a2150091261417e80,Aof,AmS,AmT,AmX,AmU,AmV,-0x7d32eee1c13b65b2ff7a9694095c]⟩,⟨[Af7,JD,GY,Ae,Ax,Ag,AA,Bn,KB,A5,A2,Aq,O6,Nc,Np,Af8,Ad,KM],[1,AzE,Ap9,0x1a551325ca5ed23228f6def51da00,0x881c457b5f561218d83a226db600,0x494ee2cf588932890a505a823e00,Am4,Am5,AzF,0x65c1a39c290b09bb99030e041e00,0x7bcd6f005fa8658dd6bd18c22800,AmS,AmT,AmX,AmU,AmV,0x24264832c6e63f04410cc847d600,-0xcad1edfe18872e9917928c0be25c]⟩,⟨[Af7,JX,Ad,Av,Ag,AA,Bn,AR,Ie,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[3,Ao9,0x5377d37803cc1e872abdcf0f57400,0x320f1c9717b2919d9bf7cc069bc00,0x111abed4e1b10ac25fe30f3c57000,AnH,ApB,0x4f5801c579f1d868e4bdebe046400,0x110e72f7c98aefc5e75581046f000,AnA,0x6af4423cd922bf578c8fe9baef400,Ani,Anj,Ann,Ank,Anl,0x2ff45b00d6baf6cc78c23639b8800,AuX]⟩,⟨[Af7,Mw,Ak,Ag,AA,Bn,AR,Ax,Az,A5,A2,Aq,O6,Nc,Np,Af8,GY,KM],[1,AoM,0xb7cb28eaedc7370b57599fa64600,Aog,Am4,Am5,0x1a54f00300261f363102b55352600,AqD,0x46d4655e8656179fbae7893e4600,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Aof,An2]⟩,⟨[Af7,Mv,Ax,Ag,AA,Bn,Ad,GY,Ak,Ap,AQ,Aq,O6,Nc,Np,Af8,Ay,KM],[1,AoM,Aof,0xc75653bbb0b4659d6d249b173800,Am4,Am5,0xa94482b09921ecb9490808449a00,AzG,AzH,AnK,0x4cd07b59a08ae0675b654e202a00,AmS,AmT,AmX,AmU,AmV,0x12a196fae526904e627c4e753800,An2]⟩,⟨[Af7,Mt,Ag,Ax,Av,AA,Bn,Ie,Az,A5,A2,Aq,O6,Nc,Np,Af8,Ak,KM],[1,AoM,Aog,AuY,AzI,Am4,Am5,AzJ,0x10eac147a4e6696f8299f9b65c400,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Ap9,An2]⟩,⟨[Af7,MC,Ag,GY,Ax,AA,Bn,Az,Ak,Ad,A2,Aq,O6,Nc,Np,Af8,Av,KM],[1,AsK,Aog,AsL,AuZ,Am4,Am5,AzK,ApC,AnR,AnK,AmS,AmT,AmX,AmU,AmV,AzL,An2]⟩,⟨[Af7,MA,Ag,GY,Ak,Av,AA,Bn,Az,Ap,Ax,Aq,O6,Nc,Np,Af8,Ad,KM],[1,AsM,Aog,AsN,AzM,0x33204b7c34c7eed2f1be1cb4c9800,Am4,Am5,0x11afaeaf54e1443832b1ca5115200,AnK,Au0,AmS,AmT,AmX,AmU,AmV,AnF,An2]⟩,⟨[Af7,JY,Ax,Av,Ak,AA,Bn,Ad,An,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[1,AoM,0x14c32f99e577a2e0ff22ce4947c00,AzB,AzH,Am4,Am5,0x1aea316f06a460329804d639ad000,0x1620fd58899d0e6d344ea7f67000,AnK,0x21d5ebf7a876ebd2ed1070521a400,AmS,AmT,AmX,AmU,AmV,AzG,An2]⟩,⟨[Af7,Mw,Ak,Ae,Ax,AA,Bn,Av,GY,A5,A2,Aq,O6,Nc,Np,Af8,Az,KM],[1,AoM,Au1,Aog,AqD,Am4,Am5,Au2,Aof,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Au3,An2]⟩,⟨[Af7,GY,Mu,Ax,Az,AA,Bn,Av,Ak,A5,A2,Aq,O6,Nc,Np,Af8,Ae,KM],[1,Aof,AoM,Aqa,0x18c2ff7d9ebaa80920b9dcacdc400,Am4,Am5,0x18faf5e379020feb0dd70244efc00,ApC,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Aog,An2]⟩,⟨[Af7,Mt,Ak,JY,AA,Bn,A5,Ag,Az,Av,A2,Aq,O6,Nc,Np,Af8,Ax,KM],[1,AzN,ApC,AzN,Am4,Am5,AnR,0x11128c417c424e1a0f84b06c67000,0x1ec0274f0f3903eca562bd6c4e00,0x145dceddb7cb082ad5249b89fc400,AnF,AmS,AmT,AmX,AmU,AmV,0xf614fe0a39accd20a46d5664c400,An2]⟩,⟨[Af7,MC,Ak,Ag,AA,Bn,Av,GY,Az,Ad,A2,Aq,O6,Nc,Np,Af8,Ax,KM],[1,AsK,ApC,Aog,Am4,Am5,AzL,AsL,AzK,AnR,AnK,AmS,AmT,AmX,AmU,AmV,AuZ,An2]⟩,⟨[Af7,MA,Ak,GY,Az,AA,Bn,A5,Ag,Av,A2,Aq,O6,Nc,Np,Af8,Ax,KM],[1,AsM,AzM,AsN,Au4,Am4,Am5,AnR,Aog,0x1f21d495cff61a40aec4e09389c00,AnF,AmS,AmT,AmX,AmU,AmV,Aqa,An2]⟩,⟨[Af7,JV,Ag,Av,Ie,AA,Bn,Ak,Ae,A5,A2,Aq,O6,Nc,Np,Af8,Ax,KM],[1,AoM,0x11d744f4fce81c68cbae42946f000,AzI,AzJ,Am4,Am5,Ap9,AuY,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AuY,An2]⟩,⟨[Af7,JU,Ax,Az,AA,Bn,AR,Io,Ak,A2,Ad,Aq,O6,Nc,Np,Af8,CJ,KM],[5,0x11128c417c424e1a0f84b06c6700,0xb575cd249b8e7fa1bef01a9d05800,0x11a9ddbe8886518a0999f65136100,Aqb,AqE,0x32a654b5bc2d33609f886ccb1c00,AzO,0x39e2aba1eb58c04901fdda8adb800,AsO,AsP,ApT,ApU,ApV,ApW,ApX,0x61c2e8bb45b53c731f60858104200,AsQ]⟩,⟨[Af7,GY,Mw,Ae,Ak,AA,Bn,Av,Ax,A5,A2,Aq,O6,Nc,Np,Af8,Az,KM],[1,Aof,AoM,Aog,Au1,Am4,Am5,Au2,AqD,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Au3,An2]⟩,⟨[Af7,Il,Ak,VQ,Az,AA,Bn,Ax,Ad,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[5,0x2c41fab1133a1cda689d4fece00,AzP,0x22251882f8849c341f0960d8ce00,0x72456895170c9c04c7e0fd193a00,Aqb,AqE,0x96e2d7aa4394bb4663b9b17f35600,AzQ,AsO,AzR,ApT,ApU,ApV,ApW,ApX,0x41c021c07cb8ea024247bab5c3000,AsQ]⟩,⟨[Af7,Mu,Ak,Ax,Az,AA,Bn,GY,Ad,Ap,Av,Aq,O6,Nc,Np,Af8,Ag,KM],[1,AoM,ApC,Au0,AzS,Am4,Am5,Aof,AnF,AnK,AzT,AmS,AmT,AmX,AmU,AmV,Aog,An2]⟩]
theorem AIa:WidePrice73.allOkay73 17 AH9=true:=by decide +kernel
@[reducible] def AIb:_L:=[⟨[Af7,JU,Ik,Av,Ax,AA,Bn,Ak,Ag,AR,A5,A2,Aq,O6,Nc,Np,Af8,KM],[11,Ao9,0x3b0ec049a926c99c6f51efbf6000,0x72d8f7a6bf2d040e8f1018e220c00,0x766dc167ba4977c40160c15cd0400,0x25c79f71624b7b9ec4ff8c7771232e,0x9238cdcde1099f29aa33a03fcbc00,0x8bf3353e3784ae3cf8f6da4357400,0xe0b53efe609199207046ca8009000,0x6df54a3521da87e6f51e1bc945000,0x5ecf721e44f5e203e5eae35437c00,0x6df78df32a821124705acab6dea00,0x1e1b5192444cbd338102f0ab0dace,0xfb6e4b779b06a77a701b4ca36c0e,0x14fdc5215406d09b59ab48b693e68,0x4c5d9e49ba9ffac184534958c04,0x48ec6387822f64c13abd3fa3ce33,-0x4dbb0f982563a3caf8cd3e8ed7cf4]⟩,⟨[Af7,Iq,Ax,Av,Ak,AA,Bn,Ad,JU,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[125,0x4f5aafb235d7bf9ed83a15acd400,0xeb186d7c0a4e848bfec2c675737400,0x3484c48afd729dccc081b6ae50d400,0xbb2c524ca518a5cfaa3b53c851c00,0x1ad50ce0874427cc6618682077a0422,0x67d9cc597e5f8f96519bf05bdae400,0x98f8638cbd261538de6958ebfea800,AzU,0xac3c24feeaad5d5a823d73ecae200,0x95bcc63186a4ddbb11978c143b4400,0x1561f2a9565397d4945ad0bf4e1382,0xb292b2b095605cc40cb64c3fb4042,0xee89919200aa8859b5260bbda7f58,0x363cac0e8bd19f2f42583e464e5c,0x33cacc81b2477a77c843801b9ca15,0x97fa28ed5f649314d3ea3f63666000,-0x3734db1354bc95c8e2290af9d08bec]⟩,⟨[Af7,MC,Ax,Av,Ag,AA,Bn,Ak,GY,AR,A5,A2,Aq,O6,Nc,Np,Af8,KM],[1,AsK,Aqa,AsR,Aog,Am4,Am5,AsS,AsL,AzV,AnR,AnF,AmS,AmT,AmX,AmU,AmV,An2]⟩,⟨[Af7,Ip,Ax,JU,Av,AA,Bn,Ad,Ak,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[65,AzO,0x7bacee91a9c458914aae53ab052000,0xf1c7cb3fdcd3e73a7fcb7aec7000,0x1d6ae3596895405887c45a9c1d6c00,0xdf3e7f9dff03da7ba35a6c933f72ca,0x36009d7637795f2534ad3f8becb400,0x4d5fec29642a43841180647259fc00,0x94e90884a6ed8888feab0155f1c00,0x598fea471ddf45061ac3cba408a00,0x4986154acec01775f2ec449da0fc00,0xb1e73f1a7c511830576e76db7f5aa,0x5cdba499436f8c65f2215ad97216a,0x7c0a187f1f10ff38e351394e24238,0x1c34078caf1b155603c77c8af58c,0x1aee934daea00c7bba0e9ec6ad9b9,0x4ea7fa60eb1ca5be7c61db42a34800,-0x1cb515c25f435820c785fb77a9e25c]⟩,⟨[Af7,MA,Ax,GY,Av,AA,Bn,Ak,Ag,AR,A5,A2,Aq,O6,Nc,Np,Af8,KM],[1,AsM,Aqa,AsN,AsR,Am4,Am5,AsS,Aog,Au4,AnR,AnF,AmS,AmT,AmX,AmU,AmV,An2]⟩,⟨[Af7,JW,Ax,Ay,AA,Bn,AQ,Io,Ad,Ap,Ak,Aq,O6,Nc,Np,Af8,CJ,KM],[5,AzW,0xc882cc3d02e6119470e4c55a4d400,0x13b059c81aae1d118e0883757000,Aqb,AqE,0x1e60da1d5dafd49282e13d5aaa00,AzX,0x3299ac0e3ce2045633df5a6ecae00,AsO,0x2ed2f1615f8efd13ff07ce528cc00,ApT,ApU,ApV,ApW,ApX,AzY,AsQ]⟩,⟨[Af7,Ax,Mw,Ae,Ak,AA,Bn,Av,GY,A5,A2,Aq,O6,Nc,Np,Af8,Az,KM],[1,AqD,AoM,Aog,Au1,Am4,Am5,Au2,Aof,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Au3,An2]⟩,⟨[Af7,JW,Il,AQ,Ax,AA,Bn,Ad,Ak,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[5,AzW,AzX,0x1c6cf854716eae4b53d65fbaeda00,0xa5243df988cbd03c36af0ad349400,Aqb,AqE,AzQ,AzP,AsO,AzR,ApT,ApU,ApV,ApW,ApX,AzY,AsQ]⟩,⟨[Af7,Mu,Az,Ax,GY,AA,Bn,Ad,Ak,Ap,Av,Aq,O6,Nc,Np,Af8,Ag,KM],[1,AoM,AzS,Au0,Aof,Am4,Am5,AnF,ApC,AnK,AzT,AmS,AmT,AmX,AmU,AmV,Aog,An2]⟩,⟨[Af7,JW,Ik,AR,Ax,AA,Bn,Ak,Ag,A5,A2,Aq,O6,Nc,Np,Af8,Av,KM],[1,0x236f402c324a78f775fdf63fa00,0x52ae406720031a4168a5e93f200,0xab032ffe00f522c02dc556d2d200,Aqa,Am4,Am5,0xd49fa808b4e293a3984c5afaf200,Aog,AnR,AnF,AmS,AmT,AmX,AmU,AmV,0xcd4ddef3b517b13798324e07c800,An2]⟩,⟨[Af7,Iq,Ak,Av,Ax,AA,Bn,Ad,JW,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[95,0x2a7177842c1f819d12a6dfd53800,0xa49585d2d0828ceb4446e050a0400,0x3fa476392c0bfecd40bf42f52fec00,0xc2b95809afad00ba0ea9c391a0d400,0x14647a6d339a32ba10270774d5cbb76,0x4eed34e7daec775dc32497f3e3cc00,0x7eb9cb77ea843cdfd745c07b10d000,AzU,0x82e607a3044651304e809fc85b600,0x86bcb4f7de6a9b9b40e3abf0b71c00,0x1040334d7f0c54abcce8dc16830496,0x87b72ba4ec67f494ff6bd38c930d6,0xb549d5088fddc3c94c3ba285e60c8,0x293859cd9d765a42a30fdd68a1f4,0x275cafe7b073c379c1290f71251e7,0x80c33876fd006dc00cc71979a95800,-0x29f4f86ad9fff6f4d4d78338bd3724]⟩,⟨[Af7,MC,Ag,AR,Ax,AA,Bn,Ak,GY,A5,A2,Aq,O6,Nc,Np,Af8,Av,KM],[1,AsK,Aog,AzV,Aqa,Am4,Am5,AsS,AsL,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AsR,An2]⟩,⟨[Af7,Ip,AQ,JW,Ax,AA,Bn,Ad,Ak,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[25,0x54e2ef08583f033a254dbfaa700,0x8beaf0c1ff87c3631f8c82fe33e00,0x78e3e59fee69f39d3fe5bd763800,0x33beb1ec3e39cb542950e91c8de800,AzZ,Az0,0x181a2f1c43a4c8ab9dda63fa445600,0x3945ef957b47aaaad81a62f9abc00,0x22726dcc9555df788072b0c8efa00,0x10f6c47089c1b532b30f5a00951000,Az1,Az2,Az3,Az4,Az5,0x21e2881f500d962510d6142d7d6800,-0xb0a923710f2845b606e9bcb901bfc]⟩,⟨[Af7,MA,AR,GY,Ax,AA,Bn,Ak,Ag,A5,A2,Aq,O6,Nc,Np,Af8,Av,KM],[1,AsM,Au4,AsN,Aqa,Am4,Am5,AsS,Aog,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AsR,An2]⟩,⟨[Af7,MJ,AR,Ax,Ad,Bf,AA,Bn,Ak,C8,Av,Ag,BS,O6,Nc,Np,Aga,KM],[1,AmS,0xebcf9663cf8dcc3aa0f49e581c80,0x5f7bc0c7d891b3c9850e1dc4d580,0x4d2dbfc3f0ef5c75444b89979e80,AuW,Am4,Am5,0x17015ba1e36cd20ceb658208e9780,AqC,0x27fe366557c72ebe61add035a4c80,AzC,Arx,AmT,AmX,AmU,AmV,-0x70dc9d3ff062ebc4eef29f93975c]⟩,⟨[Af7,MJ,Ax,Ae,JG,AR,AA,Bn,Av,Ag,A2,JD,O6,Nc,Np,Aga,Ad,KM],[1,AmS,AuZ,0x13f8f8ec07ce21966f66ae14dbc00,Aof,ApC,Am4,Am5,0x11555b79465868f7abd2c87b77400,0xf8e2f6c79504b8482e79d4359400,AnK,AzE,AmT,AmX,AmU,AmV,AnR,-0x58749be5663521ff434484aca35c]⟩,⟨[Af7,BH,AR,Ax,JG,BS,AA,Bn,Av,Ag,Ad,Aq,O6,Nc,Xc,Aga,Ae,KS],[1,Az6,Az7,Az8,AsT,AsT,Am4,Am5,Az9,AAa,AAb,AmS,AmT,AmX,AmU,AmV,AAc,-0x4871a85d8c426e18d31d8be1da5c]⟩,⟨[Af7,BH,AR,Ax,JG,BS,AA,Bn,Av,Ag,Ad,Aq,O6,Nc,Ws,Aga,Ae,On],[1,Az6,Az7,Az8,AsT,AsT,Am4,Am5,Az9,AAa,AAb,AmS,AmT,AmX,AmU,AmV,AAc,0x4871a85d8c426e18d31d8be1da5c]⟩,⟨[Af7,JY,Ae,Af,Mi,AA,Bn,Ie,An,A5,A2,Aq,O6,O7,Gt,Af8,AP,OD],[3,Ao9,AAx,AAy,AAz,AnH,AAA,AsV,AAB,AoH,AoI,Ani,Anj,Ann,Ank,Anl,AAC,AsW]⟩,⟨[Af7,AP,Av,Af,Mi,AA,Bn,JU,Ie,A5,A2,Aq,O6,O7,Gt,Af8,Ae,OD],[3,AAD,AAE,ApC,AAF,AnH,AAG,Ao9,AAH,AoH,AoI,Ani,Anj,Ann,Ank,Anl,AAI,AAJ]⟩,⟨[Af7,AP,Av,Af,Mi,AA,Bn,JW,Ie,A5,A2,Aq,O6,O7,Gt,Af8,Ae,OD],[3,AAK,AAL,Ap9,AAM,AnH,AAN,Ao9,AAO,AoH,AoI,Ani,Anj,Ann,Ank,Anl,AAP,AAQ]⟩,⟨[Af7,AP,C8,NY,An,AA,Bn,MH,GU,Bf,AK,Aq,O6,O7,Gt,Af8,AW,OD],[1,Ap9,Anq,AqD,AuV,Am4,Am5,AsX,AqB,Aof,AA0,AmS,AmT,AmX,AmU,AmV,Au6,AA1]⟩,⟨[Af7,MJ,Ae,Af,Mi,AA,Bn,Ie,An,A5,A2,JY,O6,Nc,Gt,Aga,AP,OD],[3,Ani,AAx,AAy,AAz,AnH,AAA,AsV,AAB,AoH,AoI,Ao9,Anj,Ann,Ank,Anl,AAC,AsW]⟩,⟨[Af7,MJ,Av,Af,Mi,AA,Bn,JU,Ie,A5,A2,AP,O6,Nc,Gt,Aga,Ae,OD],[3,Ani,AAE,ApC,AAF,AnH,AAG,Ao9,AAH,AoH,AoI,AAD,Anj,Ann,Ank,Anl,AAI,AAJ]⟩,⟨[Af7,MJ,Av,Af,Mi,AA,Bn,JW,Ie,A5,A2,AP,O6,Nc,Gt,Aga,Ae,OD],[3,Ani,AAL,Ap9,AAM,AnH,AAN,Ao9,AAO,AoH,AoI,AAK,Anj,Ann,Ank,Anl,AAP,AAQ]⟩,⟨[Af7,MJ,C8,NY,An,AA,Bn,MH,GU,Bf,AK,AP,O6,Nc,Gt,Aga,AW,OD],[1,AmS,Anq,AqD,AuV,Am4,Am5,AsX,AqB,Aof,AA0,Ap9,AmT,AmX,AmU,AmV,Au6,AA1]⟩,⟨[Ag3,Af,KM,Ag,AA,Bn,AP,Bm,AB,Ai,A2,Ar,O7,WB,Ag6,Ag7,Av,MJ],[3,Anp,-0x24a32f7ecdfb4cca21317f476c14,AqK,AnH,Aoh,AoO,Apb,Anr,Ao2,AnA,Ani,Anj,Ann,Ank,Anl,Au7,Au8]⟩,⟨[Ag3,AB,Af,Ah,AP,LS,AA,Bn,PC,An,Ai,A2,Ar,As,WB,Ag8,Ag7,Oa],[3,Anr,Anp,Au9,AA4,Apb,Apc,Aoh,Apd,Ava,Ao2,AnA,Ani,Anj,Ann,Ank,Anl,0x288ae1c57be37b111dc735f05300]⟩,⟨[Ag3,Af,Ac,Ag,An,Ahr,AA,Bn,AP,AB,Ai,A2,Ar,PC,Ahn,Yc,N2,Aho],[3,Anp,AoK,Au9,Ava,Ann,Apc,Aoh,AqO,Anr,Ao2,AnA,Ani,Apd,Anl,Anj,Apb,Ank]⟩,⟨[Ag3,Ac,AK,AZ,AP,Ahr,AA,Bn,Af,An,AB,Ar,PC,Ahn,Yc,N2,AO,Aho],[3,AoK,Aqc,AnA,AqO,Ann,Apc,Aoh,Anp,AqH,Anr,Ani,Apd,Anl,Anj,Apb,AqG,Ank]⟩,⟨[Ag3,Af,Ac,AK,Ahz,AP,Ahr,AA,Bn,An,AB,Ar,PC,Ahn,Yc,N2,AO,Aho],[3,Anp,AoK,Aqc,AnA,AqO,Ann,Apc,Aoh,AqH,Anr,Ani,Apd,Anl,Anj,Apb,AqG,Ank]⟩,⟨[Ag3,Af,Ac,AK,Ahr,AA,Bn,AP,An,AB,AO,Ar,PC,Ahn,Yc,N2,Ci,Aho],[3,Anp,AoK,Aqc,Ann,Apc,Aoh,AqO,AqH,Anr,Ao2,Ani,Apd,Anl,Anj,Apb,AnA,Ank]⟩]
theorem AIc:WidePrice73.allOkay73 17 AIb=true:=by decide +kernel
@[reducible] def AId:_L:=[⟨[Ag3,Ac,AK,Af,Ci,Ahr,AA,Bn,AP,An,AB,Ar,PC,Ahn,Yc,N2,AO,Aho],[3,AoK,Aqc,Anp,AnA,Ann,Apc,Aoh,AqO,AqH,Anr,Ani,Apd,Anl,Anj,Apb,Ao2,Ank]⟩,⟨[Ag3,Al,AQ,Av,Ac,AA,Bn,Af,AN,AB,A2,Ar,AhG,PC,Zy,Aho,AL,AhF],[1,0x165e06ba71d29571d98183d5fc00,0x1cbb4eed96d886693aed8b1556c00,0x51c17724bcb3f7d14741f1f9ec00,-0x9cf69985d10aadd1237e4d369d70,AqM,0x32842fcf57fed789cd5618e84800,ABg,0xfd71d0e36e0ffc0dda9e28c1ec00,Anq,AnK,AmS,AmX,AqN,AmT,AmU,AqO,AmV]⟩,⟨[Ag3,Ac,AQ,AK,AA,Bn,An,AB,AP,A2,Ar,AhG,PC,Zy,Aho,BT,Al,AhF],[1,AsZ,0x2c1796c86d3ab7a47b74157c1400,AoJ,AqM,Am5,0x46e53d77b66b69b4d6eebd6cec00,Anq,ABg,AnK,AmS,AmX,AqN,AmT,AmU,Anp,AoN,AmV]⟩,⟨[Ag3,BE,Ah,An,AA,Bn,Af,AB,Ai,A2,Ar,AhG,PC,Zy,Aho,Ac,AP,AhF],[3,Apb,Au9,Ava,Apc,Aoh,Anp,Anr,Ao2,AnA,Ani,Ann,Apd,Anj,Ank,AoK,AA4,Anl]⟩,⟨[Ah1,H5,AR,Av,GJ,Ax,Aq,Ak,Ag,HN,Ad,Aak,WK,W0,Rk,Ah4,Wg],[9,AvA,0x5c6c4fca946b47cf51c429d3a81bd4229c7cd3,0x1297d36aefd965197c9702ec23ae494e520f9d1,0x10f22b4bdc35580b8e35ec7d2fed8722f0e624,0x3c1738726ba63a1e386c9c9ed76096cb58c0f1,0x337b80d07b30635704bc1f62bc2d0afe6dde4a1,0x1185f51a81d27157551073a377b8b3c43eaca95,0x4d406cd9d62a78e5924a2cee078f18f395c659,ABT,0x448ff67d11a0ae97a7f130d0745d909495a41f,0x1d41edbc65d0730866e689d4cc79c6694d,0xed9fee86ab474544841255045ba10ea02433f,0x68f76bd510bc6d6a867b4b5fe973bfa19f05a,-0x3847cb0f8fe997621f87f09af7342f18628252,0x3bd778db0c23d8508cb5d49b27970380,0x55d50788952d8e7a5e6c3be78e50e22fd11f]⟩,⟨[Ah1,H5,AR,Ae,GJ,Ax,Aq,Ak,Av,JE,Ah4,Aak,WK,W0,Rk,Ad,Wg],[27,0x7a047816d36fbb6962d91c3dac23009f27b3b,0x26b27dc77ad792c4955e68aca07d9767aae52da,0x14d6a2f0d4a3ce061f115791d728900499bf933,0x65aaf623787ec2fb47bd3ea13db67020400580,0x4e9cc0d77b3538a96f0ee3892a460ef32f9cab,0x9a72827171912a050e345e28348720fb499ade3,0x1f33b07e0673deb84927ba157631bbab8e7835e,0x1365ab25ce011c0c1d55363fbed7d7ff88bdad9,ABT,0xb3866a91246b88f1a6217dd176c50a80,0x57c5c9353171591934b39d7e656d533be7,0x2c8dfcb9401d5cfcd8c36ff0d12e32be06c9bd,0x13ae6437f3235483f9371e21fbc5b3ee4dd10e,-0xb9c8dd43fbb1af193da0fa341f9680dba14d52,0xcdafe37734e20bc6f7d392715d18b1bdc0ec5d,0x11f2fb2be5b4719e4e246d16f0a4e6390939b9]⟩,⟨[Ah1,JE,KH,Ae,Ad,Ag,Aq,Aco,Ha,Ap,Ay,Aak,WK,W0,Rk,An,Wg],[3,AnS,0x65aaf6d6fee9541fb34630475f344197051000,0x569b1e1f70d9b97056583c16df5270c3045000,ArD,0x96d54d9b2f41c7cd10e62371fa56e557badc0,Aoj,Anv,0x70f6d960a975082338f8a76bbf1d9e3605a000,AnY,As3,Anw,Anx,Any,-0x2b3c1eb3fee9751c1083a0cae8f2f3789d57ae,0x4de8d0858739300610979cf1973f599ee095a0,0x18962206a722a72ad975ca008e665411371c9d]⟩,⟨[Ah1,J2,Ak,Av,Aco,Ax,Aq,AR,KH,A5,A2,Aak,WK,W0,Rk,An,Wg],[1,AoP,ABU,0x10f0af56d718c4c036387a2e4aa09c538270c0,Am6,ABV,An3,0x66a3f7fbbaac45fef66ddc03f0075929ddc68,ArE,ApZ,Ape,Ane,Anf,Ang,AqP,ABW,AqQ]⟩,⟨[Ah1,J3,Ad,Av,Ak,Aco,Aq,An,AP,Ap,Ay,Aak,WK,W0,Rk,KH,Wg],[1,AoP,AqR,0xd2cb928f394de145efcfd222aa8281e8240c0,0xf0fd8b78e0f9aaf5cedf4307fe1d0d400c000,Am6,An3,0x9054d3baf33636255539e6707f9a45620f2a0,AvB,Ans,AqR,Ane,Anf,Ang,AqP,AvC,AqQ]⟩,⟨[Ah1,J0,A5,An,AQ,Ak,Aq,FW,Av,A2,Aak,WK,W0,Rk,Aco,Wg],[1,AoP,ApZ,ABW,0x4e1a309eee0efa3964b996420e8e70c62b398,0x21e3a79cffa31c0a9117656d1fbc15dd01b000,An3,AvB,0xeb5559ec05eb2d0b818417e48bfb6a4bd6990,Ape,Ane,Anf,Ang,AqP,Am6,AqQ]⟩,⟨[Ah1,JZ,An,AK,Aco,Aq,AQ,AP,A5,A2,Aak,WK,W0,Rk,KH,Wg],[1,AoP,0x541570dcbaf7cb67e18215ae801302120c2a0,As4,Am6,An3,As5,0x1c3db6582a5d4208ce3e29daefc7678d816800,ApZ,Ape,Ane,Anf,Ang,AqP,0x1e1fb16f1c1f355eb9dbe860ffc3a1a8018000,AqQ]⟩,⟨[Ah1,JZ,Ae,An,Ah4,Aq,AE,Ag,Ai,A2,Aak,WK,W0,Rk,FC,Wg],[1,AoP,ABU,0x508e8b7ccecf598ba38642f4d2a80f2e94661c,Am6,An3,0x46c6f73a48b8f3490db762495c5b340a078a98,0x668384bac28dce203547dd69e47e51dec30e4,AnG,Ans,Ane,Anf,Ang,AqP,0x1e1fb175c24914d1da4946a985becf57124780,AqQ]⟩,⟨[Ah1,J1,Ak,Ae,Aco,An,Aq,Ad,AP,Ap,Ay,Aak,WK,W0,Rk,KH,Wg],[1,AoP,Aqe,0x10f2f846288a574a5adeeb3ed51b79897f3f40,Am6,0x1270592610b5ed5501bb8f8d9d2435759fd1e0,An3,As5,0x3c2d1b63acb1d66c4e84483dabb059a01c8c0,Ans,ABV,Ane,Anf,Ang,AqP,0x1a5bbb41389b4eb2e2a06b54dfcb2d73015000,AqQ]⟩,⟨[Ah1,JI,AR,Ah4,GJ,HN,Aq,Ak,Av,AO,Ad,Aak,WK,Xk,Q8,Ae,Wg],[12,AvA,ABX,ABY,ABZ,AB0,AB1,AB2,AB3,AB4,AB5,AB6,AB7,AB8,-0x3a17fe11944b7e0986faa78d2a960cedf6b85c,AB9,0x69ae57c193cf52aaf94dad0f27db1b31f8294]⟩,⟨[Ah1,JI,AR,Ah4,GJ,HN,Aq,Ak,Av,AO,Ad,Aak,WK,Wz,Ah5,Ae,Wg],[12,AvA,ABX,ABY,ABZ,AB0,AB1,AB2,AB3,AB4,AB5,AB6,AB7,AB8,0x3a17fe11944b7e0986faa78d2a960cedf6b85c,AB9,0x1db5bf9bfd49a410b466693e2497d415e13910]⟩,⟨[Ah1,AP,Ae,Am,Ah4,Aq,An,A0,Ar,AM,A2,Aak,WK,Ah6,Ah7,HN,Wg],[1,0x10fbe990f0db23bd2ac96fa8b388290937edc0,0x17ab5c264940fbd3c7c9ef66171de04b9bc658,0x120f809d3edad816c6c1127d84d82267c1cc98,Am6,An3,0x2235c16f88c5d3931da7525798110710b258e0,0xeb34eba7ad344b851264cfaefcd4a64d5180c,Apf,AnG,Ans,Ane,Anf,Ang,0x57d2b33aba10b49d63a234ad9dfef6f6fad4e,Am6,0x23044a35d0ead3c640e4874bb10b8833caf1b]⟩,⟨[Agh,BS,AR,Ax,Ad,Ag,AA,Ak,C8,Av,Bf,Aq,GC,Gc,Ns,Nt,KO],[1,Att,ADM,ADN,ADO,ADP,Am2,ADQ,AwH,ADR,ADS,AmW,AmY,AmZ,Am0,Am1,ADT]⟩,⟨[Agh,JD,AR,JG,Bf,AA,C8,Ak,Ag,Ad,Aq,GC,Gc,Ns,Nt,Av,KO],[3,Att,0x33162acb797751db29975e0c064685d4a48b81b00,Ap1,0xadc65d290c0ac9d75b1507778436708ec8e8a700,AnI,ADU,0x3bfbff95970b1925df0ceee3ec255d976ad293300,0x3ca802f0c69b20ba1f6ccb77d80051272d2778b80,Aoq,Anz,AnB,AnC,Anu,AnD,0x383b41c0ea728e8cef79e39305d1e4ce351353480,-0x14acee2503c29ae580473f278140800621dfbf10c]⟩,⟨[Agh,JD,GY,Ae,Ad,Ag,AA,KB,Ap,Aq,GC,Gc,Ns,Nt,An,KO],[3,Am7,0x39f91c22be9b90e2c9416e36183ecf406e6c53a00,0x29e2008bfb1f4eca1ae568c7790a5c888b3a57200,AnU,0x31ed8e575cdd6fd672136b7ec8a495e47cd355600,AnI,Atu,Aor,Anz,AnB,AnC,Anu,AnD,0xdd5388090f61793eea530f72757f135dec95400,-0x1ef1f122ece5adc484d2a614ca526f52c50a81b0c]⟩,⟨[Agh,JX,Ad,Az,Ag,AA,AR,Ie,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[1,Ao3,0x17588c8abb467761ca5edc92e178c4ad2e1300480,0x2029fb6f8a31428717d8c7db027f140b788a4d80,0x80c1543215709419fc9eb17971773887b5433b00,Am2,0x153109926bcb7da523ba423d48e7e8e93c3842900,0x519aa3fc882c771d110489e85f4d91b1428ab580,Ant,0x1e99fd7eb310acaae661b3b723bd16a278f404100,AmW,AmY,AmZ,Am0,Am1,0xe391b6541e49f69cdb79298b3b6cee4211dd5d00,Apg]⟩,⟨[Agh,Mw,Ak,Ag,AA,AR,Az,A5,A2,Aq,GC,Gc,Ns,Nt,GY,KO],[1,Ao3,0x103bfed81a5427ace3831346879d5d3b1d8415600,Aqo,Am2,0xf285f39e27ce4dbe257c033cd343de4470583e00,0xd00110df39c8ecf4ec9494dc9678add8691f6000,An8,AnV,AmW,AmY,AmZ,Am0,Am1,Aoc,Apg]⟩,⟨[Agh,Mv,Ak,Ag,AA,Ad,GY,Mu,Ap,Ay,Aq,GC,Gc,Ns,Nt,Az,KO],[15,AwI,AwJ,Aq3,AoU,AwK,Atv,AwL,AoV,Aq3,AoW,AoX,Ao4,AoY,AoZ,AwM,Aqp]⟩,⟨[Agh,Mt,Ag,Av,Ad,Ie,AA,Ak,Az,A5,A2,Aq,GC,Gc,Ns,Nt,KO],[1,Ao3,Aqo,ArP,AwN,AwO,Am2,Atw,0x1219ff099bebca5bc427861c731b010edf983c100,0x495f21a53df92d664e4774ee32225d0916401900,AwO,AmW,AmY,AmZ,Am0,Am1,Apg]⟩,⟨[Agh,MC,Ag,GY,Ax,AA,Az,Ak,Ad,A2,Aq,GC,Gc,Ns,Nt,Av,KO],[3,Aq4,Ap2,AnV,Aor,AnI,0x23e19c3e486993651e6bed64c44e8f2e8c90bfe00,AwP,An6,Aor,Anz,AnB,AnC,Anu,AnD,0x3a1f4083e918d6511d9038b14d01a80b7e7dadc00,Aph]⟩,⟨[Agh,MA,Ag,GY,Ak,Av,AA,Az,Ap,Aq,GC,Gc,Ns,Nt,Ad,KO],[3,Atx,Ap2,Aoc,ADV,0x52e6ad8fed2f3c1af6e07e7f7f9f39fdb88819000,AnI,0x304552c44a74c64a0b14104bdd9d5827a995f5800,Aor,Anz,AnB,AnC,Anu,AnD,AnU,Aph]⟩,⟨[Agh,JY,Ax,Az,Ag,AA,Ad,Io,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,0x1f645e11fcd10c88c5dad37a54d19b1f64899940,0x56567510dcf6cc6436fa8705f7848b9a8e434d080,0x66338bca33327f0c619434e78fbfab1e2ec0c940,0xcc225a083c459645af15cf55af9b8eab6e3b4c00,Aos,0x6ed92641fbd517855a31a7f23e969ace2069a8780,AwQ,AoD,0x8d3ec292263ce48f4c9734bb6126f804d0d962700,Aot,Aou,Aov,Aow,Aox,0x3b5a5812f060a249d1448f233107914d19aa7b300,Api]⟩,⟨[Agh,Mw,Av,Ag,AA,Ak,GY,A5,A2,Aq,GC,Gc,Ns,Nt,Az,KO],[1,Ao3,ADW,Aqo,Am2,ADX,Aoc,An8,AnV,AmW,AmY,AmZ,Am0,Am1,ADY,Apg]⟩,⟨[Agh,JY,Il,Az,Ax,AA,Ad,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,AwR,AwS,0x527d5819b557cf95a5f9cc3ebff96944a06d6f80,ADZ,Aos,AD0,AD1,AoD,AD2,Aot,Aou,Aov,Aow,Aox,AwT,Api]⟩,⟨[Agh,Mv,Mu,GY,Ax,AA,AK,Ag,A5,A2,Aq,GC,Gc,Ns,Nt,AQ,KO],[5,AwR,AwS,AwT,0x161581414dbdfdc4531c11418efbc92ed0a06b000,Aos,0xa05f55ac2de6e19b69f5b64a042b6a863286e6600,0x4918cd15e0d65140e8ca71542ffe671c4adf27a00,0x20fc2bc1dd8b877f656fd7ef932b84c5c4f345a00,0x2839c4f8e8b6a53db3e60d948e031ecbb7fcf7400,Aot,Aou,Aov,Aow,Aox,0x386569ebaa4ca1919b86ff7045103a9faab794200,Api]⟩,⟨[Agh,JY,Ik,Az,AA,Ad,Ax,Ak,Ap,Av,Aq,GC,Gc,Ns,Nt,Ag,KO],[1,Aq4,Aq4,0xb0fe2f7a6656d70f7df43bc0d740ede6c325d980,Am2,AnV,Aoc,ArQ,Ant,ArP,AmW,AmY,AmZ,Am0,Am1,ArP,Apg]⟩,⟨[Agh,Iq,Ax,Az,Ag,AA,Ad,JY,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[15,AwQ,0x1000e710b50d064746f32055efa964c223bd700080,0xff5a836085921b56d6918e995fd522f1b3d00c00,0x2d2c9c928426633038e3bb818cd8f4ff7ce1e4100,AoU,0x1479de5d9d4089ab25fae5dac87d23ff3fda822f80,0x5bcf8ee357fcbea08cf8d44641aef26d080dac80,AoV,0x19de12dde33c955f287f869ddbb91c721ab627a700,AoW,AoX,Ao4,AoY,AoZ,0xae1dcaaf1e5c9092817b987b0322405563bb92d00,Aqp]⟩,⟨[Agh,MC,Ak,Ag,AA,Av,GY,Az,A5,A2,Aq,GC,Gc,Ns,Nt,Ax,KO],[3,Aq4,AwP,Ap2,AnI,0x128a3f34df3e33b83d7068c502cd6f1e2bc027000,AnV,AoT,An6,AnU,Anz,AnB,AnC,Anu,AnD,AnU,Aph]⟩]
theorem AIe:WidePrice73.allOkay73 17 AId=true:=by decide +kernel
@[reducible] def AIf:_L:=[⟨[Agh,Ip,Ax,JY,Az,AA,Ad,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[35,AwQ,0x256f17ed8b4f0401673a8d461beafb2514319c8f00,AwU,0x2398aeda08fdc0081a5306bda1fe8f9bc90764f00,0x722df20d84cdbf3f369e8c39a6e930ee483aa0ef7,0x2fd96ca446d8da220bb4420ad7c3c8c43de9172900,0x671b5ec58c111fc4ccb8d3f874aba2e9b0a77ce00,0x32af30814e2dd034253b7782dbe53629a543db600,0x3c804ceec211e3ae19ff3833b344d6963ad4d5fa00,0x4d24f87d21bcd8780bf944e846e446ea1f94d0fee,0x265e4e171771710af4e472d1cdb1598a068973b3c,0x3617f4acdbb26822bfec9626d16304857d3169cce,0xf27925ebb36e41819379a404ef0e96a55dfa60e,0xb8681e82305382aa6065760bac0a1325131b3990,0x196999e0ec0686ddc17a73add934ef51366d0a9200,-0xcbab99fab911ca3bec687ecac5cb749a79131298c]⟩,⟨[Agh,MA,Ak,GY,Az,AA,Av,Ag,A5,A2,Aq,GC,Gc,Ns,Nt,Ax,KO],[3,Atx,ADV,Aoc,AnU,AnI,0x22a15acba2ba75d0ebcc6e33a201e1d60ef223800,Ap2,An6,AnU,Anz,AnB,AnC,Anu,AnD,AnU,Aph]⟩,⟨[Agh,JY,AE,Ae,JD,AA,An,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[45,0x11829c34f44e309d53019c9243e98952963474400,0x6d70504af6e8afd746ca129228739a442ac7d69000,0x3c116f09ba369c6a75c2f98f54f3246f550a30a600,0x64ec8dc513bbd44b6e9bb174cba52830ed2fe00,AwV,0x553198503922817107b00541a11f825c7cbfd37600,0x2226734954d6d7c226ab49cc22d36c1d93ed88e600,AD3,AwW,AwX,AwY,AwZ,Aty,Aw0,0x2076471e61501b0ff4eb539be1d6f6a52bc3fd1600,-0x103e402a2148fa202ffef988d6d2fee6b5de44d1b4]⟩,⟨[Agh,JV,Ag,A5,Ie,AA,Ak,Ae,Av,A2,Aq,GC,Gc,Ns,Nt,Ax,KO],[1,Ao3,0x14424d358acc206857b5fd0276e7b415a00bc9f00,An8,AwO,Am2,Atw,AwN,0xe39a2dd017d879f16537af8fb340910aad90b400,AnV,AmW,AmY,AmZ,Am0,Am1,AwN,Apg]⟩,⟨[Agh,JU,Ax,Az,AA,Ad,Io,Ak,Ay,Ap,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,0x123f69c2b25c982541ea7c54a30125bea3a58a60,0x755cd1f5ca735350fbd5d8e7526844255360c34c0,0x39f3535d7505a4b9091c1d5ab9b56aa3d56dda160,Aos,0x6957149e15e143614b390ffb99a65418c9139bb40,0xdeecd6ad49bec0c1acd8e889b67bfb122be6ea0,0x141a3d25b65ec9946ee77ce8e18f6c872b5670700,0x823a9f4a5a553c472ea604ce17466a9a222d48e80,AoD,Aot,Aou,Aov,Aow,Aox,0x63f2513040b06c41da54e6bc90269487e7f2b9040,Api]⟩,⟨[Agh,Il,Ag,VQ,Az,AA,Ax,Ad,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,AwS,AD1,AwR,0x34f94542ae7e7597a3cbe0a8838ab4d7be38a0d00,Aos,ADZ,AD0,AoD,AD2,Aot,Aou,Aov,Aow,Aox,AwT,Api]⟩,⟨[Agh,Mu,Ag,Mv,Az,AA,Ak,Ad,Ap,Ay,Aq,GC,Gc,Ns,Nt,GY,KO],[15,AwL,Aq3,AwI,AwM,AoU,AwJ,AwK,AoV,Aq3,AoW,AoX,Ao4,AoY,AoZ,Atv,Aqp]⟩,⟨[Agh,JU,Ik,Az,Ax,AA,Ak,Ag,AR,A5,A2,Aq,GC,Gc,Ns,Nt,KO],[11,Ap1,0x337d2515a4c0d3822df3449530a7d57fa3d32800,0x327bdcf693afa6da7815071b940563e36de626200,AD4,0x23e28de6fdda436ba373a869e400255233f52b43f,0x8c5d11c3115697732887472119a67115891633700,0xe8e7c28b30f30dcb31cb62803f7584a0ce80eb200,0x3c2300b5ec469f8f36a39e3cf28330cccc1181d00,0x48912d10e7662a18458fa7dbdd5fbdb317b0cc600,AD4,0x183ed1c0ed589bcdf52274be07a6d47577a3cca7e,0xc0f02998b06655b3705f8334f465df82df0af55c,0x110036f47f8fd795e48c2f30c576e429f4257905e,0x4c34b42581890d45fb263adcfaacd04299e0f9e,0x39f4d6636e4621c084b22c6a117f825c1bf29d10,-0x4002bb5d6d5d5cd1012827d9541b5f293bfeae12c]⟩,⟨[Agh,Iq,Ax,Az,Ag,AA,Ad,JU,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,AD5,0x63b29401f604f49a906ce2f54dcac4971d34784c0,0x1ed2a6df6255b1f74ba10a6160afb4118b5105800,0x123ef75fd7fe75e76d30fec2f4c90f6ab9e837580,Aos,0x6b9c95b11b5f5e7a72c7946d9fb0611be1beeb540,Aw1,AoD,0x86c5a170655172797dc30db2235a84a05383e8280,Aot,Aou,Aov,Aow,Aox,Aw2,Api]⟩,⟨[Agh,MC,Ax,Az,Ag,AA,Ak,GY,AR,A5,A2,Aq,GC,Gc,Ns,Nt,KO],[3,Aq4,AnU,Atz,Ap2,AnI,AtA,AnV,AD6,An6,AnU,Anz,AnB,AnC,Anu,AnD,Aph]⟩,⟨[Agh,Ip,Ax,Az,Ad,AA,JU,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[65,Aw3,0x53f8a344ef89ce648e83881824408ff53bddcdf500,0x189aa136308ab26d3a50058454541eb75f65821100,0x58dcee55a82502d18373561422fde29105432b0300,AD7,AwU,0xbf7bf925bafb3affc55740844663531fb5c955a00,AD8,0x705bfc96d621391ec290d616df36b316ff8b443e00,AD9,AEa,AEb,AEc,AEd,AEe,AEf]⟩,⟨[Agh,MA,Ax,GY,Az,AA,Ak,Ag,AR,A5,A2,Aq,GC,Gc,Ns,Nt,KO],[3,Atx,AnU,Aoc,Atz,AnI,AtA,Ap2,AEg,An6,AnU,Anz,AnB,AnC,Anu,AnD,Aph]⟩,⟨[Agh,JU,An,Ab,Ad,AA,AE,Io,Ay,Ap,Aq,GC,Gc,Ns,Nt,Br,KO],[5,AEh,0xd66d36e79948662f49a5345ebb4f304c78ef5a00,0x6179440302df10aa01e408354f520721187722700,AEi,Aos,0xae79b81c57dfafa3d5a8510dad625f98dc55ae080,AEj,0x459c20b725ce9d2d4d6a61991025ffc62e7f49f00,AoD,Aot,Aou,Aov,Aow,Aox,0x6fac4a30eb1261d8705bef99be64e92c168fcff00,Api]⟩,⟨[Agh,JU,Il,AE,Ae,AA,An,Az,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[5,Aw1,Aw3,0xd6578fa8071335d03561a60f91255f211bb88a100,0xa77fcb3e53a623dd87e077bf0dd2c816f37f82c00,Aos,AEk,0x5731a9721fc505fcc7a3565c7cfcfe558eaf09b40,ApD,AoD,Aot,Aou,Aov,Aow,Aox,0x570ee5578f2e484940bdcc3d8191202ab1ddc9680,Api]⟩,⟨[Agh,JU,Ik,Ae,AE,AA,An,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[5,AEh,AEj,AEi,AEl,Aos,AEk,0x5c77f5e9d80830092d45395df7bca9682442e6880,ApD,AoD,Aot,Aou,Aov,Aow,Aox,Aw2,Api]⟩,⟨[Agh,Iq,AE,Ae,Ag,AA,An,JU,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[5,AD5,AEl,0x4cc9eed1b909ac8327268a0c3f00ad0a566de5d40,0x5ab5dc6c9a9c775a60b9edb2ced21b0c9d119cec0,Aos,0x9540d3de7ba7adf61aaf78fc1909b8ac39974b680,Aw1,ApD,AoD,Aot,Aou,Aov,Aow,Aox,Aw2,Api]⟩,⟨[Agh,Ip,AE,Ae,An,AA,JU,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[65,Aw3,0xacd5919a97aed13611f6de2c473e72864120f8f800,0x40424d1f779a50644923508fcea9c3d9a5dda8f200,0x7c201590484749740210ed42f6d50d60aa7b04e200,AD7,AwU,0x47d588032c5cacbfb54310bb6c917eb8fff9f14a00,0x3599c71b0802bc2f04d5bee54f26b7c1600b512400,AD8,AD9,AEa,AEb,AEc,AEd,AEe,AEf]⟩,⟨[Agh,JW,Ax,Az,AA,Ak,Io,Ay,Ap,Ad,Aq,GC,Gc,Ns,Nt,CJ,KO],[15,0x48fda70ac972609507a9f1528c0496fa8e962980,0x1991ca061ccbb5567617e4f3e749c6263b9879a500,0x6f1ffe8b19f2a32b08be4cad3ccc4e2c2dc082980,AoU,AEm,0x178cfe7dcb772bff0e7e2f452f361954c495c180,0x1cb1daa792bdaef61432160a7a9178d594c34a1a00,AoV,0x15e3c242750116769bd42d9117e95230fce1136900,AoW,AoX,Ao4,AoY,AoZ,0x14e0dd9ddd07ee20b6a965d546215e45d2aae8e800,Aqp]⟩,⟨[Agh,JW,Il,Az,Ax,AA,Ad,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[15,AEn,AtB,0x3f48f045e5296f8a588b1a305b89e20052464ec00,0x1744c5abb21d653193a47d69042aca6813d618b300,AoU,0x1481c0d8b0a61457bbdf8a04a59d0ce663ad09ed00,0x2c304d3017750d9d7c4f3645e8dbd81b0290ec600,AoV,0x19edd7d40a07aab85448cef195f8ee40625b372200,AoW,AoX,Ao4,AoY,AoZ,AEo,Aqp]⟩,⟨[Agh,Mu,Az,Mv,Ak,AA,Ad,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,GY,KO],[15,AwL,AwM,AwI,AwJ,AoU,AwK,Aq3,AoV,Aq3,AoW,AoX,Ao4,AoY,AoZ,Atv,Aqp]⟩,⟨[Agh,JW,Ik,AR,Ax,AA,Ak,Ag,A5,A2,Aq,GC,Gc,Ns,Nt,Az,KO],[1,0x1ee4afd9c9407ee7b52b8f8cb6cb19b2fbe5180,0x48159a518041281ca6baf99daa84914c4bc1380,0x71cd16e80bec3cf8b29bd7c7d9a0488556c85a00,AnV,Am2,0xc3637f269751726b7ec11eadfd0408d24b796400,Aqo,An8,AnV,AmW,AmY,AmZ,Am0,Am1,0x38c173efa5d27fa68599fb66578baab177e31a80,Apg]⟩,⟨[Agh,Iq,Ag,Az,Ax,AA,Ad,JW,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[45,AEp,0x9aa668d1941d269cc809b413498f517fd85330200,0xc8e59172565b4d81332f5731da1b8a985f2321c00,0x43bc4ce4f70e5fca5322d69ce718c45bd7f3401100,AwV,0x3cd4968007844d191105bd83e45f4869b4821a6f00,AEq,AwW,0x4c682f68093b204cb7a8abc0a8fb0e2e3a079eb600,AwX,AwY,AwZ,Aty,Aw0,AEr,AEs]⟩,⟨[Agh,MC,Ag,AR,Ax,AA,Ak,GY,A5,A2,Aq,GC,Gc,Ns,Nt,Az,KO],[3,Aq4,Ap2,AD6,AnU,AnI,AtA,AnV,An6,AnU,Anz,AnB,AnC,Anu,AnD,Atz,Aph]⟩,⟨[Agh,Ip,Ad,Az,Ax,AA,JW,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[25,AEt,0x222d96be7bbf773ce3c9e607beb06ad550cb108b00,0x6b50b08f446a39b6efd4d7c0b9d01ec46fd7e1800,0x26c7f41e28dba8a7f6122659b19ca6ad7664d3d500,AtC,AEu,0x49a5d5fad1c316b12484051f2ec3bd82599c34a00,AtD,0x2b371261660cc73337240392a49ee26b4e98068e00,AtE,AtF,AtG,AtH,AtI,Aw4,AtJ]⟩,⟨[Agh,MA,Ak,Az,Ax,AA,GY,Ag,A5,A2,Aq,GC,Gc,Ns,Nt,AR,KO],[3,Atx,AtA,Atz,AnU,AnI,Aoc,Ap2,An6,AnU,Anz,AnB,AnC,Anu,AnD,AEg,Aph]⟩,⟨[Agh,JW,An,Az,Ad,AA,AE,Io,Ay,Ap,Aq,GC,Gc,Ns,Nt,Br,KO],[25,AEv,AEm,0xabbe7d1e4e794244e9f9efe243ecb900216e81900,0x25dc1d8267296fceb21fc744d116455450a1f8e000,AtC,0x2b617dd2ba98ef3fc6e6cb9534d537a004ca13a000,AtB,0x32941fe93ce0b856d3cfc60cc96a97694e45d73800,AtD,AtE,AtF,AtG,AtH,AtI,0x23b71ef7c1608591dd991861e5b4fe3d4300864e00,AtJ]⟩,⟨[Agh,JW,Il,AE,Ae,AA,An,Az,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[15,AEn,AtB,0x2bc6868462c379894f84076da9c7d74e778322a000,0x1f67f61bafaf26b9897a1673d29785844da7e88400,AoU,0x1ca4f148ae37d5dfb1b5230f7409c8029d7ed9be00,0xedac4475d5ba95a73233e1232b316bdef1f438300,0xc5e9068b31452cfc609f0f9d73051ca29db3a1c00,AoV,AoW,AoX,Ao4,AoY,AoZ,AEo,Aqp]⟩,⟨[Agh,JW,Ik,Ae,AE,AA,An,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[25,AEv,AtB,0x1b2035b08241dbaa63802846acd779c44e8b10c700,AEw,AtC,AEx,0x1937b9d2f7e20f8ad6f5fd25077a64c2dd8cc81500,AEy,AtD,AtE,AtF,AtG,AtH,AtI,Aw4,AtJ]⟩,⟨[Agh,Iq,Ag,Ae,AE,AA,An,JW,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[45,AEp,0x2df1a4ea2ceedbeb9e9b7b4ab10900ccba67d13900,0x30463d68e21e9840fdd2c810c6bd8fc02e8fe85300,0x8090e364fe92ace364289420cb780cc58c755a8000,AwV,0x548d7bc5f5cba1c2cfeda81a432d9b74eb72868a00,AEq,AD3,AwW,AwX,AwY,AwZ,Aty,Aw0,AEr,AEs]⟩,⟨[Agh,Ip,An,Ae,AE,AA,JW,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[25,AEt,AEx,0x1b788bb58778d3a174cc988bb31368e909cd927300,AEw,AtC,AEu,0x18df63cdf2ab1793c5a98ce0013e759e224a466900,AEy,AtD,AtE,AtF,AtG,AtH,AtI,Aw4,AtJ]⟩,⟨[Agh,MX,AR,Ax,Ad,Ag,AA,Ak,C8,Av,Bf,BS,GC,Gc,Ns,NC,KO],[1,AmW,ADM,ADN,ADO,ADP,Am2,ADQ,AwH,ADR,ADS,Att,AmY,AmZ,Am0,Am1,ADT]⟩,⟨[Agh,MX,Ax,Ae,JG,AR,AA,Av,Ag,A2,JD,GC,Gc,Ns,NC,Ad,KO],[3,Anz,Aor,0x2e3a29469b6c60a2b05f88f742beec25b6a68e800,Aq5,AwP,AnI,0x283afb3c8f3ac6818e670a3f188b7bc35a079600,0x38c966c5c61e2e172073fc5283e1dd3ddde006200,Aor,Am7,AnB,AnC,Anu,AnD,An6,-0xd6f54edf8977d2731d109828668e6002ed60d70c]⟩]
theorem AIg:WidePrice73.allOkay73 17 AIf=true:=by decide +kernel
@[reducible] def AIh:_L:=[⟨[Agh,BH,AR,Ax,JG,BS,AA,Av,Ag,Ad,Aq,GC,Gc,Xf,NC,Ae,KU],[1,AEz,AEA,AEB,AtK,AtK,Am2,AEC,AED,AEE,AmW,AmY,AmZ,Am0,Am1,AEF,-0x3a59f93e85650f829baf3877fe263c0ccd568804]⟩,⟨[Agh,BH,AR,Ax,JG,BS,AA,Av,Ag,Ad,Aq,GC,Gc,Wv,NC,Ae,Op],[1,AEz,AEA,AEB,AtK,AtK,Am2,AEC,AED,AEE,AmW,AmY,AmZ,Am0,Am1,AEF,0x3a59f93e85650f829baf3877fe263c0ccd568804]⟩,⟨[Agh,JY,Ae,Af,Mi,AA,Ao,Ie,AK,A5,A2,Aq,GC,Jw,Gt,Nt,AP,Zu],[3,Ap1,AES,AtR,AET,AnI,AtR,ArS,AEU,An6,AnU,Anz,AnB,AnC,Anu,AnD,AEV,AtQ]⟩,⟨[Agh,AP,AK,Af,Mi,AA,Ao,JU,Ie,A5,A2,Aq,GC,Jw,Gt,Nt,Ae,Zu],[3,AEW,AEX,ArQ,AEY,AnI,ArQ,Ap1,Aq6,An6,AnU,Anz,AnB,AnC,Anu,AnD,AEZ,AE0]⟩,⟨[Agh,Az,Av,Af,Mi,AA,Ao,JW,Ie,A5,A2,Aq,GC,Jw,Gt,Nt,Ae,Zu],[1,AE1,AE2,AtS,AE3,Am2,AtS,Ao3,AE4,An8,AnV,AmW,AmY,AmZ,Am0,Am1,Aqo,AE5]⟩,⟨[Agh,AP,C8,GU,Ae,AA,MH,Bf,AK,Aq,GC,Jw,Gt,Nt,AW,Zu],[1,AE8,Am7,AE9,AFa,Am2,Ao5,Aoc,AFb,AmW,AmY,AmZ,Am0,Am1,Aoc,ArT]⟩,⟨[Agh,MX,Ae,Af,Mi,AA,Ao,Ie,AK,A5,A2,JY,GC,Gc,Gt,NC,AP,Zu],[3,Anz,AES,AtR,AET,AnI,AtR,ArS,AEU,An6,AnU,Ap1,AnB,AnC,Anu,AnD,AEV,AtQ]⟩,⟨[Agh,MX,AK,Af,Mi,AA,Ao,JU,Ie,A5,A2,AP,GC,Gc,Gt,NC,Ae,Zu],[3,Anz,AEX,ArQ,AEY,AnI,ArQ,Ap1,Aq6,An6,AnU,AEW,AnB,AnC,Anu,AnD,AEZ,AE0]⟩,⟨[Agh,MX,Av,Af,Mi,AA,Ao,JW,Ie,A5,A2,Az,GC,Gc,Gt,NC,Ae,Zu],[1,AmW,AE2,AtS,AE3,Am2,AtS,Ao3,AE4,An8,AnV,AE1,AmY,AmZ,Am0,Am1,Aqo,AE5]⟩,⟨[Agh,MX,C8,GU,Ae,AA,MH,Bf,AK,AP,GC,Gc,Gt,NC,AW,Zu],[1,AmW,Am7,AE9,AFa,Am2,Ao5,Aoc,AFb,AE8,AmY,AmZ,Am0,Am1,Aoc,ArT]⟩,⟨[AlF,Af,KO,An,AA,Ao,Ah,Bm,AB,Ai,A2,Ar,Jw,IL,Ww,AlH,Az,MX],[1,Aod,AFi,AtX,Am2,Aod,AtY,AtT,Am7,AnL,Ant,AmW,AmY,AmZ,Am0,Am1,AtZ,At0]⟩,⟨[AlF,AB,Af,Ah,HU,BJ,Ao,AA,Az,An,A2,Ar,As,IL,AaH,AlH,AO,Oe],[1,Am7,Aod,AtU,0x44df9098a866ace4fcd07bf2ba1061b148572de8,0xe345ec7d6280fc0f3ff4176403f11a0a94169218,Aod,Am2,0x19fcec03f024fedb87af71796166f1a1fcf41be8,AFm,Ant,AmW,AmY,AmZ,Am0,Am1,AnL,0xab177c71cae9c9859beacd7b98489848cd187d2]⟩,⟨[AlF,An,A1,AQ,Az,Ah,Lm,AH,AB,AM,A2,Ar,Jc,PD,OK,Aaa,AlQ],[1,0x324fd8c9296398ff23f644aefb909f47728731c18,0x312fbf7d6330c4785bab5baaf6e49eaa30ec13e8,0xd0d1fdfc9d8f7c67707b0d6a8e88290348480610,0xb204ac098bfb0b89f49113e0af577fd57ad1410,Aok,ArZ,Axe,Am7,Axf,Ant,AmW,AmZ,Am2,AmY,Am0,Am1]⟩,⟨[AlF,NX,PD,AB,AN,Adk,Ah,Lm,Ao,Af,A2,Ar,Jw,IL,NC,AlL,Av,KX],[1,0x30476080b0aa8c1cc4015b23933302aa77f06bf00,Am2,Am7,AnL,0x594f1a0deff434a8809f35ca75f8c0cc2e7cafd00,0x529de5da2683665ab447dce6d5689b20fec7f2d00,ArZ,Axi,Axi,Ant,AmW,AmY,AmZ,Am0,Am1,0xa4ad58f4a516b7722d8392349af417646be07a900,-0x807911a0d03b1865e3624dbe06e771b2afef94c4]⟩,⟨[AlF,Az,NX,KX,AB,An,Lm,AK,AN,PD,A2,Ar,Jw,IL,NC,AlL,TG],[1,0x326da0f039551c569ea28731e16a0b2e6a0983600,AoT,0x480206e47e0faa73330915c912ce17a30a28fc,Am7,Aqq,ArZ,Aok,AnL,Am2,Ant,AmW,AmY,AmZ,Am0,Am1,AnT]⟩,⟨[AlF,N9,Ao,AN,Lm,AZ,Az,An,AB,PD,Af,Ar,Jw,At,NL,AlJ,Ah,K3],[1,AtT,Aod,AoT,ArZ,Ant,0xfd42d88152a5faeac7a388dd65580bac910aae00,AFm,Am7,Am2,Aod,AmW,AmY,AmZ,Am0,Am1,AtU,AFi]⟩,⟨[Aml,Ac,Az,Af,Au,Cj,AA,Ao,Ah,An,AB,Be,A2,Ko,DW,W3,Ka,EK],[15,Auh,Asb,Ar9,Apq,Aui,ApH,Asa,Ar8,Apq,Aqr,Asc,Aqs,0x76750fbeb2b4398373f0a3d50dce1c70,Ap7,ApJ,ApI,Auf]⟩,⟨[Aml,Ac,Az,Af,Au,Cj,AA,Ao,Ah,An,AB,Be,A2,Yt,GZ,EK,Kb,I7],[15,Auh,Asb,Ar9,Apq,Aui,ApH,Asa,Ar8,Apq,Aqr,Asc,Aqs,ApJ,0x94329ab774f8ddcdfdb9b6c1d5639511,Auf,Ap7,ApI]⟩,⟨[Aml,Ac,Az,Af,Au,Kt,AA,Ao,Ah,An,AB,Be,A2,EK,Cj,Kb,Ka,Aab],[15,Auh,Asb,Ar9,Apq,0x4a23497e1da27e3cef9d27d17842cf81,ApH,Asa,Ar8,Apq,Aqr,Asc,Aqs,Auf,Aui,Ap7,ApI,ApJ]⟩,⟨[Aml,Ac,Az,Af,Au,Cj,An,Ao,Ah,Fb,AB,Be,A2,UR,DW,Kb,Ka,EV],[15,Auh,Asb,Ar9,Apq,Aui,Apq,Asa,Ar8,ApH,Aqr,Asc,Aqs,ApJ,0x1bf187a89c373740a1c224ea7bad5c5a,0x10603e97f8da8405e291571919ddf095,ApI,0x11de62619585b95d443a05fe99f0b6366e]⟩]
theorem AIi:WidePrice73.allOkay73 17 AIh=true:=by decide +kernel
@[reducible] def AIj:_L:=[⟨[Af7,A5,Fh,NY,AK,AA,Bn,Af,An,AB,KB,A2,Aq,O6,O7,Gt,Af8,Fd,Ag1],[5,AsP,ApY,AAd,AAe,Aqb,AAf,Anp,AAg,Aof,ApY,Au5,ApT,ApU,ApV,ApW,ApX,ApY,AAh]⟩,⟨[Af7,MJ,A5,Fh,NY,AK,AA,Bn,Af,An,AB,KB,A2,O6,Nc,Gt,Aga,Fd,Ag1],[5,ApT,AsP,ApY,AAd,AAe,Aqb,AAf,Anp,AAg,Aof,ApY,Au5,ApU,ApV,ApW,ApX,ApY,AAh]⟩,⟨[Ag3,AM,Bm,AP,An,HM,AA,Bn,FR,Ag,AB,A2,Ar,O7,WB,Ag4,Ag5,Ai,MJ],[1,0xa22b8715ef8dec44771cd7c14c00,0x13fe76e5a7bc565d5bebef468ec00,0x1e212f590eb050331ec2501c0a400,0x13dea7459192ba79a8200d04f9000,AA2,Am4,Am5,AA2,0x1c548550f849a2020173f6c62b000,0xec3b00f75f3b9937f9f48851400,AnK,AmS,AmT,AmX,AmU,AmV,0x71a4507f1352bac068633a965000,0x1616f2b0fe89325382e722f211281]⟩,⟨[Ag3,AG,Me,AP,Af,EH,AA,Bn,An,FR,AB,Ap,Av,Ar,O7,WB,Ag4,Ag5,MJ],[3,0x47a54cd7dacc54b5da8e8f5c1500,0x2a12117b0081edea9d2029fca7000,AoO,Aqd,AqI,AnH,ArA,ArB,Aop,Anr,AnA,ArC,Ani,Anj,Ann,Ank,Anl,AqJ]⟩,⟨[Ag3,Af,KM,AP,Av,An,AA,Bn,FR,Me,AB,Ap,Ay,Ar,O7,WB,Ag6,Ag7,MJ],[1,0x80d94c0f0da1f5f7b1c3531da400,0x192effb4d83c2ba99d0c1756fea4,AqL,0xacd8e7e557a4a3b89be0fcab9c00,0x59027cf77b0a0f452787c3c98c00,Am4,0x53d66aeddc9a9473745938e21000,AA3,AA3,Anq,AnK,AqI,AmS,AmT,AmX,AmU,AmV,0xa26108d04bc798a8924b5b80da81]⟩,⟨[Ag3,AT,HM,Ah,AP,LS,AA,Bn,FR,PC,An,Ai,A2,Ar,O7,WB,Ag8,Ag7,On],[1,Ary,Anq,Avb,Avc,AsJ,AqM,Am5,Anq,AqN,Avd,Ave,AnK,AmS,AmT,AmX,AmU,AmV,0x461241e467caee381d05c6fa7b00]⟩,⟨[Ag3,AT,HM,Ah,FR,AP,LS,AA,Bn,A2,PC,Ai,An,Ar,O7,WB,Af8,Ag7,OU],[1,Ary,Anq,Avb,Anq,Avc,AsJ,AqM,Am5,AnK,AqN,Ave,Avd,AmS,AmT,AmX,AmU,AmV,AA5]⟩,⟨[Ag3,AT,HM,Ah,FR,AP,LS,AA,Bn,Ai,PC,An,A2,Ar,O7,WB,Ag6,Ag7,OZ],[1,Ary,Anq,Avb,Anq,Avc,AsJ,AqM,Am5,Ave,AqN,Avd,AnK,AmS,AmT,AmX,AmU,AmV,AA5]⟩,⟨[Ag3,Af,Ac,Ag,Cp,AA,Bn,AP,AB,Ai,A2,Ar,Ahe,Aha,Ahb,Ahc,Ahf,Av,MJ],[3,Anp,AoK,AqK,Apa,AnH,Aoh,AoO,Anr,Ao2,AnA,Ani,0x1ec5e77666fe19b645e027fc5d342,Ann,Ank,Anl,Anj,Au7,Au8]⟩,⟨[Ag3,Af,Ac,Ag,Cp,AA,Bn,AP,AB,Ai,A2,Ar,Ahg,Ahk,MJ,Ahi,Ahl,Av,Yc],[3,Anp,AoK,AqK,Apa,AnH,Aoh,AoO,Anr,Ao2,AnA,Ani,Ank,0x1d557bb69fcf43ac89835cbbe6b58,Au8,Anl,Ann,Au7,Anj]⟩,⟨[Ag3,Af,Ac,AP,Ahf,Ahp,AA,Bn,Ahq,AB,A5,A2,Ar,MJ,Cp,Ahn,Ahl,Ag,Aho],[3,Anp,AoK,0x82c3714dcbdbfb4edfeb11f3f4800,Anj,0x2d3c463ce4b3e27b8cf5cb0e4be9a,AnH,Aoh,AA6,Anr,AoH,AoI,Ani,0xa74a0f79dd832c9ec44d53c5fef83,0x373f0032341466f518c7e1a5c9000,Anl,Ann,Aqc,Ank]⟩,⟨[Ag3,Ac,Ag,Ahw,Ahf,Ahp,AA,Bn,AP,AB,AN,Ar,MJ,Cp,Ahn,Ahl,Ahz,Ahx,Aho],[1,AsZ,AoJ,Avg,AmT,Avh,Am4,Am5,AqL,Anq,Aop,AmS,Avi,Avj,AmV,AmX,AnK,Anp,AmU]⟩,⟨[Ag3,Ahx,Ac,Ag,Ahw,Ahf,Ahp,AA,Bn,AP,AB,Jh,Ar,MJ,Cp,Ahn,Ahl,AO,Aho],[1,Anp,AsZ,AoJ,Avg,AmT,Avh,Am4,Am5,AqL,Anq,AnK,AmS,Avi,Avj,AmV,AmX,AoN,AmU]⟩,⟨[Ag3,Ahx,Ac,Ag,Ahw,Ahp,AA,Bn,AP,AB,AO,Ar,MJ,Cp,Ahn,Ahl,Jh,Ahf,Aho],[1,Anp,AsZ,AoJ,Avg,Avh,Am4,Am5,AqL,Anq,AoN,AmS,Avi,Avj,AmV,AmX,AnK,AmT,AmU]⟩,⟨[Ag3,Af,Ac,Ag,AK,Cp,AA,Bn,AP,AB,AN,A2,Ar,AhG,PC,Zy,Aho,AhH,AhF],[3,Anp,AoK,AqK,AA6,Apa,Apc,Aoh,AoO,Anr,Ao2,AnA,Ani,Ann,Apd,Anj,Ank,Apa,Anl]⟩,⟨[Ag3,Af,Ac,Ag,AZ,Cp,AA,Bn,Ai,AP,AB,Ar,AhG,PC,Zy,Aho,AhH,Av,AhF],[3,Anp,AoK,AqK,AnA,Apa,Apc,Aoh,AqG,AoO,Anr,Ani,Ann,Apd,Anj,Ank,Apa,0x139b81711c7a91a8f2918c67ee400,Anl]⟩,⟨[Ag3,AW,AP,MH,A1,AA,Bn,Ai,Ag,AB,Pl,Ar,AhG,PC,Zy,Aho,Iy,Ac,AhF],[1,0x27635550d7aa9138b2ec89a934500,0x1c68437569b16493ebb31a7bddb80,ABe,0xd1ac75713c0a7e08faf18c5dca00,AqM,Am5,0x1dba65c16c727fb0fce2829109400,0x5b46497ac51ad8a44dafb1533000,Arx,AqC,AmS,AmX,AqN,AmT,AmU,As1,ABd,AmV]⟩,⟨[Ag3,Af,Ac,Ag,Cp,AA,Bn,AP,AB,Ai,A2,Ar,AhG,PC,Zy,Aho,AhH,Ab,AhF],[3,Anp,AoK,AqK,Apa,Apc,Aoh,AoO,Anr,Ao2,AnA,Ani,Ann,Apd,Anj,Ank,Apa,-0xb57152b87ff8f3a1b6bc860aa800,Anl]⟩,⟨[Ag3,Aj,Av,A2,FR,Ih,AP,AA,Ao,Af,MJ,Lx,AB,Ar,As,WB,AhR,Ag7,KS],[3,0x5696c3279f1127b6a664944ba400,0x103c44976dd337723f32dbce2ec00,AnA,AoN,0x19ea29a4d480c884ea590aa74dc00,0x40796466e56046bc1f37df50d5c00,AnH,0xc5c20df9f1dd413d57e06e535400,0x68bfe562079cfe17f14bd68b800,0x209c5cee722f74042c63d81073783,-0x2b27271eb27ef19ce59b0570cc400,Anr,Ani,Anj,Ann,Ank,Anl,0x5cde5959a884be215ed1fd474fec]⟩,⟨[Ag3,AhS,Lx,AP,Av,EH,AA,Ao,AB,MJ,Ih,FR,A2,Ar,O7,WB,Aga,Ahi,KV],[3,0xa4fe8863958a0b936def3bd46200,-0x3042036522ea4e59be0c55d49de00,0x4a7abd01153331b6c421da2d33400,0xfd384b20bcb9a7427418ff7a3400,0x4cc4c5a66e5a6fe467c5782e9000,AnH,0xc9080d25021a292e176acd07b000,Anr,0x2ad2157b53062d7ddd4678d816b83,0x1a38b990de067e437c4e038836600,AoN,AnA,Ani,Anj,Ann,Ank,Anl,0x5c0cd98ee47584252eef659a38ec]⟩,⟨[Ag3,AB,Af,Lx,An,AP,Ih,AA,Ao,KV,FR,MJ,AhT,A2,Ar,O7,WB,Aga,Ahi],[3,Anr,0x31d75fe9f00263bcd247078e8a00,-0x24635fdf9a119a82a09b29dae3700,0x12f0fab0aacbc0aff46600708be00,0x3dc4ae4da867bd7e6a04baae78a00,0x13266265bc13716aa5592f1164f00,AnH,0x189487aab3baf1d00b1745bc0c00,0x3c65d02accde4f3ce06c45aaf26c,AoN,0x1314ce704154c5cfa26420e4a1d83,0x9787d585565e057fa33003845f00,AnA,Ani,Anj,Ann,Ank,Anl]⟩,⟨[Ag3,Ao,Lx,EH,Ih,An,AA,AP,AB,Ahn,FR,Av,A2,Ar,As,Aha,AhU,MJ,KY],[3,ABs,ABt,ABu,Aqd,ABv,AnH,ABw,Anr,Anl,AoN,ABx,AnA,Ani,Anj,Ann,Ank,AqJ,ABy]⟩,⟨[Ag3,EH,An,FR,Ih,Lx,AA,Ao,AB,MJ,AP,Av,A2,Ar,O7,At,AhV,Ahc,K1],[3,ABu,ABv,AoN,Aqd,ABt,AnH,ABs,Anr,AqJ,ABw,ABx,AnA,Ani,Anj,Ann,Ank,Anl,ABy]⟩,⟨[Ag3,Uu,AgI,AgJ,AP,Lx,AA,Bn,Pl,PC,HM,AN,Ar,As,WB,Af8,Ag7,K4,AK],[203,0x5f3cd5cff7345b01b01898dc27ec200,0x2b11dd3e84f6cc3e247207d2f86a00,0x3693de1ff90517fa3a6708d411ca00,0xff6ec676b28a09588a4272b67f0e00,0x7ed642458f931c7fd8dd1572ec6a00,0xd87300c3710f4f5d9dbdc05ff3eaf9,0xa8a7561a8dbe01c2f738a303c3bc00,0x1203ce1a1c14f7f27c5663d630ee00,0x1e0c26669020499fd21687725056fb5,0x24c33bc3032a44c36b2d2243f7c400,0x4986778606548986d65a4487ef8800,0x22b9b0fe860ce00b67b64cdc913a4e,0x12200ab687fe6387195ab1fab09b8e,0x183627bc425f221045f8783b506868,0x5814b51dc45885967a146d537504,0x541c4a121d6defd90deea50a068f3,0x6028efd12d3b32a0d935dd9882428c,0x1c18da74a6a38fddfd2142a2d1c6c00]⟩,⟨[Ag3,HM,PA,N4,AK,Lx,Ll,Bn,LH,Pl,PC,AN,FR,Ar,As,WB,Af8,Ag7,K4],[143,0x8bb23fe09d822e5ebea483997800,0x127dddcca884bb9a76b946dd592a00,0x301626bf82a290155a6753b70d6400,0x1226de44a6886baeb2d375c3d26b400,0x22f3b7d9087c595a5c87331030c8400,0x3ab8a3f19a2461a105071d203b609b,0x76ce273746d7d151da49f233d58c00,0xb624acaa2abb76253d032be3b74c00,0x7b39d1a68c1a87939cd0cb7603000,0x1eb2318c1fdd5471000fa2210bec956,0x3be8faa6b01472509700f3b85ee000,0x1a404c31e4d299566e5636c093c800,0x18763246d77e59b9d8d2638afb1c76,0xcc499d512df568137b162e44c7cb6,0x110e302b1445897e38db2b14582b48,0x3e0c109be7a1fbbd3b83ab981c34,0x3b4010de19c681dcffb9c3b517897,-0x6406f7700850b8e7eeec14de23e064]⟩,⟨[Ag3,FR,Ov,N4,Ah,AhW,Lx,AA,Bn,PC,LH,Ay,HM,Ar,As,WB,Af8,Ag7,K4],[1,0x140790244740dc48ce2364377be00,AnK,0x29c9b716bf2bede25d9805085b000,0xf673a34d18350f2739a196ec0600,0x1fd96b3d9b1284174d30106a07000,Ary,0x5ecba6952e3c42a9a1460241bacb,Am5,0x3107163b992cefa5101983725a57f,0x2d2777629a877a9fcca6ffa1e600,0x2ad9b2f2f7c46bc26f2831dcf5200,Anq,AmS,AmT,AmX,AmU,AmV,AzD]⟩,⟨[Ag3,HM,A4,AP,LH,Lx,AA,Aba,AhX,Pl,PC,AK,AN,Ar,As,WB,Af8,Ag7,K4],[39,0xcfbe2dc809e239e63d19ae5abe00,0x2066c4e087af391652ce5953f46c00,0x166a4183b5a1dc0d7afb276e7d1600,0x2b068b7eea96665a6b8c22fcd93200,0x78b5ae61c280abf6e3818f0a930400,0x150089b9ff793d6a84f27f531054ed,0x2647a97d44b66d23499bd29c92200,0x105e0a81e411211550614d9a3f2200,0x17011a5062757f3cf0045332f2a00,0x70f1c2d7ffef78dfa9dd5b6baf5659,0x565e0d392c5e2e40703de24532dc00,0x2724868f00ccd442d67048e4c60400,0x6abdf2a97dca41b69adbe0ea19366,0x37b6fc5bf542edd6c47a69b5aada6,0x4a6c751912a3cc555530bbfbaf488,0x10ec04879c4373339bde17869354,0x1028bec835933ab0a2d5927734f6f,-0x15fa91246635df8f699a70a30e5304]⟩,⟨[Ag3,AP,AhX,Bw,Uu,K4,AK,PC,Bn,AA,Pl,Lx,Aba,AN,Ar,As,WB,Af8,Ag7],[1,0x198408537cbea8001fd33c97c3000,0x562146d7131e288e8ca3755ac600,0x41f661889841f6e89c2e5a6fd5400,0x42457a1be6479bf0eabe884a24a00,0x4e336164c3a8a86a58d7b7924f24,AoJ,0x105c204af0f9c4d5d4c11a659a97f,0x4f415cf866e5bf8f4e90232fd0800,0x2697b059fb16eef9d56cc930db6cb,Anq,-0xc4ed67affadac8b017d09ab8e00,AqB,As0,AmS,AmT,AmX,AmU,AmV]⟩,⟨[Ag3,Uu,PC,N4,Lx,AA,A4,AK,LH,AgP,HM,AP,Ar,As,WB,Af8,Ag7,AN,K4],[3,0x29ca4d9b0413904ec0cef6a3f0c00,0x47f1a290ceddcf80b38fdfca4207d,0x367202ac4699dad01e7c05e9ce400,0x15d627dbe23b6d89f4acd4fbba800,0x5ce9cf5df5544bee4af9caf920061,ApB,0x6a4c5f0b4a4c87b1c53878f2b4c00,0x65b279d7a19deb23526ff3f96000,AnA,Anr,0x1ad1b2be853f844b60b60d91c6c00,Ani,Anj,Ann,Ank,Anl,AqG,-0x2725dcfa792a5b26573fc3b6c714]⟩,⟨[Ag3,Uu,Ag,PC,N4,Lx,Bw,AA,Bn,Pl,K4,HM,AP,Ar,As,WB,Af8,Ag7,AN],[1,ABz,AoJ,0x167fea89250c5c2e60228c70c897f,As0,AuW,0x37b5859677a4809e48b459686b580,0x2073e61bc70457a14a0b5725ad6cb,0x4500810646484944fb16222866980,AqC,0x1ce8d802e8fa0bef107cee7a9d24,Arx,0xc6fb02a43324c11ab254f9c54e00,AmS,AmT,AmX,AmU,AmV,ABf]⟩,⟨[Ag3,HM,PC,AK,Lx,AA,Bn,Ah,Pl,AP,AO,Bl,Ar,As,WB,Af8,Ag7,IZ,K4],[5,0x2e43b21ecf2bc93cbdfdde41ab80,0xfe4509f0929ac49be01c4c421f77b,0x6554c95cc6824d766c3a4d7857180,0xb80d69512483471ebfc8a1656a00,0x147e094809b8be7272c925ae2e9f7,AqE,0x4bd52a60b55294b1dc7926c6d6280,As1,0x1faf8341e248574334a00a49d7280,0x52bf1b99ad6e371f0ea4d441c6f00,ABz,ApT,ApU,ApV,ApW,ApX,0x706802a689dffbe476c0fbfd1ea00,-0x2344f123fb1ee9ad8aabd1de1f4cc]⟩,⟨[Ag3,JQ,AP,Av,Ag,Lx,Ll,Bn,Is,PC,A5,A2,Ar,As,WB,Af8,Ag7,AeG,K4],[5,0x190fd31df8ae06a50c1e2f9740a00,0x227ea1895ab4bcccb5e19bbc85e400,0x2ff16189691bfd66b48cbd96feac00,0x3b0400c540d94b893917f4daf18000,0x28be26b032c4ba07c1cab671354000,0x45e7faa5150f121edef25063d97a09,AqE,0x191442bd7757f5e09a37d8b2acdc00,Aqb,AsP,Au5,ApT,ApU,ApV,ApW,ApX,0x2d827f3630250589df89f8738dc00,-0x106e183258d5ac33c2be09999f84cc]⟩]
theorem AIk:WidePrice73.allOkay73 18 AIj=true:=by decide +kernel
@[reducible] def AIl:_L:=[⟨[Ag3,JQ,Lx,LH,FR,AhW,N4,Ll,Bn,PC,Ah,Ap,Ay,Ar,As,WB,Af8,Ag7,K4],[1,AoM,AzF,0x3dc39d77521a6353cbf60b0fb900,0x1a24970be74360277fa95f88cb500,0x268a1705f33be8ee05cc5892b4e00,0x238f28cefa54d69eddda60bf2be00,0x4afec23e981340f81ec58f047935,Am5,Am4,0x94a334d3180cd13c2141e1d70f00,AnK,0x3a6f4e3d50f84be43c02e27922300,AmS,AmT,AmX,AmU,AmV,An2]⟩,⟨[Ag3,Ag,Lx,Po,AK,PC,AA,Bn,AhX,T5,AP,A5,A2,Ar,As,WB,Af8,Ag7,K4],[3,0xf85db955c569aa0f50760119ec00,-0x9dbbe773d19706cb0af55353e000,0x2843e7c4b4429cdd678d09f943400,0x32829bb139b3503368a40ee7d2c00,0x21fa7460789b8e5c3d738866a907d,0x82e0fd8e4b968d12c116225cb9061,ApB,0x321fa63bf15c0d4a183c5f2e81400,Anr,0x9dbbe82515bd5863a76d6059d000,AoH,AoI,Ani,Anj,Ann,Ank,Anl,-0x75b8f2f80bbe6df6b380b6a77a14]⟩,⟨[Ag3,JQ,AP,AS,Ab,Lx,AA,Bn,Ag,PC,Ai,A2,Ar,As,WB,Af8,Ag7,Hw,K4],[3,Ao9,AoO,0x3ab883dbb91ebbde4a56a4e511400,-0xe825be01639b2e49c3c0a40297c00,0x1b0d79b6cc9ecd9514e3e0a25e000,ABA,ApB,0x33d915302f724b3a6dd899048c000,ABB,Ao2,AnA,Ani,Anj,Ann,Ank,Anl,0xd3604a588f9b6546accac7183800,AuX]⟩,⟨[Ag3,JR,PC,EH,LH,AA,A4,AP,AX,AK,A5,A2,Ar,As,WB,Af8,Ag7,Lx,K4],[3,Ao9,ABB,0x24ec8370ff0905a104771d02aa00,0x2b33b6ff2034752fcf4286a363200,ABA,ApB,0x8fc912edb2eacb031d563fa196f00,0xdbe77deae389bfa68e3ae8324300,0x93b9c10c7fcf522d824a8fd78df00,AoH,AoI,Ani,Anj,Ann,Ank,Anl,0x7174e7b50d07b7f4b368ede924400,AuX]⟩,⟨[Ag3,JJ,Av,AP,Lx,LH,Ll,Bn,JB,PC,A5,A2,Ar,As,WB,Af8,Ag7,Ah,K4],[3,Anr,ABC,ABD,ABE,ABF,ABG,ApB,ABH,AnH,AoH,AoI,Ani,Anj,Ann,Ank,Anl,ABI,ABJ]⟩,⟨[Ag3,JJ,AP,PC,JB,Lx,Ll,Bn,Av,LH,A5,A2,Ar,As,WB,Af8,Ag7,Ah,K4],[3,Anr,ABD,AnH,ABH,ABE,ABG,ApB,ABC,ABF,AoH,AoI,Ani,Anj,Ann,Ank,Anl,ABI,ABJ]⟩,⟨[Ag3,HM,Av,LH,AP,A2,AA,Bn,FR,PC,AS,Lx,Ag,Ar,O7,WB,AhZ,Ag7,OZ],[3,Anr,ABK,ABL,ABM,AnA,ABN,ApB,AoN,ABO,ABP,ABQ,ABR,Ani,Anj,Ann,Ank,Anl,ABS]⟩,⟨[Ag3,O2,HM,LH,Ag,Av,Lx,AA,Bn,AP,PC,AS,FR,A2,Ar,O7,WB,Ag6,Ag7],[3,ABS,Anr,ABL,ABR,ABK,ABQ,ABN,ApB,ABM,ABO,ABP,AoN,AnA,Ani,Anj,Ann,Ank,Anl]⟩,⟨[Ag3,FR,Lx,Ih,Ba,AS,LH,Bn,AP,Ap,AB,An,A2,Ar,O7,WB,AhU,Ah0,Ln],[21,Avk,Avl,Avm,-0x482001d875d5ec008f5c3ab57ae612,Avn,Avo,Avp,Avq,Avr,Avs,Avt,Avu,Avv,Avw,Avx,Avy,Avz,-0x4a6d67b26d72f86c2ea71f00fd6ae7]⟩,⟨[Ag3,FR,Bj,Ih,AS,LH,Lx,Bn,AP,Ap,AB,An,A2,Ar,O7,WB,AhU,Ah0,Lp],[21,Avk,0x180aab4827474eaada741391d3a206,Avm,Avn,Avo,Avl,Avp,Avq,Avr,Avs,Avt,Avu,Avv,Avw,Avx,Avy,Avz,-0x3262bc6a462ba9c154330b6f29c8e1]⟩,⟨[Ag3,FR,Lx,Ih,AS,OH,LH,Bn,AP,Ap,AB,An,A2,Ar,O7,WB,AhU,Ah0,OG],[21,Avk,Avl,Avm,Avn,0x482001d875d5ec008f5c3ab57ae612,Avo,Avp,Avq,Avr,Avs,Avt,Avu,Avv,Avw,Avx,Avy,Avz,0x24d65d9f79d0c6b9f4ae44b8284d5]⟩,⟨[Ah8,An,JF,AP,A3,Af,Aq,Ao,HN,Ag,Ar,Ai,A2,Pe,WL,Ah9,Ac8,Ah4,Wh],[1,0x243e0b44abe316fca5cf7a33f29a001e769be4,0x15f4acceae842d2758e88d2b677fbdbdbeb538,ArF,0xae840ced011e23ada0ee9a55fa20b70d3c020,ACa,An3,ACa,Am6,0x1d98d22cdc07944de21991f0544e74af5cf1fc,Apf,AnG,Ans,Ane,Anf,Ang,0x2066c04e2d3d3ae8a18039ac0fa17caf4b4c6d,Am6,0x145a90c1729b29124eca188df2b34b204b0dc2]⟩,⟨[Ah8,AG,H4,AP,Af,Av,Aq,Ao,An,FS,Ar,Ap,Ay,Pe,WL,Ah9,Ac8,Ah4,Wh],[5,0x8404633a33d9e04f5f08c2c5bd75c02aa6a94,0x4cc6473adb9e69b0e4c89127962144aa0fdfc8,As6,Ap0,As7,Aqf,Ap0,As8,As9,ArE,Ata,Atb,Aqg,Aqh,Aqi,Atc,Aqj,0x23c2a22a231add33da6e1962dec5978c23f02a]⟩,⟨[Ah8,Af,Rl,Ag,An,Aia,Aq,Ao,HN,AP,Ar,Ai,A2,Pe,WL,Aib,Aic,Ah4,Wh],[1,AoQ,0x147222ddf026f6d50a1536ee23a3db4a1aac6,ArG,ACb,Atd,AoR,AoQ,Am6,0x110b11a5ae186370616ce7bbd58882b06e6980,Apf,AnG,Ans,Ane,Anf,Ang,AoS,Am6,0xc18209d51a8291434530801e2f537e314324]⟩,⟨[Ah8,Ar,Af,Ah,AP,Aia,Aq,Ao,HN,Aic,An,Ai,A2,Pe,WL,Aid,Yy,Ah4,Wh],[1,Apf,AoQ,ArG,0x2018e2beca081f6fcb72977a54fee81eb105fc,Atd,AoR,AoQ,Am6,AoS,ACb,AnG,Ans,Ane,Anf,Ang,0xe8b0113c017d84e7813e231d4d80f411a558,Am6,0x1aa321b111c00162ac66ea33b7cd47242e87c]⟩,⟨[Ah8,AT,HN,Ah,FS,AP,Aia,Aq,A2,Aic,Ai,An,Pe,WL,Aie,Aif,Ah4,Wh],[1,AvD,AnS,ACc,Apf,ACd,ACe,AoR,Ans,AoS,ACf,ACg,Ane,Anf,Ang,AqS,Am6,0x114a7832d423169a0d5a2fe33c6e856e45485c]⟩,⟨[Ah8,AT,HN,Ah,FS,AP,Aia,Aq,Ai,Aic,An,A2,Pe,WL,Aib,Aig,Ah4,Wh],[1,AvD,AnS,ACc,Apf,ACd,ACe,AoR,ACf,AoS,ACg,Ans,Ane,Anf,Ang,AqS,Am6,0x13727037d3a734b4421da73bb09d0eb5689280]⟩,⟨[Ah8,AQ,AL,Av,Ac,Aq,AI,Af,Ao,Ar,AM,A2,Aiw,Aic,Aix,Aiy,Aco,Wh],[1,AqT,0x3b05abd585fca211877e14744e39b646d7a1f4,0x2d39feba5f8fb7415a99695aa6f35b893e8990,-0xbee8902248c4414802fb4d9de9114eb1a14e8,AoR,0x1e6bc4de6ae828cb395b8567d3341c104f4f54,AvI,AvI,AnS,AnG,Ans,Anf,AoS,Ane,Ang,Am6,AqU]⟩,⟨[Ah8,Af,AQ,AN,Ah,Aq,Ao,AP,Ac,Ar,Aiz,A2,Aiw,Aic,Aix,AU,Aiy,Wh],[1,Aqe,Atd,AnG,0x16f2482c22c84fe5b03aa0faf6f4d36d447670,AoR,Aqe,0x27fd59d8770a92c93214e6ff527883ccc3a770,Aqk,AnS,Am6,Ans,Anf,AoS,Ane,0x338c2f308a3088123f37ec987df0c901ee5810,Ang,AqU]⟩,⟨[Ah8,AL,Af,Ac,Aq,Ao,AK,AP,Ar,AN,A2,Aiw,Aic,Aix,XL,Aiy,Aco,Wh],[1,0x241db7496a68fb5320bd46c3fb4a704fb7146,ACj,0x45bea3b49d23878dc815c421e5769d0dd8556,AoR,ACj,0x13efce3b59ea3af4182adb154cae9f669fdf68,AqT,AnS,AnG,Ans,Anf,AoS,Ane,0xd2c05c14236f4c88e0b5d501da87998c670ad,Ang,0xd2c05c7e860d43bae78bb98a3a3a747d7382d,AqU]⟩,⟨[Ah8,AO,MH,AZ,Ah4,Aq,AP,Ah,Ar,F2,AL,Aiw,Aic,Aix,KH,Aiy,Ac,Wh],[1,AqR,0x56342501ca0eaf07dc6f95eb26bd7872fcd4f8,Ans,Am6,AoR,0x5fb4785b31b3eb62e2de55182ef1e702ca7208,As4,AnS,AqR,0x3f9c5fee74f74700d10aa7a266eabf34fbb4f8,Anf,AoS,Ane,Am6,Ang,ACk,AqU]⟩,⟨[Ah8,Ac,AQ,AK,AP,Aq,Aco,An,Ar,Al,A2,Aiw,Aic,Aix,BT,Aiy,Wh],[1,ACk,0xa2b0a01e6f3fa48c83cc25a7902eab7edf9a4,As4,AvI,AoR,Am6,0x2b4d3561cbf144991a2870a1230cc0669410ac,AnS,AnG,Ans,Anf,AoS,Ane,As2,Ang,AqU]⟩,⟨[Ah8,BE,Ah,An,AP,Aq,Ao,FC,Af,Ar,Ai,A2,Aiw,Aic,Aix,Ac,Aiy,Ah4,Wh],[1,Atd,ACl,0x2ba7b887e5f5eb5dffd8dfe4662535f3f8f61c,0x2018e32fd2cff614f2b5da4b3aacf0bece457c,AoR,Aqe,Am6,Aqe,AnS,AnG,Ans,Anf,AoS,Ane,Aqk,Ang,Am6,AqU]⟩,⟨[Ah8,Aj,Av,A2,FS,Ii,AP,Aq,Ao,AA,Ac8,HD,Ar,At,WL,AiH,AiI,Ah4,Wh],[3,0x11e925ebee59376b29790461a24165af5e328,ArH,AnY,AnG,ArI,Ate,Aoj,ArJ,0x29ce45db69b3f225d42b66dca80bdf86d4,0x3a0bf74bc4855b9e5c3aac4b4d4f922578a6f7,-0x2e49e19ca9f35ce84696a725c5b4c745078080,AnW,Anw,Anx,Any,ArK,Anv,0x4fea011d7e82232a6ab6e368b12c17f6031e3]⟩,⟨[Ah8,AA,HD,FS,A2,AiJ,Aq,Ao,Ar,Ac8,Ii,Av,AP,Pe,WL,Xa,AiK,Ah4,Wh],[3,AvJ,AvK,AnG,AnY,AvL,Aoj,ArJ,AnW,AvM,ArI,ArH,Ate,Anw,Anx,Any,ArK,Anv,0x20f0d4328ff77aec7d3c84d440307f8e9df30]⟩,⟨[Ah8,AiN,AiK,Ii,HD,An,Aq,Ao,FS,Ac8,Ar,AiO,A2,Pe,WL,Xa,AP,Ah4,Ap],[15,0x2960c377780e99f384a6cf1c925763d401c10,0x391adee5dfabdb28d30bfd453740047a7380b6,0xbcd695cc4683afa56c28daf7aaca6bfffa9e38,-0xe589df179879d7d0d94001bc4e274581254668,0xc8ebe32f16ba4705b1df89f7af28e581a9f80,ACo,0x179ad2b988d075f4ad851b5ef5594d7fff53c70,0x28b348e79582106c86aea084c9a52c3f2ef7b0,0x11e6cc28b640cd8a6bdc2d97765cc9d0b5acaa3,AvC,0x1eaa9d4c14de14a3faf67188b20dc23464bc0,0x4a6757a3b39a53c6ef0aa0260f94eced62bb6c,AvN,AvO,AvP,0x1c018cb3b7bf562846f41a81dd76dcaad8883a0,AvQ,0x1db736a908b815aeebd11807c00f3761614e2]⟩,⟨[Ah8,FS,HD,AiP,Ii,Ah4,AiQ,Aq,Ao,Av,Ar,AA,A2,Pe,WL,Xa,AP,Ac8,AiK],[3,AnG,-0x2e60ed59d4593487954453453dd759a3887410,0x1359e1be94b6b1601453c659246a8b976d6b8,ArI,Anv,0x10786a1947fbbd763e9e426a20183fc74ef98,Aoj,ArJ,ArH,AnW,0x17358b7041415340d3804adeff3a6a607a64,AnY,Anw,Anx,Any,Ate,0x3a3a0ec619510adcf996048a3d94b6e27a8e17,ArK]⟩,⟨[Ah8,Ii,HD,A2,FS,An,Aq,Ao,AiT,AP,Ar,Av,Ah4,Pe,WL,Xa,AA,Ac8,AiK],[3,0x25f021ad8b5fd671a3d37ee9c26fac03219dd8,-0x2e0915cea2d94b3fc94bb1e307d6d84f617988,AnY,AnG,0x1d47d9107ff86d43fd8b20bcaad5c6b7a8d80,Aoj,0x4be0435b16bface347a6fdd384df5806433bb0,0xc7837cc34419bea9fbe02891086d06d6a90,0x59eae25a80d11a4ddbe426485d2c22f4fe6a60,AnW,0x6f108d150366ad90696c473d60e3daa9f604,Anv,Anw,Anx,Any,0x347d6480c139c084d10b6b9baa103118233c,0x398a5fafb651384d61a4c1c5d193b43a2c9907,0xb8194d6b82b857d3e1b429d27fd3280753f3e]⟩,⟨[Ah8,AP,HD,A2,Ao,AiU,AA,Aq,Ii,Ar,Ac8,FS,Av,At,Aal,WR,Rb,Ah4,Wh],[3,Ate,AvK,AnY,ArJ,AvL,AvJ,Aoj,ArI,AnW,AvM,AnG,ArH,Anw,Anx,Any,ArK,Anv,ACp]⟩,⟨[Ah8,Af,Rb,HD,A2,Ac8,FS,Aq,Ao,AP,AiV,Ar,Ii,At,Aal,WR,AiW,Ah4,Av],[3,0x16e0406c888d21e87ab3235759737e9c41c48,0xb18f47be5d902857afc3334e3ace079be2f5d,-0x2d3734c94db1559d6eb06d5246a6b549d4e476,AnY,0x37e69da50c014d08ac6e38a44f336e2f136ee3,AnG,Aoj,0x4c138020367b073e23bdbdbeaf6a6a471e744c,0x5a94be33216c17cb9c4e1d700bc2bc99e046c6,0x343c237318e3858703e2fc1b16392457b9468,AnW,0x2552be0cb6f91a8fce0945c49ce9992ead2c02,Anw,Anx,Any,0x280daa86aa6431d51b740345b81f1f0d63f26,Anv,0x3b19224e58bbfa057ed50887da5782fe89fcc]⟩,⟨[Ah8,Wh,Rb,AP,Ay,AiX,Ap,Aq,An,Ar,Ac8,FS,At,Aal,WR,AiY,Ah4,HD],[1,0x1914a7584b55a3f39e6245e05efbcb4e3f59b0,0x106d9bad4a08bbf11ee00bde11636080377242,0x82b6f14be56cd9aa45590f6594dbde522d0ce0,0x8d266c273187f8d036a7cd05535ae179ee87b8,0x4ba9beb53a28ccbe95e8d5ed3c865c0257ddf0,Ans,An3,0x3331ac17bc7fa0339a6239e646ceaed2ab01a0,AnS,0x5ea159f49a57aa0904b6ee9e3a0946bc7b5ddd,As4,Ane,Anf,Ang,0x5814728bf2a0738bcc9143a95ca26c64a89148,Am6,-0x3511f9a1e51164b78a83e7a47cb3a2c456bdf0]⟩,⟨[Ah8,Ar,Rb,A2,AP,Av,Aq,Ao,FS,AA,An,Ac8,AiZ,At,Aal,WR,Ii,Ah4,HD],[3,AnW,0xb816cc2cc0ac9908903f92d19d952c26da1ea,AnY,0x59e9a1bb1fcb3ae83329dac7ec0d2504c17fc0,0x6dcfedb3fd8747e7af20c6cc41e5ea6d0b64,Aoj,0x4bdfa30b663cbd307349d8134c4fd90e24c660,AnG,0x33dd14d03e4a0db073e5ab631a9138f9adec,ACp,0x39887ec0a4c86934e48d508527e53751d13917,0xe08ff057b98dafd889c631677443cb98fd8,Anw,Anx,Any,0x25efd185b31e5e9839a4ec09a627ec87126330,Anv,-0x2e0825571a14e3b38abff942b2ff99db33c990]⟩]
theorem AIm:WidePrice73.allOkay73 18 AIl=true:=by decide +kernel
@[reducible] def AIn:_L:=[⟨[Ah8,Ii,Av,AP,AA,HD,Aq,Ao,Ar,Ac8,Ai0,FS,A2,Pe,Au,Xv,Ai1,Ah4,Wh],[3,ArI,ArH,0x5bbf5feb88d0a1221bbcd85427d97f6078f7e0,AvJ,AvK,Aoj,ArJ,AnW,AvM,AvL,AnG,AnY,Anw,Anx,Any,ArK,Anv,0x19c5b9c5fe310e4bca1ee31825d246d562032]⟩,⟨[Ah8,AK,Ai2,Aic,Ai3,Ar,Ah4,Aq,AP,HD,An,Ao,FS,A2,Pe,Au,Xv,Ai1,Af],[3,AvR,AvS,AvT,AvU,AnW,Anv,AvV,AvW,AvX,AvY,AqV,AnG,AnY,Anw,Anx,Any,AvZ,AqV]⟩,⟨[Ah8,Ar,Af,Ac8,Ao,FC,AP,Aq,An,HD,Wh,FS,Ab,A2,Pe,Au,Xv,Ai1,PZ],[15,AvC,ACq,0x11ffeafbd58cfa32a67f63cec4e45ae056f7c83,ACq,-0xbedc84655db62d8d717e73f24b69eeb864b594,0x27f856d3f39f9fbc913b4f0074b5daceac33de8,ACo,0xc6b1b3917c400d89b27dbac4265f95b7c49908,-0xe652d5b092db3d12ae59b376c263cdfe2f9f58,0x37c976a7284c38cd04b50cd4d519a5f56ae2,ACr,-0x25d33a099e207d37c8e156e57268e87077854,ACs,AvN,AvO,AvP,0x398e244d7ef3bc402bd82c130c7a3fea80f17e,AvQ]⟩,⟨[Ah8,Af,HD,Av,Ai2,Ao,Ac8,Aq,Ai4,Ii,Ai1,Ar,FS,A2,Pe,Au,Xv,Ah4,AP],[3,0x31539ea71494c13044f8b7186725680d842d4,-0x2bf9cc5e8f20fa2611352a653a025e5885c78d,0x558c8088e4c3994d491a9c48e8096c6fcc658,0x56578f6d1f718892bd6dc5d7901677939829b,0x4b3fe52e621aca43e56b9120a6fcdafb946106,0x356bcccf8ee09619f177b2ca35eac04c753511,Aoj,0x5be930caeaeef472b34b59bcaac402819ce3a,0x241555a1f868bf18708e02d79045423d5e0f19,0xaaf2702fba8e4085bd31ce5df7618d3f925ba,AnW,AnG,AnY,Anw,Anx,Any,Anv,0x566cada70e055ab9cdf283ff9f65ac11f5e114]⟩,⟨[Ah8,Av,HD,Ajc,Ii,AN,Aq,Ac8,AP,Ai1,Ar,FS,A2,Pe,Au,Xv,Ah4,Ao,Ajd],[1,Av0,Av1,Av2,Av3,Av4,An3,Av5,Av6,Av7,AnS,Av8,Ans,Ane,Anf,Ang,Am6,Av9,Awa]⟩,⟨[Ah8,Ajc,HD,FS,AZ,Ac8,Aq,Ah4,AP,Ai1,Ar,An,Av,Pe,Au,Xv,Af,Ao,AW],[1,Awb,Awc,ACt,Ans,Awd,An3,Am6,ACu,Awe,AnS,ACv,ACw,Ane,Anf,Ang,ArL,ArL,ACx]⟩,⟨[Ah8,Aje,HD,An,Ay,AP,FS,Aq,Ai1,Ar,Ap,Ajf,Pe,Au,Xv,Ag,Ah4,Ac8],[1,ACy,ACz,ACA,ACB,AqT,ACC,An3,ACD,AnS,Ans,ACE,Ane,Anf,Ang,ACF,Am6,ACG]⟩,⟨[Ah8,A2,HD,Av,Ah4,AN,Aq,Ao,Aji,Ai1,Ar,Ii,AP,Pe,Au,Xv,Ajj,FS,Ac8],[1,Ans,Av1,Av0,Am6,Av4,An3,Av9,Av2,Av7,AnS,Av3,Av6,Ane,Anf,Ang,Awa,Av8,Av5]⟩,⟨[Ah8,Av,HD,AZ,FS,Ah4,Aq,Af,Aji,Ai1,Ar,An,AP,Pe,Au,Xv,AW,Ao,Ac8],[1,ACw,Awc,Ans,ACt,Am6,An3,ArL,Awb,Awe,AnS,ACv,ACu,Ane,Anf,Ang,ACx,ArL,Awd]⟩,⟨[Ah8,HD,An,Ay,AP,FS,Aq,Ajk,Ai1,Ar,Ap,Ag,Pe,Au,Xv,Ajl,Ah4,Ac8],[1,ACz,ACA,ACB,AqT,ACC,An3,ACE,ACD,AnS,Ans,ACF,Ane,Anf,Ang,ACy,Am6,ACG]⟩,⟨[Ah8,HD,FS,AP,A2,An,Aq,Ao,Ajo,Ai1,Ar,Ah4,AK,Pe,Au,Xv,Ajp,Af,Aic],[3,AvX,AnG,AvW,AnY,AvY,AvV,AqV,AvS,AvZ,AnW,Anv,AvR,Anw,Anx,Any,AvU,AqV,AvT]⟩,⟨[Ah8,HD,FS,AP,An,Ac8,Aq,FC,Af,Ai1,Ar,Ab,A2,Pe,Au,Xv,Ajo,Ah4,Ao],[3,ACH,AnG,0x7fd78bd4cd351c9454560ae7d994054ffe2fac,0x27c6b42a1f900fc630e6c0bbb721b4a04a13ac,ACI,Aoj,-0x26228a267ff05db1db69fa8f341510028bd8c0,Awf,ACJ,AnW,-0x6c49fdaf6d2357d41b573f055aa8edc21594,AnY,Anw,Anx,Any,ACK,Anv,Awf]⟩,⟨[Ah8,Ajo,HD,Ajq,Ah4,AP,Aq,AN,Ii,Ai1,Ar,FS,A2,Pe,Au,Xv,Av,Ao,Ac8],[1,Av2,Av1,Awa,Am6,Av6,An3,Av4,Av3,Av7,AnS,Av8,Ans,Ane,Anf,Ang,Av0,Av9,Av5]⟩,⟨[Ah8,Af,HD,Ajq,AZ,Ao,AP,Aq,Ah4,Ai1,Ar,An,F8,Pe,Au,Xv,AO,Ajr,Ac8],[1,ACL,-0xf59b617c7589ebbd0478647fb771f96132550,0x13b6d1a3a32a373b177510d9a3bc7beb015f0,Ans,ACL,AqT,An3,Am6,0x3d68fecd4ced08d1a4ad34ada89e6329e3418,AnS,0xb6430e34d51fc404ad152e14dc45702b688cc,0xf59b611212ebf48afda27ff757bf1e7025dd0,Ane,Anf,Ang,AqR,0xa092ef188af9bcc26d2166a384b73d301d94,0x1330d2e05ee61e11903e2be53790405ff42c9d]⟩,⟨[Ah8,HD,Ao,AP,Ajx,Ah4,Aq,An,Ajy,Ai1,Ar,FS,A2,Pe,Au,Xv,AK,Af,Aic],[3,AvX,AqV,AvW,AvS,Anv,AvV,AvY,AvU,AvZ,AnW,AnG,AnY,Anw,Anx,Any,AvR,AqV,AvT]⟩,⟨[Ah8,Ap,HD,Ao,An,Ajx,A2,Aq,AP,FS,Ai1,Ar,Ab,Ii,Pe,Au,Xv,Ah4,Ac8],[1,0x198d0e66fb0c0ad3550073bfd3795d521982,Awc,0x194a4ab1215183bd787ffbc522f41385451928,0x9d16b579dc98b8a962425c00e687c820cf50,Awb,0x4fbf7f28c7ef11990c960b97cadfbfea4e350,An3,0x1df80943b3be47a80a875b1561b74d58078350,0x2b2859726103c434cadaf33dd262c983331a8,Awe,AnS,-0x35215e29cbbe79d3971d622c55de8d776d88,ArL,Ane,Anf,Ang,Am6,Awd]⟩,⟨[Ah8,Av,HD,An,Ah4,AP,Aq,Ajz,Ii,Ai1,Ar,FS,A2,Pe,Au,Xv,AjA,Ao,Ac8],[3,0x1513801e4ca917e41d91dc956433e6a6a5c94,-0x2e0d22475609dc3370d692d7f2655ec2396ff0,0xf2561c38385c038e690089b1cb01dbba26f0,Anv,0x59bed0b5191391359a27f7ea600413217bbb4c,Aoj,0x3ce92399c4ea68c7e5e8793a2c108ead9764,0x2628ab8abf51a125d02f6b4a48a842a711b77c,0xb83afc67e6c71a74ee079e08f9db297da9c48,AnW,AnG,AnY,Anw,Anx,Any,0x68a7fb4edfe4c015a2fbb36def2cea4abf20,0x4c5157157ea3424ba05ed6949150854e236ef8,0x399278a11cb25a34b0ba83afa6b0c11fdc85d7]⟩,⟨[Ah8,HD,Ah4,An,AjE,AP,Aq,A2,FS,Ai1,Ar,Av,AA,Pe,Au,Xv,Ii,Ao,Ac8],[3,ACH,Anv,0x1d744206d95ca29fc26c71402b39758626df0,ACK,0x59e81bcb1b3ad6f81f9611402525e8081689f0,Aoj,AnY,AnG,ACJ,AnW,0x6c49fdaf6d2357d41b573f055aa8edc21594,0x331a1ccdf61815a6aa00e77fa6f2baa43304,Anw,Anx,Any,Awf,0x4bdee01363f48b38697ff34f68dc3a8fcf4b78,ACI]⟩,⟨[Ah8,H5,AK,AjF,AA,Ah,Aq,HG,Aic,HD,Ah4,FS,Pe,WL,AjG,Aig,AP,Wh],[3,AnW,ACM,ACN,Awg,ACO,ArM,ACP,ArN,ACQ,Anv,As5,Anw,Anx,Any,AqW,ACR,Atf]⟩,⟨[Ah8,HD,HG,AS,Av,Ag,Aq,AP,AjH,Aic,HN,FS,Pe,WL,AjG,Aig,Ah4,AdL],[3,0x4084a6bf47b8d96fbdc93264824fc0c16cf878,0x1ac5ecfe9cd41b0e9d9434b0b928e704c51e30,0x1e5f2e91ea7641e10bab833370254942fe2788,0x77bef22f1f3b6d57d66fc6fed7b73ab8d43a0,0x1b25a10279a2a8218560bca780413019832d38,0xda194990e57f6cf8e30c735d8d85037898cf52,0x62df2ebf4ca859b27ed2b04975ee5c3d950498,AnY,0x38796571ab82a4d7363434065e15e1d45bd239,AnW,AqR,Anw,Anx,Any,0xbfb3d03eb55e0f02faf794cac64c88d822fae,Anv,0x10d46eeb3d1926189ff0b099d280f089816bf0]⟩,⟨[Ah8,H5,HD,X8,Aic,Ah4,HN,Aq,AK,AjK,HG,FS,Pe,WL,AjG,Aig,AP,Ah],[1,ACS,ACT,ACU,ACV,Am6,ACW,ACX,ACY,ACZ,AC0,AC1,Ane,Anf,Ang,AC2,AC3,AC4]⟩,⟨[Ah8,HG,HD,AjL,AK,HN,Aq,FS,AjM,Ay,Ag,Aic,Pe,WL,AjG,Aig,Ah4,AP],[1,AC5,AC6,AC7,Awh,AnS,Atg,AC8,Ans,AC9,ADa,Ath,Ane,Anf,Ang,AqS,Am6,ADb]⟩,⟨[Ah8,AjU,H5,AjV,Ah4,HG,Aq,AK,Aig,FS,HD,Aic,Pe,WL,AjG,Ah,AP,HN],[1,ACZ,ACS,ACU,Am6,AC0,ACX,ACY,AC2,AC1,ACT,ACV,Ane,Anf,Ang,AC4,AC3,ACW]⟩,⟨[Ah8,AjW,HG,AjX,AK,Ag,Aq,FS,Aig,Ay,HD,Aic,Pe,WL,AjG,AP,Ah4,HN],[1,Ans,AC5,AC7,Awh,ADa,Atg,AC8,AqS,AC9,AC6,Ath,Ane,Anf,Ang,ADb,Am6,AnS]⟩,⟨[Ah8,AjY,H5,HG,Aic,AjW,Ag,Aq,AK,Aig,HD,AjZ,Pe,WL,AjG,AP,Ah4,AA],[1,0xdbc8832080dd94c1c16feacc56bc4772e60fa,AnS,0x17e15ab8962404d6842c65305ec7cc75a1d7a8,0x3cff809f4f795f881645459afce5fa6531c613,Awg,0x1472641205ec6e4ff222f5aad588b68e3a8558,0x1e86b9b6e0dca667f2259cdba6f85209ca6fc6,0x209f958938fb16f477f393b1212fbe870b7118,0xa04c05bcb894496351123b57daf1eea5ee53a,0x488129193c1f29be0b52fcd8dc5396b7c38358,0x4b9d9df3cd8f1a8e92431fe9cdb6afdc02358,Ane,Anf,Ang,0xefd2dd979247a9c1d5fe97fb9793142e273f0,Am6,0x2e6dd37c3a6ebfe3800517bda01152f116c20]⟩,⟨[Ah8,Aj0,FS,Aic,HG,Ag,Aq,Ay,Aig,AP,HD,Aj1,Pe,WL,AjG,AjZ,Ah4,HN],[1,Ans,0x120d2a5d66972935a79d7bfba08a1424e9e95e,Ath,0x14f4a3cec1ce553b84459ddc58a83739dfd4e6,0x2304cf3dd8505c0ec2790d60562e60f05c0d12,Atg,0x2417fe6da896e4a3ef3ca4e450cfbea8da6082,AqS,0x3669be9a8f888dfc470b6db87386a769386baa,0x2d918bde32f78b92896b7eb9b6a514b10b3dd4,Awh,Ane,Anf,Ang,0xdf044c3223d2d2246449787107e115a3cddd4,Am6,AnS]⟩,⟨[Ah8,AP,HD,Aic,Aj2,H5,Aq,AK,Aig,FS,Aj3,HG,Pe,WL,AjG,Ah,Ah4,HN],[8,0xf80d90b9a745b4e922a7461bb73381d1d70d0d,0x1b345504404987ec85f3c4cc9d217d24867ed30,0x16b335481dd42da0fe23bcbce613f5b0b3d4550,0x1baa00c0b3ba2b17394eddc9d84839f703f262,0x3cbe5d23d4ec83c217570666e04a9285fc4f1,0x170fe7e2fa56d5570611b47e6bdb3086ca46978,0x117f6c383bb708daa5a2b0e717a26ff016a675f,0x3e527bf1b35b44618ad4c6aa91320abc595158,0x2381ae5f5175a1da4f6d5c26be171b891f0e72,0x1f0ccca42739e9c64800466667056063779854,0x95db059fea91c7ac57b0f4c6cf780ff9c8e14a,0x1a01b6e05a8066405b7796f60b16e94128,0xd338d405ed94af5958f3d9cafc1d625575838,0x5d4db52f2b52285eb06d9855414a717338050,0x6d175af6ea55fa9ea71be0477d858e1fa63daf,0x35314efb99036af2442fd96d78863c00,0x23a70dd951ddc0a03b68ae02b88dd92d3bb0f]⟩,⟨[Ah8,Aj4,HD,Ag,AP,AK,HG,Aq,Ay,Aig,FS,Aj5,Aic,Pe,WL,AjG,Ah4,HN],[1,Ans,AvD,0xe1c681924f4985b59122a15bd7146e900c054,0x1be5327cc7cf12eb52fefa3a949e92895ca59c,0x1be08986447a5a448c892f0e20fc22b479bba8,0xdfc816d30afbeaa61235218d0692e8cc165fc,Atg,0xf2f9748f53b20f085d5c199b812a4a17f13c4,AqS,0xb1507fbd57892a4847b3038184b0b77cb7a74,0x59c24f9145db75d8aa59033462afad8807950,Ath,Ane,Anf,Ang,Am6,AnS]⟩,⟨[Ah8,Ah4,HD,Aj8,Aic,Aj9,H5,Aq,AK,Aig,FS,HG,Pe,WL,AjG,Ah,AP,HN],[351,0x91dd3695ed975f4456fb363a308018880,0x416a0ee1ac9cd26be14b46051211d9eb24804c10,0x5ac3a15148129fce7114c619ce6f6a16eec0f24,0x358c76df2947ca92ab60b2d00668058060628945,0x375401816774562e729dbb93b09073ee07e4c40,0x6323a1928bcac845a05066f21bdc70815041ff,0x47f0931d02fe27917029d9b0a445c54bcb6b4b42,0x2e313b15bc1f2edde18ef6e053c142b452eb18f1,0x9703ff5648a6768ac982c95ea6b34fc6f216d8e,0x6f69f08b3ca51bb670e7ef52bd180af1732ab26,0x1743edc5f09e569481e52f510e8763abf8554d3e,0x4750b37b382c18647ad1eff6b268d3a0abb,0x24335d568417db8d701ecaf3a9f5893a6583e99,0xffdb16d758cb4ab3a7cc87b9c90a2319f39db6,0x139bcb1d6b55ef1f84d7707f97b42524c0cf1f79,0x2e8b8a69e7bd24c9475ab9d77b5bfad2a77ea083,0xa53279cfa493df3ffe9949c7754506d4234e01]⟩,⟨[Ah8,Aig,FS,AP,AK,HN,Aq,Aka,Akb,Aic,HD,Ay,Pe,WL,AjG,H5,Ah4,HG],[108,0x12d77f9a9952958fa9d95d1ca1df044a2c9e3a1,0x303eb199cefa974434232d09bc674ec3f965e60,0xc0b7541dbb2c65de5e7ead69303565dd237fb14,0x135faa33e19a02c4997f4f22304f5c78b9ed98e0,0x32d4743fe3debad89d1b7929adeddab76d5314,0x2238969498da5350948f62e41ac85807ce1edd69,0x65168db0c03fc0aa01c7b2d57332a47aee01079,0x5d7962c44a726fe7b7325d5e5e207c20750e0dc,0x4640a07c389f730aefdb4a5f25970370447da23,0xd38a9743850b5a1d18371065c4811ae0d9c0b64,0x29e42311d27ebfe9207fbde486a9936d0bbb838,0x15f1724d4c5c56464d2ce75f995b54cef9c,0xb237f2e5007573f3630dbfc344b8caf81b26f4,0x4eb990dfcc8d520fe4dc7887ef16cfb9374438,0x1e811e05b4dbeeda58b6470f6b08c027c9ecec,0x2ce19aa4491ae23c69885f745db142a00,0x525be2cc24f4a51d8b3b4405defcc16e34d355c]⟩,⟨[Ah8,Aig,Ah,Akc,AA,H5,Aq,HD,Akd,FS,Ah4,Aic,Pe,WL,AjG,AK,AP,HG],[3,AqW,ACO,Atf,Awg,AnW,0x5b942d24a295f337d670d692f4e8f61d5f4f52,ACQ,ACN,As5,Anv,0xb6fe81ddee6c1e9842cfd0d0f6b1ef2f955239,Anw,Anx,Any,ACM,ACR,ACP]⟩,⟨[Ah8,Aig,AP,Ag,AS,H5,Aq,HD,HG,FS,HN,Aic,Pe,WL,AjG,AK,Ah4,Ake],[3,0x12b69c9536f989c6d60fbff09a31f5914f8e0e,0x4e1d72bf4e1a6671fdd4812558b5bc1c8676f0,0x234809d20a5dbecf8e6a67583f991bd370a9ec,0xc6b850e76172a4f50001c28f602268e2fd688,0xd76bf22974751ad4cc08d47db9a5a079abcc,0xaaf9ac97d405cf1a566a84e20ce8c85dfb3ab2,0x7adc8daa81ede6095fb641468f41f18d0b7fb8,0x2c29f935f59039e3cb624082df7af0a3ecfca8,0xf416e2e00ffbb4e424906f4edb90059a31ef0,0x16af48fc574487f79247565fbdb6ce5b9a434,0x6799026abcfc42b5c2d62281deb21ceef966d9,Anw,Anx,Any,0x3afe6097d8fc6c722d8fbd22decea8d9fec054,Anv,0x1af7fbf03dbb8a36028496de76bacb56e21e]⟩]
theorem AIo:WidePrice73.allOkay73 18 AIn=true:=by decide +kernel
@[reducible] def AIp:_L:=[⟨[Ah8,JS,HD,Ah4,AP,Av,GG,Akf,Aic,Ah,A5,A2,Pe,WL,AjG,Aig,Akg,Wh],[5,0x1d5b633788cf3aba1d84f55733b5713c6c4f58,0x316681d0c118e919ead66dd849d52ebcbec9cd8,Aqj,0x4a6326465817f801f2fcc197c32da6370046648,0x89a2ec1a371d2d1fc3a7cce98ea8e0bf32066d8,0x1f0d63d01f847a39928581f87362463db0568e8,0x49cbe14f52066a28b824bb20dc4245369e6c282,Aqf,0x7b2b264a9b410c8b924955ddd8603f18278ce20,Awi,Awj,Aqg,Aqh,Aqi,0x13202042b6e9f9f7dc834657a39cd7cde13b392,0x36f2d0412e1a8ec863ce6da247726e43d86eb0,0x1ca081b1bade31953fb0f222f5eaf426cb5a0b0]⟩,⟨[Ah8,AS,HG,Akh,AA,HD,Aq,AP,Aic,Wh,FS,A2,Pe,WL,AjG,Aig,Ah4,Aki],[72,0x38be8c4f692e7b295f95b5c3eca32c92b2b0828,0x39e0535e77aff1ea47b6c4ed70aa4cb5c4f2448,0x7470f41de106f91dd033f4ffb5047ed54abfbb4,0x6ce95b0e39ab16424523f0abcda81ef622e6c,0xa15d5ea576c1d21423e46f83279593d99d1f38c,0x10cd6e4ce73ad30edb3873cc4f7bf688066f5e38,0x85fae7014ce7d99ed7cc4fe18c5833f70f39e78,0x8f0521b565d5e9ca7259be50e9a8ef7307fc6d0,0x6204b700cc22b3c4269521ac27053c3e8efe703,0xbd6b1fcf657eb0e5f0e930e23b15c94f012ee0,0x16e0d68447a4f323c288b54b9046901dd771b10,0xea0f6de32e83984337344ea663ce334a68,0x76cff74355a3a2a242092a822dd087501219f8,0x347bb5ea885e36b5433da5aff4b9dfd0cf82d0,0x284df7078c8856e0d1c2b883831914f6fc0773d,0x1debbc6d8611ec28465aea4d93cb81c00,0x36390c2e65d1c6774e8bd57b65f9bc94cf8000]⟩,⟨[Ah8,Aek,AP,GG,Akj,AA,AK,Aq,Aic,Aig,HD,FS,A2,Pe,WL,AjG,JS,Ah4],[15,0x6d2ae11e973800ea1d1ff56340d56dfcea8258,0x6cd5ed262bf55d0cff9751850366079dc9f588,0x10957c00c87024f5e0a0ecf4123fbd2a67ca430,0x86b69a4360062d3365b58348bdd6626e0b2800,0xe2c3d799191b00f6f350600519eca13d0f0874,0x1eb3f8ec0f369701ef067fd9dd9d92a52d1e29c,0x44104687f66122bac6998209731aba49083c29a,0x11bd9028d6ef82d6414ab245c685ad5f043651d,0x3c1e321fc04ef56ea617631a4e3e680509d466,0x37990374d108ab348ff6fd2d98ec73fca9d178,ACr,ACs,AvN,AvO,AvP,AvB,AvQ]⟩,⟨[Ah8,JS,Ah4,An,Ab,AS,AP,Aq,HD,Aic,Wh,Ai,A2,Pe,WL,AjG,Aig,FC],[3,AqX,Anv,0x1bd436088ca69251ae3df6853ee56b01c38a48,-0xb1b305806efc48d27092fb8ed469cbba2decec,0x4e4ee3960fc0c0a0bc2e5c619c4c1c7407ea98,0x7fe77c3fd865325b6a576334a8ac55c88d72c8,Awk,ADc,Awl,0x13989781d04548706756bdd39366edff9d60,ADd,AnY,Anw,Anx,Any,AqY,0x175c1354e1a631d8585feebf54d9ae302f7be8]⟩,⟨[Ah8,HD,Aic,AP,X8,FY,Akf,Akp,Aig,GG,A5,A2,Pe,WL,AjG,JS,Ah,Ah4],[5,ADe,Aqf,ADf,ADg,ADh,ADi,ADj,ADk,ADl,Awi,Awj,Aqg,Aqh,Aqi,ADm,ADn,Aqj]⟩,⟨[Ah8,HD,Aic,GG,JS,X8,FY,Aq,AS,Aig,Ah4,A5,A2,Pe,WL,AjG,Akq,Akr],[1029,ADo,ADp,ADq,ADr,ADs,ADt,ADu,ADv,ADw,ADx,ADy,ADz,ADA,ADB,ADC,ADD,Awm]⟩,⟨[Ah8,Aig,HD,X9,Akz,GG,JS,Aq,Ah,AS,FY,A5,A2,Pe,WL,AjG,Aic,Ah4],[33,0x135472a3ddcebb4eefbf111875881884934f45a,0x2e5e133183b85a9b0e2d0a2737886a19ee34098,0x29e4880df11695e5d04c3e442dcbc0f3af6ffe0,0x19bb4694bd0ea66e38d9a56c90fd61b9ffe5f80,0x1e19649695feb51dc17ceb50bc52014a6b7e800,0xc6d12caa20012d0acaab6419cb3e5e21a3800,0x484b55bb69adc646735b8f661837cbebe469166,Awm,0x126d015518a815b54cb3a3aba2eb4bbf85236d0,0x88082e9ff2ff69853a6ff630d9c075b44ee018,0x8239a5de95c7199e15a0519b889efa6650d03a,0x129ffcafdf880bb4efd8ad870554f1b4127674c,0x6b47125d7551a5c9794d4eb6edbe822cc5,0x3674a6a98740553508eede2654ff935a084be7,0x180e08b6292b2e68697c4145fad5313fb4714a,0x747982965a03a5f89e00e3ae99c2b1b903c5f93,0xdb6b65cdd72e1927594560e39129b780]⟩,⟨[Ah8,Aig,HD,FS,AS,JS,Aq,GG,AkA,AP,Ap,Ay,Pe,WL,AjG,Ah4,Aic,AkB],[11,0x32086770d664c20388c7aadcd840b233ebfbd8,0x66122486b121fccb1fb26a9796df56fdc531a0,0x5b644c08a50528a18dc81629148d9807b615f8,0x5515a430d6e92ed48ba4289c5df52227866db0,0x4245b98e0aab0f0398e3cc089914ca0b36800,0x2f4fd02620503798ca04fcefd1092f37ec9dd0c,0x980adcdfb348d5fcd29f2e590d8ae74431ca18,0x4b01222087591c39fd99f9a8ba628e5c973698,0xa4e5b8800836b7558b5764644f6216ac4dbb58,0x37ecb70a763de0904d4e2cf199900af39cdd06,0x4b825cc5f40efd0555a65cdb04c960965d5260,0x23c25b747c708c987dc46f924f3f80b997,0x1226e238826ac711ada4f4b771aa867358194d,0x804ad920db90f7823296b17539c65bfe6d06e,0x4923cc99f264b30d1dc1caf685b89280,0xf9c77f520eaec7c3bc47ec1bf9fa55460c7347,ADE]⟩,⟨[Ah8,Aig,HD,JS,GG,Ah4,AkN,Akf,Aic,FY,A5,A2,Pe,WL,AjG,AP,Ah,AjV],[5,ADk,ADe,ADm,ADl,Aqj,ADj,ADi,Aqf,ADh,Awi,Awj,Aqg,Aqh,Aqi,ADf,ADn,ADg]⟩,⟨[Ah8,Aig,AjV,GG,Aic,JS,AkO,Aq,Ah4,FY,HD,A5,A2,Pe,WL,AjG,AS,AkP],[1029,ADw,ADs,ADq,ADp,ADr,ADD,ADu,ADx,ADt,ADo,ADy,ADz,ADA,ADB,ADC,ADv,Awm]⟩,⟨[Ah8,Aig,JS,AP,HD,Aic,Akf,Ag,AkQ,FY,A5,A2,Pe,WL,AjG,Av,Ah4,AkR],[55,0x433eda6535b6c5bc3b2f4b153a268116b4c93d6,0x8bb6d2249b597bddad16e37912ec296d2b8ee8,0x1031dd017565e52d80d63d0ec4726db10b050a20,0xc7e17fa389a7b11e1aeb5ea7a525904aaa73508,0x13a9d68884627b4691cef6a77d34c26bd82f919f,0x7cb685bf0171e9c1f0fd572268d215b5be34b16,0xbec5280e7fd42e7483aa6e163e4573ca66818b0,0x728206c6eb78c654fec3c88bd7abd09b2d682c0,0x708f3c6383bfb3cf4e35049545e1637038e7c78,0xd90abf1da44bd55cceb5dd588e5e4bffdc05b6,0x1f0aa5251f381382e513cbe108e2e82c1ec56d4,0xb2cbc9466e32befa74d62ddb8c3d839ff3,0x5ac26b1a8c15e3586438c7953854a040b87e81,0x281763da449d4d58afcf1774a20dfcbf821226,0x8575e08d798545956fcf5ea1e2b615146026a0,0x16db2ff01bbf77f4194c8f6d09c9adc80,0xee02105070080e591a9f676cc62b5493550dd0]⟩,⟨[Ah8,Aig,JS,Aic,AP,HD,Aq,FS,AkQ,AkS,Ap,Ay,Pe,WL,AjG,GG,Ah4,AS],[19,0x5dc8188035582d397cdaee6fc53caf07d52ca6,0x72786f0c9e103134c243a63d6580ffe4d2800,0x1e2f747a39d1ab1a27f392244ddbf4ef638d4d1,0x10e19a19113c4692cfe07360e75555f41ae0a7c,0x8422f3618883ae87a49c3acc54e2b2e7404d4c,0x4e7ff0cc1f947bf2e20b5ac894bc05d467f2a4a,0xd16334defdde7038e916822cf46093b918051a,0x641ba3a00c372cade801c088bd47f1b8c91aa0,ADE,0x6098df12120dc9b36e41365b7d9bb5d354c396,0x11d0311f4a5261be32ab328721dce657b684306,0x3dc41254d6f0f2d8d93c06885a5669fabf,0x1f5a6f78e144120743343254216c5c98af7185,0xdd988e5006e31fe0e30449ca7b10cd71a50be,0x10dfae356f8b3958afc667474db770aaf9390e6,0x7e551b958b681dff61f1a463fe3ece80,0x843ddb93ed273793fe8bcecc5ff6448ae16d14]⟩,⟨[Ah8,Aig,HD,Aic,GG,Av,Aq,FS,AP,AkW,Ap,Ay,Pe,WL,AjG,JS,Ah,Ah4],[1,AqZ,0xb909607738978b791a9fccdaede6712ff2c08,Aq0,0x1a1707c36f9d89fed6a8e5ab90d622ff02b3f8,0x81c7d08153cc03c9ce268fb4403c932714448,Aq1,0x124a67e3396e187ffbcd07a17bf50271f2f070,0x737a9e9fdc1d27ec7c55a105ab4914f40db48,0x9cc4bc0e822a43833ab5ee9c9b376ffceb0,Ans,0x24cfb6ff211bb282ebcb47d5e310898ff575b8,Ane,Anf,Ang,AoP,0x10cd06fcab18a3023483050a2df118d6c19650,Am6]⟩,⟨[Ah8,JT,AP,X8,Ak6,Aq,HD,HG,A5,Ah4,Aig,A2,Pe,WL,AjG,AK,Aic,An],[1,AoP,Ati,Atj,Atk,Aq1,Atl,Atm,ApZ,Am6,AqZ,Ape,Ane,Anf,Ang,ArO,Aq0,Atn]⟩,⟨[Ah8,Aig,HD,Ak7,Ak8,Ah4,JT,Aq,AP,AK,HG,A5,A2,Pe,WL,AjG,AX,Aic],[3,AqY,Awn,As3,Awo,Anv,AqX,Awp,0x7fee1dd044234e964741fa405ee375f8b7864c,0xb8111c77b7fc420c1ebe4ec6c8593d7fdce584,Awq,Aqm,Aqn,Anw,Anx,Any,0x2436a92a62e4a37d515c46a245d250209e234,Awr]⟩,⟨[Ah8,X9,Ald,HG,Aic,JT,Aq,HD,AK,An,A5,A2,Pe,WL,AjG,AP,Aig,Ah4],[1,Atj,Atk,Atm,Aq0,AoP,Aq1,Atl,ArO,Atn,ApZ,Ape,Ane,Anf,Ang,Ati,AqZ,Am6]⟩,⟨[Ah8,Aig,AI,Ale,Alf,Ah4,JT,Aq,AK,HG,A5,A2,Pe,WL,AjG,AP,Aic,HD],[3,AqY,ADF,As3,Awo,Anv,AqX,Awp,ADG,Awq,Aqm,Aqn,Anw,Anx,Any,ADH,Awr,Awn]⟩,⟨[Ah8,AjV,Aln,HG,Aic,Ah4,JT,Aq,HD,AK,An,A5,A2,Pe,WL,AjG,AP,Aig],[1,Atj,Atk,Atm,Aq0,Am6,AoP,Aq1,Atl,ArO,Atn,ApZ,Ape,Ane,Anf,Ang,Ati,AqZ]⟩,⟨[Ah8,Aig,AI,HG,Alo,Ah4,JT,Aq,AK,Alp,A5,A2,Pe,WL,AjG,AP,Aic,HD],[3,AqY,ADF,Awq,Awo,Anv,AqX,Awp,ADG,As3,Aqm,Aqn,Anw,Anx,Any,ADH,Awr,Awn]⟩,⟨[Ah8,AkW,Alw,HG,Aic,JT,Aq,HD,AK,An,A5,A2,Pe,WL,AjG,AP,Aig,Ah4],[1,Atj,Atk,Atm,Aq0,AoP,Aq1,Atl,ArO,Atn,ApZ,Ape,Ane,Anf,Ang,Ati,AqZ,Am6]⟩,⟨[Ah8,Aig,AI,Aic,Ah4,AA,JT,Aq,AK,HG,A5,A2,Pe,WL,AjG,AP,Alx,HD],[1,AqZ,ADI,Aq0,Am6,0x17d60e68e55757dc74a02974e03e99b315a20,AoP,Aq1,ArO,0x10d1ed228b8cb454509cdab9a2d5f292417da8,ApZ,Ape,Ane,Anf,Ang,0x28e06a54f54f4c798518e5331545502f43bdf0,ADI,0x2d34704c8aa2e16032e3b240f48a4c37822758]⟩,⟨[Ah8,JK,GF,AP,HD,Ah4,HG,Aq,JC,Aic,A5,A2,Pe,WL,AjG,Aig,Ah,Wh],[3,AnW,Ato,Atp,Atq,Anv,Atr,ArM,ArD,ArN,Aqm,Aqn,Anw,Anx,Any,AqW,Ats,Atf]⟩,⟨[Ah8,JK,GF,Aic,JC,Ah4,AP,Aq,HD,HG,A5,A2,Pe,WL,AjG,Aig,Ah,Wh],[3,AnW,Ato,ArN,ArD,Anv,Atp,ArM,Atq,Atr,Aqm,Aqn,Anw,Anx,Any,AqW,Ats,Atf]⟩,⟨[Ah8,H5,FS,Ag,AS,AP,Aq,Aic,HD,HG,HN,Ah4,Pe,WL,Aib,Aly,Ai,Wh],[81,0x16e0d68447a4f323c288b54b9046901dd771b1,0xea6923d0dc2e71791aa3039342d932ba1412c3,0x3092971cea5cc99233f59478ad787530fdff4a0,0x2b10e5ec9af214b72ae0631c323fcfceb39680a,0x8eb3995b873dbac86e829c4565bfd545172781d,0x12019735074d2df5399c9ade1fbede6f13c6a946,0xaf3e1403dfe09ebb90d36c96a1a77c00a066063,0xb9b2159940ac42cc70aeaf36e7b961724784926,0x3f9acfd3e0db0d7480c8d8cde5a5c8336b16c37,0x261f572feae70c2275d49adf4272640991fe4f,0x21a933fb36d429ad4f2647974644f1f80,0x107515b9f94540b4b9e1ad87b3047f9b3b5,0x85a9f62bc05816f68a4a4fd2738a983a145d37,0x3b0b2ca7d969fd8beba55a65f3511bcae9732a,0x1fa86238c0f3652731bc77572b0d5a7db7694e2,0x212e3e958a8c0f23e7f0c63ee660892444951e5,0x11074d09b6e61030fa56467a444d7d0929a7292]⟩,⟨[Ah8,JS,HD,AS,FY,AP,GG,Aq,Aic,Av,Ah4,FS,A2,Pe,WL,Aib,Aly,Wh],[3,AqX,ADc,0x2f0e599889dff214246f60ee2fa6db35e30cbc,0x1b629fa7c9d1e1d74c0827716dfeb1e30a9ca,0x4688e634427aef9a991af3b3140194a6d5b46e,0x1d8a60030943b06f22fe78fc55c5561ff43412,Awk,Awl,0x4272503c184785a6b5d76d554802f6c5a3e5a6,Anv,AnG,AnY,Anw,Anx,Any,AqY,ADJ]⟩,⟨[Ah8,JT,AP,Aic,Jt,Ah4,Ag,Aq,AS,An,Ai,A2,Pe,WL,Aib,Aly,HD,Wh],[3,AqX,0x7f232dfe4bd6688a1d5c62be13a560d65f16e0,Awl,0x16f9ec341b5eccefb1e26e840a5633b7184df4,Anv,0x1e3cbdb6da2f1a54c3db67c768287520f25a84,Awk,0x1ff8e40d12bbc1d8b1ebff1e3d1c3a8cc020bc,0x22b4e06a852f7ace19b96f8d523431f28668e4,ADd,AnY,Anw,Anx,Any,AqY,-0xb4be29d9d09525ce6fa91fdf1dae5ac32e680,ADJ]⟩,⟨[Ah8,JK,HG,AP,HD,Ah4,JC,Aq,GF,Aic,A5,A2,Pe,WL,Aib,Aly,Ah,Wh],[3,AnW,Atr,Atp,Atq,Anv,ArD,ArM,Ato,ArN,Aqm,Aqn,Anw,Anx,Any,AqW,Ats,ADK]⟩,⟨[Ah8,JK,GF,Aic,JC,Ah4,AP,Aq,HD,HG,A5,A2,Pe,WL,Aib,Aly,Ah,Wh],[3,AnW,Ato,ArN,ArD,Anv,Atp,ArM,Atq,Atr,Aqm,Aqn,Anw,Anx,Any,AqW,Ats,ADK]⟩,⟨[Ah8,FS,HD,Ii,Hv,AS,HG,Ao,AP,Ap,Ar,An,A2,Pe,WL,WR,Alz,Ah4,Wh],[21,Aws,Awt,Awu,-0x78202c911f70e7cb0b0c493bb713c451ab06acd,Awv,Aww,Awx,Awy,Awz,AwA,AwB,AwC,AwD,AwE,AwF,-0x76775389425e216b7948af544d6fbf51823523e,AwG,0xe5baf4824a270067630a705ff30d5c4f96237d7]⟩,⟨[Ah8,FS,Jb,Ii,AS,HG,HD,Ao,AP,Ap,Ar,An,A2,Pe,WL,WR,AlA,Ah4,Wh],[21,Aws,0x280ab985b525a29903aec313e7b141708e578ef,Awu,Awv,Aww,Awt,Awx,Awy,Awz,AwA,AwB,AwC,AwD,AwE,AwF,-0x4e6c9a038d387ed27599ec4065be7de0f3dd94f,AwG,0xe4121b7a6d143a07d146d6788969574f6d51f48]⟩,⟨[Ah8,FS,HD,Ii,AS,AlB,HG,Ao,AP,Ap,Ar,An,A2,Pe,WL,WR,Aic,Ah4,Wh],[21,Aws,Awt,Awu,Awv,0x76775389425e216b7948af544d6fbf51823523e,Aww,Awx,Awy,Awz,AwA,AwB,AwC,AwD,AwE,AwF,0x1a8d907dd12c65f91c399e769a4050028d188f,AwG,0x1d100c28cf1d07cdec3d835212448d5f271bc3c4]⟩,⟨[Agh,AK,AP,Ul,Fh,AA,KB,An,AB,A5,A2,Aq,GC,Jw,Gt,Nt,Fd,Ri],[1,Aok,AoE,AoF,AnT,Am2,AnT,Aqq,Am7,An8,AnV,AmW,AmY,AmZ,Am0,Am1,AnT,AEG]⟩]
theorem AIq:WidePrice73.allOkay73 18 AIp=true:=by decide +kernel
@[reducible] def AIr:_L:=[⟨[Agh,MX,AP,Ul,Fh,AA,KB,An,AB,A5,A2,AK,GC,Gc,Gt,NC,Fd,Ri],[1,AmW,AoE,AoF,AnT,Am2,AnT,Aqq,Am7,An8,AnV,Aok,AmY,AmZ,Am0,Am1,AnT,AEG]⟩,⟨[AlF,An,Bm,Ah,AP,HM,AA,FR,AB,AM,A2,Ar,Jw,IL,UB,AlG,Ai,MX],[1,0x1dc4b006f4bbe295e00989df710dadafa0a92367e,0xfd5f9df9982d3692d5c9dff7d7ef55a9a927a0b8,0x29a5a023c8074d8febc866e5f85b8109d8399ad7c,0x73ed25c87b017a61b420b46edb8893bff3a335aa,AFh,Am2,AFh,0xbdac268c14a7a22877f3368c553ffeac676c02e,0x80519d55582f572434f01a1cb236723699d25dd8,Ant,AmW,AmY,AmZ,Am0,Am1,0x4fbb7fba3a02dbd115160c449a5e325bb7fba8b2,0x117794f75cdd971166b9fa88babed9148be38af58]⟩,⟨[AlF,AG,Me,Ah,Af,EH,AA,Ao,Az,An,AB,FR,A2,Ar,Jw,IL,UB,AlG,MX],[15,0x11bd236f66220508118fabc5e3e3e2ad58a5daab2,0xa695165c66224f09622e92e0cae0d599abfdbc000,ArU,Apj,ArV,AoU,Apj,ArW,ArX,Aq5,ApD,AoV,AoW,AoX,Ao4,AoY,AoZ,AtW]⟩,⟨[AlF,Af,KO,Ah,Az,An,AA,Ao,FR,Me,AB,Ap,Ay,Ar,Jw,IL,Ww,AlH,MX],[5,AoF,Ap3,Ao5,AFj,AFk,Aos,AoF,Ao5,Ao5,Aoc,AoD,AFl,Aot,Aou,Aov,Aow,Aox,ArY]⟩,⟨[AlF,AT,HM,Ah,Az,BJ,FR,PD,An,Ai,A2,Ar,Jw,IL,AaH,AlH,AA,Op],[1,At1,Am7,Aw5,Aw6,Aw7,Am7,Aw8,Aw9,Axa,Ant,AmW,AmY,AmZ,Am0,Am1,Axb,0x37c9ec26d8a0ca0e1c3a6d58b7359c63336217d2]⟩,⟨[AlF,AT,HM,Ah,FR,Az,BJ,A2,PD,Ai,An,Ar,Jw,IL,Nt,AlH,AA,ZU],[1,At1,Am7,Aw5,Am7,Aw6,Aw7,Ant,Aw8,Axa,Aw9,AmW,AmY,AmZ,Am0,Am1,Axb,AFn]⟩,⟨[AlF,AT,HM,Ah,FR,Az,BJ,Ai,PD,An,A2,Ar,Jw,IL,Ww,AlH,AA,O1],[1,At1,Am7,Aw5,Am7,Aw6,Aw7,Axa,Aw8,Aw9,Ant,AmW,AmY,AmZ,Am0,Am1,Axb,AFn]⟩,⟨[AlF,Af,Ac,An,Cp,AA,Ao,Ah,AB,Ai,A2,Ar,G1,Pa,W2,AlJ,PL,Az,MX],[1,Aod,At3,AtX,Axd,Am2,Aod,AtY,Am7,AnL,Ant,AmW,0x82888c375281ccaf9fcdf7ec600ec0d2087bb26c,AmZ,Am0,Am1,AmY,AtZ,At0]⟩,⟨[AlF,Af,Ac,An,Cp,AA,Ao,Ah,AB,Ai,A2,Ar,Yo,G3,MX,AlL,PO,Az,Og],[1,Aod,At3,AtX,Axd,Am2,Aod,AtY,Am7,AnL,Ant,AmW,Am0,0x7b5840101d5cc9718c220507570dfda0e82eea26,At0,Am1,AmZ,AtZ,AmY]⟩,⟨[AlF,Ac,Ah,Af,Ku,AA,Ao,PL,Qr,AB,AO,A2,Ar,MX,Cp,AlO,PO,Av,Aaa],[1,-0x7fa9427dbb9800b16d7e5ddb8205b177003af390,At4,AFo,0x96d8d13427a11d9fff30d62b45e74d60f3fe8c52,Am2,AFo,AmY,0x10e4094ce6f4627d5a9d2d15192c3ccc7a940de80,Am7,AnL,Ant,AmW,0x221301b8da827c5bd00219ad52f3f109ceaf02ce8,0xc11d8202c2aa307310056c8e4ccc0aa9dfc1afc0,Am1,AmZ,0x13d737729317131be17f80c9e15b0f65040f36c00,Am0]⟩,⟨[AlF,Af,Ac,An,Ku,AA,Ao,Ah,AB,Ai,A2,Ar,MX,Cp,AlO,PO,PL,A5,Aaa],[1,Aod,At3,0x168561bbde9b2dfc78d1917176e5a665f8c567e00,0x69ce0dbc6a6ac1a70d8db348581c00950273bc92,Am2,Aod,At4,Am7,0x2ae2a494b841ae0975210a7958a9700f4b631200,0x6b478a6bbfc139c0b84fa6384d4eddb773de5b00,AmW,At0,Axd,Am1,AmZ,AmY,0x541c068868d0da92f06efa8ec4368a7136f28900,Am0]⟩,⟨[AlF,AlP,Ac,Az,AZ,MY,Lm,Ai,An,Fa,FR,Ar,PD,AlO,Og,FK,Aaa],[1,Am7,0x10291c187c9bc6034b28c7b41179263dcbf486bf0,0x265c4c3f26b7eac41bdd831eea02b5247fa406000,0xa505616ba2bb5f2ae3e7033a819b2ebf0abf4e00,AmZ,ArZ,0x2aabd9a78546c672b1c2a02a62a1a6d8ed14b6e00,Aqq,AoE,Aoc,AmW,Am2,Am1,AmY,Ao5,Am0]⟩,⟨[AlF,Ac,AK,Ci,Ah,Ku,AA,FK,An,AB,Ar,MX,Cp,AlO,PO,PL,AO,Aaa],[1,0x120081b91f83ea9cccc2457244b385e8c28a3f0,0xc5b1b33c04cfcbaed131fc2c8392b105f09af200,Ant,At4,0x56742be780d8fdf2620b9511f2bed8762dccc092,Am2,AnT,0x203252a653640fd6ce92a08ca9943a756318e5e00,Am7,AmW,0x11f9d865b0d0747068b8c966fe29d3cf1d228fde8,AnV,Am1,AmZ,AmY,AnL,Am0]⟩,⟨[AlF,Aj,Av,A2,FR,Ah,Af,AA,Ao,EH,MX,Lx,AB,Ar,As,IL,Xm,AlH,KU],[3,0x4acfcc270d326d8671d834d1151e37baabb45fb00,0xa9461273733887c021e1289e38889bd317a2fe600,Aor,AnL,0x6703900c618a8eb9d0d38549c6a0c963948694a00,AFJ,AnI,AFJ,0x2315b566580c55e9cea16b2a25219a5b5c5be9b00,0x35f1a4a9dedce8f6ac04f1e465a8d072f41c9c7b8,-0x30476080b0aa8c1cc4015b23933302aa77f06bf00,Aoq,Anz,AnB,AnC,Anu,AnD,0x12c0effbf496ccdce3d44c326d95a9f265e861ff4]⟩,⟨[AlF,AbX,AB,AN,TU,Ih,Lm,Ao,AK,Af,PD,Lx,A2,Ar,Jw,IL,NC,AlL,KX],[3,0x710d5e5a0fb3c42e83568a9f377901e45c15b0200,Aoq,0x2795014f09daa298e01fcfec4a3438ed52bd86c00,0x97d9634cba253019cfe1080669b0eaeb9e266ba00,0xa09ce4dae293574b283055570d83880c78f1b800,0xcc01337554754df04925d3de6afa26cea1d55af1,0x14a41d176a7845ff58ff7d1ba7233a61ef2818800,0x61aba680b13542bffe1b057946204310133fae000,0x90807c0e25db15f3f97270c572c9606009e1800,AnI,-0xa09ce4dae293574b283055570d83880c78f1b800,Aor,Anz,AnB,AnC,Anu,AnD,-0x169fbdb8b1d3d58764cae81ba92bb3a97090b0c]⟩,⟨[AlF,NX,HM,KX,Ai,Ab,An,Lm,PD,Lx,A2,Ar,Jw,IL,NC,AlL,Hw,Ah],[1,Aok,Am7,-0x367d63434c3cffa5a509c686674cd8d66dd9e504,AnL,-0x30562508250a13beee5e3ecf0509a01ba0fb55c00,0x46d8656827cbc5c354be3f5b6468c4a057611da00,0x2cc391e35d7e375b1fba4859010f7f4bd000458fb,Am2,At1,Ant,AmW,AmY,AmZ,Am0,Am1,ArR,0x51d61a7b0291b484d657f05ba166fb536b4809800]⟩,⟨[AlF,MX,Ai,AZ,Ag,Af,AA,Ao,BU,Iy,Lx,AW,Ar,Jw,IL,NC,AlL,AB,KX],[5,ArY,Axj,AoD,AFK,AoF,Aos,AoF,Atv,Ao5,At6,AFL,Aot,Aou,Aov,Aow,Aox,Aoc,Ap3]⟩,⟨[AlF,AB,Az,PD,FR,TG,An,Lm,Ai,Pl,Lx,Ar,Jw,IL,NC,AlL,AW,KX],[1,Att,0x2425eba738a3a1ad83e40f2c80eb7ef80399f3480,Am2,0x63c277d9ef3599cc390754e10e452da74d691d80,0x21674184d54094cbdba6542828b8297660efd8d00,0x1f538bce223bbf13e290a4f72d65532b6d2439000,0x217b83bd83770e86df7a82e9e6dd872e2eb8eafb,0x2875790f97327d5c19c92c37f98a70ac710aa4280,AwH,-0x46cc12fdc28922d2ff2e7e4d22e6c58f81425700,AmW,AmY,AmZ,Am0,Am1,Aok,0x2ef16ba281cccf586cd77f3cfd2ae7934f81853c]⟩,⟨[AlF,Ao,Lx,Af,Az,An,AA,Ah,AB,AlO,FR,Ap,Ay,Ar,As,Pa,Nk,MX,K0],[5,AoF,At6,AoF,AFj,AFk,Aos,Ao5,Aoc,Aox,Ao5,AoD,AFl,Aot,Aou,Aov,Aow,ArY,Ap3]⟩,⟨[AlF,Ah,Ao,FR,Af,Lx,AA,EH,AB,MX,Ab6,Av,A2,Ar,Jw,At,NL,AlJ,K3],[3,0x2ee7b6ef17a4bc94fb715dacf6ca1f9793bf4cdc0,AFM,AnL,AFM,-0x42fb538a73f7277e60776857d87a909922dd83dc0,AnI,0x35c9a8701b58f14b6b17785e6a69284a0749019c0,Aoq,0x5b598abd65761fb9e4f10c4cf037ec5049f6cc538,0x381bd91d49e5d224d562279ccfd6a9cc00c747c40,0x265a6d2f1c204814daa6cc305393ba4c6b2756ec0,Aor,Anz,AnB,AnC,Anu,AnD,0x966f67712f07f2c159945984af1e2fb1071d6094]⟩,⟨[AlF,Ah,Lx,N9,AB,Az,PD,Lm,AN,An,A2,Ar,Jw,At,NL,AlJ,Ac0,K3],[1,Aok,AnT,AoF,Am7,ArP,Am2,0x1974a3fb3fb5e80a4e7f0ea10ed08f3bf291168fb,AnL,0x3ca48970d72d4eaa6a01c5be1101d83da55491800,Ant,AmW,AmY,AmZ,Am0,Am1,AnT,-0x1cbed0b879dc95e48e10243bcef8ee169bf05104]⟩,⟨[AlF,A2,Lx,AN,Af,Ah,AA,Ao,MX,AB,An,Wd,Ar,Jw,At,NL,AlJ,Az,K3],[5,AoD,At6,ApD,AoF,0x6f0e0ee84416df5b96c9b74087408e6672a928000,Aos,AoF,ArY,Aoc,Axj,Ao5,Aot,Aou,Aov,Aow,Aox,0x3ca28bd7092563da1a96d18fc3cb6bea2f8c7a600,Ap3]⟩,⟨[AlF,HM,AP,Lx,Af,Ag,AA,Ao,Amc,MX,AN,A2,Ar,Jw,At,NL,AlJ,Av,K3],[1,Am7,0x53f522c5d96922dbf4f96b223fe28ff5dedb52c00,-0x3abed9c57c577ce5ee440fe996aac48b3391c6800,AFN,0x1b18ec226aadbc7fa1d04c1e475dfe7093cdd5400,Am2,AFN,ArS,0x674954c32286ea0ae888de5ced167775bde223de8,AnL,Ant,AmW,AmY,AmZ,Am0,Am1,0x6520ecea53ee783035b89464287a965dac024ba00,0x1320f7c1a986526152b71c70946a4a5d3f29399fc]⟩,⟨[AlF,Ao,Lx,Af,AB,Iy,Ah,AA,Az,MX,AZ,AW,Ar,Jw,At,NL,AlJ,Ai,K3],[5,AoF,At6,AoF,Aoc,Ao5,AFK,Aos,0x959f984e1a64db0ce3b069a22a3c6f755768bf600,ArY,AoD,AFL,Aot,Aou,Aov,Aow,Aox,Axj,Ap3]⟩,⟨[AlF,HM,PD,Lx,Ah,An,Lm,LH,Pl,AS,Az,FR,Ar,As,IL,Nt,AlH,K6],[3,0x153d38e5ba5c573f4c8df2b0bdaba1ab0d2d8080,AnI,0x5d0cc3ccb07220f9def58e8887cabf18fc6dc6e00,0x5859f3324a1e306a9aaf48ddd536dee1a7d8afd00,0x209a4430c6d0a3d94a0a13890240267a3eb4f0e80,0x573e7c565a0fb67b343ced5200819d621e1608af1,0x20ebaec56e1b92d03cd1a5e9f5dcfd0f950044700,ADU,0x9d0a7de869b28519d8f2c460a13317f880773a00,0x36575217298e0ce2229769bcaf435530a8c846800,0xc784efb3de6b3398720ea9c21c8a5b4e9ad23b00,Anz,AnB,AnC,Anu,AnD,-0x12e7d411dee593a039e61598c6c787e28b7149b0c]⟩,⟨[AlF,Lx,Kj,Adp,Ag,FI,Lm,PD,L4,Po,A5,A2,Ar,As,IL,Nt,AlH,K6],[1,AFO,0x4ac4364f5aa1b95a36f25aeca2e17df4f50fe7e00,0x212bfc460d3235b8865b0dd4faa8f672de79c2800,0x1a7ac81243c1676aba03b4f15a18d0c7aec505800,0x6f122a6110826b0108a44ceff26be36c0f5e14e00,0x335eeb917551745f14895121a37696a3414c3a8fb,Am2,Am7,AFO,An8,AnV,AmW,AmY,AmZ,Am0,Am1,-0xa16ec1d0aea56cc6a77c5b8fb99cc7e215d75b04]⟩,⟨[AlF,JQ,Kj,Ag,FR,AP,MX,AA,TS,Lx,Ap,Ay,Ar,As,IL,Nt,AlH,K6],[1,Ao3,0x4f7364c0187df17b0eade3c2ea7b5303958d92800,0x2f227477907cdb52a6bae48ed63fd57224deda00,AFP,0x2d1cdf66a2a5173d1e6761ffa845ba8d0eb60ba00,0x413f05f84255e1ba1aaea24caa3c4162ec4c295e8,Am2,0x3f1282a6a751e439f603c2a47a750b453db764400,-0x27b9b2600c3ef8bd8756f1e1753da981cac6c9400,Ant,0x7327503a73ddd9b26a6dd448b7ebdfd76787dca00,AmW,AmY,AmZ,Am0,Am1,0x9f2ecb871579f2a0908ed09b9e09741ece254dfc]⟩,⟨[AlF,JQ,Lx,Az,An,Ah,Lm,PD,I2,A5,A2,Ar,As,IL,Nt,AlH,Ac0,K6],[1,Ao3,AoE,At4,AFP,Aok,AFQ,Am2,Aok,An8,AnV,AmW,AmY,AmZ,Am0,Am1,Atw,Apg]⟩,⟨[AlF,Ami,Lx,AK,I2,Ah,AeP,Lm,Is,PD,A5,A2,Ar,As,IL,Nt,AlH,K6],[31,Axi,0x395312b7db7247bf04209ae48010987e3baa37ab00,0x21001564924e461f74916e254077591aa9dff56200,0x1c2556f5597c3d072d5ce4b78b08e8dbacf5fff100,0x397811ad069b0a62b84c3ace73bf41bab384633e00,Aq6,0x87d986fd1eed30af771e4e3a0189e833d04ae4dc65,0x2534e7a5a735597c7699455367917e869eb3320500,0x6521615c6e4fd5469e176641b117aefeef8462a83,0xcc81dc185d944815db4f079a2a0dd0ca2b7de2e00,0xf9662ba0d606007e8e925432a3acf2224186c9c00,0x4453f2086e56ce5bb2d5778be704b3d6ae41faf06,0x21fbc1822ab4ef18553f5e620df4da470d1aa84ec,0x2fe9550e21aca5609b5c84fdcf6654763baf6c566,0xd6c312f555c80e224f6bbd28f0fe4aea3d4b7a6,0xa354e7d2655147d8bbc79470bcf2fb03949474d0,-0x179946588afea4693abb49f4568f3ecc59d91f757c]⟩,⟨[AlF,Is,Lx,AK,Az,Lm,Wd,Us,An,A5,A2,Ar,As,IL,Nt,AlH,PD,K6],[3,AoF,-0x8d566e6ebe598b4ee0b3a1a393183ac53735e000,AFR,0x48690b15eee0f9d9a1d5e9325b66789491d75b200,0xf28e204d9ce8e5e8d81f3b455fd0c15d254d0af1,Aq6,Aoq,0x29d8baaae3166714a5f86ca813b93e243e5a12800,An6,AnU,Anz,AnB,AnC,Anu,AnD,AnI,-0x563c72296d95c1adaa306cb36ceaca43d3d0f30c]⟩,⟨[AlF,Amj,AK,Is,An,Lx,Lm,PD,Amc,A5,A2,Ar,As,IL,Nt,AlH,I2,K6],[3,Ap1,0xb676f4cc7a088034df81690cb11c1c672a1427200,0x475ea13636e4c3bbac153b959def3972afa6aef00,0x4bedb07344168d750fa5fe1a5b73ab9f89f741600,0x290de2c271eafa03e765bb2e0386bdaa219ba7300,0x72ef7557956fb3d03863de44cf6d8ec2bc72db0f1,AnI,ArP,An6,AnU,Anz,AnB,AnC,Anu,AnD,0x351f377384882b966a2abf40faee13b40c0124900,Aph]⟩,⟨[AlF,JQ,Ah,Ab,Lx,Lm,An,PD,I2,Ai,A2,Ar,As,IL,Nt,AlH,Hw,K6],[1,Ao3,0x510825e6abfeb136cda023494ca45bfd6cb8bce00,-0x2f883073ce771070e5a671bcb04700c5a26c09200,AoE,AFQ,0x4e15fe9f32f6e381a33475005f405ea64a6acf400,Am2,Aok,AnL,Ant,AmW,AmY,AmZ,Am0,Am1,Atw,Apg]⟩]
theorem AIs:WidePrice73.allOkay73 18 AIr=true:=by decide +kernel
@[reducible] def AIt:_L:=[⟨[AlF,JR,PD,AK,LH,Lm,AI,AX,Lx,A5,A2,Ar,As,IL,Nt,AlH,K6],[9,AFS,AFT,0x246cf035d1bc99dad8ff60ffc0ff30d02db928dc00,AFU,AFV,0x141df16bf38d23096b2ad78ad5fc03beef74e6800,0x5a28623fc4c5e57eb73149d3e5a229094846b7800,0x11a874ea1e35970cef4b16f4cfb5e741a88d663400,AFW,AFX,AFY,AFZ,AF0,Axh,AF1,AF2]⟩,⟨[AlF,AK,PD,Ami,Lx,AX,Lm,An,Po,A5,A2,Ar,As,IL,Nt,AlH,Wd,K6],[9,0x1dc90947612b94680bba0917a1a16e59ac39044a00,AFT,AFS,Atu,0xc466d126cdd63cab8b86c855db7e5071604900a00,AFV,0x56207d7b15833423692aa6f71fe023a9288d62a00,AFR,AFW,AFX,AFY,AFZ,AF0,Axh,AF1,AFU,AF2]⟩,⟨[AlF,Amj,PD,LH,Lm,AP,AX,AK,A5,A2,Ar,As,IL,Nt,AlH,Lx,K6],[3,Ap1,AnI,0x236a24f7adb01d0ef171d4d5fc9eb7cd5d5618600,0x4f85505fe7bf96c146f2096ed2ced6f55f1cc2af1,0xa0ef8b5f9c69184b5956bc56afe01df77ba73400,0x2167c8fc94d97d0124423c88703563a2eaab0e400,0xc59f54065c856510c1d929407e505a4b7119ab000,An6,AnU,Anz,AnB,AnC,Anu,AnD,0x5e2d1a35f673259a51907a6efe74d15e2d9ccbc00,Aph]⟩,⟨[AlF,JJ,Av,Az,Lx,LH,Lm,JB,PD,A5,A2,Ar,As,IL,Nt,AlH,Ah,K6],[1,Am7,AF3,AF4,AF5,AF6,AF7,AnV,Am2,An8,AnV,AmW,AmY,AmZ,Am0,Am1,AF8,AF9]⟩,⟨[AlF,JJ,Az,PD,JB,Lx,Lm,Av,LH,A5,A2,Ar,As,IL,Nt,AlH,Ah,K6],[1,Am7,AF4,Am2,AnV,AF5,AF7,AF3,AF6,An8,AnV,AmW,AmY,AmZ,Am0,Am1,AF8,AF9]⟩,⟨[AlF,HM,Av,LH,Ah,Lx,Lm,Az,PD,AS,FR,A2,Ar,Jw,IL,Xg,AlH,O1],[3,Aoq,AGa,AGb,AGc,AGd,AGe,AGf,AnI,AGg,AnL,Aor,Anz,AnB,AnC,Anu,AnD,AGh]⟩,⟨[AlF,O4,HM,LH,A2,Av,FR,Lm,Ah,PD,AS,Az,Lx,Ar,Jw,IL,Ww,AlH],[3,AGh,Aoq,AGb,Aor,AGa,AnL,AGe,AGc,AnI,AGg,AGf,AGd,Anz,AnB,AnC,Anu,AnD]⟩,⟨[AlF,An,Lx,Az,Ba,EH,LH,Ao,Ah,Af,AB,FR,A2,Ar,Jw,IL,Nk,Amk,Lo],[3,Axk,Axl,Axm,-0x9c96c84d0de6f7a72655c79f85d21738288aeb57,Axn,Ap3,Aq7,Axo,Aq7,Aoq,AnL,Aor,Anz,AnB,AnC,Anu,AnD,-0xd95eeb3a00e0786008e308778fbe200c99b8054f]⟩,⟨[AlF,An,Bj,Az,EH,LH,Lx,Ao,Ah,Af,AB,FR,A2,Ar,Jw,IL,Nk,Amk,Lq],[3,Axk,Am2,Axm,Axn,Ap3,Axl,Aq7,Axo,Aq7,Aoq,AnL,Aor,Anz,AnB,AnC,Anu,AnD,-0xa52ca875a6e8d07da6c67097b878184f36df0c32]⟩,⟨[AlF,An,Lx,Az,EH,OL,LH,Ao,Ah,Af,AB,FR,A2,Ar,Jw,IL,Nk,Amk,OJ],[3,Axk,Axl,Axm,Axn,AnI,Ap3,Aq7,Axo,Aq7,Aoq,AnL,Aor,Anz,AnB,AnC,Anu,AnD,0x3cc822ecf2f980b8e28d40d809ec08d4712d19f8]⟩]
theorem AIu:WidePrice73.allOkay73 18 AIt=true:=by decide +kernel
@[reducible] def AIv:_L:=[⟨[Ag3,Ac,An,Af,EH,OP,AA,Bn,AP,FR,AB,Ap,Av,Ar,Ag9,Aha,Ahb,Ahc,Ahd,MJ],[3,AsY,ArB,Aqd,AqI,Avf,AnH,ArA,AoO,Aop,Anr,AnA,ArC,Ani,0x63b5d43fc07a442bf8d64d3a6742,Ann,Ank,Anl,Anj,AqJ]⟩,⟨[Ag3,Ac,An,Af,EH,OP,AA,Bn,AP,FR,AB,Ap,Av,Ar,Ahg,Ahh,MJ,Ahi,Ahj,Yc],[3,AsY,ArB,Aqd,AqI,Avf,AnH,ArA,AoO,Aop,Anr,AnA,ArC,Ani,Ank,0x4caf18434d8ce39033099932ff58,AqJ,Anl,Ann,Anj]⟩,⟨[Ag3,Ac,An,Af,EH,Ahm,AA,Bn,AP,FR,AB,Ap,Av,Ar,MJ,OP,Ahn,Ahj,Ahd,Aho],[3,AsY,ArB,Aqd,AqI,0x81ca6970bff7011b75f3e7aca9a,AnH,ArA,AoO,Aop,Anr,AnA,ArC,Ani,AqJ,Avf,Anl,Ann,Anj,Ank]⟩,⟨[Ag3,Pl,Ac,Ag,Ahw,Ahd,Ahm,AA,Bn,AP,AB,FR,Ahx,Ar,MJ,GK,Ahn,Ahj,Ahy,Aho],[25,Aop,0x19803fd55fe4453568eb96dc83dc10,0x311d97033730f43ee1ca31895a3800,0x88b5259d81d27d10175c6b7d2e4000,Az2,0x4243948851fd1814ed52660a37efae,AzZ,Az0,0x28d454d3714e502ed562ec66d93c00,Au6,0x63f8527ff81926db4ede2ca63ec00,0x5ad07e0da822f99f2fba1a4d71cc00,Az1,0x101f1fd31e431efba55dc776ce10e99,0x477a5562c0aa07bee6252723c91600,Az5,Az3,0x2d876dccfdf172d08b723fbc0f600,Az4]⟩,⟨[Ag3,Pl,Ac,Ahd,Ahw,Ahm,AA,Bn,Ahx,Ah,Iy,AP,Ar,MJ,GK,Ahn,Ahj,J5,AO,Aho],[1,Anq,AA7,AmT,AA8,AA9,Am4,Am5,AsX,AoJ,Aof,ABa,AmS,ABb,ABc,AmV,AmX,AqB,As0,AmU]⟩,⟨[Ag3,Pl,Ac,Ahd,Ahw,Ahm,AA,Bn,Ahx,Ah,AO,AP,Ar,MJ,GK,Ahn,Ahj,AhB,J5,Aho],[1,Anq,AA7,AmT,AA8,AA9,Am4,Am5,AsX,AoJ,As0,ABa,AmS,ABb,ABc,AmV,AmX,Aof,AqB,AmU]⟩,⟨[Ag3,Ac,An,Af,EH,OP,AA,Bn,AP,FR,AB,Ap,Av,Ar,AQ,MJ,Ahj,Aho,Ahd,AhF],[3,0x11892403cad7e366ec8e8717728c0,0x120a93323e67203540a3ff1f96af0,0x177bb060e6e3bf724cb75a60a8888,0x140c70eed8b03d53ec4f1e3cb4998,0xa02b9f54f6084798bd216977d166,AnH,0x106541ee85079a81ca6dffdf49378,0x570248a21f8bf5e4527e8fefa46a8,Aop,Anr,AnA,0x7a0d95eb6144aa9b09e2cb12d220,Ani,0x36145699a55195cb7125a087f158,0x1a63de5b8835b496bfbe81eac3ab3,Ann,Ank,Anj,Anl]⟩,⟨[Ag3,Af,Ac,Ag,Cp,AP,Bn,PC,AB,Ai,A2,Ar,AhQ,AhP,Ahl,AF,Ahf,GK,Al,Ob],[3,Anp,AoK,0x8bbb749b9c240e6e93f5459db528,0xc7f26141c8adc45f3a42d1ffb63c,0x3e66961d5233b5e031adc0aa77928,Aoh,AnH,Anr,0x17ba007f324d21e719e2c70ecf928,AnA,Ani,Ank,Anl,Ann,0x10a5e2c2dfadca26bc7760ed016d8,Anj,ABh,0x1bfcf7ee67ad5960d7e3294dabed8,0xa2200581ef0928e2ed6d9a1c64501]⟩,⟨[Ah8,Ac,An,Af,Av,Aih,Aq,Ao,AP,FS,Ar,Ap,Ay,Aii,Aam,Aij,Aik,Ada,Ah4,Ail],[5,AvE,As8,Ap0,As7,AvF,Aqf,Ap0,As6,As9,ArE,Ata,Atb,0x1331818da49b61dbf949eb1f272e8a3c322f39,Aqh,Aqi,Aqg,Atc,Aqj,0x3254986f9f9fc13b42dbac6cf54a8e2cc9a972]⟩,⟨[Ah8,Af,Ac,Ag,An,Aim,Aq,Ao,HN,AP,Ar,Ai,A2,Aii,Aam,Aij,Aik,Ada,Ah4,Ail],[1,AoQ,Aqk,ArG,AvG,Aql,An3,AoQ,Am6,ArF,Apf,AnG,Ans,0xccbb3499869064d6eaeb76cfb7c1f64257d27,Anf,Ang,Ane,AvH,Am6,0x15950f925a77b67ffc7d3842212d8055aab6a8]⟩,⟨[Ah8,Ac,An,Af,Av,Aih,Aq,Ao,AP,FS,Ar,Ap,Ay,Ain,Aio,Ada,Aip,Aiq,Ah4,Ail],[5,AvE,As8,Ap0,As7,AvF,Aqf,Ap0,As6,As9,ArE,Ata,Atb,Aqi,0xaf159867b9fcb92bbb89dc7f7af2b532d60cf,Atc,Aqh,Aqg,Aqj,0x40e69ef62e70ddd2eb3178a1ca294bbbc12b73]⟩,⟨[Ah8,Af,Ac,Ag,An,Aim,Aq,Ao,HN,AP,Ar,Ai,A2,Ain,Aio,Ada,Aip,Aiq,Ah4,Ail],[1,AoQ,Aqk,ArG,AvG,Aql,An3,AoQ,Am6,ArF,Apf,AnG,Ans,Ang,0xb2544e1c369e83ec8c4db285862a60257ba45,AvH,Anf,Ane,Am6,0xf8a1119992463167aee724c581a6f4d5a5cf3]⟩,⟨[Ah8,Ac,An,Af,Av,Air,Aq,Ao,AP,FS,Ar,Ap,Ay,Ada,Aih,Aip,Aik,Ais,Ah4,Ail],[5,AvE,As8,Ap0,As7,0xaf14945695393027bd0649d39556464db9816,Aqf,Ap0,As6,As9,ArE,Ata,Atb,Atc,AvF,Aqh,Aqg,Aqi,Aqj,0x4f7884fa98a9894a13b6d28122547b6e151c02]⟩,⟨[Ah8,Af,Ac,Ag,An,Air,Aq,Ao,HN,AP,Ar,Ai,A2,Ada,Aim,Aip,Aik,Ais,Ah4,Ail],[1,AoQ,Aqk,ArG,AvG,0xb2541a18c8ddceebbfccfb96583e49f7a9220,An3,AoQ,Am6,ArF,Apf,AnG,Ans,AvH,Aql,Anf,Ane,Ang,Am6,0x97f0c206a18f90cdfcf9578a949db7f4fb2f4]⟩,⟨[Ah8,Ac,An,Af,AF,Aih,Aq,Ao,AP,FS,Ar,Ap,Ay,AQ,Ada,Aip,Aik,Ais,Ah4,Ail],[3,0x1c89416889d6de95c35f8246e172c5b3d49aa8,0x42003a2a15a23054b3407d3a2ae00ee39cbed0,ACh,0xb51079887666576c050b301bfa637810ed080,0x4f35eb8c8259e0c3e6dd9679a84f476983984,Aoj,ACh,0x5f735ec2ba7d4bc83b6683c182fcfbb62de2f0,0x13cd7acf2e18d9d7986f4ac4d82248cd2e8f90,AnW,AnY,0x539ee6de8bec88fb27a7322d5fb6115e19be8,0x20741d7d1de7e6932ef0df7325af5a125f8fd8,0x51329d8b1cb922fc27c293c960da7502b7217,Anx,Anw,Any,Anv,0xedada5fb937cc8b652fb6dc3565b679e0488c]⟩,⟨[Ah8,HN,Ac,An,AK,Aim,Aq,Ao,Af,AP,Ar,Ah4,A2,Ait,Abe,Aiu,Aiv,Ais,AO,Ail],[1,Am6,Aqk,0x30278d2dfd58c9b25b0efb72915879ed31488,0x16f247c1c02a58b3a964bc729741f87c37fe70,Aql,AoR,AoQ,AoQ,ArF,Apf,Am6,Ans,Anf,AoS,Ane,Aql,Ang,AnG,ACi]⟩,⟨[Ah8,Af,Ac,Ag,FC,Aim,Aq,Ao,An,AP,Ar,Ai,A2,Ait,Abe,Aiu,Aiv,Ais,Ah4,Ail],[1,Aqe,Aqk,ACl,Am6,Aql,AoR,Aqe,0x12104b74476bc82308eb5a2c896f7465f3ab84,AqT,AnS,AnG,Ans,Anf,AoS,Ane,Aql,Ang,Am6,ACi]⟩,⟨[Ah8,Ac,An,Af,Av,Aih,FS,Ao,AP,Abe,Ar,Ap,Ay,AiA,AQ,Aip,Aik,Yz,Ah4,Ail],[3,0x2e07d36161f6462784740ed6ddb0baf96f1b98,0x27c25f34d17314fa11a1aa6230831efb34fd68,ACm,0x2698efb5e5a11f90a32685f4738c6b717f2248,ACn,0x2e0b55c47247f5323a0e1d9cd27f38b59650f8,ACm,0x7fdec4184f65693dddc93027b9f1a9632154c8,Aoj,AnW,AnY,0x53f37f4db54c1a9f9756ebaac51230cf18e020,Any,0x8b82788ffc91d8c8e330ceebaac656c1e00,Anx,Anw,0x14c218ec5cb2bdab51efa765076626c6def9672,Anv,0x1753a441ac892c29b25c90004a62512d037a066]⟩,⟨[Ah8,Af,Ac,Aco,An,Aim,AP,Ao,Abe,Ar,Al,A2,AiA,AF,Aip,Aik,Yz,Ai,Ail],[3,As2,0xf559a26741d391fc78fe9329abae477940148,Anv,0x2a001e0d6fe81318ffe4a5b59dfdcd02a9ce98,ACn,0x6b1f90542972a3674d7f780007d1b509029d3c,As2,Aoj,AnW,0x14c7ebebaef28ef41cd7eb34a0daa0bf8ad58c,AnY,Any,0x20f8b03b154dd44437b554049f2b30eebc0980,Anx,Anw,0x11e1638ed6666472983a43dda11f1aaab26eefa,0x2e5780e3dbd4728a1453ae7a688186a555050,0x119239869ff079b83ef1c8f17dd438f4aa65176]⟩,⟨[AlF,Ac,Az,Af,EH,OP,AA,Ao,Ah,An,AB,FR,A2,Ar,AlI,Pa,W2,AlJ,AbE,MX],[15,At2,ArW,Apj,ArV,Axc,AoU,Apj,ArU,ArX,Aq5,ApD,AoV,AoW,0x1933b668a1c5ac7481e0981523b5582b439ff4454,Ao4,AoY,AoZ,AoX,AtW]⟩,⟨[AlF,Ac,Az,Af,EH,OP,AA,Ao,Ah,An,AB,FR,A2,Ar,Yo,AlK,MX,AlL,AlM,Og],[15,At2,ArW,Apj,ArV,Axc,AoU,Apj,ArU,ArX,Aq5,ApD,AoV,AoW,AoY,0x12766f03dff2f96a4f6f645e6b44a12d3557f883a,AtW,AoZ,Ao4,AoX]⟩,⟨[AlF,Ac,Az,Af,EH,AlN,AA,Ao,Ah,An,AB,FR,A2,Ar,MX,OP,AlO,AlM,AbE,Aaa],[15,At2,ArW,Apj,ArV,0x204dfd56830121c78c457bb5c41c3f20df87dc8e,AoU,Apj,ArU,ArX,Aq5,ApD,AoV,AoW,AtW,Axc,AoZ,Ao4,AoX,AoY]⟩,⟨[AlF,Af,Ac,An,Cp,Ah,Ao,PD,AB,Ai,A2,Ar,AlX,AlW,PO,AlY,PL,GK,Az,I3],[1,Aod,At3,AtX,0x92c635a779100a11a731a2d90f17fa5128aead32,AtY,Aod,Am2,Am7,AnL,Ant,AmW,Am0,Am1,AmZ,0x5df7e980f885d9d5c40e1ba890a7b0f77da82764,AmY,Anu,AtZ,Axg]⟩,⟨[AlF,A3,C6,An,AlW,AH,Az,Ah,AB,A1,A2,Ar,OR,Ba,AF,PO,AlX,GK,I3],[1,Axf,AmY,AFF,Am1,Axe,AFG,AFH,Am7,An8,Ant,AmW,AmW,-0x343242c459f7a7e2621c97dfd74607bd62d8f91d,AFI,AmZ,Am0,Anu,Axg]⟩,⟨[AlF,A3,C6,An,Bj,AlW,Az,Ah,AB,A1,A2,Ar,OR,AH,AF,PO,AlX,GK,Lq],[3,0x1523198004a858ebbdbf8d8c2d9e7d6d8064ff490,AnB,0x53af0b32180e94b3ad46ae59f2055680a6c025b04,Am2,AnD,0x1320ed78cc3ba7bbebd0bb15b33a7e190972cf828,0x53e2a293954ee6fde502ca3413664b4a8b13c51d8,Aoq,An6,Aor,Anz,Anz,0x1b00c295af45dfeb3323682b670d48dd23cf5e8,0x1c191f8a06914ef659850d2f05f2ffa51347ee714,AnC,Anu,Axh,-0x47d4bc8927941b4b404f11b54ee55c28501ee342]⟩,⟨[AlF,A3,C6,An,OL,AlW,Az,Ah,AB,A1,A2,Ar,OR,AH,AF,PO,AlX,GK,PD],[1,Axf,AmY,AFF,Axg,Am1,AFG,AFH,Am7,An8,Ant,AmW,AmW,Axe,AFI,AmZ,Am0,Anu,0xada98552ec9117dd6a35f58ca8ce670d1dbafa8]⟩]
theorem AIw:WidePrice73.allOkay73 19 AIv=true:=by decide +kernel
@[reducible] def AIx:_L:=[⟨[Ag3,Pl,Ac,Ahd,Ahw,Ahm,AA,Bn,Ahx,Ah,AB,AhC,AP,Ar,MJ,GK,Ahn,Ahj,AhD,AO,Aho],[1,AqC,ABd,AmT,0x3c882cde875e69eba90ad38f34600,0x217b3c1e5dc4b212edc1994d5ecde,Am4,Am5,ABe,AoJ,Arx,As1,0x3fd70dce827591cf2d70982219f80,AmS,0x815fed50e54ea9313c831d0f15a81,0x24d17a1acd8f88e61c5cf62a88800,AmV,AmX,As1,ABf,AmU]⟩,⟨[Ag3,Ac,An,Af,EH,OP,FR,Bn,AP,PC,AB,Ap,Av,Ar,AhI,Aha,Ahj,AhJ,Ahd,ZJ,Ob],[3,AsY,ArB,Aqd,AqI,0xa46093a5541f896377eaf149b514,Aop,ArA,AoO,AnH,Anr,AnA,ArC,Ani,Ank,0x2391cd9c748e3afbc257e0b60128,0x3807600c3fec991e7f1f2e099b80,Anl,Anj,ABh,0xc34da395d267880e99f7cbeb8b061]⟩,⟨[Ag3,PC,Ac,Cp,Av,AhK,Af,Bn,Ap,AP,An,Ay,Ar,AhL,AB,Ahl,AhM,AhN,AhO,Vv,Ob],[1,Am4,ABi,ABj,ABk,ABl,ABm,ABn,AnK,AqL,ABo,ABp,AmS,AmU,Anq,0xfa2dd5783a100789aa29bd539ac,AmT,0xee587360ddd463ad08513bffa8c,AmV,ABq,ABr]⟩,⟨[Ag3,PC,Ac,Cp,Av,AhK,Af,Bn,Ap,AP,An,Ay,Ar,Ahl,AhP,AhM,AB,AhI,AhN,Vv,Ob],[1,Am4,ABi,ABj,ABk,ABl,ABm,ABn,AnK,AqL,ABo,ABp,AmS,0x3add820220c90f8c51eb5e03a5e,AmV,AmT,Anq,AmU,0x1ada8c6d6f71b5baa608f9b4f9da,ABq,ABr]⟩,⟨[AlF,Ac,Az,Af,EH,OP,An,Ao,Ah,PD,AB,FR,A2,Ar,AlR,Pa,AlM,AlS,AbE,ZJ,I3],[15,At2,ArW,Apj,ArV,0x286d8541c5eb060068ce085307cdfe1271cfbf5ee,ArX,Apj,ArU,AoU,Aq5,ApD,AoV,AoW,AoY,0x913e22252968737bc23466a6ebb46b19e865e124,0xe1af470e6ff13204cf8f9ef58b84d879721186a2,AoZ,AoX,Aty,0xa907bd9b5443df28b4631e35abe14a0af9d1b894b]⟩,⟨[AlF,PD,Ac,Cp,VU,AhK,Af,Ao,Az,Ah,An,A2,Ar,UP,AB,PO,AlT,AlU,AlV,Vv,I3],[21,AFp,AFq,AFr,AFs,AFt,At5,At5,AFu,AFv,AFw,AFx,AFy,AFz,AFA,0x10735099fcea14c65bd6b1e0d4950cba79c9f9762,AFB,0x1001756753b429b4e41da83675d98f959e2079380,AFC,AFD,AFE]⟩,⟨[AlF,PD,Ac,Cp,VU,AhK,Af,Ao,Az,Ah,An,A2,Ar,PO,AlW,AlT,AB,AlR,AlU,Vv,I3],[21,AFp,AFq,AFr,AFs,AFt,At5,At5,AFu,AFv,AFw,AFx,AFy,0x453286147f397d5e43ef0c7308f658d42044b068,AFC,AFB,AFA,AFz,0x1c219da008aaa6a55bb5695019df36c2d5e627a7a,AFD,AFE]⟩]
theorem AIy:WidePrice73.allOkay73 20 AIx=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.Pay73J10
open ProximityPrize.SubmissionBinaryLower.Pay73J10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4 → q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f14 → w14
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f15 → w15
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f16 → w16
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f17 → w17
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f18 → w18
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f19 → w19
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f20 → w20
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G1024Pay73Mainx222a0n0:Rules53 .g 1024 ⟨157342055800228050187422318592,157342055800228050187422318592,-302225529968836953971723091968,-13062379834254186821135335824,242846172718786688900708041104,-229783792884532502079572705280,-13062379834254186821135335824,0,10577876933961377272133276743,-5614472067418659020800000,11667518102208095012941873152,17383253126266684910900391936,-131211549104811292095439555412,0,13129607050469806478058302328,8529079978857113355537686198,5900654049915956050569720834⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have d:=h.q.hv.1
  have u0:=h.q.hv.2
  have u2:=h.q.hr
  have u3:=h.limit
  have u4:=h.q.he.1
  have u5:=hz.hw
  have u8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,v0,d1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩;exact w14 AHQ 0 J re ezr t m h.q.hi h.pay.pos h.pay.pole.1 un n v0 d1;rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfK 25 h.so u5 az o h.b0 d u0 u4 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w15 AHS 2 J u8 u5 u2 ezr av t erz h0 d u0 x y n m;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;exact w15 AHS 3 J o u5 u0 az d t l0 erz ezr av x y n m;exact w15 AHS 4 J o u3 ez u2 u0 t h0 j ut x y n d m;rcases h.zero67plus with l|l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l h0;exact w15 AHS 5 J k0 ez ezr u0 t u5 d h.pay.pole.1 ut x y n l m;rcases step53 a (343) with s|s;rcases step53 r (170) with e0|e0;exact w15 AHS 6 J l erz u0 t u5 u4 e0 j ut x y n u3 m;exact w15 AHS 7 J l erz s t d u4 u0 j ut x y n e0 m;exact w15 AHS 8 J erz u8 ez u4 d t s j ut x y n u3 m;exact w15 AHS 9 J l u2 u0 t ezr u3 l0 j ut x y n d m;exact w15 AHS 10 J l u0 u2 d t q0 u4 j ut x y n erz m;exact w15 AHS 11 J l u0 u3 u2 t u4 erz ezr ut x y n d m;exact w15 AHS 12 J l u2 u3 erz u0 t u4 d ut x y n ezr m;rcases h.zero67 with l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 0 h0 l;exact w15 AHS 13 J k0 u4 ez u3 t d l erz j ut x y n m;exact w15 AHS 14 J u3 l0 u2 erz t d u4 ez j ut x y n m;exact w15 AHS 15 J k0 l erz t j u0 u4 d ut x y n u2 m;exact w15 AHS 16 J l erz u4 d t u3 ez j ut x y n u2 m;exact w15 AHS 17 J l erz u3 u4 t j u0 d ut x y n u2 m;exact w15 AHS 18 J k0 u0 ez d t erz q0 j ut x y n u2 m;rcases h.zero67 with l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l h0;exact w15 AHS 19 J k0 d u4 t u0 l erz j ut x y n u3 m;exact w15 AHS 20 J l0 u0 l u4 t u2 ezr d ut x y n u3 m;exact w15 AHS 21 J k0 l u4 u2 t erz u0 u5 j ut x y n m;exact w15 AHS 22 J l u2 d u0 t erz u3 u5 j ut x y n m;exact w15 AHS 23 J l u2 u3 d t erz u0 u5 j ut x y n m;rcases h.zero67 with l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l h0;exact w15 AHS 24 J k0 d u4 t u0 l erz j ut x y n u3 m;exact w15 AHS 25 J u3 l0 u4 l u2 t ezr u0 d ut x y n m;exact w15 AHS 26 J k0 l u5 u2 t erz u0 j ut x y n u4 m;exact w15 AHS 27 J l u0 u5 u2 t erz u3 j ut x y n d m;exact w15 AHS 28 J l u5 u3 u2 t erz u0 j ut x y n d m;rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 10 h.so u5 az o h.b0 d u0 u4 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w15 AHS 29 J u8 u5 u2 ezr av t erz h0 d u0 x y n m;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩;exact w15 AHS 30 J h0 u5 ez az u2 t d u0 o x y n ezr m;exact w15 AHS 31 J o u3 ez u2 u0 t h0 j ut x y n d m;exact w15 AHU 0 J k0 erz d u0 t u5 u3 j ut x y n o m;exact w15 AHU 1 J k0 ezr ez o t u2 u0 d ut x y n u3 m;exact w15 AHU 2 J k0 u0 ez d t erz q0 j ut x y n u2 m;exact w15 AHU 3 J k0 o ez d t u2 u0 j ut x y n u3 m;exact w15 AHU 4 J k0 o ez d t u2 u0 j ut x y n u3 m;rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 11 h.so u5 az o h.b0 d u0 u4 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w15 AHU 5 J u8 u5 u2 ezr av t erz h0 d u0 x y n m;exact w15 AHU 6 J o u2 ez az u5 t d u0 ut x y n ezr m;exact w14 AHQ 1 J ez kwz t h.q.hi h.pay.pos uv ut x y n h.q.he.2 m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hv.1
  have d:=h.q.hv.2
  have u3:=h.pay.floor
  have u4:=h.q.hK
  have u6:=h.q.hc
  have u8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨c0,m⟩|⟨c0,m⟩|⟨c0,m,v0⟩|⟨c0,m,v0⟩|⟨c0,m⟩;rcases h.fix with o|⟨o,d0,f0⟩;rcases hf with j|j;rcases step53 p (40909) with l|l;rcases step53 w (-10246) with s|s;exact q7 AfI 13 y h.q.ha u3 l ie d u4 s;rcases splitMultiple53 hb0 (by decide) (-49) with e0|e0;exact w16 AH0 0 J cm u3 n u4 ie j av y s uk ut t x m e0;exact w16 AH0 1 J y j n u4 u3 u6 av d e0 o ut t x m hg;rcases h.bucket hg with s|⟨s,n0⟩|⟨s,n0⟩|⟨s,n0⟩;rcases step53 w (-10246) with e0|e0;rcases step53 p (40913) with g0|g0;rcases step53 r (2047) with i0|i0;exact q8 AfM 12 u4 i0 lf d y e0 uk g0 o;exact w16 AH0 2 J h.q.ha cm u3 n ie s av i0 y uk ut t x m g0;rcases step53 w (-10247) with i0|i0;rcases step53 p (40920) with m0|m0;rcases splitMultiple53 hb0 (by decide) (-49) with o0|o0;exact w16 AH0 3 J m0 d u4 uk n s y u3 cm av ut t x m o0;exact q8 AHM 4 y lf ut d o0 i0 o m0;rcases step53 w (-10248) with o0|o0;rcases splitMultiple53 hb0 (by decide) (-49) with s0|s0;exact w16 AH0 4 J lf y o n ie s av u3 cm uk ut t x m s0;exact w15 AHU 7 J y j n lf ut d u6 s0 hg o0 o t x m;rcases h.vCases with s0|⟨s0,n2,o2,p2,r2,s2⟩;rcases splitMultiple53 hb0 (by decide) (-49) with t0|t0;exact w15 AHU 8 J m0 o0 u4 s0 n s d cm uk ut t x m t0;exact w15 AHU 9 J y j n lf ut d u6 t0 hg i0 o t x m;exact w15 AHU 10 J j n lf cm d u4 s0 i0 uv o t x m s;rcases h.vCases with m0|⟨m0,x1,e2,f2,z1,g2⟩;rcases splitMultiple53 hb0 (by decide) (-49) with o0|o0;exact w15 AHU 11 J g0 i0 u4 m0 n s d cm uk ut t x m o0;exact w15 AHU 12 J y j n lf ut d u6 o0 hg e0 o t x m;exact w15 AHU 13 J u4 n lf j d s m0 e0 uv o t x m cm;rcases h.vCases with g0|⟨g0,u0,b1,i1,a2,t2⟩;rcases splitMultiple53 hb0 (by decide) (-49) with i0|i0;exact w15 AHU 14 J l d g0 u4 n s e0 cm uk ut t x m i0;exact w15 AHU 15 J j n i0 g0 u6 d hg o ut t x m l;exact w16 AH0 5 J u0 j n o u3 u6 g0 d hg uk ut t x m lf;exact w16 AH0 6 J y n0 n u4 ie j u3 av s o ut t x m lf;exact w16 AH0 7 J y n0 n u4 ie j u3 av s o ut t x m lf;exact w16 AH0 8 J y n u4 ie n0 j u3 av s o ut t x m lf;exact w16 AH0 9 J c0 j n h.so h.q.ha u6 h.b0 h.q.hi av u8 h.pay.pole.1 un t x m hg;rcases hf with j|j;exact w16 AH0 10 J n j f0 uk y u3 u6 d u8 av t x m um hg;exact w16 AH0 11 J n j h.so c0 y o u6 h.b0 av h.q.hi u8 un t x m hg;rcases hf with o|o;exact w15 AHU 16 J c0 d h.q.hi u6 n o u8 uv ut t x m hg;exact w16 AH0 12 J h.so c0 n y h.q.hi u6 h.b0 av o u8 h.pay.pole.1 un t x m hg;exact w15 AHU 17 J u8 ie n her gr cm h.q.hi uv ut t x v0 c0;exact w16 AH0 13 J hw u3 ie av n her gr ut cm uv t x v0 y c0;exact w16 AH0 14 J hw u3 ie av n her gr uv cm ut t x m y c0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have x:=h.q.hi
  have d:=h.q.hc
  have u0:=h.pay.pole.1
  have u1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o|o;exact w17 AIa 5 J hk x h.so h.q.ha o d h.b0 m av n u0 un wax0 hX wax1 lmu hg;exact w16 AH0 15 J hk u1 x o d m n uv ut wax0 hX wax1 lmu hg
   ·rcases nu with o|o;exact w17 AIa 6 J hk x h.so h.q.ha o d h.b0 m av n u0 un wax3 wax0 hg xmu wax1;exact w16 AH0 16 J hk u1 x o d m n uv ut wax3 wax0 hg xmu wax1
   ·rcases nu with o|o;exact w17 AIa 7 J hk x h.so h.q.ha wax0 d h.b0 m av n u0 un hg o xmu lmu wax3;exact w16 AH0 17 J hk u1 x wax0 d m n uv ut hg o xmu lmu wax3
   ·rcases nu with o|o
    ·exact w17 AIa 8 J hk x h.so rv o d h.b0 m av n u0 un re hg xmu lmu wax2
    ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩
     ·rcases h.fix with l|⟨l,l0,y0⟩;exact w15 AHU 18 J hk l j g0x0 m n ue ut wax1 cm wax0 re wax2;rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 0 l s;rcases h.uCases with e0|⟨e0,p0,x0,z0,g1⟩;exact w15 AHU 19 J hk j x m g0x0 l n e0 wax1 cm wax0 re wax2;exact w16 AH0 18 J ur hk m x0 u1 g0x0 uv n0 n wax1 cm wax0 uk e0 wax2
     ·have vr:=hv j
      rcases nearDiv53 nuq with l|⟨l,l0⟩;exact w16 AH0 19 J hk u1 o g0x0 x m n uv ut wax1 cm wax0 l wax2;rcases splitGap53 h.q.hp (by decide) (0) with s|s;exact q2 Afy 8 vr m s;exact w15 AHU 20 J s ie x m g0x0 n uv ut wax1 cm wax0 hk wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o;exact w17 AIa 9 J hk x h.so h.q.ha o av h.b0 m cm n u0 un y hX xmu lmu g0x0;exact w16 AH0 20 J hk x o m cm n uv ut y rv xmu lmu ue g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have t:=h.q.hX
  have u0:=h.q.hv.2
  have u3:=h.q.hv.1
  have u4:=h.q.hL
  have u6:=h.q.ha
  have u7:=h.pay.floor
  have u8:=high.w2
  have u9:=h.pay.pole.1
  have v0:=h.pay.pos
  have v7:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 AfK 26 hw m h.b0 u0 u3 h.so u6 wax0 hg
   ·exact q8 AfK 27 u3 u6 u0 wax0 h.b0 hw h.so m hg
   ·exact w16 AH0 21 J av un u9 la n h.q.hc h.b0 u0 hg m v0 wax1 t wax2 wax0
   ·exact w16 AH0 22 J n m av h.so la h.q.hc h.b0 v0 hg u9 un u4 t wax1 wax0
   ·exact w16 AH0 23 J h.b0 m h.so la h.q.hc n v0 hg av u9 un wax1 wax2 wax3 wax0
   ·rcases splitGap53 h.q.hp (by decide) (358) with o|o;rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩;rcases splitGap53 h.q.hp (by decide) (357) with l|l;exact q9 AHO 0 u0 u3 h.so n u6 m h.b0 hg l wax0;exact w16 AH0 24 J la m hg u6 l h.q.hc h.b0 n ut v0 av j u4 wax1 wax2 wax0;exact q6 AHI 6 k0 h0 m n hg o wax0;exact w15 AHU 21 J cm g0x0 n o v0 uv h.q.hi u0 ut u4 wax1 wax2 wax0
   ·rcases h.mains60 high with ⟨o,x⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d,h1⟩|⟨o,x,f0,d,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;rcases splitGap53 h.q.hp (by decide) (340) with l|l;exact q6 AHI 2 hg u6 u0 u3 l lm n;rcases h.uCases with s|⟨s,n0,c1,e1,k1⟩;rcases h.vCases with e0|⟨e0,p0,x0,z0,g1,u1⟩;rcases step53 T (1379) with g0|g0;rcases step53 p (1295) with i0|i0;rcases step53 k (852) with m0|m0;exact q8 AHM 0 ie lm m0 m g0x0 u3 u0 wax0;exact w16 AH0 25 J m0 i0 g0 n m g0x0 h0 cm u7 s wax1 t wax2 wax0 e0;rcases splitGap53 h.modT (by decide) (344) with m0|m0;rcases step53 a (0) with o0|o0;rcases splitGap53 h.modT (by decide) (343) with s0|s0;rcases step53 r (682) with t0|t0;exact q6 AHI 7 ie u3 hg t0 u6 lm l;exact w16 AH0 26 J s0 h.q.hi l t0 o0 m g0x0 h0 cm e0 av wax1 t wax2 wax0;rcases step53 r (682) with t0|t0;exact q6 AHI 8 hg l ie u3 lm t0 u6;exact w16 AH0 27 J t0 s0 n cm o0 m g0x0 av h0 un u7 wax1 t wax2 wax0;rcases step53 e (0) with s0|s0;exact w16 AH0 28 J u7 s0 ie lm m g0x0 o0 h0 cm e0 s wax1 t wax2 wax0;rcases step53 i (0) with t0|t0;exact w16 AH0 29 J u7 t0 e0 lm m g0x0 n h0 cm o0 s wax1 t wax2 wax0;rcases step53 k (852) with w0|w0;exact q8 AHM 1 lm ie u3 w0 m g0x0 u0 wax0;exact w16 AH0 30 J g0x0 l w0 wax0 m m0 u0 h0 t0 s wax1 t wax2 n cm;exact q2 AHA 1 m0 g0 un;rcases step53 k (852) with i0|i0;exact q8 AHM 2 u3 ie lm m g0x0 i0 u0 wax0;rcases step53 i (0) with m0|m0;exact w16 AH0 31 J s g0 cm e0 u6 m m0 l g0x0 u7 lm wax1 t wax2 wax0;rcases step53 T (1383) with o0|o0;rcases splitGap53 h.modT (by decide) (345) with s0|s0;exact w16 AH2 0 J i0 s0 cm l m g0x0 e0 h0 m0 n wax1 t wax2 s wax0;exact q2 AHA 5 un o0 s0;exact w16 AH2 1 J i0 u0 cm l m g0x0 e0 o0 u7 n wax1 t wax2 s wax0;exact q1 Afw 0 o g1;rcases splitGap53 h.q.hp (by decide) (341) with e0|e0;exact q6 AHI 9 u0 hg c1 u3 e0 lm n;exact w16 AH2 2 J u7 cm uv m g0x0 e0 h0 n u3 v7 wax1 t wax2 ie wax0;rcases splitGap53 h.q.hp (by decide) (340) with j|j;exact q6 AHI 3 u3 u0 u6 lm hg n j;rcases step53 p (3358) with l|l;exact w16 AH2 3 J d n u0 u3 m g0x0 x cm o ut wax1 t wax2 l wax0;rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;rcases step53 a (0) with e0|e0;exact w16 AH2 4 J d m lm av e0 j g0x0 cm ie u9 un wax1 t wax2 wax0;rcases step53 k (853) with g0|g0;exact w16 AH2 5 J n u0 g0 cm x g0x0 e0 l f0 o ut wax1 t wax2 wax0;exact w16 AH2 6 J d m u0 s g0 cm g0x0 e0 n o ut wax1 t wax2 wax0;exact w16 AH2 7 J d m cm s u8 g0x0 u0 n uv ut wax1 t wax2 n0 wax0;rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩;rcases h.highCash64 high with ⟨l,l0⟩|l|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩;exact q1 Afw 0 l o;rcases step53 i (0) with s|s;exact w16 AH2 8 J d s cm lm g0x0 j n m o ut wax1 t wax2 l wax0;exact q3 AHC 0 j n x s;exact w16 AH2 9 J j cm r0 m x g0x0 n y0 o ut wax1 t wax2 l0 wax0;exact w16 AH2 10 J r0 cm v7 lm g0x0 n x j o ut wax1 t wax2 m wax0;exact q6 AfG 1 h.q.hi f0 u8 n j h0;exact w16 AH2 11 J d u3 n m lm g0x0 x cm o ut wax1 t wax2 ie wax0;exact w16 AH2 12 J d n cm x m g0x0 u3 lm o ut wax1 t wax2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o,x⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d,h1⟩|⟨o,x,f0,d,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w16 AH2 13 J u7 cm u3 ie m g0x0 n h0 u8 av lm u4 t y7 wax0;exact w16 AH2 14 J d m u0 x u6 f0 g0x0 cm n o ut u4 t y7 wax0;exact w16 AH2 15 J d u0 cm v7 u8 g0x0 n lm o ut u4 t y7 m wax0;exact w16 AH2 16 J d u3 n m lm g0x0 x cm o ut u4 t y7 ie wax0;exact w16 AH2 17 J d u3 cm x n g0x0 m lm o ut u4 t y7 ie wax0
    ·rcases h.mains60 high with ⟨o,x⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d,h1⟩|⟨o,x,f0,d,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w16 AH2 18 J u7 cm u3 ie m g0x0 n h0 u8 av lm u4 t wax1 ge8;exact w16 AH2 19 J d m u0 x u6 f0 g0x0 cm n av ut u4 t wax1 ge8;exact w16 AH2 20 J d n cm v7 u0 g0x0 u8 lm o ut u4 t wax1 m ge8;exact w16 AH2 21 J d lm n m x g0x0 u3 cm o ut u4 t wax1 ie ge8;exact w16 AH2 22 J d u3 cm x n g0x0 m lm o ut u4 t wax1 ie ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o|⟨o,x⟩|o;exact w16 AH2 23 J av m la g0x1 o h.b0 n h.so v0 u9 un u4 t y g0x0;exact w16 AH2 24 J h.so av g0x1 m la h.b0 v0 g0x0 n u9 un x t y o;rcases h.mains60 high with ⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0,j1⟩|⟨j,h0,q0,k0,j1⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;rcases splitGap53 h.modT (by decide) (174) with s|s;exact w16 AH2 25 J u7 g0x1 s ie m g0x0 n l0 u8 lm av u4 t y o;exact w16 AH2 26 J m g0x1 u3 g0x0 u6 u0 n o s av u7 u4 t y lm;rcases step53 p (1653) with l|l;exact w16 AH2 27 J k0 u3 u0 g0x1 l m h0 g0x0 n j ut u4 t y o;rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;rcases step53 k (1450) with e0|e0;exact w16 AH2 28 J n s g0x1 q0 l e0 g0x0 m u9 av un u4 t y u0;exact w16 AH2 29 J k0 s u0 g0x1 u6 e0 g0x0 n m j ut u4 t y lm;exact w16 AH2 30 J k0 s g0x0 g0x1 u8 n m u0 uv ut u4 t y n0 o;rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩;exact w16 AH2 31 J k0 g0x1 g0x0 v7 lm n h0 l j ut u4 t y m o;exact q6 AfG 18 q0 h.q.hi u8 n l l0;exact w16 AH4 0 J k0 u3 n m lm h0 g0x1 g0x0 j ut u4 t y ie o;exact w16 AH4 1 J k0 g0x1 g0x0 h0 m n u3 lm j ut u4 t y ie o
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o|⟨o,x,f0⟩|o;exact w16 AH4 2 J av g0x1 la o m h.b0 n h.so v0 u9 un u4 t y g0x0;exact w16 AH4 3 J v0 g0x1 av la m u8 h.b0 n g0x0 u9 un x f0 y o;exact w16 AH4 4 J o g0x0 u3 u0 n m u7 av cm u8 lm ut u4 t y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 AH4 5 J av m u7 u8 g0x1 lm n u9 v0 h.q.hi un u4 t y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G1024Pay73auxx668a0n1M:MixRules62 .aux 1024 ⟨11345852942002396697302025785083904,7032060545561001744913655040103424,-11498592923003440257242857388360704,3183593467695078592076317240282480,6594029999350651833112608220957328,-9777623467045730425188925461239808,-105605463219297512090715010682512,0,17833074149581124610016717050437706,-71433899282840217907056640,299457717765728556337247263119360,447147467675479896865442168179200,-5808350800473412938374804344456575,888198827067544653508296506682154,463602114942103367450702487840490,619278437858085287103533266842680,8800456458839780721563216007820⟩ 134460194604729683202381619919737:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have y:=h.q.hc
  have d:=h.q.hL
  have u2:=h.q.hX
  have u3:=h.q.hv.1
  have u4:=h.q.hr
  have u5:=h.q.hv.2
  have u7:=h.q.hi
  have u9:=h.q.he.1
  have v1:=h.pay.pos
  have v2:=hz.hw
  have v3:=h.limit
  have v5:=h.q.he.2
  have v6:=h.pay.pole.1
  have v9:=h.pay.floor
  have y1:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨n,t,v0,d1⟩|⟨n,t⟩|⟨n,t⟩|⟨n,t⟩|⟨n,t⟩
  ·have mixZ:=pickZero73_0 (by decide) n mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m,f0,j0⟩|⟨o,m,f0,j0,h1⟩;exact w16 AH4 6 J n re erz ezr y h.bi u7 v1 v6 u3 h.cz t v0 d1 j0;exact w16 AH4 7 J n re erz ezr y h.bi u7 v1 v6 u3 t v0 d1 h1 j0
  ·have mixZ:=pickZero73_1 (by decide) n mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩|⟨o,m,f0⟩;rcases h.noGPay with j|⟨j,h0⟩|j;exact q8 AfK 25 h.so v2 az j h.b0 u3 u5 u9 n;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;rcases splitGap53 h.modT (by decide) (514) with s|s;rcases step53 k (255) with x|x;exact w17 AIa 10 J v2 u4 ezr av y h.bi erz l0 x u3 s h.cz d u2 t m n;exact w17 AIa 11 J v9 v2 u3 ezr y h.bi av l0 x erz h.cz d u2 t m un n;exact w17 AIa 12 J un u9 u3 u5 y h.bi h.q.ha n erz v9 h.cz d u2 t m ezr s;rcases h.zeros60 with ⟨l,l0⟩|⟨l,l0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩;rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 0 l s;exact w17 AIa 13 J j v2 u5 ezr u3 y h.bi n0 erz u4 av h.cz d u2 t m n;exact w17 AIa 14 J j v3 ez u4 u5 y h.bi l0 l ut h.cz d u2 t m ezr n;rcases h.zero67plus with s|s|s|s|⟨s,n0⟩|s|s|s;exact q1 Afw 0 s l;exact q3 AfA 1 s l0;exact w17 AIa 15 J r0 ezr u3 u5 y h.bi v2 y0 v6 un h.cz d u2 t m s n;exact w17 AIa 16 J s erz u5 y h.bi v2 u4 u9 l ut h.cz d u2 t m v3 n;exact w17 AIa 17 J s u4 u5 y h.bi ezr v3 erz v6 re h.cz d u2 t m un n;exact w17 AIa 18 J s u5 u4 u3 y h.bi y0 u9 l ut h.cz d u2 t m erz n;exact w17 AIa 19 J s u5 v3 u4 y h.bi u9 erz ezr ut h.cz d u2 t m u3 n;exact w17 AIa 20 J s u5 v3 erz u3 y h.bi u9 v6 u4 h.cz d u2 t m ezr n;rcases h.zero67plus with s|s|s|s|⟨s,n0⟩|s|s|s;exact q1 Afw 0 s l;exact q3 AfA 0 l0 s;exact w17 AIa 21 J r0 u4 u3 erz y h.bi ezr u7 v6 un h.cz d u2 t m s n;exact w17 AIa 22 J s erz ez u4 y h.bi u3 v3 l ut h.cz d u2 t m u9 n;exact w17 AIa 23 J v3 n0 u4 u9 y h.bi u3 erz l ut h.cz d u2 t m ez n;exact w17 AIa 24 J s erz r0 y h.bi l u5 u9 u3 ut h.cz d u2 t m u4 n;exact w17 AIa 25 J s erz u5 y h.bi u3 v3 u9 ezr ut h.cz d u2 t m u4 n;exact w17 AIa 26 J s erz v3 u9 y h.bi l u5 u3 ut h.cz d u2 t m u4 n;exact w17 AIa 27 J r0 u5 u3 y0 y h.bi erz ez l ut h.cz d u2 t m u4 n;rcases h.alignedZero73 l l0 with ⟨s,alignedPay⟩|⟨⟨s,n0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with x|x;exact w17 AIa 28 J r0 u4 u9 y h.bi v2 s erz ut ezr h.cz d u2 t m x n;exact w17 AIa 29 J v3 x ez erz y h.bi u3 u4 l ut h.cz d u2 t m u9 n;rcases alignedPay with x|⟨x,p0⟩;exact w17 AIa 30 J n0 erz s u9 y h.bi u4 ezr v6 un h.cz d u2 t m x n;exact w17 AIa 31 J p0 erz u4 u9 y h.bi v3 ezr v6 u3 h.cz d u2 t m u5 n;exact w17 AIc 0 J r0 s u3 u4 y h.bi erz u5 v2 l ut h.cz d u2 t m n;rcases alignedPay with x|x;exact w17 AIc 1 J s u4 u3 erz y h.bi ezr r0 v6 un h.cz d u2 t m x n;exact w17 AIc 2 J x u4 u3 u5 y h.bi erz v3 v2 l ut h.cz d u2 t m n;rcases alignedPay with x|x;exact w17 AIc 3 J s u4 r0 u3 y h.bi ezr erz v6 un h.cz d u2 t m x n;exact w17 AIc 4 J x u4 v3 u3 y h.bi erz u5 v2 l ut h.cz d u2 t m n;rcases h.alignedZero73 l l0 with ⟨s,alignedPay⟩|⟨⟨s,n0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with x|x;exact w17 AIc 5 J r0 u4 un y h.bi re s ezr v6 erz h.cz d u2 t m x n;exact w17 AIc 6 J u4 x ez erz y h.bi u3 v3 l ut h.cz d u2 t m u9 n;rcases alignedPay with x|⟨x,p0⟩;exact w17 AIc 7 J r0 n0 re u4 y h.bi ezr erz v6 un h.cz d u2 t m x n;exact w17 AIc 8 J p0 u9 u4 v3 y h.bi ezr erz v6 u3 h.cz d u2 t m u5 n;exact w17 AIc 9 J r0 s v2 u4 y h.bi erz u5 l ut h.cz d u2 t m u3 n;rcases alignedPay with x|x;exact w17 AIc 10 J s erz u3 u4 y h.bi ezr r0 v6 un h.cz d u2 t m x n;exact w17 AIc 11 J x u5 v2 u4 y h.bi erz v3 l ut h.cz d u2 t m u3 n;rcases alignedPay with x|x;exact w17 AIc 12 J s re r0 u4 y h.bi ezr erz v6 un h.cz d u2 t m x n;exact w17 AIc 13 J x v2 v3 u4 y h.bi erz u5 l ut h.cz d u2 t m u3 n;rcases h.noGPay with j|⟨j,h0⟩|j;exact q8 AHM 5 v2 az j h.b0 u3 u5 h.so u9 n;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;exact w17 AIc 14 J m v2 u4 ezr av y h.bi erz l0 u3 u5 v9 d u2 t f0 n;exact w17 AIc 15 J m u4 ez az v2 y h.bi u3 u5 ut j d u2 t f0 ezr n
  ·have mixZ:=pickZero73_2 (by decide) n mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩
   ·exact w17 AIc 16 J rb v2 u4 az v9 y h.bi u3 u5 ezr h.cz d u2 t m ez n
  ·have mixZ:=pickZero73_3 (by decide) n mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩
   ·exact w17 AIc 17 J rb v2 u4 az v9 y h.bi u3 u5 ezr h.cz d u2 t m ez n
  ·have mixZ:=pickZero73_4 (by decide) n mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m,f0⟩|⟨o,m,f0⟩|⟨o,m⟩
   ·rcases h.fix with j|⟨j,h0,q0⟩
    ·rcases splitGap53 y1 (by decide) (127) with l|l
     ·exact q6 AHI 4 kwz l u3 ez n
     ·rcases h.neg hz with s|⟨s,n0⟩
      ·rcases h.vCases with x|⟨x,p0,x0,z0,g1,u1⟩
       ·rcases h.zeros60 with ⟨g0,u0⟩|⟨g0,u0⟩|⟨g0,u0,b1,i1⟩|⟨g0,u0,b1,i1⟩|⟨g0,u0,b1,i1⟩|⟨g0,u0,b1,i1⟩|⟨g0,u0,b1,i1⟩;exact q1 Afw 0 g0 j;rcases splitGap53 (remAeps73 a) (by decide) (0) with i0|i0;exact w18 AIk 0 J j ay l x y h.bi h.so u7 v1 u0 ut h.cz d m t f0 i0 o;rcases step53 k (0) with m0|m0;exact w16 AH4 8 J h.so m0 u3 y h.bi l u9 v1 j ut h.cz d m t f0 o;exact w16 AH4 9 J x ez l u7 y h.bi m0 v1 j ut h.cz d m t f0 o;exact w17 AIa 0 J ez u3 h.so u0 y h.bi b1 v9 j ut h.cz d m t f0 v5 n;exact w17 AIc 18 J i1 ez h.so u0 y h.bi b1 u7 j ut h.cz d m t f0 v5 n;exact w17 AIa 0 J ez u3 h.so u0 y h.bi b1 v9 j ut h.cz d m t f0 v5 n;exact w17 AIc 19 J v5 u3 h.so u0 y h.bi i1 b1 j ut h.cz d m t f0 ez n;exact w17 AIc 20 J v5 u3 h.so u0 y h.bi i1 b1 j ut h.cz d m t f0 ez n
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 AH4 10 J s x ut u7 y h.b0 h.so v1 ez h.cz d m t f0 j n
      ·rcases h.vCases with x|⟨x,p0,x0,z0,g1,u1⟩
       ·exact w16 AH4 11 J s l y h.bi u7 ut v1 j x h.cz d m t f0 o
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 AH4 12 J ut x u7 y h.bi kz n0 v1 j ez h.cz d m t f0 n
    ·rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 1 l j;rcases h.uCases with s|⟨s,n0,c1,e1,k1⟩;rcases splitGap53 y1 (by decide) (127) with x|x;exact q6 AHI 0 kwz u3 ez x n;exact w16 AH4 13 J j s x h0 y h.bi u7 v1 h.so h.cz d m t f0 v5 o;rcases splitGap53 y1 (by decide) (127) with x|x;exact q6 AHI 0 kwz u3 ez x n;rcases step53 T (10) with g0|g0;exact w17 AIc 21 J v5 l0 x u7 y h.bi k1 g0 av h0 h.cz d m t f0 s n;rcases splitGap53 h.modT (by decide) (2) with i0|i0;exact q2 AHA 2 g0 i0 um;exact w16 AH4 14 J i0 v5 x um y h.bi k1 v1 h0 h.cz d m t f0 u7 o
   ·rcases h.fix with j|⟨j,h0,q0⟩
    ·rcases splitGap53 y1 (by decide) (127) with l|l
     ·exact q6 AHI 4 kwz l u3 ez n
     ·rcases h.neg hz with s|⟨s,n0⟩
      ·rcases h.vCases with x|⟨x,p0,x0,z0,g1,u1⟩
       ·rcases h.zeros60 with ⟨g0,u0⟩|⟨g0,u0⟩|⟨g0,u0,b1,i1⟩|⟨g0,u0,b1,i1⟩|⟨g0,u0,b1,i1⟩|⟨g0,u0,b1,i1⟩|⟨g0,u0,b1,i1⟩;exact q1 Afw 1 j g0;rcases splitGap53 (remAeps73 a) (by decide) (0) with i0|i0;exact w18 AIk 1 J m j ay l x y h.bi h.so u7 v1 u0 ut d u2 t f0 i0 o;rcases step53 k (0) with m0|m0;exact w16 AH4 15 J m h.so m0 u3 y h.bi l u9 v1 j ut d u2 t f0 o;exact w16 AH4 16 J m ez l u7 y h.bi m0 v1 j ut x d u2 t f0 o;exact w17 AIa 1 J m u3 h.so u0 y h.bi b1 v9 j ut ez d u2 t f0 v5 n;exact w17 AIc 22 J m ez h.so u0 y h.bi b1 u7 j ut i1 d u2 t f0 v5 n;exact w17 AIa 1 J m u3 h.so u0 y h.bi b1 v9 j ut ez d u2 t f0 v5 n;exact w17 AIc 23 J m u3 h.so u0 y h.bi i1 b1 j ut v5 d u2 t f0 ez n;exact w17 AIc 24 J m u3 h.so u0 y h.bi i1 b1 j ut v5 d u2 t f0 ez n
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 AH4 17 J m x ut u7 y h.b0 h.so v1 ez s d u2 t f0 j n
      ·rcases h.vCases with x|⟨x,p0,x0,z0,g1,u1⟩
       ·exact w16 AH4 18 J m l y h.bi u7 ut v1 j x s d u2 t f0 o
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 AH4 19 J m ut x u7 y h.bi kz n0 v1 j ez d u2 t f0 n
    ·rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 1 l j;rcases h.uCases with s|⟨s,n0,c1,e1,k1⟩;rcases splitGap53 y1 (by decide) (127) with x|x;exact q6 AHI 0 kwz u3 ez x n;exact w16 AH4 20 J m s x h0 y h.bi u7 v1 h.so j d u2 t f0 v5 o;rcases splitGap53 y1 (by decide) (127) with x|x;exact q6 AHI 0 kwz u3 ez x n;rcases step53 T (10) with g0|g0;exact w17 AIc 25 J m l0 x u7 y h.bi k1 g0 av h0 v5 d u2 t f0 s n;rcases splitGap53 h.modT (by decide) (2) with i0|i0;exact q2 AHA 3 i0 um g0;exact w16 AH4 21 J m v5 x um y h.bi k1 v1 h0 i0 d u2 t f0 u7 o
   ·exact w16 AH4 22 J ez kwz y h.bi u7 uk v1 uv ut h.cz d u2 t m v5 o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.2
  have t:=h.q.hc
  have x:=h.q.hX
  have y:=h.q.hi
  have d:=h.q.hL
  have u0:=h.pay.pos
  have u1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨l,n⟩|⟨l,n⟩|⟨l,n,v0⟩|⟨l,n,v0⟩|⟨l,n⟩
  ·obtain ⟨o,m⟩:=jointFarLeft73 mix l
   rcases hf with j|j;exact w18 AIk 2 J uk j s y u1 t h.bi av h.q.hv.2 u0 ut h.cz d x n m uv hg;exact w18 AIk 3 J l j s h.so h.q.ha t h.bi y av u0 h.pay.pole.1 h.q.hv.1 h.cz d x n m hg
  ·obtain ⟨o,m,f0⟩:=jointFarOne73 mix l (by decide)
   rcases hf with j|j;exact w17 AIc 26 J h.so l h.q.hv.2 t h.bi s j u0 uv ut h.cz d x n f0 h.q.hv.1 hg;exact w18 AIk 4 J h.so l s h.q.hv.1 y t h.bi av j u0 h.pay.pole.1 un h.cz d x n f0 hg
  ·rcases jointFarTwo73 mix l hp (by decide) with ⟨o,m,f0⟩|⟨o,m⟩;exact w17 AIc 27 J u0 h.so ie s her t h.bi cm y uv ut h.cz m x v0 f0 l;exact w18 AIk 5 J hw u1 ie s her t h.bi av cm y uv ut h.cz d x v0 m o
  ·obtain ⟨o,m⟩:=jointFarRest73 mix l (by decide) (by decide)
   exact w18 AIk 6 J hw u1 ie av s her t h.bi ut cm uv y h.cz d x v0 m l
  ·obtain ⟨o,m⟩:=jointFarRest73 mix l (by decide) (by decide)
   exact w18 AIk 7 J hw u1 ie av s her t h.bi uv cm y ut h.cz d x n m l
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have x:=h.q.hc
  have u5:=h.q.hv.2
  have u6:=h.q.hv.1
  have u7:=h.q.hi
  have v0:=h.pay.pole.1
  have v1:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨o,d0⟩:=mixCell
    rcases nu with j|j;exact w19 AIw 0 J hk u7 h.so h.q.ha j x h.bi m av n v0 u6 h.cz o hX wax1 d0 lmu hg;exact w18 AIk 8 J h.so hk u5 j x h.bi m n uv ut h.cz o hX wax1 d0 lmu u6 hg
   ·obtain ⟨o,d0,f0,j0⟩:=mixCell
    rcases nu with j|j;exact w19 AIw 1 J hk u7 h.so h.q.ha j x h.bi m av n v0 u6 h.cz wax3 o hg j0 xmu wax1;exact w18 AIk 9 J h.so hk u5 j x h.bi m n uv ut h.cz wax3 o hg j0 xmu u6 wax1
   ·obtain ⟨o,d0,f0,j0⟩:=mixCell
    rcases nu with j|j
    ·exact w19 AIw 2 J hk u7 h.so h.q.ha o x h.bi m av n v0 u6 h.cz hg j j0 xmu lmu wax3
    ·have l:=j
     rcases h.cash67 with s|⟨s,n0⟩
     ·rcases splitGap53 v1 (by decide) (255) with d|d;exact w18 AIk 10 J h.so hk m lmu wax0 x h.bi d n s ut h.cz hg j j0 xmu u5 wax3;exact w17 AIc 28 J h.so hk u5 u7 wax2 x h.bi m n uv ut h.cz cm j0 wax1 d wax3
     ·rcases step53 T (2) with d|d
      ·rcases step53 k (169) with g0|g0
       ·exact q8 AHM 6 hk u5 g0 wax0 h.b0 u6 h.so hg l
       ·rcases h.vCases with i0|⟨i0,b2,u2,v2,h2,x2⟩
        ·rcases step53 r (511) with m0|m0;exact w19 AIw 3 J n0 hk u5 m0 lmu wax0 x h.bi m n av g0 h.cz hg j j0 xmu d wax3;rcases splitGap53 v1 (by decide) (255) with o0|o0;exact q2 AHA 0 m o0 m0;exact w17 AIc 29 J hk i0 s m wax2 x h.bi h.so u7 n h.cz cm j0 wax1 o0 um wax3
        ·have vr:=hv i0
         exact q1 Afw 1 h2 s
      ·rcases step53 a (3) with g0|g0
       ·rcases step53 k (169) with i0|i0
        ·exact q8 AHM 3 h.so hk u5 i0 wax0 h.b0 u6 hg l
        ·rcases h.vCases with m0|⟨m0,x1,e2,f2,z1,g2⟩
         ·rcases step53 r (511) with o0|o0;rcases step53 T (7) with s0|s0;rcases h.uCases with t0|⟨t0,w1,y1,c2,d2⟩;exact w18 AIk 11 J hk u5 o0 lmu wax0 x h.bi m n t0 h.cz hg j j0 xmu d i0 wax3;rcases splitGap53 h.modT (by decide) (1) with w0|w0;exact w19 AIw 4 J n0 hk lmu o0 wax0 x h.bi i0 ie y1 m h.cz hg j j0 xmu w0 um wax3;exact q2 AHA 6 t0 w0 s0;rcases splitGap53 h.modT (by decide) (1) with t0|t0;exact q2 AHA 7 t0 s0 um;exact w18 AIk 12 J i0 hk u5 o0 lmu wax0 x h.bi m n t0 h.cz hg j j0 xmu um wax3;rcases splitGap53 v1 (by decide) (255) with s0|s0;exact q2 AHA 0 m s0 o0;exact w17 AIc 30 J h.so hk m0 d m wax2 x h.bi u7 n h.cz cm j0 wax1 s0 um wax3
         ·have vr:=hv m0
          exact q1 AHy 0 d z1
       ·rcases splitGap53 (remAeps73 a) (by decide) (1) with i0|i0
        ·exact q2 AHA 8 g0 ay i0
        ·rcases splitGap53 h.modT (by decide) (0) with m0|m0
         ·exact q2 AHA 9 m0 um d
         ·rcases splitGap53 (remAeps73 a) (by decide) (2) with o0|o0
          ·rcases step53 k (169) with s0|s0
           ·exact q8 AHM 3 h.so hk u5 s0 wax0 h.b0 u6 hg l
           ·rcases h.vCases with t0|⟨t0,w1,y1,c2,d2,i2⟩
            ·rcases step53 r (511) with w0|w0;rcases splitGap53 h.modT (by decide) (1) with a1|a1;exact w19 AIw 5 J n0 hk lmu w0 wax0 x h.bi s0 ie um m h.cz hg j j0 xmu g0 a1 wax3;exact w18 AIk 13 J s0 hk u5 w0 wax0 x h.bi m n um h.cz hg j j0 xmu a1 lmu wax3;rcases splitGap53 v1 (by decide) (255) with a1|a1;exact q2 AHA 0 m a1 w0;exact w17 AIc 31 J h.so hk t0 wax2 x h.bi m u7 n um h.cz cm j0 wax1 a1 m0 wax3
            ·have vr:=hv t0
             exact q1 AHy 1 g0 w1
          ·rcases step53 k (169) with s0|s0
           ·exact q8 AHM 7 hk u5 s0 wax0 h.b0 u6 hg h.so l
           ·rcases h.vCases with t0|⟨t0,w1,y1,c2,d2,i2⟩
            ·rcases step53 r (511) with w0|w0;exact w20 AIy 0 J n0 hk lmu w0 wax0 x h.bi s0 ie n ya m h.cz hg j j0 xmu o0 um wax3;rcases splitGap53 v1 (by decide) (255) with a1|a1;exact q2 AHA 0 m a1 w0;exact w17 AIe 0 J hk t0 h.so m0 wax2 x h.bi m u7 n h.cz cm j0 wax1 a1 um wax3
            ·have vr:=hv t0
             exact q2 AHA 10 o0 ya w1
   ·obtain ⟨o,d0,f0⟩:=mixCell
    rcases nu with j|j
    ·exact w19 AIw 6 J hk u7 h.so h.q.ha j x h.bi m av n v0 u6 h.cz re hg xmu wax2 lmu f0
    ·have l:=j
     rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩
     ·rcases h.uCases with d|⟨d,p0,x0,z0,g1⟩
      ·rcases nearDiv53 nuq with g0|⟨g0,u0⟩
       ·exact w18 AIk 14 J h.so hk u5 s j x h.bi m n d ut h.cz wax1 cm wax0 wax2 g0 f0
       ·have i0:=g0
        have b2:=u0
        rcases step53 k (0) with m0|m0;exact w17 AIe 1 J ue re u6 hk x h.bi h.so d n ut h.cz wax1 cm wax0 wax2 m0 f0;exact w17 AIe 2 J hk re s x h.bi u7 n m ut h.cz wax1 cm wax0 wax2 m0 ue f0
      ·rcases nearDiv53 nuq with g0|⟨g0,u0⟩
       ·exact w18 AIk 15 J h.so hk u5 p0 j x h.bi uv m n h.cz wax1 cm wax0 wax2 g0 u6 f0
       ·have i0:=g0
        have b2:=u0
        rcases h.cash67 with m0|⟨m0,x1⟩;exact q1 Afw 0 p0 m0;exact w18 AIk 16 J d m g1 ur x h.bi uv u5 n x1 h.cz wax1 cm wax0 wax2 x0 hk f0
     ·have vr:=hv s
      rcases nearDiv53 nuq with d|⟨d,p0⟩
      ·exact w18 AIk 17 J h.so hk u5 j x h.bi m n uv ut h.cz wax1 cm wax0 wax2 d s f0
      ·have g0:=d
       have u0:=p0
       rcases splitGap53 v1 (by decide) (0) with i0|i0;exact q2 Afy 8 vr m i0;exact w17 AIe 3 J i0 ie u7 x h.bi h.so n uv ut h.cz wax1 cm wax0 wax2 hk m f0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o;rcases nu with j|j;exact w20 AIy 1 J hk u7 h.so h.q.ha o av h.bi m cm n v0 u6 h.cz y hX xmu2 y2 lmu2 j g0x0;exact w20 AIy 2 J cm hk j u6 o h.so h.bi v0 m u7 un h.cz y n xmu lmu2 xmu2 y2 av g0x0;rcases nu with j|j;exact w20 AIy 3 J cm hk o u6 j h.so h.bi v0 m u7 un h.cz xmu2 y2 lmu n y xmu av g0x0;exact w19 AIw 7 J h.so hk u5 o m h.bi cm n uv ut h.cz y y2 xmu2 rv lmu2 j ue g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have t:=h.q.hX
  have x:=h.q.hv.1
  have d:=h.q.hc
  have u2:=h.q.hv.2
  have u8:=h.pay.floor
  have u9:=h.q.ha
  have v0:=h.pay.pos
  have v2:=h.q.hL
  have v3:=h.q.hi
  have v4:=high.w2
  have v5:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 26 hw m h.b0 u2 x h.so u9 wax0 hg
   ·exact q8 AfK 27 x u9 u2 wax0 h.b0 hw h.so m hg
   ·obtain ⟨o,d0,f0⟩:=mixCell
    exact w18 AIk 18 J hw x ut av la n d h.b0 h.so hg m v0 h.cz wax1 t wax2 f0 wax0
   ·obtain ⟨o,d0⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (460) with j|j;exact w18 AIk 19 J j m n x u9 d h.b0 v0 hg la av ut h.cz v2 t wax1 d0 wax0;exact w18 AIk 20 J v0 h.so m v3 n la d h.b0 wax0 av hg j ut h.cz v2 t wax1 d0
   ·obtain ⟨o,d0,f0,j0⟩:=mixCell
    exact w18 AIk 21 J h.b0 m u9 la v3 d n v0 j0 av x ut h.cz wax1 wax2 wax3 hg wax0
   ·obtain ⟨o,d0,f0⟩:=mixCell
    exact w18 AIk 22 J u9 v3 av la m d h.b0 v0 hg n x ut h.cz v2 wax1 wax2 f0 wax0
   ·obtain ⟨o,d0,f0,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0,j1⟩|⟨j,h0,q0,k0,j1⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;rcases splitGap53 h.q.hp (by decide) (340) with s|s;exact q6 AHI 2 hg u9 u2 x s lm n;rcases h.vCases with e0|⟨e0,p0,x0,z0,g1,u1⟩;rcases h.uCases with g0|⟨g0,u0,b1,i1,a2⟩;rcases step53 T (1379) with i0|i0;rcases step53 p (1295) with m0|m0;rcases step53 k (852) with o0|o0;exact q8 AHM 0 ie lm o0 m g0x0 x u2 wax0;exact w18 AIk 23 J o0 m0 i0 n m d h.bi l0 cm u8 g0 h.cz wax1 t wax2 f0 wax0 e0;rcases splitGap53 h.modT (by decide) (344) with o0|o0;rcases step53 a (0) with s0|s0;rcases splitGap53 h.modT (by decide) (343) with t0|t0;exact w18 AIk 24 J u8 t0 s e0 m g0x0 h.bi lm l0 cm g0 av h.cz wax1 t wax2 f0 wax0;exact w18 AIk 25 J av t0 s ie s0 m d h.bi cm lm un u8 h.cz wax1 t wax2 f0 wax0;rcases step53 b (0) with t0|t0;exact w18 AIk 26 J u8 t0 n lm m d o0 s0 l0 cm e0 g0 h.cz wax1 t wax2 f0 wax0;rcases step53 k (852) with w0|w0;exact q8 AHM 1 lm ie x w0 m g0x0 u2 wax0;exact w18 AIk 27 J n s0 t0 w0 wax0 e0 cm h.bi d l0 m o0 g0 h.cz wax1 t wax2 f0;exact q2 AHA 1 o0 i0 un;rcases step53 k (852) with m0|m0;exact q8 AHM 2 x ie lm m g0x0 m0 u2 wax0;rcases step53 b (0) with o0|o0;exact w18 AIk 28 J m0 cm s m d o0 e0 lm i0 u8 n h.cz wax1 t wax2 f0 g0 wax0;exact w18 AIk 29 J m0 u2 cm s m o0 d h.bi l0 wax0 u8 n h.cz wax1 t wax2 f0 g0;rcases splitGap53 h.q.hp (by decide) (341) with i0|i0;exact q6 AfG 24 u2 hg b1 i0 lm n x;exact w18 AIk 30 J u8 cm e0 m d h.bi ie l0 n um high.w5 h.cz wax1 t wax2 f0 i0 wax0;exact q1 Afw 0 j g1;rcases splitGap53 h.q.hp (by decide) (340) with l|l;exact q6 AHI 3 x u2 u9 lm hg n l;rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;rcases step53 p (3358) with e0|e0;exact w18 AIk 31 J k0 n x u2 m g0x0 h.bi h0 cm j ut h.cz wax1 t wax2 f0 e0 wax0;rcases step53 a (0) with g0|g0;exact w18 AIm 0 J k0 m lm av g0 l g0x0 h.bi cm ie v5 un h.cz wax1 t wax2 f0 wax0;exact w18 AIm 1 J u2 m q0 s cm d h.bi g0 e0 n j ut h.cz wax1 t wax2 f0 wax0;exact w18 AIm 2 J k0 n v4 s m d h.bi u2 cm uv ut h.cz wax1 t wax2 f0 n0 wax0;rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩;rcases step53 b (0) with s|s;exact w18 AIm 3 J k0 cm u9 lm d s n h0 l j ut h.cz wax1 t wax2 f0 m wax0;exact q4 AHE 0 h.bi l n h0 s;exact q6 AfG 1 v3 q0 v4 n l l0;exact w18 AIm 4 J k0 x n m lm g0x0 h.bi h0 cm j ut h.cz wax1 t wax2 f0 ie wax0;exact w18 AIm 5 J k0 n cm h0 m g0x0 h.bi x lm j ut h.cz wax1 t wax2 f0 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,d0⟩:=mixCell
     exact w18 AIm 6 J u8 x lm n ut d h.bi av cm v4 m u2 h.cz v2 t y7 d0 wax0
    ·obtain ⟨o,d0⟩:=mixCell
     exact w18 AIm 7 J ge8 u8 lm u2 x m d h.bi n cm v4 av ut h.cz v2 t wax1 d0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w18 AIm 8 J av m la g0x1 v4 lm h.bi n v5 v0 v3 ut h.cz v2 t y y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w18 AIm 9 J av g0x1 la v4 lm m h.bi n v5 v0 v3 ut h.cz v2 t y y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w18 AIm 10 J av m la v4 g0x1 lm h.bi n v5 v0 v3 ut h.cz v2 t y y2 g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G2048Pay73skipx1241a0n1M:MixRules62 .skip 2048 ⟨1141665067253812704673374555884482717559751072,1141665067253812704673374555884482717559751072,-1183505341049283811400198831726836908552484464,221902214951127286386605159169664068267676904,684699094288881606645186840745916167082472880,-906601291563731821971301487830868589019429784,-281935195915677535066940426940126317567740696,-8838138535530245256042355823165360000,2041060710323006637727020763986589061205472729,-44185327816960285122994445176656718704148480,16794580362226827381784852870326346194513920,113378360492500000937006308010083659072179154,-256684962814274026375129742065605279881502211,0,1106202539549807730552057539877922482213,36800059942528572806479051438527386227501831,16255770338180914873776732405699724880277514⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have d:=h.q.hi
  have u0:=h.q.hv.1
  have u1:=h.limit
  have u2:=h.pay.pole.1
  have u3:=h.q.hv.2
  have u4:=h.pay.floor
  have u5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,v0,d1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·exact w16 AH4 23 J m re erz ezr s d h.pay.pos u2 u0 n v0 d1 h.oddLimit
  ·rcases h.noGPay with o|⟨o,d0⟩|o
   ·exact q9 AHO 1 h.so hz.hw az o h.b0 u0 u3 m h.q.he.1 high73
   ·exact w17 AIe 4 J d0 hz.hw u0 az h.q.hr s erz u3 u4 ezr t x n m ya high73
   ·rcases h.zeros60 with ⟨j,y⟩|⟨j,y⟩|⟨j,y,q0,k0⟩|⟨j,y,q0,k0⟩|⟨j,y,q0,k0⟩|⟨j,y,q0,k0⟩|⟨j,y,q0,k0⟩
    ·exact w17 AIe 5 J y hz.hw ez az h.q.hr s erz u0 o ya t x n m ezr high73
    ·exact w17 AIe 6 J o u1 ez ezr u3 s h.oddLimit y u2 un t x n m d high73
    ·exact w17 AIe 7 J k0 erz u0 h.oddLimit h.q.hr s hz.hw u1 j ut t x n m d high73
    ·exact w17 AIe 8 J k0 ezr u0 erz h.oddLimit s d u5 u2 un t x n m u1 high73
    ·exact w17 AIe 9 J k0 j d re erz s q0 u0 ut t x n m h.oddLimit high73
    ·rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩
     ·exact w17 AIe 10 J k0 d l h.oddLimit s re u5 j ut t x n m u1 high73
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact w17 AIe 11 J k0 ez d ya s vr u3 uv ut t x n m l0 high73
    ·exact w17 AIe 12 J k0 erz ez h.oddLimit d s ezr u5 u2 un t x n m u1 high73
  ·exact w17 AIe 13 J rb hz.hw ya az u4 s erz u0 um ezr t x n m ez high73
  ·exact w17 AIe 14 J rb hz.hw ya az u4 s erz u0 um ezr t x n m ez high73
  ·exact w17 AIe 15 J u5 ez kwz ya s d kz h.pay.pos uk ut t x n m u4 high73
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.q.he.2
  have s:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.pay.floor
  have d:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,v0⟩|⟨j,l,v0⟩|⟨j,l⟩;rcases hf with o|o;exact w18 AIm 11 J m o n h.q.hK h.so s h.b0 y h.q.hv.2 d uv ut t x l hg ya high73;exact w18 AIm 12 J j o n h.so h.q.hv.1 s h.b0 m av d h.pay.pole.1 un t x l hg ya high73;exact w18 AIm 13 J h.so j h.q.hv.2 m her s h.b0 y n d uv ut t x l cm ya high73;exact w18 AIm 14 J d h.so ie n her s h.b0 y cm m uv ut t x v0 j ya high73;exact w18 AIm 15 J hw y ie av n her s ut cm uv m t x v0 j ya high73;exact w18 AIm 16 J hw y ie av n her s uv cm m ut t x l j ya high73
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have x:=h.q.hc
  have d:=h.q.hi
  have u0:=h.q.hv.1
  have u1:=h.pay.pole.1
  have u5:=h.q.hv.2
  have u6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o|o;exact w19 AIw 8 J hk d h.so u0 o x h.b0 m av n u1 un wax0 hX wax1 lmu hg ya high73;exact w19 AIw 9 J h.so hk u5 d o x h.b0 u6 m n uv ut wax0 hX wax1 lmu hg ya high73
   ·rcases nu with o|o;exact w19 AIw 10 J hk d h.so u0 o x h.b0 m av n u1 un wax3 wax0 hg xmu wax1 ya high73;exact w19 AIw 11 J h.so hk u5 d o x h.b0 u6 m n uv ut wax3 wax0 hg xmu wax1 ya high73
   ·rcases nu with o|o;exact w19 AIw 12 J hk d h.so u0 wax0 x h.b0 m av n u1 un hg o xmu lmu wax3 ya high73;exact w19 AIw 13 J h.so hk u5 d wax0 x h.b0 u6 m n uv ut hg o xmu lmu wax3 ya high73
   ·rcases nu with o|o
    ·exact w19 AIw 14 J hk d h.so rv o x h.b0 m av n u1 un re hg xmu lmu wax2 ya high73
    ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩
     ·rcases nearDiv53 nuq with l|⟨l,l0⟩;exact w19 AIw 15 J u6 hk d j o x h.b0 h.so m n ya ut wax1 cm wax0 l wax2 um high73;rcases step53 k (0) with s|s;rcases h.uCases with e0|⟨e0,p0,x0,z0,g1⟩;rcases splitGap53 (remAeps73 a) (by decide) (1) with g0|g0;rcases step53 i (0) with i0|i0;exact w18 AIm 17 J re s u0 hk x i0 h.so h.b0 n uk ut wax1 cm wax0 wax2 h.oddLimit high73;exact w18 AIm 18 J h.so re e0 ie x h.b0 m hk n g0 ut wax1 cm wax0 i0 wax2 high73;exact w18 AIm 19 J s h.so hk x h.b0 j m n e0 ut wax1 cm wax0 g0 wax2 h.oddLimit high73;exact w18 AIm 20 J um g1 p0 ya x m ie n z0 s wax1 cm wax0 h.limit wax2 hk high73;exact w18 AIm 21 J hk re j m x h.oddLimit d n ue ut wax1 cm wax0 s wax2 high73
     ·have vr:=hv j
      rcases nearDiv53 nuq with l|⟨l,l0⟩;exact w19 AIw 16 J h.so hk u5 h0 o x h.b0 d m n uv ut wax1 cm wax0 l wax2 ya high73;rcases splitGap53 h.q.hp (by decide) (0) with s|s;exact q2 Afy 8 vr m s;exact w18 AIm 22 J s ie d m x h.b0 h0 h.so n uv ut wax1 cm wax0 hk wax2 ya high73
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o;exact w19 AIw 17 J hk d h.so u0 o av h.b0 m cm n u1 un y re xmu lmu g0x0 ya high73;exact w19 AIw 18 J h.so hk h.oddLimit d o m h.b0 cm n ue ut y rv xmu lmu g0x0 uv high73
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  have high73:2048≤H:=lev
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=high.eq
  have t:=h.q.hL
  have x:=h.q.hc
  have d:=h.q.hX
  have u3:=h.pay.pos
  have u4:=h.q.ha
  have u5:=h.q.hi
  have u7:=h.q.hv.1
  have u9:=h.q.hp
  have v3:=high.w2
  have v4:=h.q.hv.2
  have v5:=h.pay.floor
  have v6:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact XF (q9 AHO 2 hw n h.b0 v4 u7 h.so u4 wax0 hg high73)
   ·exact XF (q9 AHO 3 u7 u4 v4 wax0 h.b0 hw h.so n hg high73)
   ·exact LB fun J=>w18 AIm 23 J hw u7 ut av la m x h.b0 u4 hg n u3 wax1 d wax2 wax0 ya high73
   ·rcases step53 r (1843) with o|o;exact LB fun J=>w18 AIm 24 J u4 n av ut o x h.b0 u3 hg la u7 m t d wax1 wax0 ya high73;rcases splitGap53 u9 (by decide) (921) with j|j;exact XF (q2 AHA 11 o m j);rcases step53 w (2254) with l|l;exact LB fun J=>w18 AIm 25 J j wax0 la n u5 x h.b0 av hg u3 l ut t d wax1 m ya v6;rcases step53 r (1845) with s|s;exact LB fun J=>w18 AIm 26 J av n s la ya l x h.b0 u7 u3 u4 ut t d wax1 m hg wax0;rcases splitGap53 u9 (by decide) (922) with e0|e0;exact XF (q2 AHA 12 s e0 m);exact LB fun J=>w18 AIm 27 J la n ut av u5 x h.b0 e0 m u3 u7 ya t d wax1 u4 hg wax0
   ·rcases step53 r (1638) with o|o;exact LB fun J=>w18 AIm 28 J m n ut h.b0 o u4 x la u3 hg av u7 wax1 wax2 wax3 wax0 ya high73;rcases step53 k (1229) with j|j;exact LB fun J=>w18 AIm 29 J h.so wax0 n ut hg av x h.b0 m j u3 la wax1 wax2 wax3 o ya u7;rcases splitGap53 u9 (by decide) (819) with l|l;exact LB fun J=>w18 AIm 30 J high73 wax0 m un j v6 x u5 u3 hg av wax1 wax2 wax3 l ya n;exact LB fun J=>w18 AIm 31 J u3 wax0 ut m u7 x h.b0 av u4 u5 hg l wax1 wax2 wax3 la ya n
   ·rcases splitGap53 u9 (by decide) (716) with o|o;exact LB fun J=>w18 AIo 0 J la u7 m u4 n x h.b0 u3 hg o av ut t wax1 wax2 wax0 ya high73;rcases step53 w (2664) with j|j;rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩;exact LB fun J=>w18 AIo 1 J l o cm j u3 ya x m n u5 h.b0 av ut t wax1 wax2 wax0 h.so;rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact LB fun J=>w18 AIo 2 J u3 h.so hg h.b0 l0 m x u5 n high73 av l ut t wax1 wax2 wax0 s;exact XF (q2 Afy 21 l0 s ya);rcases step53 r (1435) with l|l;rcases step53 k (1332) with s|s;exact LB fun J=>w18 AIo 3 J h.so n u7 o h.b0 hg x s la wax0 u3 av ut t wax1 wax2 ya m;exact XF (q6 AHI 10 n j hg wax0 u4 s l);rcases splitGap53 u9 (by decide) (717) with s|s;exact XF (q2 AHA 13 l m s);rcases step53 k (1334) with e0|e0;rcases h.uCases with g0|⟨g0,u0,b1,i1,a2⟩;exact LB fun J=>w18 AIo 4 J u7 n s la g0 x hg m wax0 u3 av ut t wax1 wax2 ya h.b0 e0;exact LB fun J=>w18 AIo 5 J s n av u0 hg x ya m wax0 u3 u5 u7 t wax1 wax2 h.so h.b0 g0;rcases step53 r (1437) with g0|g0;exact LB fun J=>w18 AIo 6 J g0 n u5 un m av x wax0 u3 v6 e0 t wax1 wax2 v4 ya hg;rcases splitGap53 u9 (by decide) (718) with i0|i0;exact XF (q2 AHA 14 g0 m i0);rcases step53 k (1336) with m0|m0;rcases h.uCases with o0|⟨o0,j2,z2,a3,b3⟩;exact LB fun J=>w18 AIo 7 J ut n u7 ya o0 x h.b0 i0 wax0 u3 la m t wax1 wax2 m0 av hg;exact LB fun J=>w18 AIo 8 J u7 n j2 av ya x h.so i0 wax0 u3 u5 m t wax1 wax2 o0 h.b0 hg;rcases step53 r (1439) with o0|o0;exact LB fun J=>w18 AIo 9 J n u5 un m av x m0 wax0 u3 v6 v4 t wax1 wax2 o0 ya hg;rcases splitGap53 u9 (by decide) (719) with s0|s0;exact XF (q2 AHA 15 o0 m s0);rcases step53 w (2675) with t0|t0;rcases h.vCases with w0|⟨w0,k2,c3,d3,e3,f3⟩;exact LB fun J=>w18 AIo 10 J n av m ut u5 x h.b0 s0 wax0 u3 ya w0 t wax1 wax2 t0 h.so cm;exact LB fun J=>w18 AIo 11 J n av m u5 hg x k2 h.so wax0 u3 w0 ut t wax1 wax2 s0 ya h.b0;rcases step53 k (1338) with w0|w0;rcases h.uCases with a1|⟨a1,l2,m2,g3,h3⟩;exact LB fun J=>w18 AIo 12 J s0 n w0 ya m x a1 la wax0 u3 av ut t wax1 wax2 u7 h.b0 hg;exact LB fun J=>w18 AIo 13 J h.so n w0 l2 h.b0 m x ya wax0 u3 u5 m2 t wax1 wax2 um t0 hg;rcases splitGap53 u9 (by decide) (720) with a1|a1;exact XF (q7 AHK 0 n a1 m w0 wax0 u4 t0 hg);rcases step53 w (2679) with l1|l1;rcases h.vCases with f1|⟨f1,i3,j3,k3,l3,m3⟩;exact LB fun J=>w18 AIo 14 J n h.b0 m a1 ya x u5 l1 wax0 u3 av ut t wax1 wax2 f1 h.so cm;exact LB fun J=>w18 AIo 15 J v6 n h.b0 u5 a1 ut x m av wax0 u3 f1 la t wax1 wax2 ya hg;rcases step53 k (1340) with f1|f1;exact LB fun J=>w18 AIo 16 J u7 n u5 ya m x l1 la wax0 u3 av ut t wax1 wax2 f1 h.b0 hg;rcases splitGap53 u9 (by decide) (721) with m1|m1;exact XF (q7 AHK 1 n m1 f1 m l1 wax0 u4 hg);exact LB fun J=>w18 AIo 17 J n ya u5 m1 m x ut av wax0 u3 u7 u4 t wax1 wax2 la h.b0 hg
   ·clear * - wax0 extra high73
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o,d0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0,h1⟩|⟨o,d0,f0,j0,h1⟩
     ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩;rcases step53 T (1519) with l|l;exact LB fun J=>w18 AIo 18 J d0 j l u4 ie x lm cm n ya av t d y7 wax0 m high73;rcases step53 r (1365) with s|s;exact LB fun J=>w18 AIo 19 J n lm v3 u7 v4 x m l cm v5 av t d y7 wax0 ya s;rcases splitGap53 u9 (by decide) (682) with e0|e0;exact XF (q2 AHA 16 m e0 s);rcases splitGap53 h.modT (by decide) (380) with g0|g0;exact LB fun J=>w18 AIo 20 J d0 n e0 cm ya v5 x j g0 lm av t d y7 wax0 m ie;rcases step53 w (2739) with i0|i0;exact LB fun J=>w18 AIo 21 J lm n i0 j v5 x av g0 un v4 cm t d y7 wax0 ya m;rcases step53 r (1369) with m0|m0;exact XF (q7 AHK 2 m0 u4 v4 i0 n lm u7 ie);rcases splitGap53 u9 (by decide) (684) with o0|o0;exact XF (q2 AHA 17 m m0 o0);rcases splitGap53 h.modT (by decide) (381) with s0|s0;exact LB fun J=>w18 AIo 22 J s0 d0 o0 ya lm x j wax0 av n cm t d y7 ie m v5;rcases step53 w (2746) with t0|t0;exact LB fun J=>w18 AIo 23 J s0 lm t0 j v4 x av wax0 un n cm t d y7 m ya v5;rcases step53 T (1528) with w0|w0;exact LB fun J=>w18 AIo 24 J w0 d0 lm cm s0 v4 x j wax0 n t0 t d y7 m ya u4;rcases splitGap53 u9 (by decide) (686) with a1|a1;exact LB fun J=>w18 AIo 25 J w0 av cm lm v4 x un wax0 m n a1 t d y7 t0 ya v5;rcases step53 T (1530) with l1|l1;exact LB fun J=>w18 AIo 26 J m n cm l1 d0 x j wax0 av a1 lm t d y7 ie ya v5;rcases step53 r (1375) with f1|f1;exact LB fun J=>w18 AIo 27 J l1 n v4 m j lm x un wax0 av f1 cm t d y7 ya v5;rcases splitGap53 u9 (by decide) (687) with m1|m1;exact XF (q2 AHA 18 m f1 m1);rcases step53 k (2237) with n1|n1;exact LB fun J=>w18 AIo 28 J ya n m1 cm n1 d0 x j wax0 av lm t d y7 ie m v5;rcases step53 G (2066) with o1|o1;exact LB fun J=>w18 AIo 29 J wax0 av m j v5 x o1 n1 cm n un t d y7 d0 ya lm;rcases step53 T (1533) with p1|p1;exact LB fun J=>w18 AIo 30 J wax0 ie o1 u4 d0 x n p1 av ya cm t d y7 j m lm;exact LB fun J=>w18 AIo 31 J wax0 m v4 v3 d0 x n lm av v5 cm t d y7 j ya p1;exact XF (q1 Afw 0 o j1)
     ·rcases step53 p (17013) with j|j;exact LB fun J=>w18 AIq 0 J j0 n ya m u7 f0 g0x0 cm ie o ut t d y7 wax0 j high73;rcases step53 w (2731) with l|l;rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;rcases step53 k (2218) with e0|e0;exact LB fun J=>w18 AIq 1 J v3 lm e0 u4 n x m cm high73 av ut t d y7 wax0 ya j;exact LB fun J=>w18 AIq 2 J l m f0 e0 u4 s x cm wax0 n av ut t d y7 j0 ya;exact LB fun J=>w18 AIq 3 J j0 ya u5 s v3 m x n cm high73 uv ut t d y7 wax0 n0;rcases step53 r (1365) with s|s;exact XF (q4 AHE 1 u4 m d0 s l);rcases splitGap53 u9 (by decide) (682) with e0|e0;exact XF (q2 AHA 19 e0 s m);rcases step53 p (17038) with g0|g0;exact LB fun J=>w18 AIq 4 J n cm m e0 d0 g0x0 g0 wax0 f0 o ut t d y7 j0 ie ya;rcases step53 k (2221) with i0|i0;exact LB fun J=>w18 AIq 5 J n cm f0 j0 e0 d0 x v3 wax0 ya o ut t d y7 i0 g0;rcases step53 r (1367) with m0|m0;exact XF (q6 AHI 11 eq7 m0 n u4 i0 l hg);rcases splitGap53 u9 (by decide) (683) with o0|o0;exact XF (q2 AHA 20 o0 m m0);rcases step53 k (2224) with s0|s0;exact LB fun J=>w18 AIq 6 J wax0 n o0 s0 f0 j0 x ie v3 d0 o ut t d y7 cm ya;rcases step53 G (2054) with t0|t0;exact LB fun J=>w18 AIq 7 J wax0 n av v3 j0 x f0 s0 m v6 un t d y7 ya cm t0;rcases step53 k (2225) with w0|w0;exact XF (q7 AHK 3 wax0 n u4 m g0x0 d0 t0 w0);rcases splitGap53 u9 (by decide) (684) with a1|a1;exact XF (q7 AHK 4 eq7 u4 a1 t0 hg m w0 n);rcases step53 p (17088) with l1|l1;exact LB fun J=>w18 AIq 8 J wax0 n j0 f0 ya l1 g0x0 cm d0 o ut t d y7 m ie a1;rcases step53 k (2227) with f1|f1;exact LB fun J=>w18 AIq 9 J wax0 a1 f0 cm j0 f1 x ya d0 n o ut t d y7 v3 l1;rcases step53 p (17090) with m1|m1;exact LB fun J=>w18 AIq 10 J wax0 j0 m n cm g0x0 v4 f1 d0 o ut t d y7 u7 ya m1;rcases step53 w (2743) with n1|n1;exact LB fun J=>w18 AIq 11 J wax0 j0 cm m n x av f1 n1 v6 un t d y7 f0 ya v3;rcases step53 r (1371) with o1|o1;exact XF (q4 AHE 2 m u4 d0 o1 n1);rcases splitGap53 u9 (by decide) (685) with p1|p1;exact XF (q2 AHA 4 o1 m p1);exact LB fun J=>w18 AIq 12 J wax0 n cm f0 u7 x av m p1 v6 un t d y7 j0 ie ya
     ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩;rcases step53 k (2218) with l|l;exact XF (q9 AHO 4 lm j g0x0 m d0 l wax0 n high73);rcases step53 r (1365) with s|s;exact XF (q6 AHI 12 u4 s n high73 eq7 hg l);rcases splitGap53 u9 (by decide) (682) with e0|e0;exact XF (q2 AHA 21 s m e0);rcases step53 w (2733) with g0|g0;exact LB fun J=>w18 AIq 13 J j0 m e0 g0 x n lm o ya wax0 ut t d y7 j cm u5;rcases step53 G (2050) with i0|i0;exact LB fun J=>w18 AIq 14 J wax0 n g0 i0 ya j0 x m j lm o ut t d y7 d0 cm;rcases step53 i (0) with m0|m0;rcases step53 r (1367) with o0|o0;exact XF (q7 AHK 5 m0 o0 v3 i0 u4 d0 lm n);rcases splitGap53 u9 (by decide) (683) with s0|s0;exact XF (q2 AHA 22 o0 m s0);rcases step53 w (2737) with t0|t0;exact LB fun J=>w18 AIq 15 J s0 t0 lm cm j0 x n j u5 o ut t d y7 m wax0 ya;rcases step53 G (2053) with w0|w0;exact LB fun J=>w18 AIq 16 J wax0 m0 t0 w0 ya j0 x j lm o ut t d y7 m cm n;rcases step53 k (2225) with a1|a1;exact XF (q9 AHO 5 wax0 m0 g0x0 j a1 lm d0 w0 n);rcases splitGap53 u9 (by decide) (684) with l1|l1;exact XF (q7 AHK 6 eq7 hg n a1 w0 u4 m l1);rcases step53 w (2741) with f1|f1;exact LB fun J=>w18 AIq 17 J l1 f1 lm cm ya j0 x n j u5 o ut t d y7 m wax0;rcases step53 G (2056) with m1|m1;exact LB fun J=>w18 AIq 18 J wax0 m0 lm m1 ya j0 x j f1 o ut t d y7 m cm n;rcases step53 r (1371) with n1|n1;exact XF (q7 AHK 7 m0 n1 m1 v3 u4 d0 lm n);rcases splitGap53 u9 (by decide) (685) with o1|o1;exact XF (q2 AHA 4 n1 m o1);rcases step53 w (2745) with p1|p1;exact LB fun J=>w18 AIq 19 J o1 p1 lm cm j0 x n j u5 o ut t d y7 m wax0 ya;exact LB fun J=>w18 AIq 20 J wax0 m0 cm ya u4 j0 x j lm o ut t d y7 m p1 n;exact XF (q3 AHC 1 m0 d0 j m);exact XF (q6 AfG 1 u5 f0 v3 m j h0)
     ·exact LB fun J=>w18 AIq 21 J j0 f0 m n ya lm x d0 cm o ut t d y7 wax0 ie high73
     ·exact LB fun J=>w18 AIq 22 J j0 f0 cm d0 ya m x n lm o ut t d y7 wax0 ie high73
    ·rcases h.mains60 high with ⟨o,d0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0,h1⟩|⟨o,d0,f0,j0,h1⟩;exact LB fun J=>w18 AIq 23 J d0 av v4 v3 m x cm n lm v5 ya t d wax1 ge8 uv high73;exact LB fun J=>w18 AIq 24 J j0 n v3 d0 m f0 x cm u7 ya av ut t d wax1 ge8 high73;exact LB fun J=>w18 AIq 25 J j0 m cm high.w5 ya v4 x v3 u5 uv ut t d wax1 ge8 n high73;exact LB fun J=>w18 AIq 26 J j0 lm m n ya d0 x f0 cm o ut t d wax1 ge8 ie high73;exact LB fun J=>w18 AIq 27 J j0 f0 cm d0 ya m x n lm o ut t d wax1 ge8 ie high73
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact LB fun J=>w18 AIq 28 J av n la g0x1 v3 lm h.b0 m v6 u3 u5 ut t d y g0x0 ya high73
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact LB fun J=>w18 AIq 29 J av g0x1 la v3 lm n h.b0 m v6 u3 u5 ut t d y g0x0 ya high73
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact LB fun J=>w18 AIq 30 J av n la v3 g0x1 lm h.b0 m v6 u3 u5 ut t d y cm ya high73
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G256Pay73auxx589a0n1M:MixRules62 .aux 256 ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ 30079321057193024698394900337448493593296744752:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hc
  have y:=h.q.hL
  have u2:=h.q.hX
  have u3:=h.q.hv.2
  have u4:=h.q.he.1
  have u6:=h.q.hv.1
  have u7:=h.q.hi
  have u8:=h.q.hr
  have u9:=h.pay.pole.1
  have v1:=h.pay.pos
  have v2:=h.limit
  have v3:=hz.hw
  have v4:=h.q.he.2
  have v5:=h.pay.floor
  have v6:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨t,n,v0,d1⟩|⟨t,n⟩|⟨t,n⟩|⟨t,n⟩|⟨t,n⟩
  ·have mixZ:=pickZero73_0 (by decide) t mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m,f0,j0⟩|⟨o,m,f0,j0,h1⟩;exact w16 AH4 24 J u7 t erz ezr x v1 u9 un h.cz n v0 d1 j0;exact w16 AH4 25 J u7 t erz ezr x v1 u9 un n v0 d1 h1 j0
  ·have mixZ:=pickZero73_1 (by decide) t mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩|⟨o,m,f0⟩
   ·rcases h.noGPay with j|⟨j,h0⟩|j
    ·exact q8 AHM 8 h.so v3 u4 az j h.b0 u6 u3 t
    ·rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;exact w17 AIe 16 J v5 v3 u8 ezr u3 x erz l0 u6 av h.cz y u2 n m t
    ·rcases h.zeros60 with ⟨l,l0⟩|⟨l,l0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩
     ·rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 0 l s;exact w17 AIe 17 J j v3 az av x n0 erz u3 ezr h.cz y u2 n m u6 t
     ·exact w17 AIe 18 J j v2 ez ezr u3 x l0 u9 h.cz y u2 n m u7 t
     ·rcases h.zero67plus with s|s|s|s|⟨s,n0⟩|s|s|s;exact q1 Afw 0 s l;exact q3 AfA 1 s l0;exact w17 AIe 19 J r0 ezr u4 u3 x v3 y0 u9 un h.cz y u2 n m s t;exact w17 AIe 20 J s erz u3 x v3 u4 l ut h.cz y u2 n m v2 t;exact w17 AIe 21 J s erz u3 x ezr v2 n0 u9 un h.cz y u2 n m u4 t;exact w17 AIe 22 J s u3 u6 ezr y0 x erz u4 l ut h.cz y u2 n m t;exact w17 AIe 23 J s u3 v2 u8 x u4 erz ezr ut h.cz y u2 n m u6 t;exact w17 AIe 24 J s u3 v2 erz u6 x u4 u9 h.cz y u2 n m ezr t
     ·rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩
      ·rcases h.alignedZero73 l l0 with ⟨d,alignedPay⟩|⟨⟨d,p0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with g0|g0;exact w17 AIe 25 J r0 u8 u4 u3 x ezr d u9 un h.cz y u2 n m g0 t;exact w17 AIe 26 J g0 u6 u3 x erz v2 l ut h.cz y u2 n m u4 t;rcases alignedPay with g0|⟨g0,u0⟩;exact w17 AIe 27 J r0 p0 u4 u8 x ezr u3 u9 un h.cz y u2 n m g0 t;exact w17 AIe 28 J g0 u0 v2 u8 x s u3 l ut h.cz y u2 n m re t;exact w17 AIe 29 J r0 d u4 x ezr u8 erz u9 u6 h.cz y u2 n m u3 t;rcases alignedPay with g0|g0;exact w17 AIe 30 J d u8 u4 u3 x ezr r0 u9 un h.cz y u2 n m g0 t;exact w17 AIe 31 J g0 erz u3 x u6 v2 u4 l ut h.cz y u2 n m u8 t;rcases alignedPay with g0|g0;exact w17 AIg 0 J d u8 r0 u4 x ezr u3 u9 un h.cz y u2 n m g0 t;exact w17 AIg 1 J g0 erz v2 u4 x u6 u3 l ut h.cz y u2 n m u8 t
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       exact w17 AIg 2 J r0 vr ez j x u7 u3 uv ut h.cz y u2 n m n0 t
     ·exact w17 AIg 3 J r0 u3 l y0 x erz ez u6 ut h.cz y u2 n m u8 t
     ·rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩
      ·rcases h.alignedZero73 l l0 with ⟨d,alignedPay⟩|⟨⟨d,p0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with g0|g0;exact w17 AIg 4 J r0 u8 u4 x ezr d erz un u9 h.cz y u2 n m g0 t;exact w17 AIa 2 J g0 u4 u6 x u3 v2 l ut h.cz y u2 n m erz t;rcases alignedPay with g0|⟨g0,u0⟩;exact w17 AIg 5 J p0 u3 d u4 x u8 ezr u9 un h.cz y u2 n m g0 t;exact w17 AIg 6 J u0 u3 g0 u4 x erz ezr u9 un h.cz y u2 n m v2 t;exact w17 AIg 7 J r0 d u4 u8 x erz u3 v3 l ut h.cz y u2 n m t;rcases alignedPay with g0|g0;exact w17 AIg 8 J d u8 u4 u3 x ezr r0 u9 un h.cz y u2 n m g0 t;exact w17 AIg 9 J g0 u8 u4 u3 x erz v2 v3 l ut h.cz y u2 n m t;rcases alignedPay with g0|g0;exact w17 AIg 10 J d u8 u4 ezr x r0 u3 u9 un h.cz y u2 n m g0 t;exact w17 AIg 11 J g0 u8 v2 u4 x erz u3 v3 l ut h.cz y u2 n m t
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       rcases h.zero67 with d|d|d|⟨d,p0⟩|d|d|d;exact q1 Afw 0 d l;exact q3 AfA 1 d l0;exact w17 AIg 12 J r0 u7 s ezr x vr d un u9 h.cz y u2 n m n0 t;exact w17 AIg 13 J r0 p0 vr ez x u7 u4 uv ut h.cz y u2 n m n0 t;exact w17 AIg 14 J r0 d ez vr x u7 u3 uv ut h.cz y u2 n m n0 t;exact w17 AIg 15 J d vr ez u3 x u7 r0 uv ut h.cz y u2 n m n0 t;exact w17 AIg 16 J d vr ez u7 x r0 u3 uv ut h.cz y u2 n m n0 t
     ·rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩
      ·rcases h.alignedZero73 l l0 with ⟨d,alignedPay⟩|⟨⟨d,p0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with g0|g0;exact w17 AIg 17 J r0 u8 u4 x erz d un u9 ezr h.cz y u2 n m g0 t;exact w17 AIa 2 J g0 u4 u6 x u3 v2 l ut h.cz y u2 n m erz t;rcases alignedPay with g0|⟨g0,u0⟩;exact w17 AIg 18 J r0 p0 u4 u8 x ezr u3 u9 un h.cz y u2 n m g0 t;exact w17 AIg 19 J u0 u4 g0 erz x ezr u3 u9 un h.cz y u2 n m v2 t;exact w17 AIg 20 J r0 d v3 u8 x erz u3 l ut h.cz y u2 n m u4 t;rcases alignedPay with g0|g0;exact w17 AIg 21 J d u3 u4 u8 x ezr r0 u9 un h.cz y u2 n m g0 t;exact w17 AIg 22 J g0 u3 v3 u8 x erz v2 l ut h.cz y u2 n m u4 t;rcases alignedPay with g0|g0;exact w17 AIg 23 J d ezr u4 u8 x r0 u3 u9 un h.cz y u2 n m g0 t;exact w17 AIg 24 J g0 erz u4 u8 x v2 u3 l ut h.cz y u2 n m v3 t
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       rcases h.zero67 with d|d|d|⟨d,p0⟩|d|d|d;exact q1 Afw 0 d l;exact q3 AfA 1 d l0;exact w17 AIg 25 J r0 u7 u4 ezr x vr d un u9 h.cz y u2 n m n0 t;exact w17 AIg 26 J r0 p0 vr ez x u7 u4 uv ut h.cz y u2 n m n0 t;exact w17 AIg 27 J r0 d ez vr x u7 u3 uv ut h.cz y u2 n m n0 t;exact w17 AIg 28 J d u3 ez vr x u7 r0 uv ut h.cz y u2 n m n0 t;exact w17 AIg 29 J d u7 ez vr x r0 u3 uv ut h.cz y u2 n m n0 t
   ·rcases h.noGPay with j|⟨j,h0⟩|j;exact q8 AHM 9 v3 u4 az j h.b0 u6 u3 h.so t;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;exact w17 AIg 30 J m v3 u8 ezr u3 x erz l0 u6 av v5 y u2 n f0 t;exact w17 AIg 31 J m u8 ez az v3 x u6 u3 ut j y u2 n f0 ezr t
  ·have mixZ:=pickZero73_2 (by decide) t mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩
   ·exact w17 AIi 0 J rb v3 u8 az v5 x u6 u3 ezr h.cz y u2 n m ez t
  ·have mixZ:=pickZero73_3 (by decide) t mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩
   ·exact w17 AIi 1 J rb v3 u8 az v5 x u6 u3 ezr h.cz y u2 n m ez t
  ·have mixZ:=pickZero73_4 (by decide) t mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,m,f0⟩|⟨o,m,f0⟩|⟨o,m⟩
   ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩
    ·rcases h.fix with l|⟨l,l0,y0⟩;rcases splitGap53 v6 (by decide) (31) with s|s;exact q6 AHI 5 kwz s u6 ez t;rcases h.zeros60 with ⟨d,p0⟩|⟨d,p0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩;exact q1 Afw 0 d l;rcases splitGap53 (remAeps73 a) (by decide) (0) with g0|g0;rcases step53 r (64) with i0|i0;exact w16 AH4 26 J l i0 s j x h.q.hK kwz u7 v1 ut h.cz y m n f0;exact w18 AIq 31 J j v4 i0 ay x p0 u7 v1 l ut h.cz y m n f0 g0 o;rcases step53 k (0) with i0|i0;rcases step53 r (64) with m0|m0;exact w16 AH4 27 J j s m0 x l u7 v1 uk ut h.cz y m n f0 kwz;exact w16 AH4 28 J i0 h.so ez m0 u6 x h.b0 v1 l ut h.cz y m n f0 o;exact w16 AH4 29 J j ez s u7 x i0 v1 l ut h.cz y m n f0 o;exact w17 AIa 3 J ez u6 h.so p0 x h.b0 x0 v5 l ut h.cz y m n f0 u3 t;exact w17 AIi 2 J z0 ez h.so p0 x h.b0 x0 j l ut h.cz y m n f0 v4 t;exact w17 AIa 3 J ez u6 h.so p0 x h.b0 x0 v5 l ut h.cz y m n f0 u3 t;exact w17 AIi 3 J v4 j h.so p0 x h.b0 z0 x0 l ut h.cz y m n f0 ez t;exact w17 AIi 4 J u4 u6 h.so p0 x h.b0 z0 x0 l ut h.cz y m n f0 ez t;rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 1 s l;rcases h.uCases with d|⟨d,p0,x0,z0,g1⟩;rcases splitGap53 v6 (by decide) (31) with g0|g0;exact q6 AHI 1 kwz u6 ez g0 t;rcases splitGap53 h.modT (by decide) (0) with i0|i0;exact q2 Afy 2 l d i0;exact w16 AH4 30 J i0 d g0 j x h.b0 h.so u7 v1 h.cz y m n f0 v4 o;rcases splitGap53 v6 (by decide) (31) with g0|g0;exact q6 AHI 1 kwz u6 ez g0 t;rcases step53 T (10) with i0|i0;exact w17 AIi 5 J v4 n0 i0 ez x g1 av j h.cz y m n f0 d t;rcases splitGap53 h.modT (by decide) (2) with m0|m0;exact q2 AHA 2 i0 m0 um;exact w16 AH4 31 J m0 v4 g0 um x g1 v1 j h.cz y m n f0 u7 o
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,l0⟩;exact w16 AH6 0 J l ez ut u7 x h.b0 h.so v1 j h.cz y m n f0 uv t;rcases splitGap53 v6 (by decide) (32) with s|s;exact q5 AHG 0 j s l0 ve t;exact w16 AH6 1 J ut s u7 x l j v1 uv h.cz y m n f0 o
   ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩
    ·rcases h.fix with l|⟨l,l0,y0⟩;rcases splitGap53 v6 (by decide) (31) with s|s;exact q6 AHI 5 kwz s u6 ez t;rcases h.zeros60 with ⟨d,p0⟩|⟨d,p0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩;exact q1 Afw 1 l d;rcases splitGap53 (remAeps73 a) (by decide) (0) with g0|g0;rcases step53 r (64) with i0|i0;exact w16 AH6 2 J m l i0 s j x h.q.hK kwz u7 v1 ut y u2 n f0;exact w18 AIs 0 J m v4 i0 ay x p0 u7 v1 l ut j y u2 n f0 g0 o;rcases step53 k (0) with i0|i0;rcases step53 r (64) with m0|m0;exact w16 AH6 3 J m j s m0 x l u7 v1 uk ut y u2 n f0 kwz;exact w16 AH6 4 J m h.so ez m0 u6 x h.b0 v1 l ut i0 y u2 n f0 o;exact w16 AH6 5 J m ez s u7 x i0 v1 l ut j y u2 n f0 o;exact w17 AIa 4 J m u6 h.so p0 x h.b0 x0 v5 l ut ez y u2 n f0 u3 t;exact w17 AIi 6 J m ez h.so p0 x h.b0 x0 j l ut z0 y u2 n f0 v4 t;exact w17 AIa 4 J m u6 h.so p0 x h.b0 x0 v5 l ut ez y u2 n f0 u3 t;exact w17 AIi 7 J m j h.so p0 x h.b0 z0 x0 l ut v4 y u2 n f0 ez t;exact w17 AIi 8 J m u6 h.so p0 x h.b0 z0 x0 l ut u4 y u2 n f0 ez t;rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 1 s l;rcases h.uCases with d|⟨d,p0,x0,z0,g1⟩;rcases splitGap53 v6 (by decide) (31) with g0|g0;exact q6 AHI 1 kwz u6 ez g0 t;rcases splitGap53 h.modT (by decide) (0) with i0|i0;exact q2 Afy 4 d i0 l;exact w16 AH6 6 J m d g0 j x h.b0 h.so u7 v1 i0 y u2 n f0 v4 o;rcases splitGap53 v6 (by decide) (31) with g0|g0;exact q6 AHI 1 kwz u6 ez g0 t;rcases step53 T (10) with i0|i0;exact w17 AIi 9 J m n0 i0 ez x g1 av j v4 y u2 n f0 d t;rcases splitGap53 h.modT (by decide) (2) with m0|m0;exact q2 AHA 3 m0 um i0;exact w16 AH6 7 J m v4 g0 um x g1 v1 j m0 y u2 n f0 u7 o
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,l0⟩;exact w16 AH6 8 J m ez ut u7 x h.b0 h.so v1 j l y u2 n f0 uv t;rcases splitGap53 v6 (by decide) (32) with s|s;exact q5 AHG 0 j s l0 ve t;exact w16 AH6 9 J m ut s u7 x l j v1 uv y u2 n f0 o
   ·exact w16 AH6 10 J ez kwz x u7 kz v1 uv ut h.cz y u2 n m uk o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have t:=h.q.hc
  have x:=h.q.hX
  have y:=h.q.hL
  have d:=h.q.he.1
  have u0:=h.pay.pos
  have u1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨l,n⟩|⟨l,n⟩|⟨l,n,v0⟩|⟨l,n,v0⟩|⟨l,n⟩
  ·obtain ⟨o,m⟩:=jointFarLeft73 mix l
   rcases hf with j|j;exact w18 AIs 1 J s j ie h.q.he.2 u1 t av u0 uk ut h.cz y x n m uv hg;exact w18 AIs 2 J l j ie h.so h.q.ha t h.b0 d s u0 av ut h.cz y x n m hg
  ·obtain ⟨o,m,f0⟩:=jointFarOne73 mix l (by decide)
   rcases hf with j|j;exact w17 AIi 10 J h.so l s t h.b0 ie j u0 uv ut h.cz y x n f0 d hg;exact w18 AIs 3 J h.so l ie d s t h.b0 av j u0 h.pay.pole.1 un h.cz y x n f0 hg
  ·rcases jointFarTwo73 mix l hp (by decide) with ⟨o,m,f0⟩|⟨o,m⟩;exact w17 AIi 11 J u0 h.so ie her gr h.b0 t d s ut h.cz m x v0 f0 um l;exact w18 AIs 4 J hw u1 ie d gr av cm s uv ut h.cz y x v0 m t o
  ·obtain ⟨o,m⟩:=jointFarRest73 mix l (by decide) (by decide)
   exact w18 AIs 5 J hw u1 ie av d gr ut cm uv s h.cz y x v0 m t l
  ·obtain ⟨o,m⟩:=jointFarRest73 mix l (by decide) (by decide)
   exact w18 AIs 6 J hw u1 ie av d gr uv cm s ut h.cz y x n m t l
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.pay.pos
  have x:=h.q.he.1
  have u1:=h.q.hc
  have u3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨o,d0⟩:=mixCell
    rcases nu with j|j;exact w19 AIw 19 J hk x h.so u3 j u1 h.b0 ie m n av ut h.cz o hX wax1 d0 lmu hg;exact w18 AIs 7 J h.so hk m j u1 h.b0 ie n uv ut h.cz o hX wax1 d0 lmu x hg
   ·obtain ⟨o,d0,f0,d⟩:=mixCell
    rcases nu with j|j;exact w19 AIw 20 J hk x h.so u3 j u1 h.b0 ie m n av ut h.cz wax3 o hg d xmu wax1;exact w18 AIs 8 J h.so hk m j u1 h.b0 ie n uv ut h.cz wax3 o hg d xmu x wax1
   ·obtain ⟨o,d0,f0,d⟩:=mixCell
    rcases nu with j|j
    ·exact w19 AIw 21 J hk x h.so u3 o u1 h.b0 ie m n av ut h.cz hg j d xmu lmu wax3
    ·have l:=j
     rcases step53 k (42) with s|s;exact w18 AIs 9 J hk ie h.so wax0 u1 h.b0 lmu s n um ut h.cz hg j d xmu h.q.hv.1 wax3;rcases h.fix with e0|⟨e0,p0,x0⟩;exact w18 AIs 10 J h.so hk m wax0 u1 h.b0 ie n uv ut h.cz hg j d xmu lmu e0 wax3;rcases h.cash67 with g0|⟨g0,u0⟩;exact q1 Afw 0 e0 g0;rcases splitGap53 h.modT (by decide) (0) with i0|i0;exact w18 AIs 11 J x0 hk x e0 wax2 g0x0 uv m i0 av h.cz cm d wax1 s wax3;exact w18 AIs 12 J hk p0 i0 ie wax0 u1 s m n h.cz hg j d xmu lmu um wax3
   ·obtain ⟨o,d0,f0⟩:=mixCell
    exact w17 AIi 12 J m ur re x ie g0x0 h.q.hs n uk ut h.cz wax1 cm wax0 wax2 f0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o;rcases nu with j|j;exact w20 AIy 4 J hk x h.so u3 o m h.b0 ie cm n av ut h.cz y hX xmu2 y2 lmu2 j g0x0;exact w20 AIy 5 J cm hk j u3 o h.so h.b0 x ie m ut h.cz y n xmu lmu2 xmu2 y2 av g0x0;rcases nu with j|j;exact w20 AIy 6 J cm hk o u3 j h.so h.b0 x ie m ut h.cz xmu2 y2 lmu n y xmu av g0x0;rcases nearDiv53 nuq2 with l|⟨l,l0⟩;exact w19 AIw 22 J h.so hk m o ie h.b0 cm n uv ut h.cz y y2 xmu2 l lmu2 j x g0x0;rcases h.bucket hg with s|⟨s,n0⟩|⟨s,n0⟩|⟨s,n0⟩;exact q1 AHy 2 s g0x0;exact w19 AIw 23 J h.q.hK l m y2 h.q.hs x ie n ur ut h.cz l0 n0 rv xmu2 y j g0x0;exact w19 AIw 24 J h.q.hK l m n0 y2 x ie n ur ut h.cz l0 h.q.hs rv xmu2 y j s;exact w19 AIw 25 J h.q.hK l m n0 y2 x ie n ur ut h.cz l0 h.q.hs rv xmu2 y j cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have t:=h.q.hX
  have x:=h.q.hL
  have d:=h.q.he.1
  have u2:=h.q.hi
  have u5:=h.q.hv.1
  have u6:=h.pay.pos
  have u8:=h.q.hv.2
  have u9:=h.q.ha
  have v2:=h.q.he.2
  have v5:=h.q.hc
  have v6:=h.pay.floor
  have v7:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AHM 10 hw m h.b0 u8 u5 h.so u9 wax0 hg
   ·exact q8 AHM 11 u5 u9 u8 wax0 h.b0 hw h.so m hg
   ·obtain ⟨o,d0,f0⟩:=mixCell
    exact w18 AIs 13 J hw u5 ut av ie h.so v5 h.b0 u9 hg m u6 h.cz wax1 t wax2 f0 wax0
   ·obtain ⟨o,d0⟩:=mixCell
    rcases step53 r (230) with j|j;rcases splitGap53 h.q.hp (by decide) (114) with l|l;exact q9 AHO 6 l m v2 u5 u9 h.so h.b0 hg u8 wax0;exact q9 AHO 7 l m h.so u9 j h.b0 wax0 hg u5 ie;rcases h.uCases with l|⟨l,l0,y0,r0,t1⟩;rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;rcases splitGap53 h.q.hp (by decide) (115) with n|n;exact w18 AIs 14 J n u6 l j la g0x0 h.b0 s h.so cm m ut h.cz x t wax1 d0 wax0;rcases step53 k (141) with g0|g0;exact w17 AIi 13 J n cm u6 l g0 ie g0x0 h.b0 h.so ut h.cz x t wax1 d0 u5 wax0;exact w17 AIi 14 J d n wax0 u6 u2 g0x0 s l cm ut h.cz x t wax1 d0 g0;rcases splitGap53 h.q.hp (by decide) (115) with n|n;exact q6 AHI 13 n wax0 v2 e1 n0 hg m;exact w18 AIs 15 J n v6 wax0 uv s u2 g0x0 cm m ut h.cz x t wax1 d0 n0 ie;rcases step53 k (141) with s|s;rcases step53 e (0) with n|n;exact q9 AHO 8 h.so u5 ie s h.b0 hg y0 m n wax0;exact w18 AIs 16 J hg uv l0 u8 h.so v5 h.b0 n y0 m l h.cz x t wax1 d0 u6 wax0;rcases h.fix with n|⟨n,p0,x0⟩;exact q1 Afw 0 l0 n;rcases h.cash67 with g0|⟨g0,u0⟩;exact q1 Afw 1 g0 l0;exact w18 AIs 17 J u6 d cm av s u2 g0x0 uv u0 m h.cz x t wax1 d0 l wax0
   ·obtain ⟨o,d0,f0,j0⟩:=mixCell
    exact w18 AIs 18 J h.b0 m h.so d u2 v5 ie u6 j0 av h.pay.pole.1 un h.cz wax1 wax2 wax3 hg wax0
   ·obtain ⟨o,d0,f0⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with j|j;exact w18 AIs 19 J ie h.b0 av h.so m v5 u9 u6 hg j u5 ut h.cz x wax1 wax2 f0 wax0;rcases h.uCases with l|⟨l,l0,y0,r0,t1⟩;rcases h.highCash64 high with ⟨s,n0⟩|s|⟨s,n0,c1,e1⟩|⟨s,n0,c1,e1⟩;exact w17 AIi 15 J j h.b0 l g0x0 s d u2 u6 cm h.so h.cz x wax1 wax2 f0 ie wax0;exact w18 AIs 20 J ie m j u6 d cm g0x0 l u2 ut h.cz x wax1 wax2 f0 s wax0;exact w18 AIs 21 J ut m l h.so ie v5 h.b0 hg u6 u2 n0 h.cz x wax1 wax2 f0 d wax0;exact w18 AIs 22 J v6 v2 m h.so u8 v5 h.b0 c1 hg l ut h.cz x wax1 wax2 f0 u5 wax0;exact w18 AIs 23 J h.b0 m h.so u6 y0 ie v5 d hg l0 l h.cz x wax1 wax2 f0 uv wax0
   ·obtain ⟨o,d0,f0,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0,j1⟩|⟨j,h0,q0,k0,j1⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;exact w18 AIs 24 J v6 cm m ie u2 g0x0 lm l0 v7 d av h.cz wax1 t wax2 f0 wax0;rcases splitGap53 h.q.hp (by decide) (85) with l|l;rcases step53 r (170) with s|s;exact q7 AHK 8 u5 u8 h0 s lm hg m u9;rcases h.vCases with n|⟨n,p0,x0,z0,g1,u1⟩;rcases step53 p (798) with g0|g0;exact q9 AHO 9 k0 m u8 u5 g0x0 h0 v2 g0 l wax0;rcases step53 k (213) with i0|i0;exact w18 AIs 25 J m l i0 u8 s g0x0 cm g0 q0 j ut h.cz wax1 t wax2 f0 wax0;exact w18 AIs 26 J k0 l u8 av v2 hg v5 i0 m h.pay.pole.1 un h.cz wax1 t wax2 f0 wax0;exact q7 AHK 9 m n p0 v7 hg u8 l v2;rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;rcases h.highCash64 high with ⟨n,p0⟩|n|⟨n,p0,x0,z0⟩|⟨n,p0,x0,z0⟩;exact q1 Afw 1 j n;exact w18 AIs 27 J k0 m d u2 ie g0x0 cm l j ut h.cz wax1 t wax2 f0 n wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with g0|g0;exact q2 Afy 20 p0 ay g0;rcases step53 p (829) with i0|i0;exact w18 AIs 28 J z0 m s l ie i0 g0x0 h0 cm j ut h.cz wax1 t wax2 f0 wax0;exact w18 AIs 29 J h0 m s d g0x0 p0 i0 u2 j ut h.cz wax1 t wax2 f0 cm wax0;exact w18 AIs 30 J z0 s h0 u2 m g0x0 cm x0 j ut h.cz wax1 t wax2 f0 l wax0;exact w18 AIs 31 J k0 ie s m g0x0 u2 cm l uv ut h.cz wax1 t wax2 f0 n0 wax0;rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩;rcases h.highCash64 high with ⟨s,n0⟩|s|⟨s,n0,c1,e1⟩|⟨s,n0,c1,e1⟩;exact q1 Afw 0 s j;rcases step53 i (0) with n|n;exact w18 AIu 0 J k0 cm l lm g0x0 n h0 m j ut h.cz wax1 t wax2 f0 wax0;exact q3 AHC 0 l v2 h0 n;exact w18 AIu 1 J l cm e1 m h0 g0x0 u2 c1 j ut h.cz wax1 t wax2 f0 n0 wax0;exact w18 AIu 2 J e1 cm lm g0x0 v2 h0 l j ut h.cz wax1 t wax2 f0 m wax0;exact q6 AfG 1 u2 q0 v7 v2 l l0;exact w18 AIu 3 J k0 u5 d m lm g0x0 h0 cm j ut h.cz wax1 t wax2 f0 ie wax0;exact w18 AIu 4 J k0 d cm h0 m g0x0 u5 lm j ut h.cz wax1 t wax2 f0 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,d0⟩:=mixCell
     exact w18 AIu 5 J v6 u5 lm ie m g0x0 d cm v7 av ut h.cz x t y7 d0 wax0
    ·obtain ⟨o,d0⟩:=mixCell
     exact w18 AIu 6 J ge8 v6 lm ut u5 av g0x0 ie cm v7 d m h.cz x t wax1 d0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w18 AIu 7 J u2 m d g0x1 u9 lm h.b0 ie h.so u6 av ut h.cz x t y y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w18 AIu 8 J u2 g0x1 d u9 lm m h.b0 ie h.so u6 av ut h.cz x t y y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w18 AIu 9 J u2 m d u9 g0x1 lm h.b0 ie h.so u6 av ut h.cz x t y y2 g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G512Pay73Mainx188a0n0:Rules53 .g 512 ⟨6158175166527164904701601945538541568,0,-235676789234520096494447436333004107776,-2488442724890581216945764709466456696,120326837342150629464169482875968510584,-117838394617260048247223718166502053888,-8646617891417746121647366655004998264,0,334051747177041949322399329332628364340,380861074520472844839726187420256673792,5584010972536644167126105811048175616,8351667573750300651123201859838041728,-65171302114368609786737373650856048514,0,6562826903944971392215716642412581232,3927375259594416398332891687184303393,3015318746645052780319536891072534823⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hv.2
  have y:=h.q.hL
  have d:=h.q.hX
  have u0:=h.q.hr
  have u1:=h.q.hv.1
  have u3:=h.q.he.1
  have u4:=h.limit
  have u5:=h.pay.pole.1
  have u6:=hz.hw
  have u9:=h.pay.pos
  have v3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,v0,d1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·rcases h.zeros60 with ⟨o,d0⟩|⟨o,d0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩
   ·exact w14 AHQ 2 J m ez u1 ezr t h.bi h.so u9 un n v0 d1 o
   ·rcases step53 k (-1) with j|j
    ·exact w14 AHQ 3 J h.q.hs u0 re t h.so x m u9 uk ut n v0 d1 j
    ·rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩
     ·rcases step53 r (0) with s|s;exact w14 AHQ 4 J m ezr t h.bi s j u9 u5 un n v0 d1;exact w14 AHQ 5 J m ezr l t h.bi ez u9 ue ut n v0 d1 erz s
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact w15 AHU 22 J m d0 ez vr x t h.bi h.q.hi u9 uv ut n v0 d1 l0
   ·exact w15 AHU 23 J h.so ezr ez m t h.bi h.q.hi f0 u9 u5 un n v0 d1 d0
   ·exact w15 AHS 0 J f0 ez m x t h.b0 av h.q.hi u9 u5 h.so n v0 d1 d0
   ·exact w15 AHS 0 J f0 ez m x t h.b0 av h.q.hi u9 u5 h.so n v0 d1 d0
   ·exact w15 AHU 24 J j0 f0 ez m t h.b0 x u9 o ut n v0 d1 h.so d0
   ·exact w15 AHU 25 J j0 f0 ez m t h.b0 h.so x u9 o ut n v0 d1 d0
  ·rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 13 h.so u6 az o h.b0 u1 x u3 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w15 AHU 26 J x u6 u0 ezr av t h.bi erz h0 u1 v3 y d n m;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;exact w15 AHU 27 J x u6 o az u1 t h.bi l0 erz ezr av y d n m;exact w15 AHU 28 J o u4 ez u0 x t h.bi h0 j ut y d n u1 m;rcases h.zero67plus with l|l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l h0;exact w15 AHU 29 J k0 ez ezr x t h.bi u6 q0 u5 un y d n l m;exact w15 AHU 30 J l erz x t h.bi u6 u3 j ut y d n u4 m;exact w15 AHU 31 J l u0 x t h.bi ezr u4 l0 j ut y d n u1 m;exact w15 AHW 0 J l x u0 u1 t h.bi q0 u3 j ut y d n erz m;exact w15 AHW 1 J l x u4 u0 t h.bi u3 erz ezr ut y d n u1 m;exact w15 AHW 2 J l x u4 erz u0 t h.bi u3 u1 ut y d n ezr m;rcases h.alignedZero73 j h0 with ⟨l,alignedPay⟩|⟨⟨l,l0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with s|s;exact w15 AHW 3 J k0 u0 u3 x t h.bi ezr l u5 un y d n s m;exact w15 AHW 4 J s erz u3 t h.bi x u4 j ut y d n u1 m;rcases alignedPay with s|⟨s,n0⟩;exact w15 AHW 5 J k0 l0 u1 u0 t h.bi ezr x u5 un y d n s m;exact w15 AHW 6 J u4 n0 u0 u1 t h.bi x erz j ut y d n u3 m;exact w15 AHW 7 J k0 l erz t h.bi j x u3 u1 ut y d n u0 m;rcases alignedPay with s|s;exact w15 AHW 8 J l u0 u1 x t h.bi ezr k0 u5 un y d n s m;exact w15 AHW 9 J s erz x t h.bi u1 u4 u3 j ut y d n u0 m;rcases alignedPay with s|s;exact w15 AHW 10 J l u0 k0 u1 t h.bi ezr x u5 un y d n s m;exact w15 AHW 11 J s erz u4 u3 t h.bi j x u1 ut y d n u0 m;exact w15 AHW 12 J k0 x ez u1 t h.bi erz q0 j ut y d n u0 m;rcases h.alignedZero73 j h0 with ⟨l,alignedPay⟩|⟨⟨l,l0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with s|s;exact w15 AHW 13 J k0 u0 u3 t h.bi ezr l x un u5 y d n s m;exact w15 AHS 1 J s u3 erz t h.bi x u4 j ut y d n u1 m;rcases alignedPay with s|⟨s,n0⟩;exact w15 AHW 14 J l0 x l u3 t h.bi u0 ezr u5 un y d n s m;exact w15 AHW 15 J n0 x s u3 t h.bi u0 ezr u5 u1 y d n u4 m;exact w15 AHW 16 J k0 l u3 u0 t h.bi erz x u6 j ut y d n m;rcases alignedPay with s|s;exact w15 AHW 17 J l u0 u3 x t h.bi ezr k0 u5 un y d n s m;exact w15 AHW 18 J s u0 u1 x t h.bi erz u4 u6 j ut y d n m;rcases alignedPay with s|s;exact w15 AHW 19 J l u0 k0 u3 t h.bi ezr x u5 un y d n s m;exact w15 AHW 20 J s u0 u4 u1 t h.bi erz x u6 j ut y d n m;rcases h.alignedZero73 j h0 with ⟨l,alignedPay⟩|⟨⟨l,l0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with s|s;exact w15 AHW 21 J k0 u0 u3 t h.bi u5 l ezr un x y d n s m;exact w15 AHS 1 J s u3 erz t h.bi x u4 j ut y d n u1 m;rcases alignedPay with s|⟨s,n0⟩;exact w15 AHW 22 J k0 l0 re u0 t h.bi ezr x u5 un y d n s m;exact w15 AHW 23 J n0 u3 s u0 t h.bi ezr x u5 u1 y d n u4 m;exact w15 AHW 24 J k0 l u6 u0 t h.bi erz x j ut y d n u1 m;rcases alignedPay with s|s;exact w15 AHW 25 J l x u3 u0 t h.bi ezr k0 u5 un y d n s m;exact w15 AHW 26 J s x u6 u0 t h.bi erz u4 j ut y d n u1 m;rcases alignedPay with s|s;exact w15 AHW 27 J l u3 k0 u0 t h.bi ezr x u5 un y d n s m;exact w15 AHW 28 J s u6 u4 u0 t h.bi erz x j ut y d n u1 m
  ·rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 14 h.so u6 az o h.b0 u1 x u3 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w15 AHW 29 J x u6 u0 ezr av t h.bi erz h0 u1 v3 y d n m;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩;exact w15 AHW 30 J h0 u6 ez az u0 t h.bi u1 x o y d n ezr m;exact w15 AHW 31 J o u4 ez u0 x t h.bi h0 j ut y d n u1 m;exact w15 AHY 0 J k0 erz u1 x t h.bi u6 u4 j ut y d n m;exact w15 AHY 1 J k0 ezr ez o t h.bi u1 x u5 u0 y d n u4 m;exact w15 AHY 2 J k0 x ez u1 t h.bi erz q0 j ut y d n u0 m;exact w15 AHY 3 J k0 o ez ezr t h.bi u0 x j ut y d n u4 m;exact w15 AHY 4 J k0 o ez ezr t h.bi u0 x j ut y d n u4 m
  ·rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 15 h.so u6 az o h.b0 u1 x u3 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w15 AHY 5 J x u6 u0 ezr av t h.bi erz h0 u1 v3 y d n m;exact w15 AHY 6 J o u0 ez az u6 t h.bi u1 x ut y d n ezr m
  ·exact w14 AHQ 6 J ez kwz x t h.bi h.q.hi kz u9 uv ut y d n m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have u1:=h.q.hv.1
  have u2:=h.pay.floor
  have u3:=h.q.he.1
  have u4:=h.q.hK
  have u5:=h.q.he.2
  have u6:=h.pay.pos
  have u7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨d,m⟩|⟨d,m⟩|⟨d,m,v0⟩|⟨d,m,v0⟩|⟨d,m⟩;rcases h.fix with o|⟨o,d0,f0⟩;rcases hf with j|j;rcases step53 p (20429) with l|l;rcases step53 w (-5126) with s|s;exact q7 AfI 14 u1 h.q.ha u2 l ie u7 u4 s;rcases splitMultiple53 hb0 (by decide) (-49) with y|y;exact w16 AH6 11 J cm u2 u5 u4 ie n h.bi av u1 s uk ut t x m y;exact w16 AH6 12 J o j ie u2 u4 n h.bi u1 u5 y av ut t x m hg;rcases step53 w (-5126) with s|s;rcases step53 p (20433) with y|y;rcases splitMultiple53 hb0 (by decide) (-49) with g0|g0;exact w16 AH6 13 J y u7 u4 uk ie n h.bi u1 u2 cm av ut t x m g0;exact q8 AfM 16 u1 lf ut u7 g0 s o y;rcases splitMultiple53 hb0 (by decide) (-49) with g0|g0;exact w15 AHY 7 J lf u5 o uk ie n h.bi u1 cm ut t x m g0;exact w15 AHY 8 J u1 j ie lf ut u7 n h.bi g0 hg s o t x m;rcases splitGap53 h.q.hp (by decide) (511) with y|y;rcases splitMultiple53 hb0 (by decide) (-49) with g0|g0;exact q6 AHI 14 s u5 u1 u7 y u4 g0;exact w15 AHY 9 J u4 j ie g0 o n h.bi u5 y hg ut t x m l;exact w16 AH6 14 J u1 cm u3 o ie n h.bi u2 av y u4 ut t x m lf;exact w16 AH6 15 J d j ie h.so h.q.ha n h.b0 u3 h.q.hi u6 av ut t x m hg;rcases hf with j|j;exact w16 AH6 16 J ie j f0 h.q.ha u2 n h.bi u1 u5 u6 av t x m uk hg;exact w16 AH6 17 J u3 j h.so d ie o n h.b0 av u6 un t x m hg;rcases hf with o|o;exact w15 AHY 10 J h.so d u3 h.q.hi n h.bi ie o u6 ut t x m um hg;exact w16 AH6 18 J h.so d ie u3 n h.b0 av o u6 h.pay.pole.1 un t x m hg;exact w15 AHY 11 J u6 h.so ie her n h.bi u3 cm h.q.hi ut t x v0 um d;exact w16 AH6 19 J hw u2 ie u3 her n h.bi ut cm av h.q.hi t x v0 um d;exact w16 AH6 20 J hw u2 ie u3 her n h.bi av cm h.q.hi ut t x m um d
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.he.1
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with o|o;exact w17 AIi 16 J hk j h.so h.q.ha o n h.b0 ie l m av ut wax0 hX wax1 lmu hg;exact w16 AH6 21 J h.so hk j o n h.bi l ie m ut wax0 hX wax1 lmu um hg;rcases nu with o|o;exact w17 AIi 17 J hk j h.so h.q.ha o n h.b0 ie l m av ut wax3 wax0 hg xmu wax1;exact w16 AH6 22 J h.so hk j o n h.bi l ie m ut wax3 wax0 hg xmu um wax1;rcases nu with o|o;exact w17 AIi 18 J hk j h.so h.q.ha wax0 n h.b0 ie l m av ut hg o xmu lmu wax3;exact w16 AH6 23 J h.so hk j wax0 n h.bi l ie m ut hg o xmu lmu um wax3;exact w15 AHY 12 J l h.q.hr j ur ie n h.bi h.so m hk ut wax1 cm wax0 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o;exact w17 AIi 19 J hk j h.so h.q.ha o l h.b0 ie cm m av ut y hX xmu lmu g0x0;exact w16 AH6 24 J h.q.hK hk j o ie h.bi l cm m h.q.hr ut y ur xmu lmu g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hc
  have t:=h.q.hX
  have x:=h.q.hv.1
  have u1:=h.q.he.1
  have u2:=h.q.hL
  have u5:=h.pay.pos
  have u6:=h.q.hi
  have u8:=h.q.ha
  have u9:=h.q.hv.2
  have v0:=h.pay.floor
  have v1:=high.w2
  have v3:=h.q.hp
  have v5:=h.pay.pole.1
  have v7:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 AfM 17 hw m h.b0 u9 x h.so u8 wax0 hg
   ·exact q8 AfM 18 x u8 u9 wax0 h.b0 hw h.so m hg
   ·exact w16 AH6 25 J hw x ut av ie h.so n h.b0 u8 hg m u5 wax1 t wax2 wax0
   ·rcases splitGap53 v3 (by decide) (230) with o|o;rcases step53 r (460) with j|j;exact q8 AHM 12 h.so m u9 x u8 j h.b0 hg wax0;exact w16 AH6 26 J o u5 v5 av u9 n h.b0 wax0 la hg m un u2 t wax1 j;rcases h.uCases with j|⟨j,h0,q0,k0,j1⟩;exact w15 AHY 13 J ie o u6 u1 cm n h.bi wax0 u5 j ut u2 t wax1 h.so;rcases step53 r (462) with l|l;exact q9 AHO 10 l h.so m o q0 x h.b0 wax0 hg ie;exact w15 AHY 14 J cm l uv h0 u1 u5 n h.bi wax0 h.so ie j u2 t wax1
   ·exact w16 AH6 27 J h.b0 m h.so u1 n ie u5 hg av v5 un wax1 wax2 wax3 wax0
   ·rcases step53 r (358) with o|o;rcases splitGap53 v3 (by decide) (178) with j|j;exact q9 AfO 15 u9 x h.so v7 u8 m h.b0 hg j wax0;exact q9 AHO 11 x m j hg u8 h.so o ie h.b0 wax0;rcases h.uCases with j|⟨j,h0,q0,k0,j1⟩;rcases splitGap53 v3 (by decide) (179) with l|l;exact w16 AH6 28 J o m u9 l av n h.b0 la hg u5 v5 un u2 wax1 wax2 wax0;rcases step53 k (333) with s|s;exact w15 AHY 15 J s j u5 ie n h.b0 l h.so cm ut u2 wax1 wax2 x wax0;exact w15 AHY 16 J ie l j u5 u1 n h.bi cm u6 ut u2 wax1 wax2 s wax0;rcases step53 k (333) with l|l;rcases step53 e (0) with s|s;exact q9 AHO 12 m s x l h.so h.b0 q0 ie hg wax0;exact w16 AH6 29 J m s u5 h.b0 uv u9 n h.so q0 h0 x u2 wax1 wax2 hg wax0;rcases h.fix with s|⟨s,n0,c1⟩;exact q1 Afw 0 h0 s;rcases h.cash67 with e0|⟨e0,p0⟩;exact q1 Afw 1 e0 h0;exact w16 AH6 30 J u5 j u6 u1 m l n uv p0 av h.bi u2 wax1 wax2 hg wax0
   ·rcases h.mains60 high with ⟨o,d⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0,h1⟩|⟨o,d,f0,j0,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;rcases splitGap53 v3 (by decide) (170) with l|l;exact w16 AH6 31 J u9 u8 hg v1 l n h.bi v0 h0 lm x av wax1 t wax2 wax0;rcases h.uCases with s|⟨s,n0,c1,e1,k1⟩;rcases splitGap53 h.modT (by decide) (170) with e0|e0;rcases step53 k (426) with g0|g0;exact w16 AH8 0 J x cm e0 g0 ie m g0x0 h.bi l h0 lm s wax1 t wax2 wax0;exact w16 AH8 1 J e0 wax0 l m n h.bi g0 h0 u1 ie s wax1 t wax2 u6 cm;rcases step53 k (426) with g0|g0;exact w16 AH8 2 J cm x l lm g0x0 h.bi ie h0 g0 s v0 wax1 t wax2 m wax0;rcases step53 T (686) with i0|i0;rcases splitGap53 h.modT (by decide) (171) with m0|m0;exact w16 AH8 3 J g0 m0 cm u6 l u1 n h.bi m h0 s wax1 t wax2 ie wax0;exact q2 AHA 23 i0 m0 un;rcases splitGap53 h.modT (by decide) (171) with m0|m0;exact q2 AHA 24 i0 s m0;exact w16 AH8 4 J u6 s cm g0 u1 m0 n h.bi m v0 l wax1 t wax2 ie wax0;rcases splitGap53 v3 (by decide) (171) with e0|e0;rcases step53 T (692) with g0|g0;exact w16 AH8 5 J m cm c1 ie e0 n h.bi g0 h0 lm x wax1 t wax2 uv wax0;exact w16 AH8 6 J cm e0 s ie x av n h.bi lm v0 m wax1 t wax2 g0 wax0;exact w16 AH8 7 J v0 cm uv high.w5 m n h.bi x h0 ie u1 wax1 t wax2 e0 wax0;rcases splitGap53 v3 (by decide) (170) with j|j;rcases step53 p (1653) with l|l;exact q9 AHO 13 j0 x u9 d l m g0x0 v7 j wax0;exact w16 AH8 8 J av f0 j u8 m n h.bi hg l u9 v5 x wax1 t wax2 wax0;rcases step53 p (1679) with l|l;exact w16 AH8 9 J j0 ie x l m g0x0 h.bi d cm o ut wax1 t wax2 j wax0;exact w16 AH8 10 J m u1 u6 j n h.bi cm l ie o ut wax1 t wax2 d wax0;rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩;exact w16 AH8 11 J j0 cm lm n h.bi v7 d j o ut wax1 t wax2 m wax0;exact q6 AfG 1 u6 f0 v1 v7 j h0;exact w16 AH8 12 J j0 x u1 m lm n h.bi d cm o ut wax1 t wax2 ie wax0;exact w16 AH8 13 J j0 u1 cm d m n h.bi x lm o ut wax1 t wax2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o,d⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0,h1⟩|⟨o,d,f0,j0,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w16 AH8 14 J v0 cm u1 ie m n h.bi x h0 v1 av lm u2 t y7 wax0;exact w16 AH8 15 J j0 m x d u1 n h.bi cm ie o ut u2 t y7 v1 wax0;exact w16 AH8 16 J j0 u6 cm high.w5 v1 n h.bi ie lm o ut u2 t y7 m wax0;exact w16 AH8 17 J j0 x u1 m lm n h.bi d cm o ut u2 t y7 ie wax0;exact w16 AH8 18 J j0 x cm d u1 n h.bi m lm o ut u2 t y7 ie wax0
    ·rcases h.mains60 high with ⟨o,d⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0,h1⟩|⟨o,d,f0,j0,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;exact w16 AH8 19 J v0 cm u1 ie m n h.bi x h0 v1 av lm u2 t wax1 ge8;exact w16 AH8 20 J j0 m ie d u1 n h.bi cm x v1 av ut u2 t wax1 ge8;exact w16 AH8 21 J j0 ie cm high.w5 u6 n h.bi v1 lm o ut u2 t wax1 m ge8;exact w16 AH8 22 J j0 lm u1 m d n h.bi x cm o ut u2 t wax1 ie ge8;exact w16 AH8 23 J j0 x cm d u1 n h.bi m lm o ut u2 t wax1 ie ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 AH8 24 J u6 m u1 g0x1 u8 lm h.bi ie v0 u5 av ut u2 t y g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 AH8 25 J u6 g0x1 u1 u8 lm m h.bi ie v0 u5 av ut u2 t y g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 AH8 26 J u6 m u1 u8 g0x1 lm h.bi ie v0 u5 av ut u2 t y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
