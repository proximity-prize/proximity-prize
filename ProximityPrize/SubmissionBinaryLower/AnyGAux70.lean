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
def AfT:FQ.R:=.le (.sub xv5 xv4) (.mul (2) (.k 127))
def AfU:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv5) xv1)) (.neg (.k 1024))
def AfV:FQ.R:=.le (.sub xv5 xv4) (.mul (2) (.k 31))
def AfW:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv5) xv1)) (.neg (.k 256))
def AfX:FQ.R:=.le (.add xv2 xv3) xk1
def AfY:FQ.R:=.le (.sub xv4 xv5) (.mul (2) (.k 340))
def AfZ:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv0))) (.add (.mul (3) (.sub xv1 xv2)) xv5)
def Af0:FQ.R:=.le xv6 (.k 852)
def Af1:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv3) xv7)) (.mul (6) (.k 1024))
def Af2:FQ.R:=.le (.mul (4) (.add (.k 344) xk1)) (.sub xv0 (.mul (2) xv1))
def Af3:FQ.R:=.le xv0 (.k 1379)
def Af4:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv1) xv0) (.mul (2) xv2))
def Af5:FQ.R:=.le (.sub xv3 xv4) (.mul (2) (.k 127))
def Af6:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv3) xv1)) (.neg (.k 1024))
def Af7:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11345852942002396697302025785083904) (.sub xv0 xv1)) (.mul (7032060545561001744913655040103424) xv1)) (.mul (-11498592923003440257242857388360704) xv2)) (.mul (3183593467695078592076317240282480) xv3)) (.mul (6594029999350651833112608220957328) (.sub xv4 xv5))) (.mul (-9777623467045730425188925461239808) xv6)) (.mul (-105605463219297512090715010682512) (.sub xv7 xv5))) (.mul (17833074149581124610016717050437706) xv8)) (.mul (299457717765728556337247263119360) xv9)) (.mul (447147467675479896865442168179200) xv10)) (.mul (888198827067544653508296506682154) xv11)) (.mul (463602114942103367450702487840490) xv12)) (.mul (619278437858085287103533266842680) xv13)) (.mul (8800456458839780721563216007820) xv14)) (.mul (134460194604729683202381619919737) xv15)) xk0
def Af8:FQ.R:=.le (.mul (-4) (.k 1024)) xv15
def Af9:FQ.R:=.le (.sub xv0 (.mul (2) xv1)) (.mul (4) xk2)
def Aga:FQ.R:=.le (.mul (-6) (.k 1024)) xv15
def Agb:FQ.R:=.eq xv3 (.sub xv5 xv4)
def Agc:FQ.R:=.le xv3 (.k 169)
def Agd:FQ.R:=.le xv6 (.mul (3) (.k 1024))
def Age:FQ.R:=.le (.sub (.mul (4) xv7) (.mul (2) (.add xv5 xv1))) xv6
def Agf:FQ.R:=.le (.add (.k 1371) xk1) xv0
def Agg:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 685))
def Agh:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1274143165875716241897211328318789488698981726208) (.sub xv0 xv1)) (.mul (1274143165875716241897211328318789488698981726208) xv1)) (.mul (-4265196694009186284983336380302011823406233903104) xv2)) (.mul (656428261200798310581081821796721962334426317840) xv3)) (.mul (1476170085803794831910586368354283949368690633712) (.sub xv4 xv5))) (.mul (-2132598347004593142491668190151005911703116951552) xv6)) (.mul (-6423320897115200384140037985431215980367356912) (.sub xv7 xv5))) (.mul (297988373568568793144666034815220549097436543261) xv8)) (.mul (73487338245333981576322316518442636669416163840) xv9)) (.mul (132277208841601166837380169733196746004949094912) xv10)) (.mul (201333377192061601663721145148560655875524220986) xv11)) (.mul (100134730036994817465331099099059557805747547540) xv12)) (.mul (141174735077675552266931344473663668688930731482) xv13)) (.mul (2471924035835413150601515722017928824769133466) xv14)) (.mul (30079321057193024698394900337448493593296744752) xv15)) xk0
def Agi:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv3) xv1)) (.neg (.k 256))
def Agj:FQ.R:=.le (.sub xv1 xv2) (.mul (2) (.k 32))
def Agk:FQ.R:=.le xv0 (.add xv3 xv4)
def Agl:FQ.R:=.eq xv2 xk0
def Agm:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv1) xv4)) (.neg (.k 256))
def Agn:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (6158175166527164904701601945538541568) (.sub xv0 xv1)) (.mul (-235676789234520096494447436333004107776) xv2)) (.mul (-2488442724890581216945764709466456696) xv3)) (.mul (120326837342150629464169482875968510584) (.sub xv4 xv5))) (.mul (-117838394617260048247223718166502053888) xv6)) (.mul (-8646617891417746121647366655004998264) (.sub xv7 xv5))) (.mul (334051747177041949322399329332628364340) xv8)) (.mul (5584010972536644167126105811048175616) xv9)) (.mul (8351667573750300651123201859838041728) xv10)) (.mul (6562826903944971392215716642412581232) xv11)) (.mul (3927375259594416398332891687184303393) xv12)) (.mul (3015318746645052780319536891072534823) xv13)) xk0
def Ago:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (157342055800228050187422318592) (.sub xv0 xv1)) (.mul (157342055800228050187422318592) xv1)) (.mul (-302225529968836953971723091968) xv2)) (.mul (-13062379834254186821135335824) xv3)) (.mul (242846172718786688900708041104) (.sub xv4 xv5))) (.mul (-229783792884532502079572705280) xv6)) (.mul (-13062379834254186821135335824) (.sub xv7 xv5))) (.mul (10577876933961377272133276743) xv8)) (.mul (11667518102208095012941873152) xv9)) (.mul (17383253126266684910900391936) xv10)) (.mul (13129607050469806478058302328) xv11)) (.mul (8529079978857113355537686198) xv12)) (.mul (5900654049915956050569720834) xv13)) xk0
def Agp:FQ.R:=.le xv14 (.k 343)
def Agq:FQ.R:=.le (.add (.k 343) xk1) xv14
def Agr:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (157342055800228050187422318592) (.sub xv0 xv1)) (.mul (157342055800228050187422318592) xv1)) (.mul (-302225529968836953971723091968) xv2)) (.mul (-13062379834254186821135335824) xv3)) (.mul (242846172718786688900708041104) (.sub xv4 xv5))) (.mul (-229783792884532502079572705280) xv6)) (.mul (-13062379834254186821135335824) (.sub xv7 xv5))) (.mul (10577876933961377272133276743) xv8)) (.mul (-5614472067418659020800000) xv6)) (.mul (11667518102208095012941873152) xv9)) (.mul (17383253126266684910900391936) xv10)) (.mul (-131211549104811292095439555412) xv11)) (.mul (13129607050469806478058302328) xv12)) (.mul (8529079978857113355537686198) xv13)) (.mul (5900654049915956050569720834) xv14)) xk0
def Ags:FQ.R:=.le xv9 (.k 40920)
def Agt:FQ.R:=.le (.mul (1024) (.add (.neg (.k 49)) xk1)) (.mul (4) (.add (.sub xv1 xv4) xv2))
def Agu:FQ.R:=.le xv2 (.neg (.k 10247))
def Agv:FQ.R:=.le xv5 (.k 40920)
def Agw:FQ.R:=.le xv7 (.neg (.k 10248))
def Agx:FQ.R:=.le (.add (.k 40920) xk1) xv9
def Agy:FQ.R:=.le (.add (.neg (.k 10248)) xk1) xv7
def Agz:FQ.R:=.le xv7 (.neg (.k 10247))
def AgA:FQ.R:=.le (.add (.k 40913) xk1) xv9
def AgB:FQ.R:=.le (.add (.neg (.k 10247)) xk1) xv7
def AgC:FQ.R:=.le (.sub xv8 xv5) (.mul (2) (.k 357))
def AgD:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv8) xv4)) (.mul (5) (.k 1024))
def AgE:FQ.R:=.le (.mul (2) (.add (.k 357) xk1)) (.sub xv4 xv6)
def AgF:FQ.R:=.eq xv1 (.sub (.add (.mul (2) xv3) xv2) xv4)
def AgG:FQ.R:=.le (.sub xv4 xv5) (.mul (2) (.k 358))
def AgH:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv4) xv1)) (.mul (5) (.k 1024))
def AgI:FQ.R:=.le xv9 (.k 1295)
def AgJ:FQ.R:=.le xv10 (.k 1379)
def AgK:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv3))) (.add (.mul (3) (.sub xv5 xv0)) xv2)
def AgL:FQ.R:=.le (.mul (2) (.add (.k 340) xk1)) (.sub xv4 xv2)
def AgM:FQ.R:=.le (.mul (2) (.add (.k 340) xk1)) (.sub xv1 xv2)
def AgN:FQ.R:=.le (.add xv3 xv4) xv2
def AgO:FQ.R:=.le xv1 (.k 682)
def AgP:FQ.R:=.le (.add (.k 1379) xk1) xv10
def AgQ:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 345))
def AgR:FQ.R:=.le xv1 (.k 1383)
def AgS:FQ.R:=.le (.mul (4) (.add (.k 345) xk1)) (.sub xv1 (.mul (2) xv0))
def AgT:FQ.R:=.le (.add (.k 1383) xk1) xv10
def AgU:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.k 1024))
def AgV:FQ.R:=.le xv3 (.k 255)
def AgW:FQ.R:=.le (.add (.k 255) xk1) xv3
def AgX:FQ.R:=.le (.sub (.mul (2) xv0) (.mul (2) xv2)) xv3
def AgY:FQ.R:=.le (.add (.add (.sub (.mul (8) xv4) (.mul (4) xv0)) xv3) xv5) (.sub (.add (.k 34) (.mul (31) xv2)) xk1)
def AgZ:FQ.R:=.le (.add (.sub (.mul (4) xv7) (.mul (3) xv2)) xv6) (.sub (.mul (2) xv4) xv0)
def Ag0:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv1) xv0)) (.k 1024)
def Ag1:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 1024))
def Ag2:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def Ag3:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (11345852942002396697302025785083904) (.sub xv0 xv1)) (.mul (7032060545561001744913655040103424) xv1)) (.mul (-11498592923003440257242857388360704) xv2)) (.mul (3183593467695078592076317240282480) xv3)) (.mul (6594029999350651833112608220957328) (.sub xv4 xv5))) (.mul (-9777623467045730425188925461239808) xv6)) (.mul (-105605463219297512090715010682512) (.sub xv7 xv5))) (.mul (17833074149581124610016717050437706) xv8)) (.mul (-71433899282840217907056640) xv6)) (.mul (299457717765728556337247263119360) xv9)) (.mul (447147467675479896865442168179200) xv10)) (.mul (-5808350800473412938374804344456575) xv11)) (.mul (888198827067544653508296506682154) xv12)) (.mul (463602114942103367450702487840490) xv13)) (.mul (619278437858085287103533266842680) xv14)) (.mul (8800456458839780721563216007820) xv15)) (.mul (134460194604729683202381619919737) xv16)) xk0
def Ag4:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def Ag5:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def Ag6:FQ.R:=.le (.mul (-12) (.k 1024)) xv15
def Ag7:FQ.R:=.le (.mul (-6) (.k 1024)) xv16
def Ag8:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 1024))) xv15
def Ag9:FQ.R:=.le xv18 (.k 1024)
def Aha:FQ.R:=.le (.neg (.k 1024)) xv14
def Ahb:FQ.R:=.le (.mul (-5) (.k 1024)) xv15
def Ahc:FQ.R:=.le (.mul (-2) (.k 1024)) xv16
def Ahd:FQ.R:=.le (.sub xv18 (.k 1024)) xv13
def Ahe:FQ.R:=.le xv17 (.k 1024)
def Ahf:FQ.R:=.le (.sub xv17 (.k 1024)) xv13
def Ahg:FQ.R:=.le (.mul (2) (.k 1024)) xv15
def Ahh:FQ.R:=.le xv18 (.mul (2) (.k 1024))
def Ahi:FQ.R:=.le (.mul (0) (.k 1024)) xv16
def Ahj:FQ.R:=.le (.sub xv18 (.mul (2) (.k 1024))) xv14
def Ahk:FQ.R:=.le xv17 (.mul (2) (.k 1024))
def Ahl:FQ.R:=.le (.sub xv17 (.mul (2) (.k 1024))) xv14
def Ahm:FQ.R:=.le xv18 (.mul (3) (.k 1024))
def Ahn:FQ.R:=.le (.mul (3) (.k 1024)) xv16
def Aho:FQ.R:=.le (.mul (9) (.k 1024)) xv15
def Ahp:FQ.R:=.le xv17 (.mul (3) (.k 1024))
def Ahq:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 255))
def Ahr:FQ.R:=.le (.k 1024) xv14
def Ahs:FQ.R:=.le xv0 (.k 169)
def Aht:FQ.R:=.le xv5 (.mul (3) (.k 1024))
def Ahu:FQ.R:=.le (.add (.sub (.mul (4) xv4) (.mul (3) xv3)) xv6) (.sub (.mul (2) xv0) xv2)
def Ahv:FQ.R:=.le (.sub (.mul (4) xv7) (.mul (2) (.add xv1 xv3))) xv5
def Ahw:FQ.R:=.le xv4 (.k 511)
def Ahx:FQ.R:=.le (.add (.k 169) xk1) xv3
def Ahy:FQ.R:=.le xv10 xk2
def Ahz:FQ.R:=.le (.add xk2 xk1) xv10
def AhA:FQ.R:=.le (.add xk2 xk1) xv0
def AhB:FQ.R:=.le (.add xk3 xk1) xv17
def AhC:FQ.R:=.le (.sub xv17 xv19) xv17
def AhD:FQ.R:=.le (.mul (2) (.add xk2 xk1)) (.sub xv17 xv19)
def AhE:FQ.R:=.le (.mul (2) (.add xk2 xk1)) (.sub xv0 xv1)
def AhF:FQ.R:=.le (.mul (15) (.k 1024)) xv16
def AhG:FQ.R:=.le (.mul (3) (.k 1024)) xv14
def AhH:FQ.R:=.le xv17 (.sub (.mul (4) xv11) (.k 1024))
def AhI:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) xv19)) xv15
def AhJ:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) xv18)) xv16
def AhK:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv18 (.mul (2) xv11)) xv7) xv4)) xv19
def AhL:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) xv17)) xv15
def AhM:FQ.R:=.le (.sub xv19 (.k 1024)) xv13
def AhN:FQ.R:=.le (.sub xv19 (.mul (2) (.k 1024))) xv14
def AhO:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) xv19)) xv16
def AhP:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul (2) xv17)) xv16
def AhQ:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) xv18)) xv15
def AhR:FQ.R:=.le (.mul (-9) (.k 1024)) xv15
def AhS:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 460))
def AhT:FQ.R:=.le (.mul (2) (.add (.k 460) xk1)) (.sub xv4 xv6)
def AhU:FQ.R:=.le (.mul (-3) (.k 1024)) xv15
def AhV:FQ.R:=.le (.mul (0) (.k 1024)) xv15
def AhW:FQ.R:=.le xv17 xk0
def AhX:FQ.R:=.le (.add xk0 xk1) xv17
def AhY:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv3) xv2) (.mul (2) xv1))
def AhZ:FQ.R:=.le (.mul (-8) (.k 1024)) xv15
def Ah0:FQ.R:=.le (.mul (-4) (.k 1024)) xv16
def Ah1:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1141665067253812704673374555884482717559751072) (.sub xv0 xv1)) (.mul (1141665067253812704673374555884482717559751072) xv1)) (.mul (-1183505341049283811400198831726836908552484464) xv2)) (.mul (221902214951127286386605159169664068267676904) xv3)) (.mul (684699094288881606645186840745916167082472880) (.sub xv4 xv5))) (.mul (-906601291563731821971301487830868589019429784) xv6)) (.mul (-281935195915677535066940426940126317567740696) (.sub xv7 xv5))) (.mul (-8838138535530245256042355823165360000) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (2041060710323006637727020763986589061205472729) xv11)) (.mul (16794580362226827381784852870326346194513920) xv12)) (.mul (113378360492500000937006308010083659072179154) xv10)) (.mul (1106202539549807730552057539877922482213) xv13)) (.mul (36800059942528572806479051438527386227501831) xv14)) (.mul (16255770338180914873776732405699724880277514) xv15)) xk0
def Ah2:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) xv8
def Ah3:FQ.R:=.le (.k 2048) xv8
def Ah4:FQ.R:=.le (.sub xv8 xv9) xv8
def Ah5:FQ.R:=.le (.mul (3) xv16) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Ah6:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv15
def Ah7:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg xv16)
def Ah8:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1141665067253812704673374555884482717559751072) (.sub xv0 xv1)) (.mul (1141665067253812704673374555884482717559751072) xv1)) (.mul (-1183505341049283811400198831726836908552484464) xv2)) (.mul (221902214951127286386605159169664068267676904) xv3)) (.mul (684699094288881606645186840745916167082472880) (.sub xv4 xv5))) (.mul (-906601291563731821971301487830868589019429784) xv6)) (.mul (-281935195915677535066940426940126317567740696) (.sub xv7 xv5))) (.mul (-8838138535530245256042355823165360000) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (2041060710323006637727020763986589061205472729) xv11)) (.mul (-44185327816960285122994445176656718704148480) xv6)) (.mul (16794580362226827381784852870326346194513920) xv12)) (.mul (113378360492500000937006308010083659072179154) xv10)) (.mul (-256684962814274026375129742065605279881502211) xv13)) (.mul (1106202539549807730552057539877922482213) xv14)) (.mul (36800059942528572806479051438527386227501831) xv15)) (.mul (16255770338180914873776732405699724880277514) xv16)) xk0
def Ah9:FQ.R:=.le (.add (.mul (-12) xv17) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def Aia:FQ.R:=.le (.add xv17 xv6) xv4
def Aib:FQ.R:=.le (.mul (-12) xv17) xv16
def Aic:FQ.R:=.le (.sub xv13 xv17) xv11
def Aid:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) xv17)) xv16
def Aie:FQ.R:=.le (.mul (-4) xv17) xv16
def Aif:FQ.R:=.le (.mul (5) xv17) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Aig:FQ.R:=.le (.mul (7) xv17) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Aih:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv8 (.mul (2) xv13)) xv7) xv4)) xv17
def Aii:FQ.R:=.le xv17 xv18
def Aij:FQ.R:=.le (.mul (-5) xv18) xv16
def Aik:FQ.R:=.le (.sub xv17 xv18) xv14
def Ail:FQ.R:=.le (.k 2048) xv18
def Aim:FQ.R:=.le (.sub (.mul (4) xv13) (.mul (2) (.add xv4 xv0))) xv17
def Ain:FQ.R:=.le (.mul (2) xv18) xv16
def Aio:FQ.R:=.le xv17 (.mul (2) xv18)
def Aip:FQ.R:=.le (.sub xv17 (.mul (2) xv18)) xv15
def Aiq:FQ.R:=.le (.mul (2) xv18) xv14
def Air:FQ.R:=.le xv17 (.mul (3) xv18)
def Ais:FQ.R:=.le (.mul (9) xv18) xv16
def Ait:FQ.R:=.le (.mul (3) xv18) xv15
def Aiu:FQ.R:=.le (.mul (4) xv18) xv14
def Aiv:FQ.R:=.le xv17 (.sub (.mul (4) xv13) xv18)
def Aiw:FQ.R:=.le (.mul (3) xv17) xv15
def Aix:FQ.R:=.le (.mul (4) xv17) xv14
def Aiy:FQ.R:=.le (.mul (9) xv17) xv16
def Aiz:FQ.R:=.le (.sub xv8 xv9) (.mul (2) xk1)
def AiA:FQ.R:=.le (.add (.mul (-3) xv18) (.mul (3) xv17)) xv16
def AiB:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv1)) (.mul (0) xv8)
def AiC:FQ.R:=.le xv8 xv2
def AiD:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv5)) (.mul (1) xv6)
def AiE:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv2)) xv7) (.sub (.mul (2) xv3) xv5)
def AiF:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv8) xv1) xv4)
def AiG:FQ.R:=.le xv6 xv8
def AiH:FQ.R:=.le (.mul (-9) xv17) xv16
def AiI:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) xv17)
def AiJ:FQ.R:=.le xv4 (.k 1843)
def AiK:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) xv17)
def AiL:FQ.R:=.le (.add (.k 1843) xk1) xv0
def AiM:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 921))
def AiN:FQ.R:=.le (.mul (2) (.add (.k 921) xk1)) (.sub xv4 xv6)
def AiO:FQ.R:=.le xv7 (.k 2254)
def AiP:FQ.R:=.le xv4 (.k 1845)
def AiQ:FQ.R:=.le (.add (.k 2254) xk1) xv7
def AiR:FQ.R:=.le (.add (.k 1845) xk1) xv0
def AiS:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 922))
def AiT:FQ.R:=.le (.mul (2) (.add (.k 922) xk1)) (.sub xv4 xv6)
def AiU:FQ.R:=.le xv4 (.k 1638)
def AiV:FQ.R:=.le xv3 (.k 1229)
def AiW:FQ.R:=.le (.add (.k 1638) xk1) xv4
def AiX:FQ.R:=.le (.add (.k 1229) xk1) xv3
def AiY:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 819))
def AiZ:FQ.R:=.le (.mul (2) (.add (.k 819) xk1)) (.sub xv4 xv6)
def Ai0:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 716))
def Ai1:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) xv17)
def Ai2:FQ.R:=.le (.mul (2) (.add (.k 716) xk1)) (.sub xv4 xv6)
def Ai3:FQ.R:=.le xv7 (.k 2664)
def Ai4:FQ.R:=.le xv3 (.k 1332)
def Ai5:FQ.R:=.le (.add (.k 2664) xk1) xv0
def Ai6:FQ.R:=.le xv4 xv1
def Ai7:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv3) xv0)) (.mul (5) xv4)
def Ai8:FQ.R:=.le (.add (.k 1332) xk1) xv5
def Ai9:FQ.R:=.le xv3 (.k 1435)
def Aja:FQ.R:=.le (.add (.k 1435) xk1) xv0
def Ajb:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 717))
def Ajc:FQ.R:=.le (.mul (2) (.add (.k 717) xk1)) (.sub xv4 xv6)
def Ajd:FQ.R:=.le xv3 (.k 1334)
def Aje:FQ.R:=.le xv4 (.k 1437)
def Ajf:FQ.R:=.le (.add (.k 1334) xk1) xv3
def Ajg:FQ.R:=.le (.add (.k 1437) xk1) xv0
def Ajh:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 718))
def Aji:FQ.R:=.le (.mul (2) (.add (.k 718) xk1)) (.sub xv4 xv6)
def Ajj:FQ.R:=.le xv3 (.k 1336)
def Ajk:FQ.R:=.le (.add (.k 1336) xk1) xv3
def Ajl:FQ.R:=.le xv4 (.k 1439)
def Ajm:FQ.R:=.le (.add (.k 1439) xk1) xv0
def Ajn:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 719))
def Ajo:FQ.R:=.le (.mul (2) (.add (.k 719) xk1)) (.sub xv4 xv6)
def Ajp:FQ.R:=.le xv7 (.k 2675)
def Ajq:FQ.R:=.le xv3 (.k 1338)
def Ajr:FQ.R:=.le (.add (.k 2675) xk1) xv7
def Ajs:FQ.R:=.le (.sub xv3 xv4) (.mul (2) (.k 720))
def Ajt:FQ.R:=.le (.add (.k 1338) xk1) xv5
def Aju:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv3) xv0)) (.mul (5) xv6)
def Ajv:FQ.R:=.le (.add (.k 2675) xk1) xv0
def Ajw:FQ.R:=.le xv6 xv1
def Ajx:FQ.R:=.le (.mul (2) (.add (.k 720) xk1)) (.sub xv4 xv6)
def Ajy:FQ.R:=.le xv7 (.k 2679)
def Ajz:FQ.R:=.le (.add (.k 2679) xk1) xv7
def AjA:FQ.R:=.le xv3 (.k 1340)
def AjB:FQ.R:=.le (.sub xv3 xv4) (.mul (2) (.k 721))
def AjC:FQ.R:=.le (.add (.k 1340) xk1) xv5
def AjD:FQ.R:=.le (.add (.k 2679) xk1) xv0
def AjE:FQ.R:=.le (.mul (2) (.add (.k 721) xk1)) (.sub xv4 xv6)
def AjF:FQ.R:=.le xv10 (.k 1519)
def AjG:FQ.R:=.le (.mul (-8) xv17) xv16
def AjH:FQ.R:=.le (.add (.k 1519) xk1) xv10
def AjI:FQ.R:=.le (.sub xv1 xv0) (.mul (2) (.k 682))
def AjJ:FQ.R:=.le (.add (.k 1365) xk1) xv1
def AjK:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 380))
def AjL:FQ.R:=.le xv7 (.k 2739)
def AjM:FQ.R:=.le (.mul (4) (.add (.k 380) xk1)) (.sub xv10 (.mul (2) xv5))
def AjN:FQ.R:=.le xv0 (.k 1369)
def AjO:FQ.R:=.le (.add (.k 2739) xk1) xv4
def AjP:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv5) xv1) xv0)
def AjQ:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv5))) (.add (.mul (3) (.sub xv1 xv2)) xv6)
def AjR:FQ.R:=.le (.add xv2 xv3) xv6
def AjS:FQ.R:=.le (.add (.k 1369) xk1) xv1
def AjT:FQ.R:=.le (.sub xv1 xv0) (.mul (2) (.k 684))
def AjU:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 381))
def AjV:FQ.R:=.le (.mul (2) (.add (.k 684) xk1)) (.sub xv4 xv6)
def AjW:FQ.R:=.le (.mul (4) (.add (.k 381) xk1)) (.sub xv10 (.mul (2) xv5))
def AjX:FQ.R:=.le xv7 (.k 2746)
def AjY:FQ.R:=.le xv10 (.k 1528)
def AjZ:FQ.R:=.le (.add (.k 2746) xk1) xv7
def Aj0:FQ.R:=.le (.add (.k 1528) xk1) xv10
def Aj1:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 686))
def Aj2:FQ.R:=.le xv10 (.k 1530)
def Aj3:FQ.R:=.le (.mul (2) (.add (.k 686) xk1)) (.sub xv4 xv6)
def Aj4:FQ.R:=.le (.add (.k 1530) xk1) xv10
def Aj5:FQ.R:=.le xv4 (.k 1375)
def Aj6:FQ.R:=.le (.add (.k 1375) xk1) xv1
def Aj7:FQ.R:=.le (.sub xv1 xv0) (.mul (2) (.k 687))
def Aj8:FQ.R:=.le (.mul (2) (.add (.k 687) xk1)) (.sub xv4 xv6)
def Aj9:FQ.R:=.le xv3 (.k 2237)
def Aka:FQ.R:=.le xv13 (.k 2066)
def Akb:FQ.R:=.le (.add (.k 2237) xk1) xv3
def Akc:FQ.R:=.le (.add (.k 2066) xk1) xv13
def Akd:FQ.R:=.le xv10 (.k 1533)
def Ake:FQ.R:=.le (.add (.k 1533) xk1) xv10
def Akf:FQ.R:=.eq xv13 xv17
def Akg:FQ.R:=.le xv12 (.k 17013)
def Akh:FQ.R:=.le xv3 (.k 2218)
def Aki:FQ.R:=.le (.add (.k 17013) xk1) xv12
def Akj:FQ.R:=.le (.add (.k 2218) xk1) xv3
def Akk:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv2) xv3) xv1) xv0)
def Akl:FQ.R:=.le xv2 (.k 1365)
def Akm:FQ.R:=.le (.add (.k 2731) xk1) xv3
def Akn:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 682))
def Ako:FQ.R:=.le (.add (.k 1365) xk1) xv0
def Akp:FQ.R:=.le xv12 (.k 17038)
def Akq:FQ.R:=.le xv3 (.k 2221)
def Akr:FQ.R:=.le (.add (.k 17038) xk1) xv12
def Aks:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (7) xv3)
def Akt:FQ.R:=.le xv1 (.k 1367)
def Aku:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv4) xv5) xv1)
def Akv:FQ.R:=.le (.add (.k 2221) xk1) xv0
def Akw:FQ.R:=.le (.add (.k 2731) xk1) xv2
def Akx:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 683))
def Aky:FQ.R:=.le (.add (.k 1367) xk1) xv0
def Akz:FQ.R:=.le xv3 (.k 2224)
def AkA:FQ.R:=.le (.add (.k 2224) xk1) xv3
def AkB:FQ.R:=.le xv13 (.k 2054)
def AkC:FQ.R:=.le (.mul (7) xv0) (.mul (4) (.add (.sub xv1 xv2) xv3))
def AkD:FQ.R:=.eq xv3 (.sub (.add (.mul (2) xv4) xv5) xv2)
def AkE:FQ.R:=.eq xv4 xv0
def AkF:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv2) xv3) xv6) xv5)
def AkG:FQ.R:=.le (.add (.k 2054) xk1) xv4
def AkH:FQ.R:=.le xv1 (.k 2225)
def AkI:FQ.R:=.le (.sub xv1 xv5) (.mul (2) (.k 684))
def AkJ:FQ.R:=.le (.add (.k 2054) xk1) xv6
def AkK:FQ.R:=.le xv3 xv6
def AkL:FQ.R:=.le (.add (.k 2225) xk1) xv0
def AkM:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv6) xv4) xv1)
def AkN:FQ.R:=.le xv12 (.k 17088)
def AkO:FQ.R:=.le xv3 (.k 2227)
def AkP:FQ.R:=.le (.add (.k 17088) xk1) xv12
def AkQ:FQ.R:=.le (.add (.k 2227) xk1) xv3
def AkR:FQ.R:=.le xv12 (.k 17090)
def AkS:FQ.R:=.le xv7 (.k 2743)
def AkT:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv2) xv3) xv0) xv1)
def AkU:FQ.R:=.le xv2 (.k 1371)
def AkV:FQ.R:=.le (.add (.k 2743) xk1) xv3
def AkW:FQ.R:=.le (.mul (2) (.add (.k 685) xk1)) (.sub xv4 xv6)
def AkX:FQ.R:=.eq xv1 xv6
def AkY:FQ.R:=.le xv7 (.k 2218)
def AkZ:FQ.R:=.le (.mul (7) xv6) (.mul (4) (.add (.sub xv7 xv0) xv8))
def Ak0:FQ.R:=.eq xv8 (.sub (.add (.mul (2) xv1) xv2) xv0)
def Ak1:FQ.R:=.le xv1 (.k 1365)
def Ak2:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv3) xv0) xv1)
def Ak3:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv1) xv2)) (.mul (7) xv4)
def Ak4:FQ.R:=.le xv4 xv3
def Ak5:FQ.R:=.le (.add (.k 2218) xk1) xv5
def Ak6:FQ.R:=.le xv7 (.k 2733)
def Ak7:FQ.R:=.le (.add (.k 2733) xk1) xv7
def Ak8:FQ.R:=.le xv13 (.k 2050)
def Ak9:FQ.R:=.le xv2 (.sub (.add (.mul (2) xv1) xv0) (.mul (4) xv3))
def Ala:FQ.R:=.le (.add (.k 2050) xk1) xv4
def Alb:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv6) xv3) (.mul (2) xv0))
def Alc:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv4))) (.add (.mul (3) (.sub xv5 xv0)) xv6)
def Ald:FQ.R:=.le xv7 (.k 2737)
def Ale:FQ.R:=.le (.add (.k 2737) xk1) xv7
def Alf:FQ.R:=.le xv13 (.k 2053)
def Alg:FQ.R:=.eq xv5 xv0
def Alh:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv5))) (.add (.mul (3) (.sub xv7 xv4)) xv8)
def Ali:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv8) xv6) (.mul (2) xv4))
def Alj:FQ.R:=.le (.add (.k 2053) xk1) xv5
def Alk:FQ.R:=.eq xv3 (.sub (.add (.mul (2) xv5) xv7) xv2)
def All:FQ.R:=.le (.add (.k 2053) xk1) xv4
def Alm:FQ.R:=.le (.sub xv1 xv6) (.mul (2) (.k 684))
def Aln:FQ.R:=.le xv7 (.k 2741)
def Alo:FQ.R:=.le xv13 (.k 2056)
def Alp:FQ.R:=.le (.add (.k 2741) xk1) xv7
def Alq:FQ.R:=.le xv1 (.k 1371)
def Alr:FQ.R:=.le (.add (.k 2056) xk1) xv2
def Als:FQ.R:=.le xv3 (.sub (.add (.mul (2) xv1) xv0) (.mul (4) xv4))
def Alt:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv6) xv4) (.mul (2) xv0))
def Alu:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv2))) (.add (.mul (3) (.sub xv5 xv0)) xv6)
def Alv:FQ.R:=.eq xv3 (.sub (.add (.mul (2) xv2) xv5) xv1)
def Alw:FQ.R:=.le xv7 (.k 2745)
def Alx:FQ.R:=.le (.add (.k 2745) xk1) xv7
def Aly:FQ.R:=.le (.mul (8) xv17) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Alz:FQ.R:=.eq xv13 (.mul (2) xv17)
def AlA:FQ.R:=.eq xv13 (.mul (3) xv17)
def AlB:FQ.R:=.le (.mul (4) xv17) xv11
def AlC:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.k 256)
def AlD:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv1) xv0)) (.k 256)
def AlE:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def AlF:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1274143165875716241897211328318789488698981726208) (.sub xv0 xv1)) (.mul (1274143165875716241897211328318789488698981726208) xv1)) (.mul (-4265196694009186284983336380302011823406233903104) xv2)) (.mul (656428261200798310581081821796721962334426317840) xv3)) (.mul (1476170085803794831910586368354283949368690633712) (.sub xv4 xv5))) (.mul (-2132598347004593142491668190151005911703116951552) xv6)) (.mul (-6423320897115200384140037985431215980367356912) (.sub xv7 xv5))) (.mul (297988373568568793144666034815220549097436543261) xv8)) (.mul (5269161013738823471952116864054944071459153255936) xv6)) (.mul (73487338245333981576322316518442636669416163840) xv9)) (.mul (132277208841601166837380169733196746004949094912) xv10)) (.mul (-1297500257561420015493455576377118000612155757080) xv11)) (.mul (201333377192061601663721145148560655875524220986) xv12)) (.mul (100134730036994817465331099099059557805747547540) xv13)) (.mul (141174735077675552266931344473663668688930731482) xv14)) (.mul (2471924035835413150601515722017928824769133466) xv15)) (.mul (30079321057193024698394900337448493593296744752) xv16)) xk0
def AlG:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def AlH:FQ.R:=.le (.mul (-6) (.k 256)) xv16
def AlI:FQ.R:=.le xv18 (.k 256)
def AlJ:FQ.R:=.le (.mul (-2) (.k 256)) xv16
def AlK:FQ.R:=.le xv18 (.mul (2) (.k 256))
def AlL:FQ.R:=.le (.mul (0) (.k 256)) xv16
def AlM:FQ.R:=.le (.sub xv18 (.mul (2) (.k 256))) xv14
def AlN:FQ.R:=.le xv18 (.mul (3) (.k 256))
def AlO:FQ.R:=.le (.mul (3) (.k 256)) xv16
def AlP:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (18) xv10)) (.mul (10) xv5)) xv9
def AlQ:FQ.R:=.le (.mul (15) (.k 256)) xv16
def AlR:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) xv19)) xv15
def AlS:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv18)) xv16
def AlT:FQ.R:=.le (.sub xv19 (.k 256)) xv13
def AlU:FQ.R:=.le (.sub xv19 (.mul (2) (.k 256))) xv14
def AlV:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv19)) xv16
def AlW:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv17)) xv16
def AlX:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) xv18)) xv15
def AlY:FQ.R:=.le xv17 (.sub (.mul (4) xv11) (.k 256))
def AlZ:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv1)) (.mul (0) (.k 256))
def Al0:FQ.R:=.le (.k 256) xv2
def Al1:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv5)) (.mul (1) (.k 256))
def Al2:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 114))
def Al3:FQ.R:=.eq (.mul (4) (.add (.sub xv8 xv0) xv2)) (.mul (3) (.k 256))
def Al4:FQ.R:=.le (.mul (2) (.add (.k 114) xk1)) (.sub xv0 xv1)
def Al5:FQ.R:=.le xv0 (.k 230)
def Al6:FQ.R:=.le (.add xv6 xv5) xv1
def Al7:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 115))
def Al8:FQ.R:=.eq (.mul (4) (.add (.sub xv2 xv0) xv3)) (.mul (3) (.k 256))
def Al9:FQ.R:=.le xk4 (.sub (.mul (2) xv2) xv3)
def Ama:FQ.R:=.eq xv3 (.sub (.add (.mul (2) xv5) xv4) xv0)
def Amb:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv6) xv7) xv8)
def Amc:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv17) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def Amd:FQ.R:=.eq xv7 (.k 256)
def Ame:FQ.R:=.le xv6 (.k 798)
def Amf:FQ.R:=.le (.sub xv5 xv3) (.mul (2) (.k 85))
def Amg:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv5) xv1)) (.mul (6) (.k 256))
def Amh:FQ.R:=.le (.sub xv3 xv6) (.mul (2) (.k 85))
def Ami:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv17)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv17))) (.mul (2) xv9)
def Amj:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv17)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def Amk:FQ.R:=.le (.mul (-4) (.k 256)) xv16
def Aml:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (6158175166527164904701601945538541568) (.sub xv0 xv1)) (.mul (-235676789234520096494447436333004107776) xv2)) (.mul (-2488442724890581216945764709466456696) xv3)) (.mul (120326837342150629464169482875968510584) (.sub xv4 xv5))) (.mul (-117838394617260048247223718166502053888) xv6)) (.mul (-8646617891417746121647366655004998264) (.sub xv7 xv5))) (.mul (334051747177041949322399329332628364340) xv8)) (.mul (380861074520472844839726187420256673792) xv6)) (.mul (5584010972536644167126105811048175616) xv9)) (.mul (8351667573750300651123201859838041728) xv10)) (.mul (-65171302114368609786737373650856048514) xv11)) (.mul (6562826903944971392215716642412581232) xv12)) (.mul (3927375259594416398332891687184303393) xv13)) (.mul (3015318746645052780319536891072534823) xv14)) xk0
def Amm:FQ.R:=.le (.add (.neg (.k 5126)) xk1) xv0
def Amn:FQ.R:=.le (.sub xv4 xv1) (.mul (2) (.k 511))
def Amo:FQ.R:=.le (.neg xv3) xv5
def Amp:FQ.R:=.le (.mul (4) (.add (.sub xv5 xv4) xv0)) (.mul (512) (.neg (.k 49)))
def Amq:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 511))
def Amr:FQ.R:=.le xv7 (.k 460)
def Ams:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 512))
def Amt:FQ.R:=.le (.add (.k 460) xk1) xv4
def Amu:FQ.R:=.le xv0 (.k 462)
def Amv:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv6) xv7) xv0)
def Amw:FQ.R:=.le (.mul (2) (.add (.k 230) xk1)) (.sub xv0 xv8)
def Amx:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv0) xv5)) (.mul (3) (.k 512))
def Amy:FQ.R:=.le (.mul (2) (.add (.k 178) xk1)) (.sub xv4 xv5)
def Amz:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv6)) xv7) (.sub (.mul (2) xv8) xv1)
def AmA:FQ.R:=.le (.add xv6 xv0) xv5
def AmB:FQ.R:=.eq (.mul (4) (.add (.sub xv8 xv4) xv1)) (.mul (5) (.k 512))
def AmC:FQ.R:=.le xv6 (.k 333)
def AmD:FQ.R:=.le (.add (.sub (.mul (4) xv5) (.mul (3) xv7)) xv8) (.sub (.mul (2) xv6) xv0)
def AmE:FQ.R:=.le (.add xv7 xv5) xv4
def AmF:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv3) xv0)) (.mul (5) (.k 512))
def AmG:FQ.R:=.le xv0 (.k 686)
def AmH:FQ.R:=.le (.mul (4) (.add (.k 171) xk1)) (.sub xv0 (.mul (2) xv1))
def AmI:FQ.R:=.le (.add (.k 686) xk1) xv0
def AmJ:FQ.R:=.le (.add (.k 692) xk1) xv10
def AmK:FQ.R:=.le xv6 (.k 1653)
def AmL:FQ.R:=.eq xv8 (.k 512)
def AmM:FQ.R:=.le (.sub xv5 xv3) (.mul (2) (.k 170))
def AmN:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv5) xv1)) (.mul (6) (.k 512))
def AmO:Int:=13129607050469806478058302328
def AmP:Int:=5900654049915956050569720834
def AmQ:Int:=8529079978857113355537686198
def AmR:Int:=10577876933961377272133276743
def AmS:Int:=888198827067544653508296506682154
def AmT:Int:=463602114942103367450702487840490
def AmU:Int:=8800456458839780721563216007820
def AmV:Int:=134460194604729683202381619919737
def AmW:Int:=201333377192061601663721145148560655875524220986
def AmX:Int:=619278437858085287103533266842680
def AmY:Int:=100134730036994817465331099099059557805747547540
def AmZ:Int:=141174735077675552266931344473663668688930731482
def Am0:Int:=2471924035835413150601515722017928824769133466
def Am1:Int:=30079321057193024698394900337448493593296744752
def Am2:Int:=297988373568568793144666034815220549097436543261
def Am3:Int:=11667518102208095012941873152
def Am4:Int:=17833074149581124610016717050437706
def Am5:Int:=4313792396441394952388370744980480
def Am6:Int:=8838138535530245256042355823165360000
def Am7:Int:=73487338245333981576322316518442636669416163840
def Am8:Int:=6562826903944971392215716642412581232
def Am9:Int:=3927375259594416398332891687184303393
def Ana:Int:=3015318746645052780319536891072534823
def Anb:Int:=97508643315999566128885960704
def Anc:Int:=114891896442266251039786352640
def Ane:Int:=1106202539549807730552057539877922482213
def Anf:Int:=36800059942528572806479051438527386227501831
def Ang:Int:=16255770338180914873776732405699724880277514
def Anh:Int:=6158175166527164904701601945538541568
def Ani:Int:=2664596481202633960524889520046462
def Anj:Int:=1390806344826310102352107463521470
def Ank:Int:=26401369376519342164689648023460
def Anl:Int:=403380583814189049607144859759211
def Anm:Int:=17383253126266684910900391936
def Ann:Int:=1857835313574255861310599800528040
def Ano:Int:=5584010972536644167126105811048175616
def Anp:Int:=3289198930914376104167032250964992
def Anq:Int:=299457717765728556337247263119360
def Anr:Int:=898373153297185669011741789358080
def Ans:Int:=113378342816222929876515795925372012741459154
def Ant:Int:=132277208841601166837380169733196746004949094912
def Anu:Int:=7415772107506239451804547166053786474307400398
def Anv:Int:=26514415606590735768127067469496080000
def Anw:Int:=3318607618649423191656172619633767446639
def Anx:Int:=110400179827585718419437154315582158682505493
def Any:Int:=48767311014542744621330197217099174640832542
def Anz:Int:=604000131576184804991163435445681967626572662958
def AnA:Int:=1341442403026439690596326504537600
def AnB:Int:=300404190110984452395993297297178673417242642620
def AnC:Int:=423524205233026656800794033420991006066792194446
def AnD:Int:=90237963171579074095184701012345480779890234256
def AnE:Int:=55840109725366441671261058110481756160
def AnF:Int:=3244212268065677160510946605137408
def AnG:Int:=176007195064481140764724309870334177701093876
def AnH:Int:=53499222448743373830050151151313118
def AnI:Int:=893965120705706379433998104445661647292309629783
def AnJ:Int:=334051747177041949322399329332628364340
def AnK:Int:=447147467675479896865442168179200
def AnL:Int:=1205192347223477297851685990902459241378425086976
def AnM:Int:=18474525499581494714104805836615624704
def AnN:Int:=19688480711834914176647149927237743696
def AnO:Int:=11782125778783249194998675061552910179
def AnP:Int:=9045956239935158340958610673217604469
def AnQ:Int:=-55071995552476928359425531804
def AnR:Int:=2797064800390197263645504436958208
def AnS:Int:=16794580362226827381784852870326346194513920
def AnT:Int:=662851582097913510965221859782153178314793674752
def AnU:Int:=2204620147360019447289669495553279100082484915200
def AnV:Int:=734873382453339815763223165184426366694161638400
def AnW:Int:=50383741086680482145354558610979038583541760
def AnX:Int:=229789407356599920738593505280
def AnY:Int:=340135028448668789629547387776116038224377462
def AnZ:Int:=8351667573750300651123201859838041728
def An0:Int:=167520329176099325013783174331445268480
def An1:Int:=113108611862451551950153973760
def An2:Int:=-2293186955752412429705315625667420
def An3:Int:=2041060710323006637727020763986589061205472729
def An4:Int:=5833759051104047506470936576
def An5:Int:=229783792884532502079572705280
def An6:Int:=1807788520835215946777528986353688862067637630464
def An7:Int:=27920054862683220835630529055240878080
def An8:Int:=602596173611738648925842995451229620689212543488
def An9:Int:=47488442151616141020137856250643714432
def Aoa:Int:=45956758576906500415914541056
def Aob:Int:=19471780069508548939678695424
def Aoc:Int:=367436691226669907881611582592213183347080819200
def Aod:Int:=220950527365971170321740619927384392771597891584
def Aoe:Int:=1002155241531125847967197987997885093020
def Aof:Int:=1497288588828642781686236315596800
def Aog:Int:=7037616224919602387394278683158528
def Aoh:Int:=9652178258409808752998079983976448
def Aoi:Int:=120633672170849914823306278669
def Aoj:Int:=6123182130969019913181062291959767183616418187
def Aok:Int:=4265196694009186284983336380302011823406233903104
def Aol:Int:=94976884303232282040275712501287428864
def Aom:Int:=32814134519724856961078583212062906160
def Aon:Int:=19636876297972081991664458435921516965
def Aoo:Int:=15076593733225263901597684455362674115
def Aop:Int:=6488424536131354321021893210274816
def Aoq:Int:=220462014736001944728966949555327910008248491520
def Aor:Int:=396831626524803500512140509199590238014847284736
def Aos:Int:=1489941867842843965723330174076102745487182716305
def Aot:Int:=1006666885960308008318605725742803279377621104930
def Aou:Int:=500673650184974087326655495495297789028737737700
def Aov:Int:=705873675388377761334656722368318343444653657410
def Aow:Int:=12359620179177065753007578610089644123845667330
def Aox:Int:=150396605285965123491974501687242467966483723760
def Aoy:Int:=4105450111018109936467734630359027712
def Aoz:Int:=142465326454848423060413568751931143296
def AoA:Int:=1670258735885209746611996646663141821700
def AoB:Int:=262688595879263370278485114880
def AoC:Int:=195017286631999132257771921408
def AoD:Int:=661386044208005834186900848665983730024745474560
def AoE:Int:=2132598347004593142491668190151005911703116951552
def AoF:Int:=2795449929102506653456890049933159090017910626304
def AoG:Int:=25055002721250901953369605579514125184
def AoH:Int:=8391194401170591790936513310874624
def AoI:Int:=9732636804197031481532839815412224
def AoJ:Int:=11498592923003440257242857388360704
def AoK:Int:=-2972382541256483567894887218917456
def AoL:Int:=41758337868751503255616009299190208640
def AoM:Int:=149728858882864278168623631559680
def AoN:Int:=5594129600780394527291008873916416
def AoO:Int:=29332870615438889124087430104889344
def AoP:Int:=8397290181113413690892426435163173097256960
def AoQ:Int:=167945838974822415938829552872686754606579200
def AoR:Int:=1784375747508732611351891021920983781323970518
def AoS:Int:=256684962814274026375129742065605279881502211
def AoT:Int:=1469746764906679631526446330368852733388323276800
def AoU:Int:=4469825603528531897169990522228308236461548148915
def AoV:Int:=1984158132624017502560702545997951190074236423680
def AoW:Int:=3020000657880924024955817177228409838132863314790
def AoX:Int:=1502020950554922261979966486485893367086213213100
def AoY:Int:=37078860537531197259022735830268932371537001990
def AoZ:Int:=451189815857895370475923505061727403899451171280
def Ao0:Int:=341198833518725814932267950608429078528
def Ao1:Int:=141652999368925159146386512591383904256
def Ao2:Int:=16782388802341183581873026621749248
def Ao3:Int:=36743669122666990788161158259221318334708081920
def Ao4:Int:=2117621026165133284003970167104955030333960972230
def Ao5:Int:=5072091876817952405544560850888711378479763505152
def Ao6:Int:=13062379834254186821135335824
def Ao7:Int:=278578292973377447115374425869
def Ao8:Int:=-10577876933961377272133276743
def Ao9:Int:=449186576648592834505870894679040
def Apa:Int:=11377236269654219533616355940894720
def Apb:Int:=22754472539308439067232711881789440
def Apc:Int:=36074170047323135014925738117943393
def Apd:Int:=17425052401420238815124413033369725
def Ape:Int:=201381940348463500258877950860539101592006092
def Apf:Int:=16794571524088291851539596827970523029153920
def Apg:Int:=-531543756526869485526882038041393673930687398660
def Aph:Int:=-1594631269580608456580646114124181021792062195980
def Api:Int:=-2657718782634347427634410190206968369653436993300
def Apj:Int:=8386349787307519960370670149799477270053731878912
def Apk:Int:=2052725055509054968233867315179513856
def Apl:Int:=-27297944181460575531394087877874263906
def Apm:Int:=30790875832635824523508009727692707840
def Apn:Int:=65171302114368609786737373650856048514
def Apo:Int:=268880445062673339535661955681772315826
def App:Int:=235676789234520096494447436333004107776
def Apq:Int:=548712079040016034595425289318850091264
def Apr:Int:=4345813281566671227725097984
def Aps:Int:=3889172700736031670980624384
def Apt:Int:=204351005368222895213775749120
def Apu:Int:=2916879525552023753235468288
def Apv:Int:=116675181022080950129418731520
def Apw:Int:=107208243336837821713951170560
def Apx:Int:=34766506252533369821800783872
def Apy:Int:=118398495661210952308064927744
def Apz:Int:=125411694099100354844622077952
def ApA:Int:=144529002356627710400047690924
def ApB:Int:=12941377189324184857165112234941440
def ApC:Int:=6283776108571661667539504882158592
def ApD:Int:=6025961736117386489258429954512296206892125434880
def ApE:Int:=2792005486268322083563052905524087808
def ApF:Int:=-136489720907302877656970439389371319530
def ApG:Int:=-81893832544381726594182263633622791718
def ApH:Int:=5010776207655629239835989939989425465100
def ApI:Int:=98442403559174570883235749636188718480
def ApJ:Int:=45229781199675791704793053366088022345
def ApK:Int:=7321704820641423785216775168
def ApL:Int:=58337590511040475064709365760
def ApM:Int:=328356036664253712063705855148
def ApN:Int:=653381013723653320724744896512
def ApO:Int:=316276375316198733096528936960
def ApP:Int:=813159697994937252726666362880
def ApQ:Int:=289310239782116109870703656960
def ApR:Int:=589712109032259980793824376589
def ApS:Int:=955606543692490274696467988480
def ApT:Int:=4440994135337723267541482533410770
def ApU:Int:=2318010574710516837253512439202450
def ApV:Int:=3096392189290426435517666334213400
def ApW:Int:=44002282294198903607816080039100
def ApX:Int:=672300973023648416011908099598685
def ApY:Int:=6578397861828752208334064501929984
def ApZ:Int:=88003597532240570382362154935167088850546938
def Ap0:Int:=1410438720106813714485337586025370621185567384
def Ap1:Int:=110231007368000972364483474777663955004124245760
def Ap2:Int:=6102757779162661817446841778381895829144381540352
def Ap3:Int:=577189638050255438502092747720677092090922415852
def Ap4:Int:=123996569783787213151925320112040595456
def Ap5:Int:=111680219450732883342522116220963512320
def Ap6:Int:=621547710533539064763724233429818591232
def Ap7:Int:=58910628893916245974993375307764550895
def Ap8:Int:=65108838298006833097144865942853368598
def Ap9:Int:=7781064697400304449225741197755392
def Aqa:Int:=3493847358474068757649420579081216
def Aqb:Int:=89165370747905623050083585252188530
def Aqc:Int:=21338983045352816355060443161222144
def Aqd:Int:=7840093438776063917613574627322880
def Aqe:Int:=167945803622268273817848528703263461945139200
def Aqf:Int:=10205303551615033188635103819932945306027363645
def Aqg:Int:=5531012697749038652760287699389612411065
def Aqh:Int:=184000299712642864032395257192636931137509155
def Aqi:Int:=81278851690904574368883662028498624401387570
def Aqj:Int:=44190692677651226280211779115826800000
def Aqk:Int:=113989392293409261249091898236862855622601496
def Aql:Int:=285354850997736172698047471254526655729935692
def Aqm:Int:=264010792596721711147086464805501266551640814
def Aqn:Int:=604145821045390500776633852581617304776018276
def Aqo:Int:=2034252593054220605815613926127298609714793846784
def Aqp:Int:=-7973156347903042282903230570620905108960310979900
def Aqq:Int:=1274143165875716241897211328318789488698981726208
def Aqr:Int:=83760164588049662506891587165722634240
def Aqs:Int:=125275013606254509766848027897570625920
def Aqt:Int:=227465889012483876621511967072286052352
def Aqu:Int:=72441737084304451892150386688
def Aqv:Int:=175012771533121425194128097280
def Aqw:Int:=233350362044161900258837463040
def Aqx:Int:=140010217226497140155302477824
def Aqy:Int:=26243974247016796913241104484
def Aqz:Int:=55071995552476928359425531804
def AqA:Int:=113409586063517403424134897564
def AqB:Int:=750683403387434328483546884298240
def AqC:Int:=111786866918869974216360542044800
def AqD:Int:=499270180816783194276947947887616
def AqE:Int:=21568961982206974761941853724902400
def AqF:Int:=9777623467045730425188925461239808
def AqG:Int:=19465273608394062963065679630824448
def AqH:Int:=14517783774854253026406900618380288
def AqI:Int:=7164258987453709119317733918798848
def AqJ:Int:=9880314645749888065554841224777603
def AqK:Int:=8236688764454186040825811263409152
def AqL:Int:=9777623538479629708029143368296448
def AqM:Int:=12024723349107711671641912705981131
def AqN:Int:=5808350800473412938374804344456575
def AqO:Int:=6578398076130450056854718223099904
def AqP:Int:=-139448455548915958505575554144047748039488826
def AqQ:Int:=824148108595603589779969586654198140892895
def AqR:Int:=402763880696927000517755901721078203184012184
def AqS:Int:=89064714462235476360220995533068709455947066
def AqT:Int:=950786619380692107094295933007525307723578264
def AqU:Int:=21574867098125139220212131433914413429760
def AqV:Int:=165635816869632036044843448204643230794473148
def AqW:Int:=670264072080150286243499455487038437036175278
def AqX:Int:=25191870543340241072677279305489519291770880
def AqY:Int:=418345366646747875516726662432143244118466478
def AqZ:Int:=139448455548915958505575554144047748039488826
def Aq0:Int:=772491800049367695128126364828141786856715795
def Aq1:Int:=1268568910273638942598894399158447274348756934
def Aq2:Int:=611291583777802730931989468536636310384188051456
def Aq3:Int:=20342525930542206058156139261272986097147938467840
def Aq4:Int:=18371834561333495394080579129610659167354040960
def Aq5:Int:=1102310073680009723644834747776639550041242457600
def Aq6:Int:=3602345111911272774018114520519858645091440228352
def Aq7:Int:=984642391801197465871622732695082943501639476760
def Aq8:Int:=353515183851780144741671154499506161664
def Aq9:Int:=117838394617260048247223718166502053888
def Ara:Int:=465195403302513028084193270720469673984
def Arb:Int:=3496094079099069004345305346088665184
def Arc:Int:=207182570177846354921241411143272863744
def Ard:Int:=1396002743134161041781526452762043904
def Are:Int:=8376016458804966250689158716572263424
def Arf:Int:=93205693951151388628417310384347887616
def Arg:Int:=356541156465608580930849032962577914486
def Arh:Int:=306546439295524908454360323473159292928
def Ari:Int:=397038943244092256603529008718910834688
def Arj:Int:=41414556050189462914149988609486263474
def Ark:Int:=292637191126852486408249340723142100866
def Arl:Int:=542223228530045004948807759806163400704
def Arm:Int:=25602226095890839353089925120
def Arn:Int:=39388821151409419434174906984
def Aro:Int:=25587239936571340066613058594
def Arp:Int:=17701962149747868151709162502
def Arq:Int:=43009581029948804073467847774
def Arr:Int:=675263505698389360894147166208
def Ars:Int:=137870275730719501247743623168
def Art:Int:=302225529968836953971723091968
def Aru:Int:=26484978507397951476235845632
def Arv:Int:=-137870275730719501247743623168
def Arw:Int:=78972310401263766146034073600
def Arx:Int:=187670850846858582120886721074560
def Ary:Int:=6882691544103118780213999408397312
def Arz:Int:=1622106130461143616113462407215872
def ArA:Int:=5101283750548120939551537607618560
def ArB:Int:=5415994759130877399513815865664512
def ArC:Int:=3353019522225289219747619554484224
def ArD:Int:=704454231223976180099722119053444223716618952
def ArE:Int:=83972901811134136908924264351631730972569600
def ArF:Int:=950786610542553571564050676965169484558218264
def ArG:Int:=335714790085513006880156310365755712425073788
def ArH:Int:=50486373678067820584251482343271604722893700
def ArI:Int:=856248800440359528505030916913362038169813304
def ArJ:Int:=1712497600880719057010061833826724076339626608
def ArK:Int:=261697739006834299462561589079432967884148974
def ArL:Int:=281995177731861174601912862108755955468635284
def ArM:Int:=2463847359582703953219498261902734880208313522
def ArN:Int:=3659334771386315959961564030057032303408104665
def ArO:Int:=1351451144671552085218047360430100370497623664
def ArP:Int:=1666815901827550697934002343535085426367713027584
def ArQ:Int:=1397724964551253326728445024966579545008955313152
def ArR:Int:=1471212302796587308304767341485022181678371476992
def ArS:Int:=5439528568044622313426172433480924561826844324352
def ArT:Int:=361626749343442468525842044922517200867865258030
def ArU:Int:=24406589524790327944008935150819972063986455596032
def ArV:Int:=9190313894336470727375252598153837928547165080576
def ArW:Int:=22641850476223126997897794957739100332354088969728
def ArX:Int:=18359687651003511691355094626203382584309985852416
def ArY:Int:=3656682465828804733621843819891832753898748224904
def ArZ:Int:=999511883992851222348789541561897451514719213819
def Ar0:Int:=6593892835908691153413499339825484408
def Ar1:Int:=113732944506241938310755983536143026176
def Ar2:Int:=109627494395223828374288248905783998464
def Ar3:Int:=2087916893437575162780800464959510432
def Ar4:Int:=7749785611486700821995332507002537216
def Ar5:Int:=294595986543150120618059295416255134720
def Ar6:Int:=6210241819854909595819932020617901824
def Ar7:Int:=13960027431341610417815264527620439040
def Ar8:Int:=1572308579596193479392229141144137326848
def Ar9:Int:=371989709351361639455775960336121786368
def Asa:Int:=279617081853454165885251931153043662848
def Asb:Int:=2373031618951998469495307897662181971712
def Asc:Int:=474884421516161410201378562506437144320
def Asd:Int:=35556790890728919970990502181468567552
def Ase:Int:=217202263734938601780342630496388483072
def Asf:Int:=201598559205309710754115305332224688128
def Asg:Int:=431190695577625925854659557285572253318
def Ash:Int:=570964545953499922112538430712312839702
def Asi:Int:=-54835947498386013142400696220
def Asj:Int:=87506385766560712597064048640
def Ask:Int:=15599968546451985821268013056
def Asl:Int:=972293175184007917745156096
def Asm:Int:=38891727007360316709806243840
def Asn:Int:=486146587592003958872578048
def Aso:Int:=19445863503680158354903121920
def Asp:Int:=31113381605888253367844995072
def Asq:Int:=35325157847730918530541486080
def Asr:Int:=52889384669806886360666383715
def Ass:Int:=65648035252349032390291511640
def Ast:Int:=42645399894285566777688430990
def Asu:Int:=29503270249579780252848604170
def Asv:Int:=31733630801884131816399830229
def Asw:Int:=52149759378800054732701175808
def Asx:Int:=2768849088976226433483455394
def Asy:Int:=15028488937487510725433380122
def Asz:Int:=264550299137065871901373489152
def AsA:Int:=20069441245852643320599912348
def AsB:Int:=104975896988067187652964417936
def AsC:Int:=34467568932679875311935905792
def AsD:Int:=5614472067418659020800000
def AsE:Int:=210317627287091371798914809856
def AsF:Int:=65428538646415049355593236480
def AsG:Int:=65005762210666377419257307136
def AsH:Int:=277319370018225899291241969421
def AsI:Int:=3742861614646625640746622789138432
def AsJ:Int:=5290593665068440095672904157797376
def AsK:Int:=24954809813810713028103938593280
def AsL:Int:=998192392552428521124157543731200
def AsM:Int:=12477404906905356514051969296640
def AsN:Int:=499096196276214260562078771865600
def AsO:Int:=2235737338377399484327210840896000
def AsP:Int:=13985324001950986318227522184791040
def AsQ:Int:=-11465934778762062148526578128337100
def AsR:Int:=5112346310483337769287696779965440
def AsS:Int:=4786661504283587819568137742583808
def AsT:Int:=243564284306293569229066992096960
def AsU:Int:=-3571694964142010895352832
def AsV:Int:=24251761128137081848918948197386240
def AsW:Int:=10929258673417701310570124270994176
def AsX:Int:=21256661996858089484401868038126592
def AsY:Int:=6129406474466892058998197533798320
def AsZ:Int:=105605463219297512090715010682512
def As0:Int:=4995214165248937414616514347677696
def As1:Int:=558934334594349871081802710224000
def As2:Int:=503837410866804821453545586109790385835417600
def As3:Int:=200616820357171358646176532943653837881201352
def As4:Int:=1183505341049283811400198831726836908552484464
def As5:Int:=234818077074658726699907373017814741238872984
def As6:Int:=4753933096903460535471479665037626538617891320
def As7:Int:=1436357236976560159477414732782678760532661368
def As8:Int:=1477009175948622379910860021346301724242053208
def As9:Int:=1712129061795724358537058547315380818552814152
def Ata:Int:=566891714081114649382578979626860063707295770
def Atb:Int:=3122567781902538073022396133340751439738381536
def Atc:Int:=2140833397901463940500920944726293469351717249
def Atd:Int:=570709701995472345396094942509053311459871384
def Ate:Int:=1996111057701716792777856882109213885000921488
def Atf:Int:=421571566795604000510224615811659407586004320
def Atg:Int:=1621255097880402317616376309435300544433549254
def Ath:Int:=419805612442604320110644454551288516771923475
def Ati:Int:=811910879323594900133009117036444241762430864
def Atj:Int:=132891018034814247781316041602352182225889408
def Atk:Int:=66018744582423794899257197287800902932155624
def Atl:Int:=941656077151185848007833974931779868738679576
def Atm:Int:=341876329266819506815667831775255807625536392
def Atn:Int:=99241499091127356844586207688388948488627976
def Ato:Int:=75308726919596824674318981278741623850654048
def Atp:Int:=1484661605143608674490531409539789654190493472
def Atq:Int:=5238990929025219573181632394041557696235377352
def Atr:Int:=1897175493776736316381772496055724732176789168
def Ats:Int:=3475207296228254609526277513901769101806799344
def Att:Int:=40418036034933689866977274085143450168178890112
def Atu:Int:=6397795041013779427475004570453017735109350854656
def Atv:Int:=15682813333671151647302243369519690798780181521920
def Atw:Int:=1765161655777923234610056607558792728356036132352
def Atx:Int:=9185917280666747697040289564805329583677020480
def Aty:Int:=111236581612593591777068207490806797114611005970
def Atz:Int:=622988022685368170092694936731183918898617421824
def AtA:Int:=3346416151432448518751583681262069820537160084480
def AtB:Int:=201723795702191530140306117646674888768382400512
def AtC:Int:=7449709339214219828616650870380513727435913581525
def AtD:Int:=3306930221040029170934504243329918650123727372800
def AtE:Int:=5033334429801540041593028628714016396888105524650
def AtF:Int:=2503368250924870436633277477476488945143688688500
def AtG:Int:=3529368376941888806673283611841591717223268287050
def AtH:Int:=61798100895885328765037893050448220619228336650
def AtI:Int:=751983026429825617459872508436212339832418618800
def AtJ:Int:=-13288593913171737138172050951034841848267184966500
def AtK:Int:=56952687140133835721649795301793043418797526976
def AtL:Int:=686091349630823268388300010460937108231655919432
def AtM:Int:=23239767532909757423078150678783929916862244680
def AtN:Int:=588051816244892973508911317857852380467325806776
def AtO:Int:=3406741512880309384388879518469795400402098677760
def AtP:Int:=-5809941883227439355769537669695982479215561170
def AtQ:Int:=2444762390041482983934069243137782743060306855178
def AtR:Int:=1030288273324583418846833442374366361661874493952
def AtS:Int:=588387218592641078203352202519597576118678710784
def AtT:Int:=1690697292272650801848186950296237126159921168384
def AtU:Int:=3381394584545301603696373900592474252319842336768
def AtV:Int:=1066299173502296571245834095075502955851558475776
def AtW:Int:=10970047397486414200865531459675498261696244674712
def AtX:Int:=1096796528826976234928490427930414195165684132864
def AtY:Int:=2176202237321824305844687909690015010941417249792
def AtZ:Int:=960360429412406023615760764213923148814619054592
def At0:Int:=2083894326983881588202918324215356251707686579688
def At1:Int:=1544699641041921289881089658003464818347787640832
def At2:Int:=6926275656603065262025112972648125105091068990224
def At3:Int:=-214527206468855969937600581941953176791230534672
def At4:Int:=3136562666734230329460448673903938159756036304384
def At5:Int:=11077538276282547484875393223288407003296132706480
def At6:Int:=-5072091876817952405544560850888711378479763505152
def At7:Int:=16752032917609932501378317433144526848
def At8:Int:=698001371567080520890763226381021952
def At9:Int:=92372627497907473570524029183078123520
def Aua:Int:=279200548626832208356305290552408780800
def Aub:Int:=63146613279874648051113652325001029632
def Auc:Int:=74314635224947936385365863947097380864
def Aud:Int:=89344175560586306674017692976770809856
def Aue:Int:=73166306836966894910214871678116648960
def Auf:Int:=1069623469396825742792547098887733743458
def Aug:Int:=162294586898115266834774593421430003838
def Auh:Int:=781306059576081997165738391314240423176
def Aui:Int:=255899125139044361199200962956321808896
def Auj:Int:=1439109969299851196114437666380813694976
def Auk:Int:=-341198833518725814932267950608429078528
def Aul:Int:=13984376316396276017381221384354660736
def Aum:Int:=83808862358158993706023500879191077632
def Aun:Int:=81893832544381726594182263633622791718
def Auo:Int:=54731189079227540998267279724964895232
def Aup:Int:=55217999044143796367024616933115141986
def Auq:Int:=157342055800228050187422318592
def Aur:Int:=197462906277360361945774205952
def Aus:Int:=63994034778912657368806179840
def Aut:Int:=49586673191720725015397465088
def Auu:Int:=29050771228474779923842265088
def Auv:Int:=151146348464336997140332975104
def Auw:Int:=337932295437906497573180242944
def Aux:Int:=209641010866153227309600189440
def Auy:Int:=350025543066242850388256194560
def Auz:Int:=1783284579814699089632378880
def AuA:Int:=3566569159629398179264757760
def AuB:Int:=42737621964588489243441352704
def AuC:Int:=310488608976669266695018217472
def AuD:Int:=260905311299448671188852736000
def AuE:Int:=120241750181710348308683489280
def AuF:Int:=5655430593122577597507698688
def AuG:Int:=332192697268095859491932405760
def AuH:Int:=54835947498386013142400696220
def AuI:Int:=14436367191184321446425328546
def AuJ:Int:=373037975729552406922424074240
def AuK:Int:=138226932646682441065670098944
def AuL:Int:=53328094198544638156231572386
def AuM:Int:=214183824338080516258304692224
def AuN:Int:=35002554306624285038825619456
def AuO:Int:=29286819282565695140867100672
def AuP:Int:=717382924706216610808632229888
def AuQ:Int:=-113409586063517403424134897564
def AuR:Int:=332036798070590375890383584256
def AuS:Int:=1148918964422662510397863526400
def AuT:Int:=97874524600614058757947342848
def AuU:Int:=154378051642898134112803389440
def AuV:Int:=149369001457882964699655631706112
def AuW:Int:=746605185441208453202689431298560
def AuX:Int:=-6879560867257237289115946877002260
def AuY:Int:=1247914475231104585120066105686016
def AuZ:Int:=696782558083871494003916142123008
def Au0:Int:=249635090408391597138473973943808
def Au1:Int:=12272930463886232794284450144545792
def Au2:Int:=17090307052031342155347848952695808
def Au3:Int:=17019366165903318664920984944448512
def Au4:Int:=2495306996840502369095524683305984
def Au5:Int:=16221061340328385802554733025687040
def Au6:Int:=998018408011859587409288367709184
def Au7:Int:=3680094521442553267638394723936256
def Au8:Int:=28083892677196639319341010730209155
def Au9:Int:=4556594243011632773187416539472896
def Ava:Int:=19074378017865885799594317157853184
def Avb:Int:=6503378757754502842626343040683008
def Avc:Int:=10690950913399963898645334988062720
def Avd:Int:=4252250052577919341085332924086272
def Ave:Int:=4695756447483208858279267084558336
def Avf:Int:=3413170880896265860084906782268416
def Avg:Int:=12042228932433087681134619218189312
def Avh:Int:=8182446181482032346524020459548894
def Avi:Int:=31252956136655471065938220512471681
def Avj:Int:=9265326734282221001078256214232064
def Avk:Int:=43365315664565931080534146358215680
def Avl:Int:=-47308569202021330826486449475007024
def Avm:Int:=33427731410798325216801331022966040
def Avn:Int:=16098552518828253363590133676373736
def Avo:Int:=9828159291114308490283009302058232
def Avp:Int:=23734177503672643566553123598658000
def Avq:Int:=162074203606159590161527670409201136
def Avr:Int:=6309612688654754084245626361201152
def Avs:Int:=6288612073080299683082192525506560
def Avt:Int:=35234778243013207375144932213691392
def Avu:Int:=3080484132530323749928659170562048
def Avv:Int:=18652175368418437723674226640325234
def Avw:Int:=9735644413784170716464752244650290
def Avx:Int:=13004847195019791029174198603696280
def Avy:Int:=184809585635635395152827536164220
def Avz:Int:=2823664086699323347250014018314477
def AvA:Int:=56689171408111464938257897962686006370729577
def AvB:Int:=125959352716701205363386396527447596458854400
def AvC:Int:=251918705433402410726772793054895192917708800
def AvD:Int:=705372375213526750034963820553706540169584640
def AvE:Int:=1711366365457990997037649376202420901032750248
def AvF:Int:=428032276496604259047071206881789983594903538
def AvG:Int:=402832364437091516903344327810094336579055876
def AvH:Int:=884734441176670664417060142952501343038240557
def AvI:Int:=548022738683765106576540031286447104539566080
def AvJ:Int:=24978146701407845293964997499951271636199932
def AvK:Int:=-1057234168720664121154455992410714957003187112
def AvL:Int:=49927841881356499069141826490698327292364368
def AvM:Int:=1344413448998506163183522758624614074361867591
def AvN:Int:=16593038093247115958280863098168837233195
def AvO:Int:=552000899137928592097185771577910793412527465
def AvP:Int:=243836555072713723106650986085495873204162710
def AvQ:Int:=132572078032953678840635337347480400000
def AvR:Int:=2711965560604842149256498392491603624778466924
def AvS:Int:=2212525072401865859650229025340052597264329180
def AvT:Int:=418040445285028584414469070202012545250158881
def AvU:Int:=1190612003570415103581566491712843112320007232
def AvV:Int:=5705141685683991328766593221757754638366259306
def AvW:Int:=639834785740210461632658773682523325906405612
def AvX:Int:=-176007221578896747355460077997401647197173876
def AvY:Int:=2928087751152542005885593323039518460295833772
def AvZ:Int:=-83608752778529446767532145274926435803521104
def Av0:Int:=9189757745729214649395201256705580486952952
def Av1:Int:=-336446307192792033074808372112536274034984112
def Av2:Int:=15287550801073181596973308551837980834701728
def Av3:Int:=285416266813453176168343638971120679389937768
def Av4:Int:=22917100440880176636065878573154863262034844
def Av5:Int:=416207651571310039774487002159467268188466013
def Av6:Int:=650082801766165749328978985484566647498938768
def Av7:Int:=83241309073754097993351290020385478053196760
def Av8:Int:=51030031541200321376219477099059771479686344
def Av9:Int:=570832533626906352336687277942241358779875536
def Awa:Int:=15965082380762673976676958691035378299411592
def Awb:Int:=462831447507841475773275481590843842390964
def Awc:Int:=-342148122328778702352193000216477480570488252
def Awd:Int:=427611281843283378329256258367349681259474293
def Awe:Int:=85522035128148765704305141261961960667398416
def Awf:Int:=845985533195583523805738586326267866405905852
def Awg:Int:=117409038537329363349953686508907370619436492
def Awh:Int:=746785893412153063300632528925041366146888952
def Awi:Int:=440017987661202851911810774675835444252734690
def Awj:Int:=1006909701742317501294389754302695507960030460
def Awk:Int:=3807413788560850143762286491528842575769427122
def Awl:Int:=2315768342408169769418775800430924607846991065
def Awm:Int:=2017743197931034302705329056988927072942686512
def Awn:Int:=3223641285558000287367450049602396152893706952
def Awo:Int:=265782036069628495562632083204704364451778816
def Awp:Int:=3805706730820916827796683197475341823046270802
def Awq:Int:=1158520005835272768228319536928119605102498584
def Awr:Int:=2317475400148103085384379094484425360570147385
def Aws:Int:=1282650545215272572012474325472427712550692816
def Awt:Int:=27898710024306369557823680544865827159684384
def Awu:Int:=2329973256986836507059354171281472716810607492
def Awv:Int:=3562767147218085359788571113916314124952262740
def Aww:Int:=1213507565942441564921600851396079514331181564
def Awx:Int:=4659946513973673014118708342562945433621214984
def Awy:Int:=16423038184065256176999259570480479231053354488
def Awz:Int:=75900269645856879989106234570132702964553526
def AwA:Int:=352686187606763375017481910276853270084792320
def AwB:Int:=7451783539337310715350075320343693533566535112
def AwC:Int:=2305044929494824647417725479862679564606088708
def AwD:Int:=23230253330545962341593208337436372126473
def AwE:Int:=772801258793100028936060080209075110777538451
def AwF:Int:=341371177101799212349311380519694222485827794
def AwG:Int:=185600909246135150376889472286472560000
def AwH:Int:=33069302210400291709345042433299186501237273728
def AwI:Int:=508563148263555151453903481531824652428698461696
def AwJ:Int:=623348537726593842770536113225707077986391229440
def AwK:Int:=21194363702071200265526417108402888548986393809920
def AwL:Int:=42591888576449710368513892356495122591922767104
def AwM:Int:=6363388139929042825594451586013100202044667630080
def AwN:Int:=183718345613334953940805791296106591673540409600
def AwO:Int:=551155036840004861822417373888319775020621228800
def AwP:Int:=4193174893653759980185335074899738635026865939456
def AwQ:Int:=4501362522214144049875081587642074273710497728
def AwR:Int:=174715620568906665841055628120822443126119414144
def AwS:Int:=9002725044428288099750163175284148547420995456
def AwT:Int:=5331495867511482856229170475377514779257792378880
def AwU:Int:=1232012069026774948987139560021041250430256894464
def AwV:Int:=13409476810585595691509971566684924709384644446745
def AwW:Int:=5952474397872052507682107637993853570222709271040
def AwX:Int:=9060001973642772074867451531685229514398589944370
def AwY:Int:=4506062851664766785939899459457680101258639639300
def AwZ:Int:=6352863078495399852011910501314865091001882916690
def Aw0:Int:=1353569447573686111427770515185182211698353513840
def Aw1:Int:=87357810284453332920527814060411221563059707072
def Aw2:Int:=7631028391615477440444078306404200192447981249280
def Aw3:Int:=96360535328881621020277977235695370110480702528
def Aw4:Int:=44129041394448080865251415188969818208900903308800
def Aw5:Int:=3206979023276376950284295022436437855366641143808
def Aw6:Int:=3070981703187360752475967985942941058811324416
def Aw7:Int:=1175797411925343705221157064295082186710658621440
def Aw8:Int:=121702845636076310272298512082035813901497135640
def Aw9:Int:=2203014703546739763315514538683505607313721790976
def Axa:Int:=984730332487475353122719041347131331370176595456
def Axb:Int:=176285527932492482872367522733184735195939407621
def Axc:Int:=3804068907613464304158420638166533533859822628864
def Axd:Int:=845348646136325400924093475148118563079960584192
def Axe:Int:=3211660448557600192070018992715607990183678456
def Axf:Int:=643581619406567909812801745825859530373691604016
def Axg:Int:=236023633353399411974637624092798549107597461877
def Axh:Int:=22247316322518718355413641498161359422922201194
def Axi:Int:=2940226298758313101442053166295790190921670653696
def Axj:Int:=8128549795706966060204508193571892930400703762432
def Axk:Int:=6788761575672081706182319762932332814152978216084
def Axl:Int:=-965372429109851864719202618738789295560537406024
def Axm:Int:=2335049470653654733271606550209247116525312613708
def Axn:Int:=1491748996037140882373794870998361330454879566604
def Axo:Int:=7651828167599291693611832219223244454833718715296
def Axp:Int:=3006465724593377543901593963993655279060
def Axq:Int:=59065442135504742529941449781713231088
def Axr:Int:=35346377336349747584996025184658730537
def Axs:Int:=27137868719805475022875832019652813407
def Axt:Int:=181545223289038034044919337406865269664
def Axu:Int:=93980609089745547924701977779912191136
def Axv:Int:=31440497826836955439541791258063764960
def Axw:Int:=24497007438748148629983094279354877984
def Axx:Int:=13935678546286944818249307670886217344
def Axy:Int:=79405708632224954798991316216260958560
def Axz:Int:=167609544742751089226670029735979052320
def AxA:Int:=6263750680312725488342401394878531296
def AxB:Int:=880917138659497758166300405576313574400
def AxC:Int:=108809398480780279654644635548511682560
def AxD:Int:=151342460452479913249980353032791107584
def AxE:Int:=41880082294024831253445793582861317120
def AxF:Int:=89918339754576827411593189111261175808
def AxG:Int:=185994854675680819727887980168060893184
def AxH:Int:=3105120909927454797909966010308950912
def AxI:Int:=8351293679426048733059983233315709108500
def AxJ:Int:=153954379163179122617540048638463539200
def AxK:Int:=164070672598624284805392916060314530800
def AxL:Int:=98184381489860409958322292179607584825
def AxM:Int:=75382968666126319507988422276813370575
def AxN:Int:=21035753095602499025083760045774523177
def AxO:Int:=78224851385622349538897395068142902016
def AxP:Int:=973914565997338168030244395660344020992
def AxQ:Int:=1648473208977172788353374834956371102
def AxR:Int:=223360438901465766685044232441927024640
def AxS:Int:=56866472253120969155377991768071513088
def AxT:Int:=90801050516357131714714111571368408000
def AxU:Int:=-55217999044143796367024616933115141986
def AxV:Int:=34078230029210385740332131000779419648
def AxW:Int:=387798821829454501504637483921617229579
def AxX:Int:=29672517761589110190360747029214679836
def AxY:Int:=243056560629151183387940338972442255107
def AxZ:Int:=71610278851033075017152800064107918355
def Ax0:Int:=612053483400328007443066596497724894464
def Ax1:Int:=933166021833967956354661766049921261
def Ax2:Int:=15818866895775964545023655667094605587
def Ax3:Int:=78671027900114025093711159296
def Ax4:Int:=210337929380852343724669583360
def Ax5:Int:=169025847520491976683234263040
def Ax6:Int:=77138246932507366436180754432
def Ax7:Int:=-93963722559837245069231775644
def Ax8:Int:=435918082832570096382980833280
def Ax9:Int:=54771021351411076885444608000
def Aya:Int:=60120875090855174154341744640
def Ayb:Int:=236916931203791298438102220800
def Ayc:Int:=155566908029441266839224975360
def Ayd:Int:=193813427954588316565599485952
def Aye:Int:=237086369783372530925395189760
def Ayf:Int:=178328457981469908963237888
def Ayg:Int:=73937559057492460885977378816
def Ayh:Int:=97142762031385073499824578560
def Ayi:Int:=81350023174350031598877245440
def Ayj:Int:=565543059312257759750769868800
def Ayk:Int:=487543216579997830644429803520
def Ayl:Int:=574459482211331255198931763200
def Aym:Int:=93340144817664760103534985216
def Ayn:Int:=173236406294211857357103942552
def Ayo:Int:=57445948221133125519893176320
def Ayp:Int:=222910572476837386204047360
def Ayq:Int:=231567077464347201169205084160
def Ayr:Int:=16471416090353949454646415736
def Ays:Int:=213312376794178552624926289544
def Ayt:Int:=-649491841022917289053764272128
def Ayu:Int:=20037985249983347633911173496
def Ayv:Int:=276453865293364882131340197888
def Ayw:Int:=75956891691398075192634593280
def Ayx:Int:=87690839990142015914013447197
def Ayy:Int:=570743580521750522048125380390
def Ayz:Int:=1604716477297649250017891814642
def AyA:Int:=346472812588423714714207885104
def AyB:Int:=1160166151521936919266138184204
def AyC:Int:=233322684680541375248404566432
def AyD:Int:=255540025895054659174125513045
def AyE:Int:=223854154012158594592323367461
def AyF:Int:=26259214100939612956116604656
def AyG:Int:=17058159957714226711075372396
def AyH:Int:=11801308099831912101139441668
def AyI:Int:=21155753867922754544266553486
def AyJ:Int:=45085466812462532176300140366
def AyK:Int:=8542012097268928761531941982
def AyL:Int:=183827034307626001663658164224
def AyM:Int:=3265594958563546705283833956
def AyN:Int:=359992846317764513734928447245
def AyO:Int:=62480048304850207204498934003
def AyP:Int:=160014732325374847218946301952
def AyQ:Int:=73807725826968883473940832256
def AyR:Int:=86634748117307679334383954104
def AyS:Int:=21729066407833356138625489920
def AyT:Int:=91913517153813000831829082112
def AyU:Int:=700051086132485700776512389120
def AyV:Int:=266431364851469918501702011904
def AyW:Int:=135133202909004683426069667840
def AyX:Int:=348609254741697359086107181056
def AyY:Int:=85841125213791471115944087552
def AyZ:Int:=186325660068865789802321725440
def Ay0:Int:=237308853192930864952725010189
def Ay1:Int:=641713495621445225711803023360
def Ay2:Int:=47018787841843903003815858276
def Ay3:Int:=171682250427582942231888175104
def Ay4:Int:=58343204983107893723730165760
def Ay5:Int:=919140786010197426977311621120
def Ay6:Int:=1772841804429844967280988405760
def Ay7:Int:=1470616274461008013309265313792
def Ay8:Int:=2418471601016174935619033331469
def Ay9:Int:=689351378653597506238718115840
def Aza:Int:=80245999051604905818887208960
def Azb:Int:=56554305931225775975076986880
def Azc:Int:=-752357839223794793934422794240
def Azd:Int:=242053875989040079197160407040
def Aze:Int:=20634719890223291081324707840
def Azf:Int:=133743331752674843031478681600
def Azg:Int:=130176762593045444852213923840
def Azh:Int:=719862762307352635204415201280
def Azi:Int:=131344297939631685139242557440
def Azj:Int:=550245008930549589240384380928
def Azk:Int:=192442391241441682736944081920
def Azl:Int:=242698792993967043986531832832
def Azm:Int:=301144111026691610055766822912
def Azn:Int:=47465143715005749030340358144
def Azo:Int:=62108553356288596600773908480
def Azp:Int:=111400631051501808910899488768
def Azq:Int:=42619597937543031634928934912
def Azr:Int:=39053028777913633455664177152
def Azs:Int:=325829868488457579786687528960
def Azt:Int:=52070705037218177940885569536
def Azu:Int:=-155106879290589087672180967667
def Azv:Int:=466228627980141970083625254912
def Azw:Int:=91898003338047926908304455437
def Azx:Int:=74045138537729640904932937201
def Azy:Int:=726727123548454945448082751488
def Azz:Int:=-3183593467695078592076317240282480
def AzA:Int:=1568229474956666272113100323844096
def AzB:Int:=6559365422259377811448757218522112
def AzC:Int:=5668427374794733081047832721605248
def AzD:Int:=-1394813802455226760693573836309340
def AzE:Int:=99819239255242852112415754373120
def AzF:Int:=9278353286228947230911977513352192
def AzG:Int:=4491865766485928345058708946790400
def AzH:Int:=294621753257090540794559619771392
def AzI:Int:=11101152696716771028602903690308608
def AzJ:Int:=2245932883242964172529354473395200
def AzK:Int:=4294179404678271111616871576532992
def AzL:Int:=13700705119839879992521439933031424
def AzM:Int:=7281968501124090188663662425889792
def AzN:Int:=74864429441432139084311815779840
def AzO:Int:=402373817158636415486365509825792
def AzP:Int:=3717242362403510309157312572984320
def AzQ:Int:=25029239945105090333949830897917440
def AzR:Int:=17616357209553409062790195744460800
def AzS:Int:=4242230676077536747920234972846592
def AzT:Int:=14595000055190839786252324269389824
def AzU:Int:=9059135748550760799405181709140992
def AzV:Int:=1497114604288073847971367139574784
def AzW:Int:=461693969674246633809003530630144
def AzX:Int:=286950324740074757034114627168256
def AzY:Int:=35188081124598011936971393415792640
def AzZ:Int:=445826853739528115250417926260942650
def Az0:Int:=107844809911034873809709268624512000
def Az1:Int:=22204970676688616337707412667053850
def Az2:Int:=11590052873552584186267562196012250
def Az3:Int:=15481960946452132177588331671067000
def Az4:Int:=220011411470994518039080400195500
def Az5:Int:=3361504865118242080059540497993425
def Az6:Int:=18631144486478329036060090340800
def Az7:Int:=6842710443166011538621307592382592
def Az8:Int:=1527428163345520305672846658450688
def Az9:Int:=5949504022082492591067934200306560
def AAa:Int:=4558038627361948857623625972342208
def AAb:Int:=3355999134984547134727307147182208
def AAc:Int:=6178060047754889721232551321960640
def AAd:Int:=48888117335228652125944627306199040
def AAe:Int:=44336168891359696869546157937943552
def AAf:Int:=18279763051292598657774821473937408
def AAg:Int:=28581904865976256516234210698587136
def AAh:Int:=-4111498681501444950918844790470400
def AAi:Int:=3516030272780500872456827520051712
def AAj:Int:=7258891887427126513203450309190144
def AAk:Int:=2565528168118563232584452691846144
def AAl:Int:=797762123660894079931543224928768
def AAm:Int:=10004454808911855193478720730326528
def AAn:Int:=226831341866124768289795269086720
def AAo:Int:=-879007571766820182256217775365760
def AAp:Int:=8209393992089064153075825137395712
def AAq:Int:=10321259476475377849080687291068416
def AAr:Int:=19919853768204530952376534640346112
def AAs:Int:=11757010304543771076154971056375808
def AAt:Int:=6583233826337390223876752145277952
def AAu:Int:=47605149102976978028826154605414400
def AAv:Int:=6358143362986794633288360089663488
def AAw:Int:=8514643479635474654178499954015232
def AAx:Int:=15349828690038245228315497898834944
def AAy:Int:=4786487519743018885853268566561792
def AAz:Int:=61979119555731948733014023235143680
def AAA:Int:=8154889669581165971311843668379648
def AAB:Int:=8007199067994313642103348309501952
def AAC:Int:=11737108827855981874721924011489280
def AAD:Int:=16749730718193009953452799689797632
def AAE:Int:=976532464977543048014069584078848
def AAF:Int:=69465562499875162641445204813127680
def AAG:Int:=6657601080752523189625607352782848
def AAH:Int:=16765318183993867940487766619402240
def AAI:Int:=10337206799701217149584622220526592
def AAJ:Int:=13549513703867826178521037823288576
def AAK:Int:=13755153540535724390080327058604032
def AAL:Int:=9960263997949399738131487477659648
def AAM:Int:=67968273911046519859758968497530880
def AAN:Int:=5160312491923880407939371037186048
def AAO:Int:=18262606772822510722174002934999040
def AAP:Int:=13331783977358502712957094851720192
def AAQ:Int:=13923835851074986873942596902187776
def AAR:Int:=-17834277478133751018323918995358720
def AAS:Int:=6457041208479531484707563054464000
def AAT:Int:=575019337081470260206091985639424
def AAU:Int:=4888811733522865212594462730619904
def AAV:Int:=7032060545561001744913655040103424
def AAW:Int:=-822299736300288990183768958094080
def AAX:Int:=-11345852942002396697302025785083904
def AAY:Int:=13520485081692356065935548250378240
def AAZ:Int:=-822299743443678918467790748799744
def AA0:Int:=10001304334174797475556621072763904
def AA1:Int:=1497288585256947817544225420243968
def AA2:Int:=3571694964142010895352832
def AA3:Int:=4550894507861687813446542376357888
def AA4:Int:=11134992319142082830042134762572800
def AA5:Int:=1394813802455226760693573836309340
def AA6:Int:=13102294280898630314234631897812992
def AA7:Int:=6094759818533868638835660273069712
def AA8:Int:=32405353740502629512067433110305792
def AA9:Int:=15369431407859517698617954774413534
def ABa:Int:=19778927872654427183585764441060352
def ABb:Int:=60000897042165412474313957771930241
def ABc:Int:=16452311960659706353172190529096704
def ABd:Int:=2341342801596696996417925851578512
def ABe:Int:=9996410946046574557148664773652992
def ABf:Int:=5370555866942654578858287789826816
def ABg:Int:=3289199002348275387007250158021632
def ABh:Int:=79204108129558026494068944070380
def ABi:Int:=1768302709293826408509433789220432
def ABj:Int:=343540977743922013945790069223760
def ABk:Int:=2543844765543351140640238963934496
def ABl:Int:=1034661333642245349177898573322344
def ABm:Int:=2475948088494452500292875514751456
def ABn:Int:=1837844307946942452095495230229024
def ABo:Int:=1393082413084252716436323872152992
def ABp:Int:=5927511467575589869112889669593312
def ABq:Int:=4138645334568981396711594293289376
def ABr:Int:=21676177929221362520848261569454923
def ABs:Int:=2738809688227942978062037019704320
def ABt:Int:=-13652683523585063440339627129073664
def ABu:Int:=218460484028604995435043627834368
def ABv:Int:=2677185070902934421451778845960192
def ABw:Int:=21492777176662825206473855477566464
def ABx:Int:=2458724586874329426016735218125824
def ABy:Int:=1532351618616723014749549383449580
def ABz:Int:=11501855970767669089396615995249152
def ABA:Int:=18516003836498806941655678987014241
def ABB:Int:=34983218612244566888394472164298877
def ABC:Int:=43515080188480325696820458933203968
def ABD:Int:=34180193240642318341204055010916352
def ABE:Int:=74251528065996474726153865851623424
def ABF:Int:=26747068124977584218014472880692224
def ABG:Int:=5440613584759477565324102062534559
def ABH:Int:=10481542075422206272948261737243648
def ABI:Int:=78010858957490646468549031098286080
def ABJ:Int:=-11371426633743165634174655823792660
def ABK:Int:=29116640428047999740947445585476608
def ABL:Int:=6287854326517887542820362335158272
def ABM:Int:=22146643135623815912255325980372992
def ABN:Int:=32889974289253777645843547616743521
def ABO:Int:=20609248159489596184206603534569597
def ABP:Int:=6480268100238902570460178304275456
def ABQ:Int:=14167806532070453770181819920916480
def ABR:Int:=32097217195322315703544295659540480
def ABS:Int:=4184441407365680282080721508928020
def ABT:Int:=94462051851929981497805777870251109379895703
def ABU:Int:=864614840658164753516839355655052723533144984
def ABV:Int:=66872273452390452882058844314551279293733784
def ABW:Int:=33222745670565026415083754358232222391112352
def ABX:Int:=6170547594579346971678902678602346176526369459
def ABY:Int:=106057662426362943072508269877984320000
def ABZ:Int:=31467344064725107403701468047588257237658309
def AB0:Int:=31467450122387533766644540555858135221978309
def AB1:Int:=24492728523876079652724249167839068734465672748
def AB2:Int:=3591526333648198972451449783051419943930839451
def AB3:Int:=1606091673330848607922344977524003759832619952
def AB4:Int:=2775673857997139500703549872645046943616071192
def AB5:Int:=1368881383631661042384307861780061785520414970
def AB6:Int:=13274430474597692766624690478535069786556
def AB7:Int:=441600719310342873677748617262328634730021972
def AB8:Int:=195069244058170978485320788868396698563330168
def AB9:Int:=5887340331362534315053215668583083203559924678
def ACa:Int:=86865987210060698702600662241152911665850528
def ACb:Int:=973542066432563862299439270319147648038927260
def ACc:Int:=1041087289032979254338553715512443776909698428
def ACd:Int:=1639493751127147771999957793325158273702086268
def ACe:Int:=335585576924296762051107002324484464736676504
def ACf:Int:=125623480492216265210105519386422608613632116
def ACg:Int:=1662120365057760310176597832416809762439517980
def ACh:Int:=651042075447077311910384000094059442435353776
def ACi:Int:=285376425864834297837267683385960570143365452
def ACj:Int:=184725292220152158273782035519673217011254722
def ACk:Int:=281935195915677535066940426940126317567740696
def ACl:Int:=335714931495729575364080407043448883070833788
def ACm:Int:=846111319505248290395704788962456140998683944
def ACn:Int:=256705431478832601706619402139499316372449758
def ACo:Int:=30615910654845099565905311459798835918082090935
def ACp:Int:=40920380099955013049848656340002520220268576
def ACq:Int:=4231316160320441143456012758076111863556702152
def ACr:Int:=880035975322405703823621549351670888505469380
def ACs:Int:=1700675142243343948147736938880580191121887310
def ACt:Int:=342148113490640166821947744174121657405128252
def ACu:Int:=950323787933184265618522657525934463881187300
def ACv:Int:=295679534058229180867635969558214851153845220
def ACw:Int:=286623483368801053829400360882308570727184924
def ACx:Int:=623680459774993499948087330801286769031372572
def ACy:Int:=1221516272057223915132515793656351629855028600
def ACz:Int:=-812140085215213993355381103731070739684880392
def ACA:Int:=1513030331926021058248437539922604709592715144
def ACB:Int:=2033656348434299372957651641345066546374548992
def ACC:Int:=812140076377075457825135847688714916519520392
def ACD:Int:=273518820282722882105580382667799264313155272
def ACE:Int:=1315977496082018814808926689840861125520297992
def ACF:Int:=371365264672208353575062984038121992032964072
def ACG:Int:=1367595207616153960335632465396536199488258573
def ACH:Int:=-1026444366986336107056579000649432441711464756
def ACI:Int:=1282833845529850134987768775102049043778422879
def ACJ:Int:=256566105384446297112915423785885882002195248
def ACK:Int:=1388494342523524427319826444772531527172892
def ACL:Int:=295876335262320952850049707931709227138121116
def ACM:Int:=2105848013340386142525078480229136276142394548
def ACN:Int:=566772311111579888986834667221506656279374218
def ACO:Int:=1209849932732806564975610641933559708276185860
def ACP:Int:=1544948378164748226331911436529002620318479692
def ACQ:Int:=4534536697801243393081910274988113472518758400
def ACR:Int:=2265342707276732249199814211372237818210732160
def ACS:Int:=8314906186240157337315178063990439979960250
def ACT:Int:=1104487872153054302226092367625247659207676640
def ACU:Int:=41192299878068599365718811779111579501928760
def ACV:Int:=885440358872053131000294426134753155649697475
def ACW:Int:=8479674175986670044469674806335906214553670
def ACX:Int:=1155620351450953506726726337851835905555775254
def ACY:Int:=746403662359020875979775450384200745749016462
def ACZ:Int:=36289968536099902195157409226455906897825346
def AC0:Int:=395055087062082374956755012795336860661789504
def AC1:Int:=130731585302241743844972979844695205726686792
def AC2:Int:=155583963952156735058742420044992229295629066
def AC3:Int:=770855120721374867616226944804729718522286290
def AC4:Int:=306370093388021191575450401497940957076781210
def AC5:Int:=280629569237997164738457044780258155837867944
def AC6:Int:=642819463290159476344671445803357930120946520
def AC7:Int:=62552911923367273690292374750348610048638120
def AC8:Int:=215863815947920309722239285365387060421811232
def AC9:Int:=471584252779279788401993546225827003564339820
def ADa:Int:=220855631689210438377327017436408481983784280
def ADb:Int:=653362469780468114974054035356940805691196400
def ADc:Int:=772856726982673845146693287117054384101242216
def ADd:Int:=528021585193443422294172929611002533103281628
def ADe:Int:=4858598989268613061888085561208087484817839100
def ADf:Int:=4097481015269987751182569328551039168932475584
def ADg:Int:=2553611855907603925632289666777856322793465900
def ADh:Int:=1559155897092323121616129753167320729627077756
def ADi:Int:=795319240993563067016716012811256063015825610
def ADj:Int:=203947536924621650857462514531528355278846008
def ADk:Int:=1716979962367688046815190343377880516591674170
def ADl:Int:=1859840942688203679091248193836745439760483304
def ADm:Int:=143960219367877893883193389441580043125707804
def ADn:Int:=4057685762558215377909745964797439103001939016
def ADo:Int:=479720132331197808968255881441287174634843640464
def ADp:Int:=1223569091398283591076520267468082182267753056047
def ADq:Int:=314157214473392697194299596037308214433372768112
def ADr:Int:=7631939997400185536575642273288441580606068584
def ADs:Int:=439288529374194593280253554128805799213382123944
def ADt:Int:=89243526978247809468822231138678686432565626512
def ADu:Int:=876682379524090239144584098674117961712678382094
def ADv:Int:=225917445366580086184126250452401741116783436336
def ADw:Int:=204731750638046554557905564937071458960090073810
def ADx:Int:=9094444553060622368467584142037155440000
def ADy:Int:=90555701860675546923450657428286934427212799202
def ADz:Int:=207222016618568941766385411435494735538174268668
def ADA:Int:=1138282413196752154738067208534382234197177
def ADB:Int:=37867261680861901417866943930244680428099384099
def ADC:Int:=16727187677988161405116257645465016901805561906
def ADD:Int:=285312023471468819076779860031163846368678017664
def ADE:Int:=1805783287885700554337353753844357705889036826
def ADF:Int:=100948556831060672810189501741889701211784296
def ADG:Int:=4054353434014656255654142081290301111492870992
def ADH:Int:=2701514674040413195961659434314037089739071408
def ADI:Int:=426764434983328991400823513375188180789080
def ADJ:Int:=224983180328510212997009167617247298278292630
def ADK:Int:=896766394817583308268403282430301146058849430
def ADL:Int:=-656428261200798310581081821796721962334426317840
def ADM:Int:=1466072397994412932447630214542930601554852468608
def ADN:Int:=385808525788003403275692161721823842514434860160
def ADO:Int:=260880050770935634595944223640471360176427381632
def ADP:Int:=1523515592249149433860173826324122284862351508096
def ADQ:Int:=1665953749146722359482021480258895168852324311168
def ADR:Int:=1317751045162214285446471340072482902187986249344
def ADS:Int:=205764547086935148413702486251639382674365258752
def ADT:Int:=-575636159474069874472675427952459255932337096964
def ADU:Int:=99207906631200875128035127299897559503711821184
def ADV:Int:=4928048276107099795948558240084165001721027577856
def ADW:Int:=2769125975507560421578837091311724976408955485184
def ADX:Int:=2867471729457932958254891355335432278397278589952
def ADY:Int:=2572056838586689355171281078145492283429565734400
def ADZ:Int:=7841406666835575823651121684759845399390090760960
def AD0:Int:=9990264391832222284444447654333764855118690471680
def AD1:Int:=1345454686381486856027786592842529406793788572160
def AD2:Int:=12631794959131046411256663656823266043295764559360
def AD3:Int:=54233655625056478403325869590610665862029128913920
def AD4:Int:=8083607206986737973395454817028690033635778022400
def AD5:Int:=16060089221480270170046329539282561685080117088
def AD6:Int:=846758742221311461433751393637668814489705854976
def AD7:Int:=19369244281956971554403292262989335691333375311965
def AD8:Int:=8598018574704075844429711032657788490321691169280
def AD9:Int:=13086669517484004108141874434656442631909074364090
def AEa:Int:=6508757452404663135246521441438871257373590590100
def AEb:Int:=9176357780048910897350537390788138464780497546330
def AEc:Int:=160675062329301854789098521931165373609993675290
def AEd:Int:=1955155868717546605395668521934152083564288408880
def AEe:Int:=102415386935297260759782283891111114838839779658240
def AEf:Int:=-34550344174246516559247332472690588805494680912900
def AEg:Int:=1581632124674651277196974558822095181183867493376
def AEh:Int:=119477988727413873260620473138976344933219941248
def AEi:Int:=6853583947089842312145972677203635496833461633920
def AEj:Int:=64240356885921080680185318157130246740320468352
def AEk:Int:=13954567047547058079630465354155233503345255508480
def AEl:Int:=18936423695497653959704272438730532218366770690560
def AEm:Int:=1341678396180226925473311741654348516766353159680
def AEn:Int:=349431241137813331682111256241644886252238828288
def AEo:Int:=26477424836668848519150849113381890925340541985280
def AEp:Int:=100861897851095765070153058823337444384191200256
def AEq:Int:=1048293723413439995046333768724934658756716484864
def AEr:Int:=77415036552984630256049486163678923888337801950720
def AEs:Int:=-23919469043709126848709691711862715326880932939700
def AEt:Int:=25215474462773941267538264705834361096047800064
def AEu:Int:=616006034513387474493569780010520625215128447232
def AEv:Int:=716867932364483239563722838833858069599319647488
def AEw:Int:=106629917350229657124583409507550295585155847577600
def AEx:Int:=69772835237735290398152326770776167516726277542400
def AEy:Int:=30129808680586932446292149772561481034460627174400
def AEz:Int:=5511550368400048618224173738883197750206212288
def AEA:Int:=1563071475603254785275170237133075477515141681792
def AEB:Int:=257205683858668935517128107814549228342956573440
def AEC:Int:=293345967772256587978949118233791355903005171584
def AED:Int:=1714954317253243458719698896068864757829520737984
def AEE:Int:=767942684663740107472568207617725553195398912128
def AEF:Int:=1307702975200719199297450187231487315088920512448
def AEG:Int:=-337235732932184194838380467560772571636612398546
def AEH:Int:=271170382562781893443232065560153031531815706112
def AEI:Int:=403447591404383060280612235293349777536764801024
def AEJ:Int:=8231669792347187620270972976062926666261915009024
def AEK:Int:=7815981807600348278968218509576353600567068508160
def AEL:Int:=7229171010507458110080513503426163866499043856384
def AEM:Int:=-869115203869759664164528492626536797538171352950
def AEN:Int:=1936994747973629752862433188100942667013775400960
def AEO:Int:=6177333026277777482746037620897689825101102363136
def AEP:Int:=514788996737463864089703700747916545688656688128
def AEQ:Int:=10658595121353242682123377917406521213645440157184
def AER:Int:=1248196841300896003074605854816173464092770126336
def AES:Int:=3898137631802642370157172282828616729061896625152
def AET:Int:=14185987357129273797786849110291767773777416021504
def AEU:Int:=4776299356926582809405503088579953294509307108352
def AEV:Int:=1948502372371132195495414913736081231026833000704
def AEW:Int:=846192298691122471850580165959441680985590543104
def AEX:Int:=2204242518339893454234222010434461011079741373952
def AEY:Int:=16023170813262623337194907023252833690512820117504
def AEZ:Int:=5000447705482652093802007030605256279103139082752
def AE0:Int:=3087776599688155322726889512674155813917698288778
def AE1:Int:=85372591662962417264751527272399289685217304832
def AE2:Int:=122604773415598633645686355903677090783274786816
def AE3:Int:=5218578040678651143104431813553540169055246432768
def AE4:Int:=1323260601045980893966575367704023942812840349184
def AE5:Int:=1059878590831607599899097469440736369918156164526
def AE6:Int:=441901054731942340643481239854768785543195783168
def AE7:Int:=-61047573724720231936204692651542080672115034066
def AE8:Int:=1494605180611718186626178277874117398707230217728
def AE9:Int:=161672144139734759467909096340573800672715560448
def AFa:Int:=270556475166205047983878329684675329648805914624
def AFb:Int:=3627203527616311329117846468025123310410347169280
def AFc:Int:=2536045938408976202772280425444355689239881752576
def AFd:Int:=207843992373419670651377233243286532847423250432
def AFe:Int:=-3337790694228070440343354181053465153081542038528
def AFf:Int:=3060004346785708987131650389399552582027808816128
def AFg:Int:=-171522837407705817097075002615234277057913979858
def AFh:Int:=5809941883227439355769537669695982479215561170
def AFi:Int:=-53631801617213992484400145485488294197807633668
def AFj:Int:=10610721456853199241757682518630979420300418016768
def AFk:Int:=3056457918889013654659947342683181551920940257280
def AFl:Int:=7867541805920459059001450900821870468497674131456
def AFm:Int:=3992686168323104334628363369129110562704030388224
def AFn:Int:=311081741790867540797915088486065763922438907140
def AFo:Int:=735239766925816734957803417963468728766673688448
def AFp:Int:=6257755844939944656037986731119631531046167408481
def AFq:Int:=8370083067348330447548068188845652797569312738320
def AFr:Int:=1658378564869951149108862466077152936947729809992
def AFs:Int:=10876385174227117639394718678122789575628755340816
def AFt:Int:=4828182901197864681089130153610001066319432737412
def AFu:Int:=29045184962920455958482732995111295766179356861632
def AFv:Int:=36822631038498380960186689156871405588697405530432
def AFw:Int:=27030265563300877287184222449546457967592164041376
def AFx:Int:=2777821385673624503584983564397131666103930993152
def AFy:Int:=4228000921033293634938144048119773773386008640706
def AFz:Int:=51910404752543676162631830162376505320151802786
def AFA:Int:=1543234103152013613102768646887295370057739440640
def AFB:Int:=2102829330776891166771953081080250713920698498340
def AFC:Int:=631665742201053518666292907086418365459231639792
def AFD:Int:=8436346430564341084961801936317214689648975608832
def AFE:Int:=24269227905212846375823910720388773796537277649065
def AFF:Int:=2547999144903265680307745239898848644671235388332
def AFG:Int:=582427387782016252255240812758388631831161623224
def AFH:Int:=2554135278952214077205207861145549527924874681160
def AFI:Int:=855530707528486103889064259578231147740679610972
def AFJ:Int:=4410705832609946571357660002222727648455018030592
def AFK:Int:=2015633957928938750884613508205529826558823247872
def AFL:Int:=779815971173567902572276541727629263459087378432
def AFM:Int:=2702308410642169959305456269558457526927348246336
def AFN:Int:=4116756479628610645052370736148957101777353375232
def AFO:Int:=1846446619961634175626849236206933770701738543104
def AFP:Int:=3996105756732888913777779061733505942047476188672
def AFQ:Int:=5264708578002037507332125921863909274920953116923
def AFR:Int:=12795590082027558854950009140906035470218701709312
def AFS:Int:=330693022104002917093450424332991865012372737280
def AFT:Int:=2681895362117119138301994313336984941876928889349
def AFU:Int:=9704725262053808598409508813782936385233078227456
def AFV:Int:=21791197037963219856089115014963112533851174633683
def AFW:Int:=5423365562505647840332586959061066586202912891392
def AFX:Int:=6613860442080058341869008486659837300247454745600
def AFY:Int:=1812000394728554414973490306337045902879717988874
def AFZ:Int:=901212570332953357187979891891536020251727927860
def AF0:Int:=1270572615699079970402382100262973018200376583338
def AF1:Int:=270713889514737222285554103037036442339670702768
def AF2:Int:=-4783893808741825369741938342372543065376186587940
def AF3:Int:=2178296193765073215411616536931844986473529774080
def AF4:Int:=2425570674725990617611410115480663492854082806784
def AF5:Int:=5806965259271292221307784016073137745173925143552
def AF6:Int:=2058133983499320709729798532888450309507001987584
def AF7:Int:=4380906468538152826045163442154371703834561550587
def AF8:Int:=6443492887774259500394952917233856809879763677184
def AF9:Int:=-898980447753539393408493620633606857277768217860
def AGa:Int:=3272050763202390864246138757376681891298511647744
def AGb:Int:=1353632561604052937782651635055513963007305614848
def AGc:Int:=8630722214802150783672329466616322530572297576448
def AGd:Int:=3076167352324683460225235863819410557651740249088
def AGe:Int:=3736340110211708836366233812102457617818415680241
def AGf:Int:=2353060361740595087220635139706333821711365443072
def AGg:Int:=1557931570801080409418033110190983897391622673408
def AGh:Int:=933245225372602622393745265458197291767316721420
def AGi:Int:=51875426966062412512981056079242714752
def AGj:Int:=633132265705234310626923085652549824512
def AGk:Int:=8646617891417746121647366655004998264
def AGl:Int:=134541729764760649549470121886178137344
def AGm:Int:=8210900222036219872935469260718055424
def AGn:Int:=-27249246411351244332262174164405820514
def AGo:Int:=269755019263730482234779567333783527424
def AGp:Int:=325595128989096923906040625444265283584
def AGq:Int:=463472910720541465871466782316998576128
def AGr:Int:=82037672006078100294165098762251536384
def AGs:Int:=-142352573644643541943969523203258454054
def AGt:Int:=241834964401047261399149038278542649344
def AGu:Int:=309985655630947748074196743083376411776
def AGv:Int:=173678504342626489918484776276983810048
def AGw:Int:=195440384038782545849413703386686146560
def AGx:Int:=263022679903212796592502469253754619904
def AGy:Int:=586321152116347637548241110160058439680
def AGz:Int:=61998284891893606575962660056020297728
def AGA:Int:=67582295864430250743088765867068473344
def AGB:Int:=-409469162721908632970911318168113958590
def AGC:Int:=60458741100261815349787259569635662336
def AGD:Int:=193222542746504744503426146615652424704
def AGE:Int:=154995712229734016439906650140050744320
def AGF:Int:=260934289740561692406673805016110597120
def AGG:Int:=22336043890146576668504423244192702464
def AGH:Int:=614241206979030858383871639215299317760
def AGI:Int:=208791689343757516278080046495951043200
def AGJ:Int:=26380511071051429609455128568856242688
def AGK:Int:=-682448604536514388284852196946856597650
def AGL:Int:=1348775096318652411173897836668917637120
def AGM:Int:=13190255535525714804727564284428121344
def AGN:Int:=15032328622966887719507969819968276395300
def AGO:Int:=277117882493722420711572087549234370560
def AGP:Int:=375825040818763529300544083692711877760
def AGQ:Int:=295327210677523712649707248908566155440
def AGR:Int:=176731886681748737924980125923293652685
def AGS:Int:=135689343599027375114379160098264067035
def AGT:Int:=4175833786875150325561600929919020864
def AGU:Int:=55423576498744484142314417509846874112
def AGV:Int:=1295932396678094612080125421147042603520
def AGW:Int:=821748835988329285340784147000663832320
def AGX:Int:=10545159980973436397544801774137541888
def AGY:Int:=67008131670439730005513269732578107392
def AGZ:Int:=335614822546189170765141844797380902912
def AG0:Int:=105522044284205718437820514275424970752
def AG1:Int:=429968844885321600868710147450709522432
def AG2:Int:=512006516891399701162875246212961058816
def AG3:Int:=789068039709638389777507407761263859712
def AG4:Int:=14534299122882110807980444053683626742
def AG5:Int:=149289735396970858281746485717611593728
def AG6:Int:=230092778261983452327321330521955932160
def AG7:Int:=127858088174352295106324937519617673216
def AG8:Int:=56988438113347483146412050379462488064
def AG9:Int:=10545911263850643030015770444729737058
def AHa:Int:=565133436614182102354887679184846469120
def AHb:Int:=139026110119425583440577149141714024448
def AHc:Int:=454005252581785658573570557856842040000
def AHd:Int:=23101695619866852157134738455181908126
def AHe:Int:=213040335337306897864400897571290559666
def AHf:Int:=313278778656042594096637421553188200448
def AHg:Int:=111106055256742362604946620086473146368
def AHh:Int:=503709315916279016516500515263316537344
def AHi:Int:=121011411839735051457998431761337804674
def AHj:Int:=3079087583263582452350800972769270784
def AHk:Int:=10488282237297207013035916038265995552
def AHl:Int:=430411531255876626668548937870077159046
def AHm:Int:=403688217937770520751665727012081209504
def AHn:Int:=593629684744610399394724200779305564960
def AHo:Int:=450334467124148790482437602493683032192
def AHp:Int:=571743710275249221298649050127807933974
def AHq:Int:=256698311724458112380665121331007317216
def AHr:Int:=69824486041762717688642279494836416896
def AHs:Int:=166442827333881695914134597017464262720
def AHt:Int:=81747739234053732996786522493217461542
def AHu:Int:=655625940562749450504056364430598010880
def AHv:Int:=92136181046854628757580745882294897664
def AHw:Int:=192648378552514223765850650481162058752
@[reducible] def AHx:List FQ.C:=[⟨[AhA,AI],[1,1]⟩,⟨[T1,Fs],[1,1]⟩,⟨[Lj,Of],[1,1]⟩]
theorem AHy:FQ.allOk 1 AHx=true:=by decide +kernel
@[reducible] def AHz:List FQ.C:=[⟨[AJ,Pw,L2],[1,1,1]⟩,⟨[Af2,Af3,Ao],[1,1,2]⟩,⟨[Tu,Af9,P2],[1,1,2]⟩,⟨[Af9,P2,Tu],[1,2,1]⟩,⟨[Agf,P2,Agg],[1,1,1]⟩,⟨[An,AgR,AgS],[2,1,1]⟩,⟨[F1,YX,Acz],[2,1,1]⟩,⟨[AaW,Uo,P2],[1,1,2]⟩,⟨[T1,BI,AaZ],[1,1,1]⟩,⟨[E9,P2,AhA],[1,2,1]⟩,⟨[AhE,Pu,Fs],[1,1,1]⟩,⟨[AiL,P2,AiM],[1,1,1]⟩,⟨[AiR,AiS,P2],[1,1,1]⟩,⟨[Aja,P2,Ajb],[1,1,1]⟩,⟨[Ajg,P2,Ajh],[1,1,1]⟩,⟨[Ajm,P2,Ajn],[1,1,1]⟩,⟨[AJ,AjI,AjJ],[1,1,1]⟩,⟨[AJ,AjS,AjT],[1,1,1]⟩,⟨[AJ,Aj6,Aj7],[1,1,1]⟩,⟨[Akn,Ako,P2],[1,1,1]⟩,⟨[Akx,P2,Aky],[1,1,1]⟩,⟨[Ako,P2,Akn],[1,1,1]⟩,⟨[Aky,P2,Akx],[1,1,1]⟩,⟨[AmG,AmH,Ao],[1,1,2]⟩,⟨[AmI,A4,AaX],[1,2,1]⟩]
theorem AHA:FQ.allOk 2 AHz=true:=by decide +kernel
@[reducible] def AHB:List FQ.C:=[⟨[AI,P2,Af4,Dv],[1,3,1,2]⟩,⟨[AU,Wa,AK,P2],[2,1,1,3]⟩]
theorem AHC:FQ.allOk 3 AHB=true:=by decide +kernel
@[reducible] def AHD:List FQ.C:=[⟨[P1,AK,De,AhY,AU],[2,1,3,1,2]⟩,⟨[An,P2,Akk,Akl,Akm],[1,1,1,2,1]⟩,⟨[AJ,Ao,AkT,AkU,AkV],[1,1,1,2,1]⟩]
theorem AHE:FQ.allOk 4 AHD=true:=by decide +kernel
@[reducible] def AHF:List FQ.C:=[⟨[Fs,Agj,Agk,Agl,Agm],[-4,4,4,4,1]⟩]
theorem AHG:FQ.allOk 5 AHF=true:=by decide +kernel
@[reducible] def AHH:List FQ.C:=[⟨[Mx,Aw,Ts,AfT,AfU],[4,4,4,4,1]⟩,⟨[Mx,Aw,Ts,AfV,AfW],[4,4,4,4,1]⟩,⟨[MI,Ao,AfX,Aw,AfY,AfZ,AO],[4,3,3,3,6,1,5]⟩,⟨[An,AV,Av,LD,MM,AO,AbO],[3,3,3,1,4,5,6]⟩,⟨[Mx,Af5,Ay,LN,Af6],[4,4,4,4,1]⟩,⟨[Mx,AbM,Ay,LN,Agi],[4,4,4,4,1]⟩,⟨[Wp,Ab,AgF,AO,ML,AgG,AgH],[2,-6,-6,10,12,10,1]⟩,⟨[BA,Ao,ML,AdU,Ay,AgK,AgL],[3,3,4,8,3,1,2]⟩,⟨[MI,AgM,AgN,Ax,S4,AgO,Ay],[4,2,3,3,1,8,3]⟩,⟨[EE,MK,Iz,Ao,PS,Ti,AO],[3,4,3,3,6,1,5]⟩,⟨[Dm,Ai5,Ai6,Ai7,Av,Ai8,Ai9],[-5,3,10,2,5,8,13]⟩,⟨[Aks,Akt,Aku,Ay,Akv,Akw,AdH],[2,15,-7,7,8,1,14]⟩,⟨[An,Ak1,Ak2,Wi,Ak3,Ak4,Ak5],[4,8,-4,1,1,8,4]⟩,⟨[Al7,Al8,P2,Al9,A7,F6,Ama],[10,1,10,2,-6,12,-6]⟩,⟨[Amm,P2,Av,VB,Amn,Amo,Amp],[4,4,4,4,4,4,1]⟩]
theorem AHI:FQ.allOk 6 AHH=true:=by decide +kernel
@[reducible] def AHJ:List FQ.C:=[⟨[Dm,Ajs,Eb,Ajt,Aju,Av,Ajv,Ajw],[-5,13,13,8,2,5,3,10]⟩,⟨[Dm,AjB,AjC,Eb,AjD,Aju,Av,Ajw],[-5,13,8,13,3,2,5,10]⟩,⟨[AjN,Ao,AfX,AjO,AjP,AjQ,Aw,AjR],[4,1,2,2,2,1,3,1]⟩,⟨[AkC,AkD,Ay,AP,AkE,AkF,AkG,AkH],[3,4,4,8,21,8,13,12]⟩,⟨[Aks,Ax,AkI,AkJ,AkK,AO,AkL,AkM],[1,4,8,1,7,8,4,-4]⟩,⟨[AI,Akt,Ak9,Ala,Ay,Alb,Alc,Aku],[29,75,1,50,37,4,12,-1]⟩,⟨[Aks,AdH,Aku,AkL,All,Ay,AP,Alm],[1,7,-4,4,1,4,8,8]⟩,⟨[AI,Alq,Alr,Als,Ay,Alt,Alu,Alv],[29,75,50,1,37,4,12,-1]⟩,⟨[An,AV,Ir,Qq,HF,F7,Hy,Ay],[3,3,1,9,1,6,-1,5]⟩,⟨[Dm,A7,Ab,Acr,F5,VJ,Amh,AP],[-1,-5,-1,1,2,1,3,3]⟩]
theorem AHK:FQ.allOk 7 AHJ=true:=by decide +kernel
@[reducible] def AHL:List FQ.C:=[⟨[BA,LF,Af0,Ly,SF,Ao,EE,Af1],[4,4,12,12,8,12,8,-3]⟩,⟨[Dt,VF,Ay,Af0,Lw,Si,VE,RY],[4,4,12,12,12,8,8,-3]⟩,⟨[An,BX,CQ,CP,SF,Aer,AV,R9],[12,4,4,12,8,12,8,-3]⟩,⟨[Bc,Agb,AV,Agc,Agd,Av,An,VX,Age],[2,-2,8,6,1,2,16,4,1]⟩,⟨[An,Vl,YB,Ic,Agt,Agu,Bo,Agv],[155,1,6,155,10,60,30,3]⟩,⟨[Acp,AgX,AgY,Az,Bi,Vz,AgZ,Ay,Ag0],[4,1,1,2,51,43,2,1,-1]⟩,⟨[Sh,VC,Ahs,Aht,Az,Ax,Ahu,VX,Ahv],[-2,8,6,1,2,16,2,4,1]⟩,⟨[Sh,VC,Ahs,Aht,Az,Ax,VX,Ahu,Ahv],[-2,8,6,1,2,16,4,2,1]⟩,⟨[Bc,Hb,Az,Pq,LL,Av,An,AV,AlC],[2,4,1,1,1,2,51,43,-1]⟩,⟨[Acp,Aw,AaD,Tq,Az,Bi,Vz,Vg,AlD],[4,1,1,1,2,51,43,2,-1]⟩,⟨[ED,Ek,Ax,EG,Az,EA,Aw,AlZ,Al0],[5,-1,2,6,14,2,1,1,2]⟩,⟨[An,Ao,FT,Al1,Az,FV,FO,Fz,MZ],[14,1,6,1,2,5,2,-1,2]⟩,⟨[Bc,Bt,AV,An,Az,Amr,Av,F9,Ams],[2,-6,6,14,6,10,2,12,1]⟩]
theorem AHM:FQ.allOk 8 AHL=true:=by decide +kernel
@[reducible] def AHN:List FQ.C:=[⟨[EE,Ao,Mf,AO,Az,SM,Av,VX,AgC,AgD],[6,14,2,10,6,-6,2,12,10,1]⟩,⟨[Bc,Hb,Pp,LK,Av,An,AV,Ah2,Bi,Ah3],[2,4,1,1,2,51,43,-1,1,1]⟩,⟨[ED,Ek,Ax,EG,Az,EA,Aw,AiB,AiC,Ah3],[5,-1,2,6,14,2,1,1,2,2]⟩,⟨[An,Ao,FT,AiD,Bi,FV,AiE,AiF,AiG,Wj],[14,1,6,1,2,5,2,-1,2,1]⟩,⟨[Dt,AN,AkX,Eb,Wb,AkY,AkZ,Ak0,Wj],[4,6,8,14,6,12,3,12,13]⟩,⟨[AkC,Fo,Alg,Bo,AkH,Alh,Ali,Alj,Alk],[9,28,63,4,36,12,4,39,36]⟩,⟨[Al2,SB,P2,Ay,Ax,Ve,Bi,Wl,VN,Al3],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[Al4,SB,Ve,Ax,Al5,Bi,Al3,Wl,Ay,Al6],[6,-6,2,6,16,2,1,12,14,6]⟩,⟨[Bc,An,FP,Adk,Av,F7,Cg,Amb,AN,Rv],[8,56,24,20,8,8,4,-4,24,-1]⟩,⟨[JL,Hr,Ig,AA,Amd,It,De,Ame,Amf,Amg],[1,25,42,42,50,15,20,2,5,-10]⟩,⟨[Amu,By,Amv,Amw,Cg,Ao,Aw,Amx,EL,Vx],[16,2,-6,6,6,14,2,1,12,6]⟩,⟨[An,El,Amy,Wq,Aw,Amz,AdQ,AmA,Bi,AmB],[14,-6,6,12,6,2,16,6,2,1]⟩,⟨[Dm,Fo,Ay,AmC,AmD,AA,Cf,AmE,DL,AmF],[-4,24,56,20,8,8,4,24,8,-1]⟩,⟨[JL,Bi,VH,It,AmK,Sk,AmL,De,AmM,AmN],[1,42,42,15,2,25,50,20,5,-10]⟩]
theorem AHO:FQ.allOk 9 AHN=true:=by decide +kernel
@[reducible] def AHP:List FQ.C:=[⟨[Ago,AQ,Ad,AA,Aa,An,AB,Ap,Ay,Aq,Ar,As],[1,Ax3,151112764984418476985861545984,AmR,Ao6,Auq,Am3,Anm,Aqu,AmO,AmQ,AmP]⟩,⟨[Ago,Ae,Am,AA,An,AB,Ai,A2,Aac,WA,Ch,AP,OD],[1,Apw,An5,AmR,Apx,Am3,AoC,Anm,AmO,AmQ,AmP,122575549547694680365621534720,Arq]⟩,⟨[Agn,Aa,Ae,Av,Ad,AA,Bn,Af,AB,Ay,Aq,Ar,As,AZ],[1,Ar0,Aoy,Aoy,Ar1,AnJ,Aoy,Apk,Ano,115785669561750993278989850851322540032,Am8,Am9,Ana,AnZ]⟩,⟨[Agn,AH,Ax,AQ,AA,Af,Ag,Aa,AB,AM,A2,Aq,Ar,As,G9],[3,AGi,AGi,Aq8,Aoe,AnM,AGj,-96285525757453081375124818030086059416,At7,284930652909696846120827137503862286592,AoG,AnN,AnO,AnP,AGj]⟩,⟨[Agn,Aa,Ad,AA,Bn,Fo,Ez,AB,Ap,Ay,Aq,Ar,As],[1,AGk,Aq9,AnJ,Anh,Anh,Anh,Ano,AnZ,Ap4,Am8,Am9,Ana]⟩,⟨[Agn,Aa,Ad,AK,AA,Bn,Ae,AB,Al,A2,Aq,Ar,As,Ak,CS],[3,7465328174671743650837294128399370088,84431724322258845642730910727149886976,366676138295118959220200753985303162624,Aoe,AnM,AGl,At7,116067204265179154835365316049562512640,AoG,AnN,AnO,AnP,AnM,AGl]⟩,⟨[Agn,Ae,Am,Ag,AA,Bn,An,A0,AB,Ai,A2,JA,IN,Ch,Jk],[1,Aq9,Ap5,AGX,AnJ,Anh,AGX,Anh,Ano,Aol,AnZ,Am8,Am9,Ana,AxN]⟩]
theorem AHQ:WidePrice73.allOkay73 14 AHP=true:=by decide +kernel
@[reducible] def AHR:List FQ.C:=[⟨[Agn,BZ,Ae,Aa,Ag,AA,Ao,Bd,An,AB,Ap,Af,Aq,Ar,As,H6],[9,Ara,1060545551555340434225013463498518484992,1548136939381868693261718616604186269240,204885913401884271970939426605311399936,Axp,74731168451569893914312504547732262912,335040658352198650027566348662890536960,930390806605026056168386541440939347968,50256098752829797504134952299433580544,75165008163752705860108816738542375552,130154744950314378056626922057579137024,Axq,Axr,Axs,1265431464957224706195952890103829884928]⟩,⟨[Agn,B4,Az,Ak,AA,Bn,Ag,CG,A5,A2,JA,IN,Nu,Av,Ed],[1,ApE,AGw,AGv,AnJ,Anh,Arc,An7,An9,AnE,Am8,Am9,Ana,AGx,Apl]⟩,⟨[Ago,BR,AR,Ax,Ad,Bd,AA,Ak,D0,Av,Ag,Aac,WA,WS,KM],[1,ApK,Aur,Aus,Aut,Auu,AmR,Auv,Apr,Auw,Aux,AmO,AmQ,AmP,Asi]⟩,⟨[Ago,Cm,AR,Ag,Cn,Av,AA,D0,Ak,Ad,Bd,Aac,WA,WS,KM],[1,2440568273547141261738925056,207764439038235911556324034560,268214649431284617591334390784,18446026855003160966723143680,397584453336411856982102701056,AmR,Apr,162526400558586515878071060480,33325484550376923754181529600,39891563656037314097986222080,AmO,AmQ,AmP,-64598220592574578189356396444]⟩,⟨[Ago,Cm,CG,Ae,Ax,Ag,AA,CL,A5,A2,Aac,WA,WS,Av,KM],[1,Aps,Aqv,Ax4,An1,Ax5,AmR,Aqw,Anb,Anc,AmO,AmQ,AmP,Ax6,Ax7]⟩,⟨[Ago,Cx,Ae,Ad,Ag,AA,AR,Av,Ap,A2,Aac,WA,WS,BK,KM],[1,An4,Asj,An1,116844619601662182616711700480,AmR,Auy,Am3,Ask,Auz,AmO,AmQ,AmP,ApL,AnQ]⟩,⟨[Ago,B4,Ak,Ag,AA,AR,Az,AdO,A5,A2,Aac,WA,WS,CG,KM],[1,An4,78106057555827266911328354304,AoB,AmR,271919485510415583476927840256,Aqx,AuA,Anb,Anc,AmO,AmQ,AmP,ApL,AnQ]⟩,⟨[Ago,B4,Ak,Agp,AA,Av,Az,Ag,A5,A2,Aac,WA,WS,FI,KM],[1,An4,Auy,ApL,AmR,485501380509790691889146314752,411929702736912723632230318080,Apt,Anb,Anc,AmO,AmQ,AmP,An1,AnQ]⟩,⟨[Ago,Ak,BR,Ae,Az,Av,AA,Agq,A5,A2,Aac,WA,WS,CG,KM],[1,Aqx,Am3,Ax8,357812025276742829471652478976,413712987316727422721862696960,AmR,103224378340058156026844479488,Anb,Anc,AmO,AmQ,AmP,91556860237850061013902606336,-20069441245852643320599912348]⟩,⟨[Ago,CY,Ax,Ag,AA,Ad,CG,B3,A5,A2,Aac,WA,WS,Av,KM],[1,Apu,Apv,Apt,AmR,Ax9,Apv,Apu,AuB,Aya,AmO,AmQ,AmP,Am3,AnQ]⟩,⟨[Ago,B2,Ag,Ax,Av,AA,BZ,Az,A5,A2,Aac,WA,WS,Ak,KM],[1,An4,AoB,Arm,AuC,AmR,Asj,Ayb,Anb,Anc,AmO,AmQ,AmP,Aqv,AnQ]⟩,⟨[Ago,Cc,Ag,CG,Ax,AA,Az,Ak,Ad,A2,Aac,WA,WS,Av,KM],[1,Asl,AoB,Asm,Ask,AmR,178858666490349597727763206144,Apv,Anb,Anm,AmO,AmQ,AmP,388830714586587448823371407360,AnQ]⟩,⟨[Ago,Ca,Ax,CG,Ak,Ag,AA,Az,Av,A2,Aac,WA,WS,Ad,KM],[1,Asn,Ask,Aso,Ayc,AoB,AmR,217750393497709914437569449984,466614168601308082242983895040,Anm,AmO,AmQ,AmP,Anb,AnQ]⟩,⟨[Ago,Cy,Az,Ae,CG,AA,Av,B7,Ak,A5,A2,Aac,WA,WS,KM],[1,89164228990734954481618944,661689485412519525510880686080,AuD,Aya,AmR,529572694382313574236796649472,5744594822113312551989317632,342892404746984054029726679040,Anb,Anc,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,CG,B6,Ax,Ak,AA,Av,Az,Ae,A5,A2,Aac,WA,WS,KM],[1,ApL,An4,An1,Apv,AmR,Ayd,324592755549933243522459238400,AoB,Anb,Anc,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,Cy,B5,Ak,AA,A5,Ag,Az,Av,A2,Aac,WA,WS,Ax,KM],[1,Apu,Apu,Apv,AmR,Anb,Apt,47319762042909754477796782080,135475837443547841500890120192,Anc,AmO,AmQ,AmP,171446202373492027014863339520,AnQ]⟩,⟨[Ago,Cd,Ak,Az,Av,AA,CG,Ae,A5,A2,Aac,WA,WS,Ax,KM],[1,Asl,Apv,344038619053613401877362360320,Ayd,AmR,Asm,AoB,Anb,Anc,AmO,AmQ,AmP,An1,AnQ]⟩,⟨[Ago,Cb,Ak,CG,Az,AA,A5,Ag,Av,A2,Aac,WA,WS,Ax,KM],[1,Asn,Ayc,Aso,AuE,AmR,Anb,AoB,271596881969308949985211973632,Anc,AmO,AmQ,AmP,An1,AnQ]⟩,⟨[Ago,Cv,Ag,Ae,Av,AA,Ak,BZ,A5,A2,Aac,WA,WS,Ax,KM],[1,An4,Aye,Arm,AuC,AmR,Aqv,Asj,Anb,Anc,AmO,AmQ,AmP,Arm,AnQ]⟩,⟨[Ago,Cu,Av,Az,AA,Ag,B7,Ak,A5,A2,Aac,WA,WS,CG,KM],[1,Ayf,502823425685093087892310966272,382505507169970188653296066560,AmR,AuD,AuF,328626128108466461312667648000,Anb,Anc,AmO,AmQ,AmP,70820582569743368692136017920,AnQ]⟩,⟨[Ago,B6,Ag,DA,Az,AA,Ax,Ad,Av,A2,Aac,WA,WS,CG,KM],[1,Apu,Apt,Apu,AuB,AmR,Ayg,Anb,Ayh,Anm,AmO,AmQ,AmP,Apv,AnQ]⟩,⟨[Ago,Cu,B5,Az,Ax,AA,Ak,Ag,AR,A5,A2,Aac,WA,WS,KM],[11,17501277153312142519412809728,46670072408832380051767492608,198347807737537615220011843584,1244194730486967071451693711360,116356646273575149993466044173,304959523259215422909872922624,2714561783138775647869208166400,1445168192071998829031408050176,1072595076475995227417745567744,1263810860864928761437649879040,144425677555167871258641325608,93819879767428246910914548178,64907194549075516556266929174,-605791951077246211953680849844]⟩,⟨[Ago,Cd,Ax,Av,Ag,AA,Ak,CG,AR,A5,A2,Aac,WA,WS,KM],[1,Asl,An1,Asp,AoB,AmR,Asq,Asm,Ayi,Anb,Anc,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,Cb,Ax,CG,Av,AA,Ak,Ag,AR,A5,A2,Aac,WA,WS,KM],[1,Asn,An1,Aso,Asp,AmR,Asq,AoB,AuE,Anb,Anc,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,Cw,Av,Az,AA,Ag,B7,Ak,A5,A2,Aac,WA,WS,CG,KM],[1,Ayf,511739848584166583340472860672,386072076329599586832560824320,AmR,AoB,AuF,AuG,Anb,Anc,AmO,AmQ,AmP,69037297989928669602503639040,AnQ]⟩,⟨[Ago,CG,B6,Az,DA,Ax,AA,Ad,Ag,Av,A2,Aac,WA,WS,KM],[1,Apv,Apu,AuB,Apu,Ayg,AmR,Anb,Apt,Ayh,Anm,AmO,AmQ,AmP,AnQ]⟩,⟨[Ago,Cw,B5,AR,Ax,AA,Ak,Ag,A5,A2,Aac,WA,WS,Az,KM],[5,8750638576656071259706404864,20418156678864166272648278016,776221522441673166737545543680,Ayj,Asr,98842335223933959233094942720,1313442979396316851392425574400,Ayk,Ayl,Ass,Ast,Asu,14584397627760118766177341440,-275359977762384641797127659020]⟩,⟨[Ago,Cd,Ag,AR,Ax,AA,Ak,CG,A5,A2,Aac,WA,WS,Av,KM],[1,Asl,AoB,Ayi,An1,AmR,Asq,Asm,Anb,Anc,AmO,AmQ,AmP,Asp,AnQ]⟩,⟨[Ago,Cb,AR,CG,Ax,AA,Ak,Ag,A5,A2,Aac,WA,WS,Av,KM],[1,Asn,AuE,Aso,An1,AmR,Asq,AoB,Anb,Anc,AmO,AmQ,AmP,Asp,AnQ]⟩,⟨[Ago,BR,AR,Ax,Ad,Bd,AA,Ak,D0,Av,Ag,Aac,WA,Xb,KS],[1,ApK,Aur,Aus,Aut,Auu,AmR,Auv,Apr,Auw,Aux,AmO,AmQ,AmP,Asi]⟩,⟨[Ago,Mg,AR,Ae,Cn,Ax,AA,Av,Ag,Cm,Aac,WA,Xb,Ad,KS],[9,8691626563133342455450195968,1397741691724062249382776422400,873500340719163738256366069760,525038314599364275582384291840,27408571597334420470559569920,95200892405652395449199490687,3278645046389589749768715233280,3144036605060499503096204603392,32105345452246504220342220800,118166463454228258302524720952,76761719809714020199839175782,53105886449243604455127487506,990568935164729547080826193920,-378579365526726546410369662076]⟩,⟨[Ago,Cm,CG,Ae,Ax,Ag,AA,CL,A5,A2,Aac,WA,Xb,Av,KS],[1,Aps,Aqv,Ax4,An1,Ax5,AmR,Aqw,Anb,Anc,AmO,AmQ,AmP,Ax6,Ax7]⟩]
theorem AHS:WidePrice73.allOkay73 15 AHR=true:=by decide +kernel
@[reducible] def AHT:List FQ.C:=[⟨[Ago,Cx,Ak,Av,Ag,AA,AR,CG,A5,A2,Aac,WA,Xb,Cm,KS],[1,AuF,200912211725648047728823418880,252745446658900357993519644672,266255165038892768457749872640,AmR,145546762180965404480168017920,Ax9,Anb,Anc,AmO,AmQ,AmP,118885638654313272642158592,-54477567359205361996214738844]⟩,⟨[Ago,Cy,Ad,Ae,Cm,AA,Ax,Ag,Av,A2,Aac,WA,Xb,CG,KS],[3,Am3,292525929947998698386657882112,319041994690878174432447746048,Aps,Asv,280150267683517857722641502208,352348611924830986273588867072,349765876605195695564183101440,Asw,Arn,Aro,Arp,291687952555202375323546828800,-145770123153750626723373473492]⟩,⟨[Ago,Cv,Ag,Ae,Av,AA,Ak,BZ,A5,A2,Aac,WA,Xb,Ax,KS],[1,An4,Aye,Arm,AuC,AmR,Aqv,Asj,Anb,Anc,AmO,AmQ,AmP,Arm,AnQ]⟩,⟨[Ago,Cu,Cm,Ae,Av,AA,Ax,Ag,A5,A2,Aac,WA,Xb,CG,KS],[5,Am3,Am3,1032243783400581560268444794880,35665691596293981792647577600,Asr,Ayj,514549558039897191382818242560,Ayk,Ayl,Ass,Ast,Asu,758388676643526175841221754880,-217022387251344166732418293260]⟩,⟨[Ago,Cw,Cm,Ae,Av,AA,Ax,Ag,A5,A2,Aac,WA,Xb,CG,KS],[1,Apu,1944586350368015835490312192,205476463504932304135943802880,18800656421466891371471388672,AmR,An1,115549722885371541207250677760,Anb,Anc,AmO,AmQ,AmP,Aqv,-45349063800636849181973970844]⟩,⟨[Ago,BR,AR,Ax,Ad,Bd,AA,Ak,D0,Av,Ag,Aac,WA,Wr,On],[1,ApK,Aur,Aus,Aut,Auu,AmR,Auv,Apr,Auw,Aux,AmO,AmQ,AmP,AuH]⟩,⟨[Ago,Cm,Ax,Ae,Cn,AR,AA,Av,Ag,A2,Aac,WA,Wr,Ad,On],[1,Aps,Ask,112829286064852777595783622656,ApL,Apv,AmR,330493124075546973758662041600,324872081347532017876829589504,Anm,AmO,AmQ,AmP,Anb,35626132048796770004522409884]⟩,⟨[Agr,Av,Bm,AP,EB,A2,Ag,AA,Xw,MJ,Agw,A5,O6,Nc,UA],[1,AuJ,An5,AnX,Aps,AuK,Arr,AmR,AuL,ApM,Aqw,AuM,AmO,AmQ,AmP]⟩,⟨[Agr,Agx,Agy,A3,AK,AP,Ll,Ag,PC,AM,A2,O6,Nc,UA,Zi],[1,Am3,An5,Apx,An5,AnX,Aoi,Aqu,AmR,AoC,Anm,AmO,AmQ,AmP,Arq]⟩,⟨[Agr,Av,Bm,AP,EB,A2,Ag,AA,Xw,MJ,Agz,A5,O6,Nc,UA],[1,AuJ,An5,AnX,Aps,AuK,Arr,AmR,AuL,ApM,Aqw,AuM,AmO,AmQ,AmP]⟩,⟨[Agr,Bm,AP,EB,PC,Ag,A3,Ab,Agz,Ai,A5,O6,Nc,UA,Ll],[1,Ayr,AnX,Aps,AmR,Arr,Ays,Ayt,Ayu,Ayv,Ayw,AmO,AmQ,AmP,Ayx]⟩,⟨[Agr,AgA,AgB,A3,AK,AP,Ll,Ag,PC,AM,A2,O6,Nc,UA,Zi],[1,Am3,An5,Apx,An5,AnX,Aoi,Aqu,AmR,AoC,Anm,AmO,AmQ,AmP,Arq]⟩,⟨[Agr,Av,Bm,AP,EB,A2,Ag,AA,Xw,MJ,Aet,A5,O6,Nc,UA],[1,AuJ,An5,AnX,Aps,AuK,Arr,AmR,AuL,ApM,Aqw,AuM,AmO,AmQ,AmP]⟩,⟨[Agr,A3,AP,EB,Bm,Ag,Ll,Ab,Aet,Ai,A5,O6,Nc,UA,PC],[1,Ays,AnX,Aps,Ayr,Arr,Ayx,Ayt,Ayu,Ayv,Ayw,AmO,AmQ,AmP,AmR]⟩,⟨[Agr,T9,Ag,AK,A3,AP,Ll,U7,PC,AM,A2,O6,Nc,UA,Zi],[1,Am3,Aqu,An5,Apx,AnX,Aoi,An5,AmR,AoC,Anm,AmO,AmQ,AmP,Arq]⟩,⟨[Agr,Bm,AP,Xw,AK,AA,Ag,MJ,A5,A2,O6,Nc,UA,T9],[1,An5,AnX,AuI,An5,AmR,Aqu,ApM,Anb,Anc,AmO,AmQ,AmP,Am3]⟩,⟨[Agr,KM,Ag,An,AA,AP,Bm,AB,Ai,A2,O6,Nc,Ws,MJ],[1,AyM,Apw,Apx,AmR,AnX,An5,Am3,AoC,Anm,AmO,AmQ,AmP,ApM]⟩,⟨[Agr,AB,Ah,AP,LS,BJ,PC,An,Ai,A2,O6,Nc,AaG,Oa],[1,Am3,Apw,227847529979755155196278249229,109150120713682587256266426611,Aoi,AmR,Asz,AoC,Anm,AmO,AmQ,AmP,AuI]⟩,⟨[Agr,Ac,A5,AK,Ll,AP,AB,Al,A2,YH,PC,Zx,AQ,Z9],[1,Ao6,18837615415885541035174801408,Art,Aoi,AsD,Am3,Auq,36220868542152225946075193344,AmQ,AmR,AmO,Aqu,AmP]⟩,⟨[Agr,Ac,AK,An,AP,Ll,AZ,AB,AN,YH,PC,Zx,AQ,Z9],[1,Ao6,Art,Auq,AsD,Aoi,Anm,Am3,An5,AmQ,AmR,AmO,An5,AmP]⟩,⟨[Agr,BE,Ah,An,AP,Ll,AB,Ai,A2,YH,PC,Zx,Ac,Z9],[1,An5,Apw,Asz,107213857808905240372971970560,Aoi,Am3,AoC,Anm,AmQ,AmR,AmO,Ao6,AmP]⟩,⟨[Agr,PC,Ll,AP,N5,AB,Ai,An,Ag,A2,O6,As,NI,K1],[1,AmR,Aoi,AsD,An5,Am3,AoC,Asz,Apw,Anm,AmO,AmQ,AmP,AyM]⟩,⟨[Agn,Aa,CL,Ae,AE,Ag,AA,Bn,An,AB,Ai,A2,Aq,Ar,As,Bq],[1,-3669732441636583687755837236072084872,Anh,Aq9,Ap4,22861510314027766206948005665214625024,AnJ,Anh,140699904931287814454171723831716678912,Ano,Aol,AnZ,Am8,Am9,Ana,Anh]⟩,⟨[Agn,Af,Ad,Ae,Aa,AA,Bn,An,BZ,AB,Ap,Ay,Aq,Ar,As,H6],[1,Apk,Ar2,AGm,14804793057944911026348968600543539832,AnJ,Aoy,Aoy,Aoy,Ano,AnZ,107574769339714773406054381590604484608,Am8,Am9,Ana,AGm]⟩,⟨[Agn,Cu,BZ,Ae,Aa,AA,Ao,Ag,AB,A5,A2,Aq,Ar,As,Af,H6],[133,Ao0,10577163839080500262900306468861301434368,13966512316501957342219414763102627774464,40228586546335566578925565715702276483160,44428882374546579259879110801239572457220,1728634025359430144664910964885109837824,7187815361659043183581198174619975094272,60275792309922044363236171652549199872,6315962806164946755678334881335614019456,7426734593473736742277720728694073569280,872855978224681195164690313440873303856,522340909526057380978274594395512351269,401037393303792019782498406512647131459,2547671322507543076990224023641735866368,48450234359659065720382048986396929150976]⟩,⟨[Agn,Cw,BZ,Ae,Aa,AA,Ao,Af,Ag,AB,A5,A2,Aq,Ar,As,H6],[7,14216618063280242288844497942017878272,653964430910891145286846905332822400512,753785672004419126286343537455424985856,2064917014837155243089813203145317105480,2338362230239293645256795305328398550380,113428029855675653333170837007665588736,156535256021365807666082050626435379712,269810828551758318510460314369862249728,10654840681196024592193744793301472768,332419095061312987140964993754506001024,390880768077565091698827406773372293120,45939788327614799745510016496888068624,27491626817160914788330241810290123751,21107231226515369462236758237507743761,2303092126251399250792808666606896280064]⟩,⟨[Agn,Ag,AR,Ax,Ad,Bd,AA,Bn,Ak,D0,Av,BR,JA,IN,Nu,Ed],[1,Axt,Axu,Axv,Axw,Axx,AnJ,Anh,Axy,Ar3,Axz,Arb,Am8,Am9,Ana,AGn]⟩,⟨[Agn,Ag,AR,Cm,Cn,Av,AA,Bn,D0,Ak,Ad,Bd,JA,IN,Nu,Ed],[3,628541927765491758239045340526723773408,299349251009567991997134589499977234240,Arb,21122657784922407623467573216937321280,593580986974501068195592287065837121568,Aoe,AnM,AxA,262470644484876357031297474360795536704,42245315569844815246935146433874642560,62637506803127254883424013948785312960,AnN,AnO,AnP,-95732115550450009014167743877572122278]⟩,⟨[Agn,Cm,CG,Ae,Ax,Ag,AA,Bn,CL,A5,A2,JA,IN,Nu,Av,Ed],[3,Ano,AGo,AGp,An0,AGq,Aoe,AnM,Aq8,Aoz,An0,AnN,AnO,AnP,AGr,AGs]⟩,⟨[Agn,Cx,Ae,Ad,Ag,AA,Bn,AR,BZ,Ap,Ay,JA,IN,Nu,BK,Ed],[1,ApE,47607634315059105604965773427532084224,56270732870859332224442680211349530624,131367798903108768111857360593254718464,AnJ,Anh,173391422245631229549697028209738627072,143541048497630184393874033622591488,AnZ,861246290985781106363244201735548928,Am8,Am9,Ana,28207136959678481204418277122486061056,Apl]⟩,⟨[Agn,B4,Ak,Ag,AA,Bn,AR,Az,A5,A2,JA,IN,Nu,CG,Ed],[1,ApE,42167164391020091622233541650106500096,Arc,AnJ,Anh,131511339951606398296251234626877309952,63929044087176147553162468759808836608,An9,AnE,Am8,Am9,Ana,An7,Apl]⟩,⟨[Agn,CY,Ax,Ag,AA,Bn,Ad,CG,B3,A5,A2,JA,IN,Nu,Av,Ed],[5,Ar4,263805110710514296094551285688562426880,AxB,AoA,Apm,170391150146051928701660655003897098240,Ar5,Ar6,67051060612028776399028626249321473920,AxC,Aom,Aon,Aoo,43315492779001133097384533919087232000,ApF]⟩]
theorem AHU:WidePrice73.allOkay73 15 AHT=true:=by decide +kernel
@[reducible] def AHV:List FQ.C:=[⟨[Agn,B2,Ag,Ax,Av,AA,Bn,BZ,Az,A5,A2,JA,IN,Nu,Ak,Ed],[1,ApE,Arc,Ar7,AxD,AnJ,Anh,AxE,Ap5,An9,AnE,Am8,Am9,Ana,AxF,Apl]⟩,⟨[Agn,Cc,Ag,CG,Ax,AA,Bn,Az,Ak,Ad,A2,JA,IN,Nu,Av,Ed],[3,Ard,Ap6,AnE,AoG,Aoe,AnM,254145545905581306402935684972894655616,AxG,Aoz,AoG,AnN,AnO,AnP,571437705091037260856985022270790340864,ApG]⟩,⟨[Agn,Ca,Ag,CG,Ak,Ax,AA,Bn,Az,Av,A2,JA,IN,Nu,Ad,Ed],[3,At8,Ap6,An7,AGt,AoG,Aoe,AnM,AGu,683117924541770144199507138491753853184,AoG,AnN,AnO,AnP,Aoz,ApG]⟩,⟨[Agn,Cy,Ax,Az,Ag,AA,Bn,Ad,B7,Ap,Ay,JA,IN,Nu,BK,Ed],[5,10854906521414155619905298517311488128,758408046014014591549432155875578254080,9523629343093343158203218331244293760,462116315719249445631842469747700403200,AoA,Apm,389185024325950066399297016061749576960,AxH,AoL,219968951398235716085983451018681592320,Aom,Aon,Aoo,356698404741699216576258615622434152960,ApF]⟩,⟨[Agn,B4,Ak,Az,AA,Bn,Ag,CG,A5,A2,JA,IN,Nu,Av,Ed],[1,ApE,AGv,AGw,AnJ,Anh,Arc,An7,An9,AnE,Am8,Am9,Ana,AGx,Apl]⟩,⟨[Agn,Cy,B6,Av,Ax,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[5,Ar4,Ar6,136208786810186053579091863852958958080,659252443509647016780786563846009265920,AoA,Apm,364135790433219449251543967678960528640,AGy,AoL,169870483612774481790477354253103495680,Aom,Aon,Aoo,Ar5,ApF]⟩,⟨[Agn,CG,B3,Ax,Av,AA,Bn,Ag,Ak,A5,A2,JA,IN,Nu,Az,Ed],[1,An7,ApE,AnE,95502350727113471578719294922309351424,AnJ,Anh,Arc,AGz,An9,AnE,Am8,Am9,Ana,An7,Apl]⟩,⟨[Agn,Cy,B5,Ak,AA,Bn,A5,Ag,Az,Av,A2,JA,IN,Nu,Ax,Ed],[1,Ard,Ard,AGz,AnJ,Anh,An9,179262515315163134085610882088031985664,20940041147012415626722896791430658560,AGA,AnE,Am8,Am9,Ana,Aqr,Apl]⟩,⟨[Agn,Cd,Ax,Av,Ag,AA,Bn,Ad,Cy,Ap,Ay,JA,IN,Nu,BK,Ed],[15,AxH,1915654912330391954384160371331848779520,346523942232009064779076271352697856000,1821065874547592008602922650686354337280,ApH,At9,1030304953101109251796432582830702567680,23249356834460102465985997521007611648,Aqs,385406614441225253455033422346952450560,ApI,Ap7,ApJ,821685541430901265895978566042586385920,AGB]⟩,⟨[Agn,Cc,Ak,Ag,AA,Bn,Av,CG,Az,A5,A2,JA,IN,Nu,Ax,Ed],[3,Ard,AxG,Ap6,Aoe,AnM,286507052181340414736157884766928054272,AnE,Ap5,Aoz,An0,AnN,AnO,AnP,An0,ApG]⟩,⟨[Agn,Cb,Ax,Cy,Av,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[35,AxH,4459511059071156377570007646406617315840,AGC,1015563925869851471011842367176891724800,11691811151196468226283976526641992751900,215536130828450771664556068093848954880,2580001742131810692739907433855813209600,4104248064814433462837687771120409077760,292308365081260522789312065094331460480,1251195803487970468491540799977903488000,229698941638073998727550082484440343120,137458134085804573941651209051450618755,105536156132576847311183791187538718805,1937967069404952652410016427501427906560,-955428046351120143598793075725599236710]⟩,⟨[Agn,Ca,Ak,CG,Az,AA,Bn,A5,Ag,Av,A2,JA,IN,Nu,Ax,Ed],[3,At8,AGt,An7,An0,Aoe,AnM,Aoz,Ap6,398187271632073298078680000987891566592,An0,AnN,AnO,AnP,An0,ApG]⟩,⟨[Agn,Cv,Ag,Ae,Av,AA,Bn,Ak,BZ,A5,A2,JA,IN,Nu,Ax,Ed],[1,ApE,AGD,Ar7,AxD,AnJ,Anh,AxF,AxE,An9,AnE,Am8,Am9,Ana,Ar7,Apl]⟩,⟨[Agn,Cu,Ax,Az,AA,Bn,Ad,B7,Ag,Ay,Ap,JA,IN,Nu,BK,Ed],[5,7236604347609437079936865678207658752,939323154704250518547853797830769722880,280896292378447233655835681264031496960,AoA,Apm,497734089540091622598350001234864458240,6723423083732173337878398849412780288,317384228767060704033105156183547228160,437067081826518828484089421364911354880,AoL,Aom,Aon,Aoo,646162578646076699773733242750740503040,ApF]⟩,⟨[Agn,B6,Ag,DA,Az,AA,Bn,Ax,Ad,Ap,Ay,JA,IN,Nu,BK,Ed],[5,Ar6,AGy,Ar4,125640246882074493760337380748583951360,AoA,Apm,727356836914740043570332495772488744960,296031397028126422461998035752481049600,AoL,33661696802588428211385490400144537600,Aom,Aon,Aoo,Ar5,ApF]⟩,⟨[Agn,B3,Ag,CY,Az,AA,Bn,Ax,Ad,Ap,Av,JA,IN,Nu,CG,Ed],[5,Ar6,AxB,Ar4,AxC,AoA,Apm,AGE,Aua,AoL,AGF,Aom,Aon,Aoo,Ar5,ApF]⟩,⟨[Agn,Cu,B5,Az,Ax,AA,Bn,Ak,Ag,AR,A5,A2,JA,IN,Nu,Ed],[11,Are,AGG,61058223117223543865284988087357006848,AGH,3674569218947461442546392622658912007740,67739926831798813951717621400923957248,198598287105730409906078932126383159296,2195248107368260241626763935410278866944,706743285606565029114554560931767140352,522372863667777551221516418757080858752,AGH,72191095943394685314372883066538393552,43201127855538580381661808559027337323,33168506213095580583514905801797883053,-300277385996066330845334966656616902966]⟩,⟨[Agn,Cd,Ax,Az,Ag,AA,Bn,Ad,Cu,Ap,Ay,JA,IN,Nu,BK,Ed],[5,1680855770933043334469599712353195072,754429019901615751756197829471918264960,45576484447821166830091721534584186880,619938267535008504237633104407122341120,AoA,Apm,279222839318795989117302038628949098880,3874892805743350410997666253501268608,AoL,44581383927561521993496153080636160,Aom,Aon,Aoo,377225655296789766258597288774229291520,ApF]⟩,⟨[Agn,Cc,Ax,Av,Ag,AA,Bn,Ak,CG,AR,A5,A2,JA,IN,Nu,Ed],[3,Ard,An0,Aub,Ap6,Aoe,AnM,Auc,AnE,Ap5,Aoz,An0,AnN,AnO,AnP,ApG]⟩,⟨[Agn,Cb,Ax,Cu,Az,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[65,10085134625598260006817598274119170432,10261408316872926473137363705470300113920,AGC,525260066984353435412408391455466626560,21713363566507726705955956406620843682100,400281385824265718805604126460005201920,3848408161365643492005974464782253644800,7622174977512519288127134432080759715840,542858392293769542323008120889472712320,437602058433649566748011375201878988800,426583748756423140494021581756817780080,255279391873637065891637959666979720545,195995718531928430720769897919714763495,5240104673044875628255684696535619804160,-1774366371794937409540615712061827153890]⟩,⟨[Agn,Ca,Ax,CG,Av,AA,Bn,Ak,Ag,AR,A5,A2,JA,IN,Nu,Ed],[3,At8,An0,An7,Aub,Aoe,AnM,Auc,Ap6,An0,Aoz,An0,AnN,AnO,AnP,ApG]⟩,⟨[Agn,Cw,Ax,Az,AA,Bn,Ap,B7,Ad,Ay,Ag,JA,IN,Nu,BK,Ed],[25,43419626085656622479621194069245952512,5203178077853913188334849586628384727040,861736135821528387283913480454583078400,AxI,AxJ,AGI,AGJ,2271572317272175000593644035828092528640,1751139148276027917624235166132097249280,1876385317739681003363000408046042490880,AxK,AxL,AxM,3303178936706477869668034870535779102720,AGK]⟩,⟨[Agn,Cw,B6,AQ,Ax,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[15,15499571222973401643990665014005074432,AGJ,10568539928111559818754483104375006720,2636489107505310620211962954633243461120,ApH,At9,888094191084379267385994107257443148800,1758963456349042912644723330480175319040,Aqs,100985090407765284634156471200433612800,ApI,Ap7,ApJ,AGL,AGB]⟩,⟨[Agn,B3,Az,CY,Ax,AA,Bn,Ad,Ag,Ap,Av,JA,IN,Nu,CG,Ed],[5,Ar6,AxC,Ar4,AGE,AoA,Apm,Aua,AxB,AoL,AGF,Aom,Aon,Aoo,Ar5,ApF]⟩,⟨[Agn,Cw,B5,AR,Ax,AA,Bn,Ak,Ag,A5,A2,JA,IN,Nu,Av,Ed],[5,4188008229402483125344579358286131712,9772019201939127292470685169334307328,369940726930552676072104509981941634560,Aua,AoA,Apm,79650971842331460985861435574364244480,1035912850889231774606207055716364318720,237442210758080705100689281253218572160,Aua,Aom,Aon,Aoo,16830848401294214105692745200072268800,ApF]⟩,⟨[Agn,Cd,Ag,Az,Ax,AA,Bn,Ad,Cw,Ap,Ay,JA,IN,Nu,BK,Ed],[45,AGM,5540695479757643034028721277129088384000,100196935570922468591012193531156193280,7545465276234495095950325384680011763200,AGN,AGO,2532380017897880654110706678928048232960,46498713668920204931971995042015223296,AGP,39150160512781557807918127912738411520,AGQ,AGR,AGS,3782520178245442937427142224318190484480,-1228407488165725898912733954504341875770]⟩,⟨[Agn,Cc,Ag,AR,Ax,AA,Bn,Ak,CG,A5,A2,JA,IN,Nu,Av,Ed],[3,Ard,Ap6,Ap5,An0,Aoe,AnM,Auc,AnE,Aoz,An0,AnN,AnO,AnP,Aub,ApG]⟩,⟨[Agn,Cb,Az,Cw,Ax,AA,Bn,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[25,3297563883881428701181891071107030336,4369526012356924976621801966755191040,30229370550130907674893629784817831168,4411762745722370300051195729562697446400,AxI,AxJ,1480156985140632112309990178762405248000,2931605760581738187741205550800292198400,AGI,168308484012942141056927452000722688000,AxK,AxL,AxM,2247958493864420685289829727781529395200,AGK]⟩,⟨[Agn,Ca,AR,CG,Ax,AA,Bn,Ak,Ag,A5,A2,JA,IN,Nu,Av,Ed],[3,At8,An0,An7,An0,Aoe,AnM,Auc,Ap6,Aoz,An0,AnN,AnO,AnP,Aub,ApG]⟩,⟨[Agn,Ag,AR,Ax,Ad,Bd,AA,Bn,Ak,D0,Av,BR,JA,IN,Xj,Ef],[1,Axt,Axu,Axv,Axw,Axx,AnJ,Anh,Axy,Ar3,Axz,Arb,Am8,Am9,Ana,AGn]⟩,⟨[Agn,Mg,AR,Ae,Cn,Ax,AA,Bn,Av,Ag,Cm,JA,IN,Xj,Ad,Ef],[9,AGT,725017915502048472206127977700943514112,481184122417118047219375021554991746752,251280493764148987520674761497167902720,20879168934375751627808004649595104320,Axp,AGU,1498339651052104088160307502842675101888,2174882994557822462563876371595238922880,15360088321984882392857783789838186560,Axq,Axr,Axs,481681818593922223413541518344740701120,-189760224957596519446065876601272546674]⟩,⟨[Agn,Cm,CG,Ae,Ax,Ag,AA,Bn,CL,A5,A2,JA,IN,Xj,Av,Ef],[3,Ano,AGo,AGp,An0,AGq,Aoe,AnM,Aq8,Aoz,An0,AnN,AnO,AnP,AGr,AGs]⟩]
theorem AHW:WidePrice73.allOkay73 15 AHV=true:=by decide +kernel
@[reducible] def AHX:List FQ.C:=[⟨[Agn,Cx,Ak,Av,Ag,AA,Bn,AR,CG,A5,A2,JA,IN,Xj,Ef],[1,ApE,103878367185918437829408453638881614848,123422405589796692414349823977550229504,Arc,AnJ,Anh,69800137156708052089076322638102195200,An7,An9,AnE,Am8,Am9,Ana,Apl]⟩,⟨[Agn,Cy,Ad,Ae,Cm,AA,Bn,Av,Ag,Ap,Ax,JA,IN,Xj,CG,Ef],[45,88378795962945036185417788624876540416,2512804937641489875206747614971679027200,2223824003923388923074832118984172659200,24840967279419638383279728082471607296,AGN,AGO,2721023116856349807409260166382069483520,6077044753203385476171067452439723619840,AGP,1767575919258900723708355772497530808320,AGQ,AGR,AGS,2278749369697056509813337737509222103040,-1104202651768627706996335314091983839290]⟩,⟨[Agn,Cv,Ag,Ae,Av,AA,Bn,Ak,BZ,A5,A2,JA,IN,Xj,Ax,Ef],[1,ApE,AGD,Ar7,AxD,AnJ,Anh,AxF,AxE,An9,AnE,Am8,Am9,Ana,Ar7,Apl]⟩,⟨[Agn,Cu,Cm,Ae,Ad,AA,Bn,Ax,Ag,A5,A2,JA,IN,Xj,CG,Ef],[25,29459598654315012061805929541625513472,26893692334928693351513595397651121152,2564123064029216249412594297851166873600,100070346456066429701401031615001300480,AxI,AxJ,AGV,3127655973921653303545789547243933219840,1087140707334337095802045374651091560320,AGV,AxK,AxL,AxM,1953362507321270564671770432365274260480,-547980142861870921527284219958600991890]⟩,⟨[Agn,Cw,Cm,Ae,Ad,AA,Bn,Ax,Ag,A5,A2,JA,IN,Xj,CG,Ef],[15,22094698990736259046354447156219135104,AGM,1575298336735423514724813990637732016000,15852809892167339728131724656562510080,ApH,At9,AGW,1928147881998043253235634105044204580480,696473822382074775573936119103093206400,AGW,ApI,Ap7,ApJ,AGL,-343517885044280058947273496745973351870]⟩,⟨[Agn,Ag,AR,Ax,Ad,Bd,AA,Bn,Ak,D0,Av,BR,JA,IN,Wy,EY],[1,Axt,Axu,Axv,Axw,Axx,AnJ,Anh,Axy,Ar3,Axz,Arb,Am8,Am9,Ana,27249246411351244332262174164405820514]⟩,⟨[Agn,Cm,Ax,Ae,Cn,AR,AA,Bn,Av,Ag,A2,JA,IN,Wy,Ad,EY],[3,Ano,AoG,183129802534248500845627056692334140288,Aqr,AxG,Aoe,AnM,450728489503824608921883823431836457216,689698401763439551438771938234652353664,AoG,AnN,AnO,AnP,Aoz,53973777681698505758551734578381913638]⟩,⟨[Aml,EB,AP,A5,AM,Ah,AA,Bn,Av,Fb,A2,DV,DN,UC,Zm],[3,Ano,AG1,133228063705057675703361165833623330944,Aq8,1219036884594959990646217555211973382144,806641335188020018606985867045316947478,AnM,AG2,195513906343105829360212120952568145542,24266803085429117645704231947981241344,AnN,AnO,AnP,7267149561441055403990222026841813371]⟩,⟨[Aml,Av,Bm,Ah,EB,A2,Ag,AA,Bn,ZZ,EK,Aeu,A5,DV,DN,UC],[3,AG2,Aq8,AG3,Ano,201024395011319190016539809197734322176,AG1,Aoe,AnM,81111646401503980781427566598034727045,511516461360454460123130188046444177786,Aq8,AGu,AnN,AnO,AnP]⟩,⟨[Aml,A3,Bm,Ah,ZZ,A5,AA,Bn,AP,Amq,EK,A2,DV,DN,UC,TO],[1,Anh,229518614067992931589745834387465566208,App,6884301767080721810546769009466354903,An9,AnJ,Anh,90492503948567348149168685245751541760,Aq9,393865926021617253392754295124075083902,AnE,Am8,Am9,Ana,Ano]⟩,⟨[Aml,Af,Ed,Az,An,AA,Bn,Ah,Bm,AB,A2,DV,DN,Nb,AO,EK],[1,Apk,AxQ,Asd,Ar2,AnJ,Aoy,Aqt,Ar1,Ano,AnZ,Am8,Am9,Ana,Aol,Aug]⟩,⟨[Aml,AB,Af,Ah,Ex,AA,Bn,Az,Fb,An,A2,DV,DN,AaI,AO,Gq],[1,Ano,Apk,Aqt,Ar1,Apo,Aoy,AG5,Apn,AxR,AnZ,Am8,Am9,Ana,Aol,7397483030957985552605235838261233367]⟩,⟨[Aml,An,Ax,Az,A1,Ah,AA,Bn,Af,AB,Ac,A2,Je,Fb,Jn,Aab],[1,175871996749849625664906376191283310208,66244502354625797290618127285499311744,Asd,An9,Aqt,Apo,Aoy,Apk,Ano,Ar0,AnZ,Am9,Apn,Am8,Ana]⟩,⟨[Aml,Ah,N1,An,Az,Fb,AA,Bn,Eg,AB,AN,A2,DV,DN,EP,Af],[1,Aqt,Ar1,AxR,AG5,Apn,Apo,Aoy,AxQ,Ano,Aol,AnZ,Am8,Am9,Ana,Apk]⟩,⟨[Aml,Fb,Ud,Ai,AZ,Az,AB,AA,Bn,Eg,Af,Ah,AW,DV,DN,EP],[1,Apn,Ar1,AxR,AnZ,258917229792194686656034734623395592192,Ano,Apo,Aoy,AxQ,Apk,Aoy,Ap5,Am8,Am9,Ana]⟩,⟨[Aml,Kz,AN,AB,Ah,AA,Ao,DQ,Af,Fb,A2,DV,As,EQ,Av,Ei],[1,AHa,Aol,Ano,AHa,Apo,184272362093709257515161491764589795328,302110756710969305762385209931091849216,190430537260236422419863093710128336896,Apn,AnZ,Am8,Am9,Ana,1091178796420607695539892617692355708928,-45445979842204669074553931763780834658]⟩,⟨[Aml,Ah,DQ,AN,AB,Az,AA,Bn,Fb,An,A2,DV,As,EQ,HX,Ei],[1,App,Ap5,Aol,Ano,AHb,Apo,Anh,Apn,App,AnZ,Am8,Am9,Ana,Anh,2161654472854436530411841663751249566]⟩]
theorem AHY:WidePrice73.allOkay73 15 AHX=true:=by decide +kernel
@[reducible] def AHZ:List FQ.C:=[⟨[Agr,PC,Bb,AP,A3,Ah,Bm,Be,Av,U7,AM,A2,O6,Nc,UA,Zi],[8,84623015471691018177066213944,Aym,5964774658598495864980280573952,822338954331179660420065993676,4219799544563361259175067516928,482534688683399659293225114676,Aym,1895335449630330387504817766400,982375075122201316929216586700,1280117858602998777751570415616,139066025010133479287203135488,105036856403758451824466418624,68232639830856906844301489584,47205232399327648404557766672,223442976068740517764436503523]⟩,⟨[Agr,Av,Bm,AP,A3,Bb,AA,Be,Ag,Xw,A5,A2,O6,Nc,UA,MJ],[1,Ayb,183113720475700122027805212672,218121889254391825725651632128,Aqx,Am3,AmR,Am3,527474943070420157396883439616,Asx,80007366162687423609473150976,97390619288954108520373542912,AmO,AmQ,AmP,235015891846588951960170869932]⟩,⟨[Agr,Au,PC,Bb,AP,Ah,Ll,Be,TP,Av,AM,A2,O6,Nc,UA,AeI],[1,7176073745255229812869335594,AmR,AuI,678774773586113371301034985620,463421733420697772008866808886,Aoi,7260293445929091633555992952,172038324119795216293871391096,168456496897789909670699709870,Ayn,Anm,AmO,AmQ,AmP,Asx]⟩,⟨[Agr,Ags,Ag,A3,AM,AP,Ll,Av,Bb,PC,Be,A2,O6,Nc,UA,Zi],[1,45778430118925030506951303168,2312833717708496347167984263168,666671936684997750540625723392,22679441968599755698092392448,172343459135466795218700328960,Aoi,2068054135960792518716154347520,Ayo,AmR,Ayo,Anm,AmO,AmQ,AmP,Arq]⟩,⟨[Agr,EB,Av,A5,AP,Ah,Ll,Be,Bb,PC,AM,A2,O6,Nc,UA,Zi],[1,3814869176577085875579275264,370437352383989304083376855040,95836814022423285732355605504,902006468564472504021285357568,672439971780349420668895899648,Aoi,Ayp,Ayp,AmR,Ayq,21663206910839909629353391104,AmO,AmQ,AmP,4860889264177945317675095134]⟩,⟨[Agr,A6,Bm,AP,A5,Bb,AA,Ab,Ag,MJ,AM,A2,O6,Nc,UA,EB],[1,-7514244468743755362716690061,116661342340270687624202283216,222275162887856165375876815219,52423176503537033952585820338,7514244468743755362716690061,AmR,-277857545792131505661346000134,580083075760968459633069092102,102111135575730083152965011020,Ayn,36580240562089001661684747546,AmO,AmQ,AmP,1384424544488113216741727697]⟩,⟨[Agr,Av,Ba,AP,A3,Ah,Bm,Bb,Be,Ln,A5,A2,O6,Nc,UA,EB],[2,Ayy,-21155753867922754544266553486,Ayz,AyA,AyB,AyC,Asy,Asy,-225378025019382920850196575526,AyD,AyE,AyF,AyG,AyH,Asx]⟩,⟨[Agr,Av,Bj,AP,A3,Ah,Bm,Bb,Be,Lp,A5,A2,O6,Nc,UA,EB],[6,1712230741565251566144376141170,AyI,4814149431892947750053675443926,1039418437765271144142623655312,3480498454565810757798414552612,699968054041624125745213699296,AyJ,AyJ,-654978321190226008006323173092,766620077685163977522376539135,671562462036475783776970102383,78777642302818838868349813968,51174479873142680133226117188,35403924299495736303418325004,8306547266928679300450366182]⟩,⟨[Agr,Av,AP,A3,Ah,OH,Bm,Bb,Be,OG,A5,A2,O6,Nc,UA,EB],[2,Ayy,Ayz,AyA,AyB,AyI,AyC,Asy,Asy,204222271151460166305930022040,AyD,AyE,AyF,AyG,AyH,Asx]⟩,⟨[Agr,AG,BV,AP,Af,Au,AA,Ao,An,Be,AB,Ap,Ay,O6,Nc,UA,MJ],[1,AyK,Ars,AnX,Aoa,Aob,AmR,Aoa,Aob,Apy,Am3,Anm,Apz,AmO,AmQ,AmP,ApA]⟩,⟨[Agr,AP,Bm,CV,AM,Av,Bb,AA,Ag,AB,Be,O6,Nc,UA,AO,MJ],[3,646059120496246797876504530202,516114972359385648881614173288,2897208854377780818483398656,519709218882635572071311827656,593945311859965040467394518000,28823057301664060246858992358,Asv,1457312800192922938043287808266,3282288150582443973483228442,43309101573552964339275985638,Arn,Aro,Arp,10742766506525232964744344710,638595297404337421476909680340]⟩,⟨[Agr,AP,BV,Af,AG,Av,AZ,AA,Ao,Be,An,AB,Ay,O6,Nc,UA,MJ],[1,AnX,Ars,Aoa,AyK,Aob,Anm,AmR,Aoa,Ars,Aob,Am3,AyL,AmO,AmQ,AmP,ApA]⟩,⟨[Agr,Af,KM,AP,Av,An,AA,Ao,Be,BV,AB,Ap,Ay,O6,Nc,Ws,MJ],[1,Aoa,Aqy,AnX,Aob,Aob,AmR,Aoa,Ars,Ars,Am3,Anm,AyL,AmO,AmQ,AmP,ApA]⟩,⟨[Agr,AT,Bb,Ah,Be,AP,LS,BJ,A2,PC,Ai,O6,Nc,Np,Av,OU],[1,Aqx,Am3,Apt,Am3,AyN,AyO,Aoi,Anm,AmR,AyP,AmO,AmQ,AmP,AyQ,AsA]⟩,⟨[Agr,AT,Bb,Ah,Be,AP,LS,BJ,Ai,PC,A2,O6,Nc,Ws,Av,OZ],[1,Aqx,Am3,Apt,Am3,AyN,AyO,Aoi,AyP,AmR,Anm,AmO,AmQ,AmP,AyQ,AsA]⟩,⟨[Agr,Ac,Ag,An,Co,AA,AP,AB,Ai,A2,P9,O7,W1,Abg,MJ],[1,Ao6,Apw,Apx,Anc,AmR,AnX,Am3,AoC,Anm,101762289391796444561728050312,AmQ,AmP,AmO,ApM]⟩,⟨[Agr,Ac,Ag,An,Co,AA,AP,AB,Ai,A2,Yd,Qc,MJ,Abj,Yb],[1,Ao6,Apw,Apx,Anc,AmR,AnX,Am3,AoC,Anm,AmP,106362816463409137684248666442,ApM,AmQ,AmO]⟩,⟨[Agr,Ac,Ag,An,AcS,AA,AP,AB,Ai,A2,MJ,Co,Abj,Abg,Z9],[1,Ao6,Apw,Apx,93233209412939331206190364114,AmR,AnX,Am3,AoC,Anm,ApM,Anc,AmQ,AmO,AmP]⟩,⟨[Agr,A1,Ac,AP,BD,Ag,Ll,Ai,BF,AB,YH,PC,Zx,AM,AW,Z9],[1,142867527253199077525070745600,99978645465587611375637295504,208060340948766564599968015360,AyS,37675230831771082070349602816,Aoi,Asz,Apr,ApK,AmQ,AmR,AmO,260748796894000273663505879040,624708490468598510812699133952,AmP]⟩,⟨[Agr,Ac,Ag,Co,Ll,An,AP,AB,Ai,A2,YH,PC,Zx,AcW,Z9],[1,Ao6,Apw,Anc,Aoi,Apx,AnX,Am3,AoC,Anm,AmQ,AmR,AmO,Anc,AmP]⟩,⟨[Agr,Ac,An,Co,AP,PC,AB,Ai,A2,UN,AF,Abj,Abg,Al,Ob],[3,39187139502762560463406007472,40945526610307392146462413720,118081947537224363955915453084,494451476353871731711806879952,Asv,AuN,390135114180069366269342128336,Asw,Arp,258270737863220747822913573784,Aro,Arn,194916745715928030503973635888,110426773636347711353742976329]⟩,⟨[Agr,Be,Ay,Ap,CX,AP,AA,Ao,Ag,MJ,BN,AB,Ar,Nc,Xl,KS],[1,AyT,Aoa,Anm,Aoa,183832648779693420322678964224,AmR,AyT,Aru,ApA,Arv,Am3,AmO,AmQ,AmP,Aqy]⟩,⟨[Agr,AP,BN,Be,Af,CX,AA,Ao,AB,MJ,Ap,Ay,O6,Nc,Nx,KV],[1,AsE,Arv,Apy,Aru,Aob,AmR,AsF,Am3,ApA,Anm,Apz,AmO,AmQ,AmP,Aqy]⟩,⟨[Agr,Ao,BN,Af,CX,AA,AP,AB,MJ,Be,Ap,Ay,Ar,O7,Ni,KY],[1,AsF,Arv,Aru,Aob,AmR,AsE,Am3,ApA,Apy,Anm,Apz,AmO,AmQ,AmP,Aqy]⟩,⟨[Agr,CX,BN,MJ,Au,AgE,AA,Ao,AP,A2,AB,Be,AK,O6,As,NI,K1],[1,39335513950057012546855579648,-118006541850171037640566738944,104801534595530783185693922476,13665265689447647674453852160,33106223134247439345294807040,AmR,Ax3,157347670272295468846443118592,Anm,Am3,AsG,79877711957942526365043466240,AmO,AmQ,AmP,22933351933592052978711623780]⟩,⟨[Agr,Uu,AgI,AgJ,AP,BN,Ll,BF,PC,Bb,AN,Ar,Nc,Np,K4,AK],[203,256553604755580538571842925445120,7337321867391702745265610883072,10088426551007965891271038889984,23324194715609734948857851985920,23323054977780048961076629585920,71134745406242630631284433741647,3404306733910025732045954613248,2147309017594159586243055178829,6301521308229920300846856519680,12603042616459840601693713039360,2665310231245370715045835372584,1731403235707994011174150298194,1197832772132939078265653329302,18155207009923436701980090482508,61351782583673901656259787669504]⟩,⟨[Agr,PA,An,N4,L3,D6,BN,Ll,BF,PC,AK,Be,Ar,Nc,Np,K4],[1,AuO,AuP,171451816845559445673884139520,1225083786259782557699875880960,698940912430639539789099081728,AyU,1520735844435821316376331056909,Am3,AmR,244998113159642639894427033600,57227416809194314077296058368,AmO,AmQ,AmP,AuQ]⟩,⟨[Agr,L3,Ov,AP,PC,D6,BN,Ll,Be,BF,Ay,Bb,Ar,Nc,Np,K4],[79,52935678668824689401836463226880,555872975502176527106027966464,16414225229624062651471375941632,835652277782948804498528862697,43006334334558761319418744995840,20869655418567973042530131705856,51269370938633089356101459426563,23875816867538119363766124265472,Apt,56629786969422872433361942503424,AuP,1037238956987114711766605883912,673797318329711955087477209642,466151669943360527995007945886,-3220293901368141984037599068452]⟩,⟨[Agr,Bb,Bo,Ah,BP,BN,Ll,HO,BF,PC,AK,AN,Ar,Nc,Np,K4],[1,ApK,AuR,AyV,AyW,AyX,AsH,AyY,Apr,AmR,35794165117367035470021080064,AyZ,AmO,AmQ,AmP,Asi]⟩,⟨[Agr,Bb,AI,AK,BP,BN,Ll,AP,BF,PC,HO,AN,Ar,Nc,Np,K4],[1,ApK,AyV,Art,AyW,AyX,AsH,65605433219120457388681572352,Apr,AmR,AyY,AyZ,AmO,AmQ,AmP,Asi]⟩,⟨[Agr,Ll,N4,Uu,K4,BN,Aba,Ag,BF,AU,AN,Ar,Nc,Np,AP,PC],[1,Ay0,An1,Ay1,Ay2,ApL,AuO,Art,Am3,1019608454675053564780355321856,Ay3,AmO,AmQ,AmP,Ay4,AmR]⟩,⟨[Agr,AN,AgP,PC,AK,Au,BN,AI,N4,Ll,Bb,BP,Ar,Nc,Np,K4],[5,AuS,86916265631333424554501959680,Asr,1511127649844184769858615459840,93323301401462504126472585216,AyU,1756791823864022205907154354176,845597180597656552015499624448,1023221470422010669218522026817,ApL,245012265674302576612758536192,Ass,Ast,Asu,-100347206229263216602999561740]⟩]
theorem AH0:WidePrice73.allOkay73 16 AHZ=true:=by decide +kernel
@[reducible] def AH1:List FQ.C:=[⟨[Agr,Uu,AgQ,PC,N4,BN,Ll,AK,BF,AU,AP,Ar,Nc,Np,AN,K4],[1,Ay1,AuO,AmR,An1,ApL,Ay0,Art,Am3,AuP,Ay4,AmO,AmQ,AmP,Ay3,Ay2]⟩,⟨[Agr,Uu,Ag,PC,N4,BN,Ll,AK,AgT,Bb,AP,Ar,Nc,Np,AN,K4],[1,128342699124289045142360604672,Apt,AmR,206448756680116312053688958976,Am3,143968708375266104849190024973,AuT,Anm,Am3,11673132574275513671962673152,AmO,AmQ,AmP,An5,12016233535219617964990238820]⟩,⟨[Agr,Bb,PC,Ai,BN,Ll,IZ,BF,AP,Av,Bl,Ar,Nc,Np,Ah,K4],[5,36608524103207118926083875840,Asr,931628300344328949011608627200,145253856142373899619211325440,2171910007191887690004013708097,1177969735651137290321705791488,AyS,89557676151435492356310199296,323451848688536416081782789120,319558483513222579162264915968,Ass,Ast,Asu,902951198188392236928789621760,-274179737491930065712003481100]⟩,⟨[Agr,Cr,AP,Ag,Av,BN,Ll,BC,PC,A5,A2,Ar,Nc,Np,AeG,K4],[1,Aoa,Ay5,Ay6,Ay7,AuS,Ay8,Ay9,AmR,Anb,Anc,AmO,AmQ,AmP,Aza,-456301990810501457453861576604]⟩,⟨[Agr,Cr,BN,BP,Be,D6,N4,Ll,PC,Ah,Ap,Ay,Ar,Nc,Np,K4],[1,An4,Aqw,18208615403244067064432455680,159923859412962807694068707328,280310784736352031694899437568,353882462509229999951815434240,514499934646197447083251382029,AmR,142301670555874146277654384640,Anm,249987785354355921002633416704,AmO,AmQ,AmP,AnQ]⟩,⟨[Agr,AP,Ag,AdB,PC,BC,Ll,HO,T5,C9,A5,A2,Ar,Nc,Np,K4],[1,AsD,149036334712481952585341288448,An5,AmR,76594597628177500693190901760,Aoi,An5,Am3,153189195256355001386381803520,Anb,Anc,AmO,AmQ,AmP,-54180353262569578814609342364]⟩,⟨[Agr,Cr,BN,Ag,AK,Uv,PC,Ll,HO,AP,A5,A2,Ar,Nc,Np,K4],[1,An4,Auz,87675824346141945084357017600,214549705622695008887366074368,Ayq,AmR,124200241330479313002571036429,Azb,AnX,Anb,Anc,AmO,AmQ,AmP,2819773813609871932875739236]⟩,⟨[Agr,Cr,BN,PC,Ab,AS,Ll,Ag,AP,Ai,A2,Ar,Nc,Np,A6,K4],[1,An4,Arw,AmR,Azc,AuU,Ao7,Azd,AnX,AoC,Anm,AmO,AmQ,AmP,Aze,AnQ]⟩,⟨[Agr,Cs,AI,PC,BP,Ll,AK,AP,BN,A5,A2,Ar,Nc,Np,CI,K4],[1,An4,AuD,AmR,135526616332489542121111060480,Ao7,418900710990917904101141823488,327613153068272278876319907840,Auy,Anb,Anc,AmO,AmQ,AmP,Auz,AnQ]⟩,⟨[Agr,AK,PC,JM,BN,AX,Ll,AP,C9,A5,A2,Ar,Nc,Np,F3,K4],[1,346063442141907926513901600768,AmR,An4,Arw,198215963815969106654981898240,Ao7,515681195518710972477932421120,AuU,Anb,Anc,AmO,AmQ,AmP,Azf,AnQ]⟩,⟨[Agr,JN,PC,Bl,BP,Ll,AP,AX,AK,A5,A2,Ar,Nc,Np,BN,K4],[1,An4,AmR,AuA,Azg,Ao7,Azh,Azi,Azj,Anb,Anc,AmO,AmQ,AmP,AuG,AnQ]⟩,⟨[Agr,Cq,Av,AP,BN,BP,Ll,DZ,PC,A5,A2,Ar,Nc,Np,Ah,K4],[1,Am3,ApN,ApO,ApP,ApQ,ApR,An1,AmR,Anb,Anc,AmO,AmQ,AmP,ApS,AuQ]⟩,⟨[Agr,Cq,AP,PC,DZ,BN,Ll,Av,BP,A5,A2,Ar,Nc,Np,Ah,K4],[1,Am3,ApO,AmR,An1,ApP,ApR,ApN,ApQ,Anb,Anc,AmO,AmQ,AmP,ApS,AuQ]⟩,⟨[Agr,Bb,PC,Av,Ah,BN,Ll,AP,BF,AS,Be,BP,O6,Nc,Xc,OZ],[1,ApK,AmR,Azk,Azl,Azm,AsH,AuR,Apr,Azn,Azo,Azp,AmO,AmQ,AmP,AuH]⟩,⟨[Agr,Cr,BN,Ag,BC,Au,C9,Ll,PC,AP,A5,A2,O6,Nc,Xc,OZ],[1,An4,Arw,230708961427938617675934400512,82861483101999797817014697984,Azf,71516568540898336295788691456,Ao7,AmR,169617753376803045964030820352,Anb,Anc,AmO,AmQ,AmP,Aqz]⟩,⟨[Agr,Cs,Ag,PC,Bl,AS,Ll,AP,BP,A5,A2,O6,Nc,Xc,BN,OZ],[1,An4,AoB,AmR,Azq,Azr,Ao7,Azs,Azt,Anb,Anc,AmO,AmQ,AmP,AuT,Aqz]⟩,⟨[Agr,Cq,Av,AP,BN,BP,Ll,DZ,PC,A5,A2,O6,Nc,Xc,Ah,OZ],[1,Am3,ApN,ApO,ApP,ApQ,ApR,An1,AmR,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Cq,Av,PC,DZ,AP,Ll,BN,BP,A5,A2,O6,Nc,Xc,Ah,OZ],[1,Am3,ApN,AmR,An1,ApO,ApR,ApP,ApQ,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Bb,PC,Av,Ah,BN,Ll,AP,BF,AS,Be,BP,O6,Nc,Ws,O2],[1,ApK,AmR,Azk,Azl,Azm,AsH,AuR,Apr,Azn,Azo,Azp,AmO,AmQ,AmP,AuH]⟩,⟨[Agr,Cr,BN,Ag,BC,Au,C9,Ll,PC,AP,Be,A2,O6,Nc,Ws,O2],[1,An4,Arw,187371786620827699396429529088,104530070505555256956767133696,68737569542008465612221374464,49847981137342877156036255744,Ao7,AmR,234623515587469423383288127488,AsG,Anm,AmO,AmQ,AmP,Aqz]⟩,⟨[Agr,Cs,AP,PC,Bl,Ag,Ll,AS,BP,A5,A2,O6,Nc,Ws,BN,O2],[1,An4,Azs,AmR,Azq,AoB,Ao7,Azr,Azt,Anb,Anc,AmO,AmQ,AmP,AuT,Aqz]⟩,⟨[Agr,Cq,BP,AP,BN,DZ,Ll,Av,PC,A5,A2,O6,Nc,Ws,Ah,O2],[1,Am3,ApQ,ApO,ApP,An1,ApR,ApN,AmR,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Cq,Av,PC,DZ,AP,Ll,BN,BP,A5,A2,O6,Nc,Ws,Ah,O2],[1,Am3,ApN,AmR,An1,ApO,ApR,ApP,ApQ,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Be,BN,CX,Ba,Zp,Ao,AP,Af,AB,Ap,Ay,O6,Nc,Ni,Ln],[1,Apy,Arv,Aob,Ao8,Aqy,AsF,AsE,Aru,Am3,Anm,Apz,AmO,AmQ,AmP,Azu]⟩,⟨[Agr,Af,Be,Ba,BN,CX,Ao,AB,Ln,AP,Ap,Ay,Ar,Nc,Ni,Q0],[1,Aru,Apy,Ao8,Arv,Aob,AsF,Am3,Azu,AsE,Anm,Apz,AmO,AmQ,AmP,Aqy]⟩,⟨[Agr,Bb,Ba,Aa6,Ah,BN,Ln,AP,BF,AS,BP,Be,O6,Nc,Ni,Xx],[63,268825012458968015731712753664,-666406246839566768144396434809,769769564965766730947776327680,8426245337675170420200499879936,29492263049213716756466252988416,25681995670783076785457858235443,10077396905179312220246315859968,Azv,1707354779102417637331815350272,10225612943601975340335735824384,3784543933951887130690793512960,827165244179597808117673046664,537332038667998141398874230474,371741205144705231185892412542,4994203822329852289866796517220]⟩,⟨[Agr,BN,Ba,Av,Ln,Au,Ag,AP,Xx,YZ,Be,Bb,O6,Nc,Ni,BP],[1,Aqx,Ao8,198698315074399519830515048448,Azw,38218616129391778607587172352,Ax8,140932863432942758669249937408,AsA,Anm,AsG,Am3,AmO,AmQ,AmP,77189025821449067056401694720]⟩,⟨[Agr,Cr,Av,Ag,Ba,QH,BN,BC,Ln,AP,A5,A2,O6,Nc,Ni,Xx],[1,Aoa,Ay7,Ay6,Ao8,Aza,AuS,Ay9,Ay8,Ay5,Anb,Anc,AmO,AmQ,AmP,456301990810501457453861576604]⟩,⟨[Agr,AP,AK,Ba,C9,HQ,Adl,Ln,BN,Ap,Be,Ay,O6,Nc,Ni,Ag],[1,59183705654572670257364587328,46115711348251064777208451504,Ao8,85302850851013625240614458976,Am3,Ao6,-23847269862668962015651967635,-72240471016759438419479123152,Anm,157543321867773063660093582128,242846172718786688900708041104,AmO,AmQ,AmP,13263645901799200293806599360]⟩,⟨[Agr,Cr,AK,Ag,Ba,Au,TH,Ln,AP,BN,A5,A2,O6,Nc,Ni,BP],[1,An4,203270610368255521155863117424,98954919600581432815859974544,Ao8,Azb,220287982209907713437702127216,131719638166772304823573007725,226029708938453424828092519632,Ao6,Anb,Anc,AmO,AmQ,AmP,3759698418146495910500985648]⟩,⟨[Agr,Cr,Ab,Ln,Ba,AS,AP,BN,Ag,Ai,A2,O6,Nc,Ni,A6,Xx],[1,An4,Azc,Ao7,Ao8,AuU,AnX,Arw,Azd,AoC,Anm,AmO,AmQ,AmP,Aze,Aqz]⟩,⟨[Agr,Cs,Ba,Ln,Bl,BP,AP,AX,AK,A5,A2,O6,Nc,Ni,BN,Xx],[1,An4,Ao8,Ao7,AuA,Azg,Azh,Azi,Azj,Anb,Anc,AmO,AmQ,AmP,AuG,Aqz]⟩]
theorem AH2:WidePrice73.allOkay73 16 AH1=true:=by decide +kernel
@[reducible] def AH3:List FQ.C:=[⟨[Agr,Cq,Av,AP,BN,BP,DZ,Ba,Ln,A5,A2,O6,Nc,Ni,Ah,Xx],[1,Am3,ApN,ApO,ApP,ApQ,An1,Ao8,ApR,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Cq,Ba,Ln,DZ,BN,AP,Av,BP,A5,A2,O6,Nc,Ni,Ah,Xx],[1,Am3,Ao8,ApR,An1,ApP,ApO,ApN,ApQ,Anb,Anc,AmO,AmQ,AmP,ApS,AqA]⟩,⟨[Agr,Be,Bj,CX,Zj,BN,Ao,AP,Af,AB,Ap,Ay,O6,Nc,Ni,Lp],[3,355195486983632856924194783232,AmR,58415340208525646819036086272,78731922741050390739723313452,-413610827192158503743230869504,196285615939245148066779709440,630952881861274115396744429568,79454935522193854428707536896,AuN,Asw,376235082297301064533866233856,Arn,Aro,Arp,-454742760937805885744409626258]⟩,⟨[Agr,AB,Bj,Be,CX,BN,AS,Ao,AP,Lp,Ap,Ay,Ar,O7,Ni,AgU],[21,245017880146369995271779336192,Azx,1850728924707879163039703187456,Azy,-2577456048256334108487785938944,397274677610969272143537684480,1453454247096909890896165502976,4098850430940143390062380859392,-2547559842387090364781207088638,365048315651600383128908230656,Azy,275721748059865936039224348888,179110679555999380466291410158,123913735048235077061964137514,431941055904061953535001888820]⟩,⟨[Agr,XB,Lp,Av,Ag,AP,BN,Bb,Be,PC,AS,BP,A2,O6,Nc,Ni],[1,AsA,Azw,Azv,397699466703178317775393660928,179151479562334537276837109760,63572984967713582940128133120,Am3,AsG,AmR,76437232258783557215174344704,38970409692057288448814522368,Anm,AmO,AmQ,AmP]⟩,⟨[Agr,Be,BN,Bb,AS,OH,BP,AP,Ap,AB,An,Ay,O6,Nc,Ni,OG],[7,603847261735038867525432393328,-240777873752035990947236286460,11429582354972413468493418846,377932862011704952569157312612,Azx,117213268542676821036567562674,1479883000598550210665093555440,121682771883866794376302743552,70243044360484251622099693218,17504669957716118109800245284,203055235013389088019288243024,91907249353288645346408116296,59703559851999793488763803386,41304578349411692353988045838,31927977941100221372665935732]⟩,⟨[Af7,Aa,AQ,Ak,Ad,AA,Bn,An,AB,Ap,Av,Aq,Ar,As,At,Au],[1,Azz,AnF,Anp,AnF,Am4,Am5,AsI,Anq,AnK,AzA,AmS,AmT,AmX,AmU,AmV]⟩,⟨[Af7,Aa,AQ,Ak,Ad,AA,Bn,An,AB,Ap,Av,Ar,As,At,Aga,MJ],[1,Azz,AnF,Anp,AnF,Am4,Am5,AsI,Anq,AnK,AzA,AmT,AmX,AmU,AmV,AmS]⟩,⟨[Af7,Af,AL,Av,AA,Bn,NY,Az,AB,A5,A2,Aq,O6,O7,Gt,Af8,Ag1],[1,AAi,AAj,AAk,Am4,AAl,AAm,AAn,Anq,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AAo]⟩,⟨[Af7,AK,Ae,NY,An,AA,Bn,BT,AB,A5,A2,Aq,O6,O7,Gt,Af8,Ag1],[1,AAp,Anp,Aop,AAq,Am4,Am5,Anp,Anq,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AsU]⟩,⟨[Af7,Bi,Ab,A2,An,AA,Ao,Af,AB,Ae,Aq,O6,O7,Gt,Af8,A5,OD],[1,Apa,AAR,AnF,AAS,Am4,AAT,AAU,Anq,AqF,AmS,AmT,AmX,AmU,AmV,AnR,Arz]⟩,⟨[Af7,Dg,NY,AA,Bn,An,A2,AB,A5,AK,Aq,O6,O7,Gt,Af8,Ag1],[1,Anp,AqF,Am4,Am5,AAV,AnF,Anq,AnR,AoJ,AmS,AmT,AmX,AmU,AmV,AAW]⟩,⟨[Af7,A2,Ab,An,AA,Bn,A0,G5,AB,A5,Ae,Aq,O6,O7,Gt,Af8,OD],[1,AnF,AAX,AAY,Am4,Am5,Anp,Aop,Anq,AnR,AqF,AmS,AmT,AmX,AmU,AmV,Arz]⟩,⟨[Af7,AZ,AN,NY,AK,AA,Bn,An,AB,Af,Aq,O6,O7,Gt,Af8,AP,Ag1],[3,AnA,AqG,Apb,Aqc,AnH,Aoh,AqH,Anr,Anp,Ani,Anj,Ann,Ank,Anl,ApY,AAZ]⟩,⟨[Af7,Y0,AP,NY,AO,AA,Bn,MH,AB,AK,Aq,O6,O7,Gt,Af8,An,Ag1],[1,AnK,Anp,Aop,AoN,Am4,Am5,Anp,Anq,AoJ,AmS,AmT,AmX,AmU,AmV,AsI,AsU]⟩,⟨[Af7,MJ,Af,AL,Av,AA,Bn,NY,Az,AB,A5,A2,O6,Nc,Gt,Aga,Ag1],[1,AmS,AAi,AAj,AAk,Am4,AAl,AAm,AAn,Anq,AnR,AnF,AmT,AmX,AmU,AmV,AAo]⟩,⟨[Af7,MJ,Ae,NY,An,AA,Bn,BT,AB,A5,A2,AK,O6,Nc,Gt,Aga,Ag1],[1,AmS,Anp,Aop,AAq,Am4,Am5,Anp,Anq,AnR,AnF,AAp,AmT,AmX,AmU,AmV,AsU]⟩,⟨[Af7,MJ,Ab,A2,An,AA,Ao,Af,AB,Ae,Bi,O6,Nc,Gt,Aga,A5,OD],[1,AmS,AAR,AnF,AAS,Am4,AAT,AAU,Anq,AqF,Apa,AmT,AmX,AmU,AmV,AnR,Arz]⟩,⟨[Af7,MJ,NY,AA,Bn,An,A2,AB,A5,AK,Dg,O6,Nc,Gt,Aga,Ag1],[1,AmS,AqF,Am4,Am5,AAV,AnF,Anq,AnR,AoJ,Anp,AmT,AmX,AmU,AmV,AAW]⟩,⟨[Af7,MJ,A2,Ab,An,AA,Bn,A0,G5,AB,A5,Ae,O6,Nc,Gt,Aga,OD],[1,AmS,AnF,AAX,AAY,Am4,Am5,Anp,Aop,Anq,AnR,AqF,AmT,AmX,AmU,AmV,Arz]⟩,⟨[Af7,MJ,AN,NY,AK,AA,Bn,An,AB,Af,AZ,O6,Nc,Gt,Aga,AP,Ag1],[3,Ani,AqG,Apb,Aqc,AnH,Aoh,AqH,Anr,Anp,AnA,Anj,Ann,Ank,Anl,ApY,AAZ]⟩,⟨[Af7,MJ,AP,NY,AO,AA,Bn,MH,AB,AK,Y0,O6,Nc,Gt,Aga,An,Ag1],[1,AmS,Anp,Aop,AoN,Am4,Am5,Anp,Anq,AoJ,AnK,AmT,AmX,AmU,AmV,AsI,AsU]⟩,⟨[Af7,Ae,Am,AA,Bn,An,AM,AB,Ai,A2,Aq,O6,Nc,Gt,Ag2,AP,Ze],[1,9193662253137421834118880765409280,Aop,Am4,Am5,6448099331652693153843610344272896,Anp,Anq,2304930669866018423123976622951424,AnK,AmS,AmT,AmX,AmU,AmV,583961213908308591070044695830528,Arz]⟩,⟨[Ah1,Aa,AQ,Ak,Ad,Aq,An,Ar,Ap,Av,As,At,Au,Aco],[1,-221902214951127286386605159169664068267676904,Ape,As2,Ape,An3,637827638710730812159338457689980685393613472,AnS,Ans,226933361381252832024648242213822066302362920,Ane,Anf,Ang,Am6]⟩,⟨[Agh,An,Aa,Ak,Ad,AA,AB,Ap,Ay,Aq,Ar,As,At,Au],[1,Aq2,ADL,AnT,AoT,Am2,Am7,Ant,AoT,AmW,AmY,AmZ,Am0,Am1]⟩,⟨[Agh,An,Aa,Ak,Ad,AA,AB,Ap,Ay,Ar,As,At,NC,MX],[1,Aq2,ADL,AnT,AoT,Am2,Am7,Ant,AoT,AmY,AmZ,Am0,Am1,AmW]⟩,⟨[Agh,A5,AdT,Gp,AK,AA,A3,Am,An,AB,A2,Aq,GC,Jw,Gt,Nt],[1,An8,AtL,AoE,Aok,Am2,AnT,AtM,AtN,Am7,AnV,AmW,AmY,AmZ,Am0,Am1]⟩,⟨[Agh,AK,Gp,AdT,AA,A5,An,AB,AM,A2,Aq,GC,Jw,Gt,Nt,Am],[1,Aok,AoE,AtL,Am2,AEH,AtN,Am7,AnT,AEI,AmW,AmY,AmZ,Am0,Am1,AtM]⟩,⟨[Agh,AL,Af,Ae,Ul,Av,AA,Ao,AB,A5,A2,Aq,GC,Jw,Gt,Nt,Ri],[3,AEJ,AtO,Atu,AEK,AEL,AnI,AtO,Aoq,An6,AnU,Anz,AnB,AnC,Anu,AnD,AEM]⟩,⟨[Agh,AK,Ae,Gp,An,AA,BT,AB,A5,A2,Aq,GC,Jw,Gt,Nt,Ri],[1,Aq6,AnT,AoT,AEN,Am2,AnT,Am7,An8,AnV,AmW,AmY,AmZ,Am0,Am1,AtP]⟩,⟨[Agh,Ci,AN,Gp,AK,AA,Ao,Af,An,AB,Aq,GC,Jw,Gt,Nt,AP,Ri],[1,Ant,AnL,AtT,AtU,Am2,Aod,Aod,Aq2,Am7,AmW,AmY,AmZ,Am0,Am1,AE6,AE7]⟩,⟨[Agh,Y0,AP,Gp,AO,AA,MH,AB,AK,Aq,GC,Jw,Gt,Nt,An,Ri],[1,Ant,AnT,AoT,AnL,Am2,AnT,Am7,Aok,AmW,AmY,AmZ,Am0,Am1,Aq2,AtP]⟩]
theorem AH4:WidePrice73.allOkay73 16 AH3=true:=by decide +kernel
@[reducible] def AH5:List FQ.C:=[⟨[Agh,Bi,Ae,A2,An,AA,Ao,Af,AB,Ab,Aq,GC,Jw,Gt,Nt,Ai,Zu],[1,AFc,AoE,Ant,AFd,Am2,AtV,AtV,Am7,AFe,AmW,AmY,AmZ,Am0,Am1,AnL,ArT]⟩,⟨[Agh,A2,XX,An,AA,Dg,Ab,AB,Ai,Aq,GC,Jw,Gt,Nt,Ri],[1,Ant,AoE,Aqq,Am2,AnT,AFf,Am7,AnL,AmW,AmY,AmZ,Am0,Am1,AFg]⟩,⟨[Agh,MX,A5,AdT,Gp,AK,AA,A3,Am,An,AB,A2,GC,Gc,Gt,NC],[1,AmW,An8,AtL,AoE,Aok,Am2,AnT,AtM,AtN,Am7,AnV,AmY,AmZ,Am0,Am1]⟩,⟨[Agh,MX,AK,Gp,AdT,AA,A5,An,AB,AM,A2,GC,Gc,Gt,NC,Am],[1,AmW,Aok,AoE,AtL,Am2,AEH,AtN,Am7,AnT,AEI,AmY,AmZ,Am0,Am1,AtM]⟩,⟨[Agh,MX,Af,Ae,Ul,Av,AA,Ao,AB,A5,A2,AL,GC,Gc,Gt,NC,Ri],[3,Anz,AtO,Atu,AEK,AEL,AnI,AtO,Aoq,An6,AnU,AEJ,AnB,AnC,Anu,AnD,AEM]⟩,⟨[Agh,MX,Ae,Gp,An,AA,BT,AB,A5,A2,AK,GC,Gc,Gt,NC,Ri],[1,AmW,AnT,AoT,AEN,Am2,AnT,Am7,An8,AnV,Aq6,AmY,AmZ,Am0,Am1,AtP]⟩,⟨[Agh,MX,AN,Gp,AK,AA,Ao,Af,An,AB,Ci,GC,Gc,Gt,NC,AP,Ri],[1,AmW,AnL,AtT,AtU,Am2,Aod,Aod,Aq2,Am7,Ant,AmY,AmZ,Am0,Am1,AE6,AE7]⟩,⟨[Agh,MX,AP,Gp,AO,AA,MH,AB,AK,Y0,GC,Gc,Gt,NC,An,Ri],[1,AmW,AnT,AoT,AnL,Am2,AnT,Am7,Aok,Ant,AmY,AmZ,Am0,Am1,Aq2,AtP]⟩,⟨[Agh,MX,Ae,A2,An,AA,Ao,Af,AB,Ab,Bi,GC,Gc,Gt,NC,Ai,Zu],[1,AmW,AoE,Ant,AFd,Am2,AtV,AtV,Am7,AFe,AFc,AmY,AmZ,Am0,Am1,AnL,ArT]⟩,⟨[Agh,MX,A2,XX,An,AA,Dg,Ab,AB,Ai,GC,Gc,Gt,NC,Ri],[1,AmW,Ant,AoE,Aqq,Am2,AnT,AFf,Am7,AnL,AmY,AmZ,Am0,Am1,AFg]⟩,⟨[Agh,Ae,Am,AA,An,A0,AB,Ai,A2,Aq,GC,Gc,Gt,AlE,AM,Ox],[1,AoE,AoT,Am2,Aqq,530085860626343118535068019676899949546495179776,Am7,1072426625751906905421532150797206012610126592000,Ant,AmW,AmY,AmZ,Am0,Am1,132765721471570392430153840105253228768298494976,ArT]⟩,⟨[Aml,Fb,Bb,AP,A3,Ah,AA,Bn,Be,Av,U8,AM,A2,DV,DN,UC,Zm],[1,Apn,Ano,AGY,84285631011930852045335169586744556800,AGZ,Apo,Anh,Ano,AG0,Aud,AxO,AnZ,Am8,Am9,Ana,AxN]⟩,⟨[Aml,A5,Bm,Ah,Bb,A3,AA,Bn,Av,AP,ZZ,Be,A2,DV,DN,UC,EK],[1,39112425692811174769448697534071451008,Aud,AGZ,Ano,Aue,AnJ,Anh,AG0,AGY,1300290794544077643420663198418179287,Ano,47464093266561475420571899393909492736,Am8,Am9,Ana,113517049006804003561298012302685571198]⟩,⟨[Aml,AeD,Ag,A3,AM,Ah,AA,Bn,Av,Bb,Fb,Be,A2,DV,DN,UC,Zm],[1,AGG,915777799496009643408681353011900801024,329982113803543195398883825272864283904,11216719715182619533384125335564794624,290942734765896017428132998308995497984,Apo,Anh,998963799890068785177997444043133069312,An7,Apn,An7,AnZ,Am8,Am9,Ana,AxN]⟩,⟨[Aml,Av,Fb,Az,A5,Ah,AA,Bn,Bb,Be,X5,A3,A2,DV,DN,UC,EB],[4,280559746788794535863041376132034405226,260685208457474439146949494603424194056,90441200097854259072826748517272924642,246169767594786056473820550827140174835,1208732604603992811032850677410367209588,1075521780250693358142647822727089263304,24632700666108659618806407782154166272,AG4,AG4,232548785966113772927687104858938027872,355079185485983306525051320236539201616,217162479751671532194121524742419735971,26251307615779885568862866569650324928,15709501038377665593331566748737213572,12061274986580211121278147564290139292,2600581589088155286841326396836358574]⟩,⟨[Aml,AG,BV,Ah,Af,Au,AA,Ao,Az,An,AB,Be,A2,DV,DN,UC,EK],[15,59637171294993124177055437730296038759,1023596500556177444796803851825287235584,Ar8,Ar9,Apq,ApH,Asa,Asb,Apq,Aqr,Asc,Aqs,ApI,Ap7,ApJ,Auf]⟩,⟨[Aml,Ah,Bm,CV,Au,Bb,AA,Bn,Av,AP,AB,Be,DV,DN,UC,AM,EK],[9,2829681234835025489264881241683760822025,757287111441689964903015361647882834372,AGT,7146892622265827246348399032774461259,41079546969350744667112916435602089807,Axp,AGU,763401955005805289863426836739146584909,400518399802383823637438097314772048762,5000717996603902511460434933912469873,54811823281460669048572522052422732868,Axq,Axr,Axs,798928167343462439681365470532213203636,928032503854062441725394360438061232118]⟩,⟨[Aml,Az,BV,Af,AG,Ah,AZ,AA,Ao,Be,AB,Ay,DV,DN,UC,EK],[5,AxP,Ao0,Ap4,19879057098331041392351812576765346253,Ao0,AoL,AoA,Arf,Ao0,An7,Ara,Aom,Aon,Aoo,Arg]⟩,⟨[Aml,Af,Ed,Ah,Az,AA,Ao,Be,BV,AB,Ap,Ay,DV,DN,Nb,EK],[5,Ap4,Ap8,Ao0,AxP,AoA,Arf,Ao0,Ao0,An7,AoL,Ara,Aom,Aon,Aoo,Arg]⟩,⟨[Aml,AT,Bb,Ah,Az,Ex,AA,Bn,A2,Fb,Be,An,DV,DN,Gg,AO,Jr],[1,Aue,Ano,AG6,AG7,Aud,Apo,Anh,AnZ,Apn,Ano,AG8,Am8,Am9,Ana,AxO,AG9]⟩,⟨[Aml,AT,Bb,Ah,Az,Ex,AA,Bn,Be,Fb,An,A2,DV,DN,Nb,AO,E3],[1,Aue,Ano,AG6,AG7,Aud,Apo,Anh,Ano,Apn,AG8,AnZ,Am8,Am9,Ana,AxO,AG9]⟩,⟨[Aml,Af,Ac,Az,Co,AA,Bn,An,Ah,AB,A2,AcP,DW,W3,Abh,AO,EK],[1,Apk,Ar0,Asd,AxS,AnJ,Aoy,Ar2,Aqt,Ano,AnZ,50303645349175997763162275125658931856,Am9,Ana,Am8,Aol,Aug]⟩,⟨[Aml,Af,Ac,Az,Co,AA,Bn,An,Ah,AB,A2,Yt,AcR,EK,Abk,AO,I7],[1,Apk,Ar0,Asd,AxS,AnJ,Aoy,Ar2,Aqt,Ano,AnZ,Ana,52939096993526552757045100080887209695,Aug,Am9,Aol,Am8]⟩,⟨[Aml,Af,Ac,Az,AcU,AA,Bn,An,Ah,AB,A2,EK,Co,Abk,Abh,AO,Aab],[1,Apk,Ar0,Asd,46376270089581581364829383438474628463,AnJ,Aoy,Ar2,Aqt,Ano,AnZ,Aug,AxS,Am9,Am8,Aol,Ana]⟩,⟨[Aml,A3,Ac,Az,Co,Ah,Bn,An,Fb,AB,Ax,A2,UQ,A1,Abk,Abh,EV],[1,Anh,AGk,27345890668692700098055032920750512128,19536158403474546131507219002814489094,App,Anh,142957855109427698306593540131192873588,AnJ,Ano,25119460492167650059369821964690819700,AnZ,Ana,An9,Am9,Am8,347025078676571524061690831693030272202]⟩,⟨[Aml,Aj,Av,A2,Be,Ah,Af,AA,Ao,Au,EK,BN,AB,Ar,DN,Xo,Ef],[3,486957282998669084015122197830172010496,1253737976588270228323257096060711611136,AoG,Aol,AG3,269180855069739961497204071199293161472,Aoe,250706329570158466783099265362677536768,207133872407737023722109497429804420352,408707607078832782164558298909615552890,-302110756710969305762385209931091849216,At7,AnN,AnO,AnP,136456759578537916661311359131746423258]⟩,⟨[Aml,Ab0,AB,Ap,Be,Ag,AA,Ao,Eg,CX,EK,BN,Ay,DV,DN,EP,Amt],[5,Auj,An7,AoL,Ase,Ara,AoA,Ase,Ap8,Ap4,Arg,Auk,Arf,Aom,Aon,Aoo,Auj]⟩,⟨[Aml,Ao,BN,Af,Az,AA,Ah,AB,EK,Be,Ap,Ay,Ar,DW,Gf,Eh],[5,Arf,Auk,Ap4,AxP,AoA,Ao0,An7,Arg,Ao0,AoL,Ara,Aom,Aon,Aoo,Ap8]⟩,⟨[Aml,Ew,BN,Ag,Ki,Be,AA,Ao,CX,EK,AB,Ap,Ay,DV,As,EQ,Ei],[5,Auj,Auk,Ara,Auj,Ase,AoA,Ase,Ap4,Arg,An7,AoL,Arf,Aom,Aon,Aoo,Ap8]⟩,⟨[Aml,BN,BU,AB,Ao,Ai,Ag,AA,Af,BD,AZ,Av,DV,As,EQ,EK,Ei],[5,Auk,1315113399516063982962512346268773099520,An7,Arf,558401097253664416712610581104817561600,Ao0,AoA,Ap4,Ao0,AoL,Ase,Aom,Aon,Aoo,Arg,Ap8]⟩,⟨[Aml,AB,AW,An,Az,BN,HX,AA,Ai,BF,Be,Bn,DV,As,EQ,EK,Ei],[1,Arb,App,100220010885003607813478422318056500736,273462264370400672406406471578552172064,-34960940790990690043453053460886651840,166394129563772364715002683303995819328,AnJ,190276263976341530637090380547319903776,Ar3,45400525258178565857357055785684204000,Anh,Am8,Am9,Ana,4750579467612770300168733270917255166,21341474137789984855179107353770464686]⟩,⟨[Aml,Ag,Au,EK,AS,Kh,AA,Bn,Bb,BF,BP,Av,Be,Ar,DN,Gg,Ej],[15,4158764263273599595483040377295956019424,1190615839550547598509419373399428194624,936545020201842966277939816827795238242,2600794765829557540855399409942597245440,4632904014721839149431026759267271550208,ApH,At9,52441411186486035065179580191329977760,31318753401563627441712006974392656480,478528637979343028269750105397658991488,11480796740655813970061497029928125424544,AHc,ApI,Ap7,ApJ,-408738696170268664983932612466087307710]⟩]
theorem AH6:WidePrice73.allOkay73 16 AH5=true:=by decide +kernel
@[reducible] def AH7:List FQ.C:=[⟨[Aml,Av,Fb,Py,Adt,Ah,BN,Em,Bn,IW,BF,BP,AN,Ar,DN,Gg,Ej],[1,418513740843253052165670187761367988224,AnJ,Aul,608944278103489474585533281471496325120,654190530077773148660117624094372096000,950143111622215289517801232079925403648,401775035835714481257046237778499124046,Anh,AnE,Ano,307407685586510689560723567674894841856,Aum,Am8,Am9,Ana,-207454068570016165013407937300989223266]⟩,⟨[Aml,Py,Ej,IW,BN,AA,Bn,Uc,BF,Az,Ah,AN,Ar,DN,Gg,An,Fb],[1,Aul,AHd,AnE,An7,AHe,Anh,AHf,Ano,AHg,App,Aum,Am8,Am9,Ana,AHh,AHi]⟩,⟨[Aml,Fb,Av,IW,BP,Em,Bn,Ah,BF,Adt,AN,Bb,Ar,DN,Gg,BN,Ej],[1,AnJ,301394589193434240520102458667397704560,Aum,176304157620295601897774617196569897456,111599227270491753896385894053139913774,Anh,537071378427954337014549895000401812336,Ar3,369461833685203247787879865264422760016,AxT,Arb,Am8,Am9,Ana,542848151407173750511573159260595909712,-119614704832652056279232140480511510518]⟩,⟨[Aml,Uc,Aa5,Fb,An,IW,Az,AA,Bn,BN,BF,AN,Ar,DN,Gg,Ah,Ej],[1,AHf,Aul,AHi,AHh,AnE,AHg,AHe,Anh,An7,Ano,Aum,Am8,Am9,Ana,App,AHd]⟩,⟨[Aml,An,AN,Fb,Uc,Az,Ou,AA,Bn,BN,Bb,IW,Ar,DN,Gg,Ah,Ej],[1,62572449085884127313538156190510663680,Aol,76339324059441898120989585272952399746,AGA,133442099146888939273451043330665848832,AnZ,257712423117600051201409744059675964594,Anh,Ano,Ano,100512197505659595008269904598867161088,Am8,Am9,Ana,App,6349662702256919655756421022037381278]⟩,⟨[Aml,BN,Fb,BD,Ah,AbY,AA,Bn,AcI,BF,BP,Av,Ar,DN,Gg,Ai,Ej],[1,Ao0,126882504909266955993912285639631163266,152236069525872368646383320367874081280,197482321500156042720967662990749852160,248632029326378295621505582625266406400,207169242267774993328487043692997201074,Anh,Aul,Ano,155171616060638320914340247307020760576,17645641991002387897781284768227500544,Am8,Am9,Ana,AnE,AxU]⟩,⟨[Aml,Fb,AbY,AW,Ah,Av,Be,AA,Bn,BP,Bb,BN,Ar,DN,Gg,AmJ,Ej],[1,45914345807485615570583751379432616834,12707565736705079560427612108480986624,58149425412814128510524158840058709248,297296517634248557208346804363235991296,118229610020910797998248126383905957376,56609881621182337284348758353674073856,288137401369556333751815577953195747506,Anh,41397392495204196009145841406914182400,Ano,Aue,Am8,Am9,Ana,AnZ,-10545911263850643030015770444729737058]⟩,⟨[Aml,Bb,Fb,Ai,Bl,BN,AA,Bn,Av,BF,Ah,Az,Ar,DN,Gg,XP,Ej],[5,17480470395495345021726526730443325920,1103015852737446728737955890264290145418,AHc,159450639175683557905443986325286932352,69678392731434724091246538354431086720,567242883147763017874040756398851676282,Apm,113669030122940622234683524871716762720,10439584467187875813904002324797552160,838047723713755446133350148679895261600,1444140297851588903166858199315125109856,Aom,Aon,Aoo,578494950966478526435561490721242320512,-136246232056756221661310870822029102570]⟩,⟨[Aml,Be,C9,Kh,Au,BN,AA,Bn,EK,HQ,Ag,Ap,Av,Ar,DN,Gg,Ej],[3,Ap5,1161057749061000029233283368097385646080,3111183537831638448244074143956035151872,2191960753171685680409939814137192155136,-1142583223561418534519178562260770021376,Aoe,AnM,2089652540779731239678145003568971897210,At7,2322115498122000058466566736194771292160,AoG,2887823098930172681559029911514108127232,AnN,AnO,AnP,1866332043667935912709323532099842522]⟩,⟨[Aml,Cr,Ah,Av,KL,BN,Em,Bn,BC,Fb,A5,A2,Ar,DN,Gg,IW,Ej],[31,187351449676972839967512292737359066112,7868760886432859278635516294969080776704,562780420162736287307645768645953435648,Asf,4779237957005492055210682148589824047104,1223182117068110584815843671044706303602,190903430162342112045749660311694788608,2905723460235763655535559221216233385984,10355604162488300428994379209311479294540,1472141706700100371624273543769955147392,1731043401486359691809092801424934440960,203447634022294113158687215914790018192,121748633047426908348319642302713405183,93474881145996636189905643623248579513,2620781269669026239803498969318920945664,-1854229065651826395243793250875225621726]⟩,⟨[Aml,BN,Az,An,IW,AA,Bn,Fb,HR,Ah,A5,A2,Ar,DN,Gg,BC,Ej],[1,AHj,AHb,App,114759307033996465794872917193732783104,262722269896146174630960353736233774258,Anh,71329477280895774691438975596394590082,Ano,App,An9,AnE,Am8,Am9,Ana,AHj,622110681222645304236441177366614174]⟩,⟨[Aml,Cs,Fb,BP,AA,Bn,AP,AX,AK,A5,A2,Ar,DN,Gg,BN,Ej],[3,Are,Asg,Asf,Ash,AnM,276695625237559146641529985714129875968,310773855266769532381862116714909295616,1185324552146429146878987600045366887424,Aoz,An0,AnN,AnO,AnP,521035513027879469755454328830951430144,ApG]⟩,⟨[Aml,Cq,Av,Az,BN,BP,AA,Bn,DZ,Fb,A5,A2,Ar,DN,Gg,Ah,Ej],[1,Ano,Arh,Ao1,Ari,Ao1,Arj,Anh,AnE,Ark,An9,AnE,Am8,Am9,Ana,Arl,AxU]⟩,⟨[Aml,Cq,Az,Fb,DZ,BN,AA,Bn,Av,BP,A5,A2,Ar,DN,Gg,Ah,Ej],[1,Ano,Ao1,Ark,AnE,Ari,Arj,Anh,Arh,Ao1,An9,AnE,Am8,Am9,Ana,Arl,AxU]⟩,⟨[Aml,Bb,Fb,Az,Ah,BN,AA,Bn,Av,BF,AS,Be,BP,DV,DN,NG,E3],[3,AHk,AHl,AHm,AHn,AHo,AHp,AnM,AHq,AxA,AHr,AxT,AHs,AnN,AnO,AnP,AHt]⟩,⟨[Aml,Cr,BN,Av,BC,Az,AA,Bn,Fb,Ah,A5,A2,DV,DN,NG,AS,E3],[3,Are,Aq9,652755119592796846816178883758146181120,AxV,Asf,Ash,AnM,Asg,553391250475118293283059971428259751936,Aoz,An0,AnN,AnO,AnP,Asf,Aun]⟩,⟨[Aml,Cs,An,Fb,Bl,AS,AA,Bn,Ah,BP,A5,A2,DV,DN,NG,BN,E3],[3,Are,AxV,Asg,Auo,Auo,Ash,AnM,AHu,AHv,Aoz,An0,AnN,AnO,AnP,AHw,Aun]⟩,⟨[Aml,Cq,Av,Az,BN,BP,AA,Bn,DZ,Fb,A5,A2,DV,DN,NG,Ah,E3],[1,Ano,Arh,Ao1,Ari,Ao1,Arj,Anh,AnE,Ark,An9,AnE,Am8,Am9,Ana,Arl,Aup]⟩,⟨[Aml,Cq,Av,Fb,DZ,Az,AA,Bn,BN,BP,A5,A2,DV,DN,NG,Ah,E3],[1,Ano,Arh,Ark,AnE,Ao1,Arj,Anh,Ari,Ao1,An9,AnE,Am8,Am9,Ana,Arl,Aup]⟩,⟨[Aml,Bb,Fb,Az,Ah,BN,AA,Bn,Av,BF,AS,Be,BP,DV,DN,Nb,E4],[3,AHk,AHl,AHm,AHn,AHo,AHp,AnM,AHq,AxA,AHr,AxT,AHs,AnN,AnO,AnP,AHt]⟩,⟨[Aml,Cr,BN,Ah,BC,Az,AA,Bn,Fb,Av,AS,Be,A2,DV,DN,Nb,E4],[3,Are,Aq9,458414366171886011242784258926972323072,129055114332442667780607843502066848512,Asf,Ash,AnM,Asg,272847582379867718655076033752996465664,106621674902077428713839592830937259264,Aol,AoG,AnN,AnO,AnP,Aun]⟩,⟨[Aml,Cs,Ah,Fb,Bl,An,AA,Bn,AS,BP,A5,A2,DV,DN,Nb,BN,E4],[3,Are,AHu,Asg,Auo,AxV,Ash,AnM,Auo,AHv,Aoz,An0,AnN,AnO,AnP,AHw,Aun]⟩,⟨[Aml,Cq,BP,Az,BN,DZ,AA,Bn,Av,Fb,A5,A2,DV,DN,Nb,Ah,E4],[1,Ano,Ao1,Ao1,Ari,AnE,Arj,Anh,Arh,Ark,An9,AnE,Am8,Am9,Ana,Arl,Aup]⟩,⟨[Aml,Cq,Av,Fb,DZ,Az,AA,Bn,BN,BP,A5,A2,DV,DN,Nb,Ah,E4],[1,Ano,Arh,Ark,AnE,Ao1,Arj,Anh,Ari,Ao1,An9,AnE,Am8,Am9,Ana,Arl,Aup]⟩,⟨[Aml,An,BN,Az,Ba,Au,BP,Bn,Ah,Bb,AB,Be,A2,DV,DN,Gf,En],[3,AxW,AxX,AxY,-1002155241531125847967197987997885093020,AxZ,Ap8,AnM,Ax0,Ax1,Ax2,Aol,AoG,AnN,AnO,AnP,-1007731652856869130614843836758301062198]⟩,⟨[Aml,An,Bj,Az,Au,BP,BN,Bn,Ah,Bb,AB,Be,A2,DV,DN,Gf,Eo],[3,AxW,AnJ,AxY,AxZ,Ap8,AxX,AnM,Ax0,Ax1,Ax2,Aol,AoG,AnN,AnO,AnP,-673679905679827181292444507425672697858]⟩,⟨[Aml,An,BN,Az,Au,E1,BP,Bn,Ah,Bb,AB,Be,A2,DV,DN,Gf,Gx],[3,AxW,AxX,AxY,AxZ,Aoe,Ap8,AnM,Ax0,Ax1,Ax2,Aol,AoG,AnN,AnO,AnP,5576411325743282647645848760415969178]⟩]
theorem AH8:WidePrice73.allOkay73 16 AH7=true:=by decide +kernel
@[reducible] def AH9:List FQ.C:=[⟨[Af7,Ae,Av,Af,Mi,AA,Bn,Ie,BS,A5,A2,Aq,O6,O7,Gt,Af8,AP,OD],[3,AAr,AAs,AAt,AAu,AnH,AAv,AsV,Anr,AoH,AoI,Ani,Anj,Ann,Ank,Anl,AAw,AsW]⟩,⟨[Af7,MJ,Av,Af,Mi,AA,Bn,Ie,BS,A5,A2,Ae,O6,Nc,Gt,Aga,AP,OD],[3,Ani,AAs,AAt,AAu,AnH,AAv,AsV,Anr,AoH,AoI,AAr,Anj,Ann,Ank,Anl,AAw,AsW]⟩,⟨[Agh,Mw,Az,Av,AA,Ag,GY,A5,A2,Aq,GC,Gc,Ns,Nt,Ak,KO],[1,Ao3,ADY,ADW,Am2,Aqo,Aoc,An8,AnV,AmW,AmY,AmZ,Am0,Am1,ADX,Apg]⟩,⟨[Agh,Ae,Av,Af,Mi,AA,Ao,Ie,BS,A5,A2,Aq,GC,Jw,Gt,Nt,Ag,Zu],[3,AEO,AEP,ArR,AEQ,AnI,ArR,ArS,Aoq,An6,AnU,Anz,AnB,AnC,Anu,AnD,AER,AtQ]⟩,⟨[Agh,MX,Av,Af,Mi,AA,Ao,Ie,BS,A5,A2,Ae,GC,Gc,Gt,NC,Ag,Zu],[3,Anz,AEP,ArR,AEQ,AnI,ArR,ArS,Aoq,An6,AnU,AEO,AnB,AnC,Anu,AnD,AER,AtQ]⟩,⟨[Agr,Ac,An,Af,Au,Cj,AA,Ao,AP,Be,AB,Ap,Ay,Qf,O7,W1,Abm,MJ],[1,AsB,Aob,Aoa,Aob,AsC,AmR,Aoa,AnX,Apy,Am3,Anm,Apz,21337961882210068833877603464,AmQ,AmP,AmO,ApA]⟩,⟨[Agr,Ac,An,Af,Au,Cj,AA,Ao,AP,Be,AB,Ap,Ay,Yd,Qi,MJ,Abr,Yb],[1,AsB,Aob,Aoa,Aob,AsC,AmR,Aoa,AnX,Apy,Am3,Anm,Apz,AmP,25938488953822761956398219594,ApA,AmQ,AmO]⟩,⟨[Agr,Ac,An,Af,Au,Ql,AA,Ao,AP,Be,AB,Ap,Ay,MJ,Cj,Abr,Abm,Z9],[1,AsB,Aob,Aoa,Aob,12808881903352955478339917266,AmR,Aoa,AnX,Apy,Am3,Anm,Apz,ApA,AsC,AmQ,AmO,AmP]⟩,⟨[Agr,Ac,An,Af,AF,Cj,AA,Ao,AP,Be,AB,Ap,Ay,AQ,MJ,Abr,Abm,Z9],[3,212456635737377919132173915680,212121923048761112559115093464,AyR,150116676542678553287240798588,64976061087980759500787965578,Asv,AyR,583307260545419205936222969108,259904244351923038003151862312,AuN,Asw,90361354402171607770737471096,106060961524380556279557546732,126173841389412199719985058388,Aro,Arn,Arp]⟩,⟨[Agr,Ac,An,Af,Au,Cj,Be,Ao,AP,PC,AB,Ap,Ay,UO,O7,Abr,Abm,Ob],[1,AsB,Aob,Aoa,Aob,AsC,Apy,Aoa,AnX,AmR,Am3,Anm,Apz,AmP,4893080246394912673369245236,3635999732462200682168440962,AmO,155106879290589087672180967667]⟩,⟨[Af7,AR,Ax,Ad,Bf,AA,Bn,Ak,C8,AgV,Av,Abb,Aq,O6,Nc,Np,Af8,KM],[1,13377370319480389340377737224633344,247595981435278659498045247443968,251674199381504534778902700443648,Aof,Am4,Am5,8028660678835583108723786445199360,Anq,AuV,AzB,AqB,AmS,AmT,AmX,AmU,AmV,-3827817794945525952566465849190748]⟩,⟨[Af7,BS,AR,Av,Ad,AA,Bn,Bf,C8,AgW,Ak,Aq,O6,Nc,Np,Af8,Ay,KM],[1,Arx,1051019294176142997776372160081792,7310048825646812139932304102820352,3502003794366520508211135485080576,Am4,Am5,AuW,AqC,AzC,5529014487238001463775100544860672,AmS,AmT,AmX,AmU,AmV,3873267278114011797172051474230016,-872001894107503284162499992266428]⟩,⟨[Af7,Ay,Az,Av,Ag,AA,Bn,Bh,KM,Ak,BS,Aq,O6,Nc,Np,Af8,Ad,Y6],[1,4987057729356485664054799441678336,2695119459891557007035225368074240,21981797744619379776285959269022720,9133820249279702281755009524994048,Am4,Am5,Anq,AzD,Ary,Anq,AmS,AmT,AmX,AmU,AmV,AsJ,AnK]⟩,⟨[Af7,JD,AR,Ag,Ad,Av,AA,Bn,C8,Ak,Ax,Bf,Aq,O6,Nc,Np,Af8,KM],[1,62556950282286194040295573691520,5283268632172159732560543734104192,7169794181569601738014926490201728,439345050228363116899789421518208,14980298609474703430269595182554240,Am4,Am5,AqC,8466559330811586467005855461040000,59925130588420077377158526369408,Aof,AmS,AmT,AmX,AmU,AmV,-2539336538935331330585640467433820]⟩,⟨[Af7,JD,GY,Ae,Ax,Ag,AA,Bn,KB,A5,A2,Aq,O6,Nc,Np,Af8,Ad,KM],[1,AzE,Ap9,8545327510556240011388793652369920,2760647598260792604411367542076928,1486865892020647939377957661982208,Am4,Am5,AzF,2063865040176921110407451399953920,2511012507852401007272893568133120,AmS,AmT,AmX,AmU,AmV,733199760213276153238053037004288,-4113679081033434976871231232139868]⟩,⟨[Af7,JX,Ad,Av,Ag,AA,Bn,AR,Ie,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[3,Ao9,27086937517894227103037421910324224,16245084013764475007960207415950336,5550719279958198263731353653964800,AnH,ApB,25748527763344017829460576984916992,5535131814157340276696386724360192,AnA,34708601427394391243009164189824000,Ani,Anj,Ann,Ank,Anl,15562129394800608898451482395510784,AuX]⟩,⟨[Af7,Mw,Ak,Ag,AA,Bn,AR,Ax,Az,A5,A2,Aq,O6,Nc,Np,Af8,GY,KM],[1,AoM,3727776937870561716610525668197888,Aog,Am4,Am5,8545153526015671077673924476347904,AqD,1436596414968045199852781784942080,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Aof,An2]⟩,⟨[Af7,Mv,Ax,Ag,AA,Bn,Ad,GY,Ak,Ap,AQ,Aq,O6,Nc,Np,Af8,Ay,KM],[1,AoM,Aof,4043039047262316824021806051964928,Am4,Am5,3433155184613471175815966048426496,AzG,AzH,AnK,1557980762689240363519690846251520,AmS,AmT,AmX,AmU,AmV,377885833095588030610038886578176,An2]⟩,⟨[Af7,Mt,Ag,Ax,Av,AA,Bn,Ie,Az,A5,A2,Aq,O6,Nc,Np,Af8,Ak,KM],[1,AoM,Aog,AuY,AzI,Am4,Am5,AzJ,5489884174497787932467997314499584,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Ap9,An2]⟩,⟨[Af7,MC,Ag,GY,Ax,AA,Bn,Az,Ak,Ad,A2,Aq,O6,Nc,Np,Af8,Av,KM],[1,AsK,Aog,AsL,AuZ,Am4,Am5,AzK,ApC,AnR,AnK,AmS,AmT,AmX,AmU,AmV,AzL,An2]⟩,⟨[Af7,MA,Ag,GY,Ak,Av,AA,Bn,Az,Ap,Ax,Aq,O6,Nc,Np,Af8,Ad,KM],[1,AsM,Aog,AsN,AzM,16591384840295696828500639356852224,Am4,Am5,5739519264906179529606471288443392,AnK,Au0,AmS,AmT,AmX,AmU,AmV,AnF,An2]⟩,⟨[Af7,JY,Ax,Av,Ak,AA,Bn,Ad,An,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[1,AoM,6737798649728892517588063420185600,AzB,AzH,Am4,Am5,8734357419374318493551247683670016,448826719223611521036902894825472,AnK,10980290302617282666080602157065216,AmS,AmT,AmX,AmU,AmV,AzG,An2]⟩,⟨[Af7,Mw,Ak,Ae,Ax,AA,Bn,Av,GY,A5,A2,Aq,O6,Nc,Np,Af8,Az,KM],[1,AoM,Au1,Aog,AqD,Am4,Am5,Au2,Aof,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Au3,An2]⟩,⟨[Af7,GY,Mu,Ax,Az,AA,Bn,Av,Ak,A5,A2,Aq,O6,Nc,Np,Af8,Ae,KM],[1,Aof,AoM,Aqa,8035634632931461974803567050867712,Am4,Am5,8106575519059485465230431059115008,ApC,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Aog,An2]⟩,⟨[Af7,Mt,Ak,JY,AA,Bn,A5,Ag,Az,Av,A2,Aq,O6,Nc,Np,Af8,Ax,KM],[1,AzN,ApC,AzN,Am4,Am5,AnR,5540327636090959605708042367561728,623696260804698891987729288809984,6609286930230842683544194743518208,AnF,AmS,AmT,AmX,AmU,AmV,4991135947302711539335656894678016,An2]⟩,⟨[Af7,MC,Ak,Ag,AA,Bn,Av,GY,Az,Ad,A2,Aq,O6,Nc,Np,Af8,Ax,KM],[1,AsK,ApC,Aog,Am4,Am5,AzL,AsL,AzK,AnR,AnK,AmS,AmT,AmX,AmU,AmV,AuZ,An2]⟩,⟨[Af7,MA,Ak,GY,Az,AA,Bn,A5,Ag,Av,A2,Aq,O6,Nc,Np,Af8,Ax,KM],[1,AsM,AzM,AsN,Au4,Am4,Am5,AnR,Aog,10102960304164342507478746146577408,AnF,AmS,AmT,AmX,AmU,AmV,Aqa,An2]⟩,⟨[Af7,JV,Ag,Av,Ie,AA,Bn,Ak,Ae,A5,A2,Aq,O6,Nc,Np,Af8,Ax,KM],[1,AoM,5789701749688497802274212577472512,AzI,AzJ,Am4,Am5,Ap9,AuY,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AuY,An2]⟩,⟨[Af7,JU,Ax,Az,AA,Bn,AR,Io,Ak,A2,Ad,Aq,O6,Nc,Np,Af8,CJ,KM],[5,346270477255684975356752647972608,58887189151328953527100004386232320,5732146388076558323128209994113280,Aqb,AqE,1027298571604988448868656581647360,AzO,18784896477143978479743276384368640,AsO,AsP,ApT,ApU,ApV,ApW,ApX,31725376352041162183403866936066560,AsQ]⟩,⟨[Af7,GY,Mw,Ae,Ak,AA,Bn,Av,Ax,A5,A2,Aq,O6,Nc,Np,Af8,Az,KM],[1,Aof,AoM,Aog,Au1,Am4,Am5,Au2,AqD,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Au3,An2]⟩,⟨[Af7,Il,Ak,VQ,Az,AA,Bn,Ax,Ad,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[5,56103339902951440129612861853184,AzP,692540954511369950713505295945216,2317693804709590242456060898654720,Aqb,AqE,48965340006233878313969952910169600,AzQ,AsO,AzR,ApT,ApU,ApV,ApW,ApX,21337262034370612922701287496888320,AsQ]⟩,⟨[Af7,Mu,Ak,Ax,Az,AA,Bn,GY,Ad,Ap,Av,Aq,O6,Nc,Np,Af8,Ag,KM],[1,AoM,ApC,Au0,AzS,Am4,Am5,Aof,AnF,AnK,AzT,AmS,AmT,AmX,AmU,AmV,Aog,An2]⟩]
theorem AIa:WidePrice73.allOkay73 17 AH9=true:=by decide +kernel
@[reducible] def AIb:List FQ.C:=[⟨[Af7,JU,Ik,Av,Ax,AA,Bn,Ak,Ag,AR,A5,A2,Aq,O6,Nc,Np,Af8,KM],[11,Ao9,1197830871062914225348989052477440,37270153956820573560805671248727040,38432320943214756334143626369893376,196163815645392370710183887554814766,47451716360855344476272078194785280,45416381701114359237099372976370688,72921912707629697916278356567953408,35683464203803061359325071252148224,30767712804292169900100548806540288,35686334948722448765620412656511488,9770187097742991188591261573503694,5099623264363137041957727366245390,6812062816438938158138865935269480,96805021047237587937195376086020,1479062140652026515226197819117107,-25225056513276536726758471882341620]⟩,⟨[Af7,Iq,Ax,Av,Ak,AA,Bn,Ad,JU,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[125,1609495268634545661945462039303168,1220685213844487453294169816281871360,272692286446676701369637558952186880,60741153687396844490023573538544640,2229134268697640576252089631304713250,539224049555174369048546343122560000,794267047223656522272473792710092800,AzU,55893433459434987108180271022400000,777481027430893754417210934135833600,111024853383443081688537063335269250,57950264367762920931337810980061250,77409804732260660887941658355335000,1100057057354972590195402000977500,16807524325591210400297702489967125,789110670629442690430233018303406080,-286648369469051553713164453208427500]⟩,⟨[Af7,MC,Ax,Av,Ag,AA,Bn,Ak,GY,AR,A5,A2,Aq,O6,Nc,Np,Af8,KM],[1,AsK,Aqa,AsR,Aog,Am4,Am5,AsS,AsL,AzV,AnR,AnF,AmS,AmT,AmX,AmU,AmV,An2]⟩,⟨[Af7,Ip,Ax,JU,Av,AA,Bn,Ad,Ak,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[65,AzO,642159989434852385757917429847367680,4903890021482541095124149933469696,152744556778986795213440672522398720,1159149819722773099651086608278450890,280396505768690671905244098423731200,401752397675859571948068137934126080,48324150711245634019045063448796160,29064585398906193296253740931648000,381757200503181113029713217200389120,57732923759390402478039272934340010,30134137471236718884295661709631850,40253098460775543661729662344774200,572029669824585746901609040508300,8739912649307429408154805294782905,408406154404948744229386615070607360,-149057152123906807930845515668382300]⟩,⟨[Af7,MA,Ax,GY,Av,AA,Bn,Ak,Ag,AR,A5,A2,Aq,O6,Nc,Np,Af8,KM],[1,AsM,Aqa,AsN,AsR,Am4,Am5,AsS,Aog,Au4,AnR,AnF,AmS,AmT,AmX,AmU,AmV,An2]⟩,⟨[Af7,JW,Ax,Ay,AA,Bn,AQ,Io,Ad,Ap,Ak,Aq,O6,Nc,Np,Af8,CJ,KM],[5,AzW,65069516648917692006835616548705280,399337725148923640743318114365440,Aqb,AqE,616145694944332891745588552051200,AzX,16420730202902847622926392082869760,AsO,15195255352006500590521897659714560,ApT,ApU,ApV,ApW,ApX,AzY,AsQ]⟩,⟨[Af7,Ax,Mw,Ae,Ak,AA,Bn,Av,GY,A5,A2,Aq,O6,Nc,Np,Af8,Az,KM],[1,AqD,AoM,Aog,Au1,Am4,Am5,Au2,Aof,AnR,AnF,AmS,AmT,AmX,AmU,AmV,Au3,An2]⟩,⟨[Af7,JW,Il,AQ,Ax,AA,Bn,Ad,Ak,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[5,AzW,AzX,9224655437146575602769027367098880,53591503659314701725471031461975040,Aqb,AqE,AzQ,AzP,AsO,AzR,ApT,ApU,ApV,ApW,ApX,AzY,AsQ]⟩,⟨[Af7,Mu,Az,Ax,GY,AA,Bn,Ad,Ak,Ap,Av,Aq,O6,Nc,Np,Af8,Ag,KM],[1,AoM,AzS,Au0,Aof,Am4,Am5,AnF,ApC,AnK,AzT,AmS,AmT,AmX,AmU,AmV,Aog,An2]⟩,⟨[Af7,JW,Ik,AR,Ax,AA,Bn,Ak,Ag,A5,A2,Aq,O6,Nc,Np,Af8,Av,KM],[1,44918657664859283450587089467904,104810201218004994718036542091776,3468544579579120177191578288443904,Aqa,Am4,Am5,4312520117821184272034162909311488,Aog,AnR,AnF,AmS,AmT,AmX,AmU,AmV,4164063537558530674219747113420800,An2]⟩,⟨[Af7,Iq,Ak,Av,Ax,AA,Bn,Ad,JW,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[95,860850974220224271102343881504768,53410585401262210451942061256606720,330450383879764639912835016047979520,1011064811408477463858096732098319360,1694142044210206837951588119791582070,409810277661932520476895220773145600,657997770381283521723511172714516480,AzU,42479009429170590202217005977024000,699595209830088382949942490452925440,84378888571416742083288168134804630,44042200919499819907816736344846550,58831451596518102274835660350054600,836043363589779168548505520742900,12773718487449319904226253892375015,668573541367362226802456474900060160,-217852760796479180822004984438404900]⟩,⟨[Af7,MC,Ag,AR,Ax,AA,Bn,Ak,GY,A5,A2,Aq,O6,Nc,Np,Af8,Av,KM],[1,AsK,Aog,AzV,Aqa,Am4,Am5,AsS,AsL,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AsR,An2]⟩,⟨[Af7,Ip,AQ,JW,Ax,AA,Bn,Ad,Ak,Ap,Ay,Aq,O6,Nc,Np,Af8,CJ,KM],[25,107606371777528033887792985188096,45405901373882691121259850267573760,2451945010741270547562074966734848,268674894108423695519940443877795840,AzZ,Az0,125146199725525451669749154489587200,18586211812017551545786562864921600,11178686691886997421636054204480000,88081786047767045313950978722304000,Az1,Az2,Az3,Az4,Az5,175940405622990059684856967078963200,-57329673893810310742632890641685500]⟩,⟨[Af7,MA,AR,GY,Ax,AA,Bn,Ak,Ag,A5,A2,Aq,O6,Nc,Np,Af8,Av,KM],[1,AsM,Au4,AsN,Aqa,Am4,Am5,AsS,Aog,AnR,AnF,AmS,AmT,AmX,AmU,AmV,AsR,An2]⟩,⟨[Af7,MJ,AR,Ax,Ad,Bf,AA,Bn,Ak,C8,Av,Ag,BS,O6,Nc,Np,Aga,KM],[1,AmS,4782813029913870180238179144572032,1936633639057005898586025737115008,1565370155309514609625109747965568,AuW,Am4,Am5,7465648126295007362361126281975680,AqC,12978476200441545220980136824425600,AzC,Arx,AmT,AmX,AmU,AmV,-2289108737806186554424458172667740]⟩,⟨[Af7,MJ,Ax,Ae,JG,AR,AA,Bn,Av,Ag,A2,JD,O6,Nc,Np,Aga,Ad,KM],[1,AmS,AuZ,6481462470379318900981342252416000,Aof,ApC,Am4,Am5,5625018669182485002501139115504640,5048019521026211831471645377532928,AnK,AzE,AmT,AmX,AmU,AmV,AnR,-1794090759476198169143236853801820]⟩,⟨[Af7,BH,AR,Ax,JG,BS,AA,Bn,Av,Ag,Ad,Aq,O6,Nc,Xc,Aga,Ae,KS],[1,Az6,Az7,Az8,AsT,AsT,Am4,Am5,Az9,AAa,AAb,AmS,AmT,AmX,AmU,AmV,AAc,-1469338380401140076837814197672540]⟩,⟨[Af7,BH,AR,Ax,JG,BS,AA,Bn,Av,Ag,Ad,Aq,O6,Nc,Ws,Aga,Ae,On],[1,Az6,Az7,Az8,AsT,AsT,Am4,Am5,Az9,AAa,AAb,AmS,AmT,AmX,AmU,AmV,AAc,1469338380401140076837814197672540]⟩,⟨[Af7,JY,Ae,Af,Mi,AA,Bn,Ie,An,A5,A2,Aq,O6,O7,Gt,Af8,AP,OD],[3,Ao9,AAx,AAy,AAz,AnH,AAA,AsV,AAB,AoH,AoI,Ani,Anj,Ann,Ank,Anl,AAC,AsW]⟩,⟨[Af7,AP,Av,Af,Mi,AA,Bn,JU,Ie,A5,A2,Aq,O6,O7,Gt,Af8,Ae,OD],[3,AAD,AAE,ApC,AAF,AnH,AAG,Ao9,AAH,AoH,AoI,Ani,Anj,Ann,Ank,Anl,AAI,AAJ]⟩,⟨[Af7,AP,Av,Af,Mi,AA,Bn,JW,Ie,A5,A2,Aq,O6,O7,Gt,Af8,Ae,OD],[3,AAK,AAL,Ap9,AAM,AnH,AAN,Ao9,AAO,AoH,AoI,Ani,Anj,Ann,Ank,Anl,AAP,AAQ]⟩,⟨[Af7,AP,C8,NY,An,AA,Bn,MH,GU,Bf,AK,Aq,O6,O7,Gt,Af8,AW,OD],[1,Ap9,Anq,AqD,AuV,Am4,Am5,AsX,AqB,Aof,AA0,AmS,AmT,AmX,AmU,AmV,Au6,AA1]⟩,⟨[Af7,MJ,Ae,Af,Mi,AA,Bn,Ie,An,A5,A2,JY,O6,Nc,Gt,Aga,AP,OD],[3,Ani,AAx,AAy,AAz,AnH,AAA,AsV,AAB,AoH,AoI,Ao9,Anj,Ann,Ank,Anl,AAC,AsW]⟩,⟨[Af7,MJ,Av,Af,Mi,AA,Bn,JU,Ie,A5,A2,AP,O6,Nc,Gt,Aga,Ae,OD],[3,Ani,AAE,ApC,AAF,AnH,AAG,Ao9,AAH,AoH,AoI,AAD,Anj,Ann,Ank,Anl,AAI,AAJ]⟩,⟨[Af7,MJ,Av,Af,Mi,AA,Bn,JW,Ie,A5,A2,AP,O6,Nc,Gt,Aga,Ae,OD],[3,Ani,AAL,Ap9,AAM,AnH,AAN,Ao9,AAO,AoH,AoI,AAK,Anj,Ann,Ank,Anl,AAP,AAQ]⟩,⟨[Af7,MJ,C8,NY,An,AA,Bn,MH,GU,Bf,AK,AP,O6,Nc,Gt,Aga,AW,OD],[1,AmS,Anq,AqD,AuV,Am4,Am5,AsX,AqB,Aof,AA0,Ap9,AmT,AmX,AmU,AmV,Au6,AA1]⟩,⟨[Ag3,Af,KM,Ag,AA,Bn,AP,Bm,AB,Ai,A2,Ar,O7,WB,Ag6,Ag7,Av,MJ],[3,Anp,-743095635314120891973721804729364,AqK,AnH,Aoh,AoO,Apb,Anr,Ao2,AnA,Ani,Anj,Ann,Ank,Anl,Au7,Au8]⟩,⟨[Ag3,AB,Af,Ah,AP,LS,AA,Bn,PC,An,Ai,A2,Ar,As,WB,Ag8,Ag7,Oa],[3,Anr,Anp,Au9,AA4,Apb,Apc,Aoh,Apd,Ava,Ao2,AnA,Ani,Anj,Ann,Ank,Anl,822299743443678918467790748799744]⟩,⟨[Ag3,Af,Ac,Ag,An,Ahr,AA,Bn,AP,AB,Ai,A2,Ar,PC,Ahn,Yc,N2,Aho],[3,Anp,AoK,Au9,Ava,Ann,Apc,Aoh,AqO,Anr,Ao2,AnA,Ani,Apd,Anl,Anj,Apb,Ank]⟩,⟨[Ag3,Ac,AK,AZ,AP,Ahr,AA,Bn,Af,An,AB,Ar,PC,Ahn,Yc,N2,AO,Aho],[3,AoK,Aqc,AnA,AqO,Ann,Apc,Aoh,Anp,AqH,Anr,Ani,Apd,Anl,Anj,Apb,AqG,Ank]⟩,⟨[Ag3,Af,Ac,AK,Ahz,AP,Ahr,AA,Bn,An,AB,Ar,PC,Ahn,Yc,N2,AO,Aho],[3,Anp,AoK,Aqc,AnA,AqO,Ann,Apc,Aoh,AqH,Anr,Ani,Apd,Anl,Anj,Apb,AqG,Ank]⟩,⟨[Ag3,Af,Ac,AK,Ahr,AA,Bn,AP,An,AB,AO,Ar,PC,Ahn,Yc,N2,Ci,Aho],[3,Anp,AoK,Aqc,Ann,Apc,Aoh,AqO,AqH,Anr,Ao2,Ani,Apd,Anl,Anj,Apb,AnA,Ank]⟩]
theorem AIc:WidePrice73.allOkay73 17 AIb=true:=by decide +kernel
@[reducible] def AId:List FQ.C:=[⟨[Ag3,Ac,AK,Af,Ci,Ahr,AA,Bn,AP,An,AB,Ar,PC,Ahn,Yc,N2,AO,Aho],[3,AoK,Aqc,Anp,AnA,Ann,Apc,Aoh,AqO,AqH,Anr,Ani,Apd,Anl,Anj,Apb,Ao2,Ank]⟩,⟨[Ag3,Al,AQ,Av,Ac,AA,Bn,Af,AN,AB,A2,Ar,AhG,PC,Zy,Aho,AL,AhF],[1,453662540864450970899154724060160,9323960997615178737129988644236288,1658203086389661290786143243725824,-3183593539128977874916535147339120,AqM,1024593394093119565381120586958848,ABg,5140467059915943556391854149856256,Anq,AnK,AmS,AmX,AqN,AmT,AmU,AqO,AmV]⟩,⟨[Ag3,Ac,AQ,AK,AA,Bn,An,AB,AP,A2,Ar,AhG,PC,Zy,Aho,BT,Al,AhF],[1,AsZ,894294935350959793730884336358400,AoJ,AqM,Am5,1437930944780607217622646166187008,Anq,ABg,AnK,AmS,AmX,AqN,AmT,AmU,Anp,AoN,AmV]⟩,⟨[Ag3,BE,Ah,An,AA,Bn,Af,AB,Ai,A2,Ar,AhG,PC,Zy,Aho,Ac,AP,AhF],[3,Apb,Au9,Ava,Apc,Aoh,Anp,Anr,Ao2,AnA,Ani,Ann,Apd,Anj,Ank,AoK,AA4,Anl]⟩,⟨[Ah1,H5,AR,Av,GJ,Ax,Aq,Ak,Ag,HN,Ad,Aak,WK,W0,Rk,Ah4,Wg],[9,AvA,2061103836727125180603271505724615424363756755,6634228967555250032226108358256467242970577361,377907829349240486416887963302478732745303588,1340067502391754214643000512190919663714615537,18369546392907059739543186875879301550849254561,6252512109085484913914006054862714277466917525,1722769606636606151722661598209727100060288601,ABT,1528991606095614177638612067931421882474406943,9955822855948269574968517858901302339917,331200539482757155258311462946746476047516479,146301933043628233863990591651297523922497626,-1255095801425011006748052143499106436069360210,79543246819772207304381202408488240000,7477034462127812505891882482564486981996831]⟩,⟨[Ah1,H5,AR,Ae,GJ,Ax,Aq,Ak,Av,JE,Ah4,Aak,WK,W0,Rk,Ad,Wg],[27,170067514224334394814773693888058019112188731,13807633678241373515920749536429556417149424346,7435398064356138011115323463515207925298362675,2267268110270881237224333224350449510794659200,1753113262728943087981662867686732366026349739,55108639178721179218629560627637904652547763683,11133214159196456767631083145332432688342598494,6921131810992073704403793705144008065912920793,ABT,238629740459316621913143607225464720000,29867468567844808724905553576703907019751,993601618448271465774934388840239428142549437,438905799130884701591971774953892571767492878,-4143135611682752946235379541978323745727663442,4586974818286842532915836203794265647423220829,400279310794103363508898758928697898465573305]⟩,⟨[Ah1,JE,KH,Ae,Ad,Ag,Aq,Aco,Ha,Ap,Ay,Aak,WK,W0,Rk,An,Wg],[3,AnS,2267268348900621696540955137494056736259379200,1931376741656085148905258080087529812369100800,ArD,210230819043813925095894176986092465855114688,Aoj,Anv,2519187054334024107267727930548951929177088000,AnY,As3,Anw,Anx,Any,-964169228419119765424734380717749495440168878,1737438386844789331792857934038528559562134944,548296306098158700677347627045568845744381085]⟩,⟨[Ah1,J2,Ak,Av,Aco,Ax,Aq,AR,KH,A5,A2,Aak,WK,W0,Rk,An,Wg],[1,AoP,ABU,377778536644777421815631350880005076568666304,Am6,ABV,An3,143059981075444889390251816564528048137690216,ArE,ApZ,Ape,Ane,Anf,Ang,AqP,ABW,AqQ]⟩,⟨[Ah1,J3,Ad,Av,Ak,Aco,Aq,An,AP,Ap,Ay,Aak,WK,W0,Rk,KH,Wg],[1,AoP,AqR,293805634833643284906707086528373345596096704,335891607244536547635697057406526923890278400,Am6,An3,201168549292833300232932283061495684336251552,AvB,Ans,AqR,Ane,Anf,Ang,AqP,AvC,AqQ]⟩,⟨[Ah1,J0,A5,An,AQ,Ak,Aq,FW,Av,A2,Aak,WK,W0,Rk,Aco,Wg],[1,AoP,ApZ,ABW,108858724357957521336520976490367144780018584,755756116300207232180318379164685578753126400,An3,AvB,328006891551130652960437926602534248953768336,Ape,Ane,Anf,Ang,AqP,Am6,AqQ]⟩,⟨[Ah1,JZ,An,AK,Aco,Aq,AQ,AP,A5,A2,Aak,WK,W0,Rk,KH,Wg],[1,AoP,117195647481699163324008018709863953363681952,As4,Am6,An3,As5,629796763583506026816931982637237982294272000,ApZ,Ape,Ane,Anf,Ang,AqP,671783214489073095271394114813053847780556800,AqQ]⟩,⟨[Ah1,JZ,Ae,An,Ah4,Aq,AE,Ag,Ai,A2,Aak,WK,W0,Rk,FC,Wg],[1,AoP,ABU,1796477025631852000291367167464132178326349340,Am6,An3,1578384523729081988303186114728634083130706584,142883305326637917118635166201450007318245604,AnG,Ans,Ane,Anf,Ang,AqP,671783223327211630801639370855409670945916800,AqQ]⟩,⟨[Ah1,J1,Ak,Ae,Aco,An,Aq,Ad,AP,Ap,Ay,Aak,WK,W0,Rk,KH,Wg],[1,AoP,Aqe,377977579655429810364687028284680502184460096,Am6,411200325325994836779770782642912724575572448,An3,As5,83873380305807942634396425649294018164672704,Ans,ABV,Ane,Anf,Ang,AqP,587810312677938958362469850461422116807987200,AqQ]⟩,⟨[Ah1,JI,AR,Ah4,GJ,HN,Aq,Ak,Av,AO,Ad,Aak,WK,Xk,Q8,Ae,Wg],[12,AvA,ABX,ABY,ABZ,AB0,AB1,AB2,AB3,AB4,AB5,AB6,AB7,AB8,-1295533259179271576075683538247568538954283100,AB9,147297852842014979220536906332827684872094356]⟩,⟨[Ah1,JI,AR,Ah4,GJ,HN,Aq,Ak,Av,AO,Ad,Aak,WK,Wz,Ah5,Ae,Wg],[12,AvA,ABX,ABY,ABZ,AB0,AB1,AB2,AB3,AB4,AB5,AB6,AB7,AB8,1295533259179271576075683538247568538954283100,AB9,662554135788602641354937289106809429573056784]⟩,⟨[Ah1,AP,Ae,Am,Ah4,Aq,An,A0,Ar,AM,A2,Aak,WK,Ah6,Ah7,HN,Wg],[1,378756585396281689144386097557128029538872768,527844697329311597296670134231384736315197016,402763863020649929457265389636366556853292184,Am6,An3,762908110655712523258687704548410115075758304,327830321859986107051764348747726086118643724,Apf,AnG,Ans,Ane,Anf,Ang,122407462557677657039966512969379867129785678,Am6,48806236470080961619277858034785216752299803]⟩,⟨[Agh,BS,AR,Ax,Ad,Ag,AA,Ak,C8,Av,Bf,Aq,GC,Gc,Ns,Nt,KO],[1,Att,ADM,ADN,ADO,ADP,Am2,ADQ,AwH,ADR,ADS,AmW,AmY,AmZ,Am0,Am1,ADT]⟩,⟨[Agh,JD,AR,JG,Bf,AA,C8,Ak,Ag,Ad,Aq,GC,Gc,Ns,Nt,Av,KO],[3,Att,4666445978578707830096467098921107428507926403840,Ap1,992079066312008751280351272998975595037118211840,AnI,ADU,5479203312947104657770975613972484776741648806656,5540579641585856858387976057015809658623347886976,Aoq,Anz,AnB,AnC,Anu,AnD,5136399281236519959718203316164375156941558985856,-1888580622561944382885935380197951568469726851340]⟩,⟨[Agh,JD,GY,Ae,Ad,Ag,AA,KB,Ap,Aq,GC,Gc,Ns,Nt,An,KO],[3,Am7,5295484967333769703830169822676378185068108397056,3825738202427090072303723492307525451679785120256,AnU,4560611584880429888066946657491951818373946758656,AnI,Atu,Aor,Anz,AnB,AnC,Anu,AnD,78971860784838695634158875864302340826865423360,-2826643338607383405567785674145222272222319090444]⟩,⟨[Agh,JX,Ad,Az,Ag,AA,AR,Ie,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[1,Ao3,2132503939749561644227806318871301389452431066240,183623938358303455676943920016402069422854524288,735062196963402812290946907743835411195533409024,Am2,1935718024593785072611835919544182263225098971392,465876852432073942821527717895625007586089809280,Ant,2795261114592443656929166307373750045516538855680,AmW,AmY,AmZ,Am0,Am1,1299190396090817793524667018383463198519260437760,Apg]⟩,⟨[Agh,Mw,Ak,Ag,AA,AR,Az,A5,A2,Aq,GC,Gc,Ns,Nt,GY,KO],[1,Ao3,1482908741704152747465472809679569790192800847360,Aqo,Am2,1384562987753780210789418545655862488204477742592,1187493850832909144381862532489629795225087991808,An8,AnV,AmW,AmY,AmZ,Am0,Am1,Aoc,Apg]⟩,⟨[Agh,Mv,Ak,Ag,AA,Ad,GY,Mu,Ap,Ay,Aq,GC,Gc,Ns,Nt,Az,KO],[15,AwI,AwJ,Aq3,AoU,AwK,Atv,AwL,AoV,Aq3,AoW,AoX,Ao4,AoY,AoZ,AwM,Aqp]⟩,⟨[Agh,Mt,Ag,Av,Ad,Ie,AA,Ak,Az,A5,A2,Aq,GC,Gc,Ns,Nt,KO],[1,Ao3,Aqo,ArP,AwN,AwO,Am2,Atw,1653465110520014585467252121664959325061863686400,418877827998403694985037204155123029015672133888,AwO,AmW,AmY,AmZ,Am0,Am1,Apg]⟩,⟨[Agh,MC,Ag,GY,Ax,AA,Az,Ak,Ad,A2,Aq,GC,Gc,Ns,Nt,Av,KO],[3,Aq4,Ap2,AnV,Aor,AnI,3277535285741895578303975316722541595455960907264,AwP,An6,Aor,Anz,AnB,AnC,Anu,AnD,5309094526113054816422560759982715353114686970880,Aph]⟩,⟨[Agh,MA,Ag,GY,Ak,Av,AA,Az,Ap,Aq,GC,Gc,Ns,Nt,Ad,KO],[3,Atx,Ap2,Aoc,ADV,7572504544069341448973288108750748562532704817152,AnI,4409240294720038894579338991106558200164969830400,Aor,Anz,AnB,AnC,Anu,AnD,AnU,Aph]⟩,⟨[Agh,JY,Ax,Az,Ag,AA,Ad,Io,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,179216983091120809890930709708464517399829911872,7886420292057717264149872500636266142127195738240,583466574041992145430766779132423825499095091520,1165400185492921094032783329336846435845368663040,Aos,10125305267498646605940700101963027083330005403520,AwQ,AoD,12901876710463895054249168552081790499718394423040,Aot,Aou,Aov,Aow,Aox,5421523117955765737226672107130356264732002333440,Api]⟩,⟨[Agh,Mw,Av,Ag,AA,Ak,GY,A5,A2,Aq,GC,Gc,Ns,Nt,Az,KO],[1,Ao3,ADW,Aqo,Am2,ADX,Aoc,An8,AnV,AmW,AmY,AmZ,Am0,Am1,ADY,Apg]⟩,⟨[Agh,JY,Il,Az,Ax,AA,Ad,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,AwR,AwS,470932510986638544183889739441371968656332648320,ADZ,Aos,AD0,AD1,AoD,AD2,Aot,Aou,Aov,Aow,Aox,AwT,Api]⟩,⟨[Agh,Mv,Mu,GY,Ax,AA,AK,Ag,A5,A2,Aq,GC,Gc,Ns,Nt,AQ,KO],[5,AwR,AwS,AwT,2017237957021915301403061176466748887683824005120,Aos,14649032916152961712659724833290014930979588564480,6676950553892969712256957068220044186051580951040,3012980868058693244629214977256148103446062717440,3674366912266699078816115825922131833470808192000,Aot,Aou,Aov,Aow,Aox,5151441366622917094234167211871831808309372469760,Api]⟩,⟨[Agh,JY,Ik,Az,AA,Ad,Ax,Ak,Ap,Av,Aq,GC,Gc,Ns,Nt,Ag,KO],[1,Aq4,Aq4,1010450900873342246674431852128586254204472252800,Am2,AnV,Aoc,ArQ,Ant,ArP,AmW,AmY,AmZ,Am0,Am1,ArP,Apg]⟩,⟨[Agh,Iq,Ax,Az,Ag,AA,Ad,JY,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[15,AwQ,23389179124840303149457112606650273969958957351040,1457811158182057073050420034200536648706102922240,4126391309588743449080861410280429705855575671040,AoU,29925779550274525412834592147124873822618966437760,524146861706719997523166884362467329378358242432,AoV,37805357626948856352772489338716956644413083723520,AoW,AoX,Ao4,AoY,AoZ,15904460352090165687690009794379702852299167182080,Aqp]⟩,⟨[Agh,MC,Ak,Ag,AA,Av,GY,Az,A5,A2,Aq,GC,Gc,Ns,Nt,Ax,KO],[3,Aq4,AwP,Ap2,AnI,1693517484442622922867502787275337628979411709952,AnV,AoT,An6,AnU,Anz,AnB,AnC,Anu,AnD,AnU,Aph]⟩]
theorem AIe:WidePrice73.allOkay73 17 AId=true:=by decide +kernel
@[reducible] def AIf:List FQ.C:=[⟨[Agh,Ip,Ax,JY,Az,AA,Ad,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[35,AwQ,54709792166960465003562848529813234824782215417600,AwU,3251513951684328368788477360213183037857223560960,10429593074899907760063311218532719218410279014135,69931850742825555991111133580336353985830833301760,9418182804670407992194506149897705847556520005120,4629702309456040839308305940661886110173218321920,88422564713917324878796645597762862303070351915520,7046668201722156058230240080199622955643347734510,3504715551294818611286588468467084523201164163900,4941115727718644329342597056578228404112575601870,86517341254239460271053050270627508866919671310,1052776237001755864443821511810697275765386066320,37140416571691814231609190064136920483856126743040,-18604031478440431993440871331448778587574058953100]⟩,⟨[Agh,MA,Ak,GY,Az,AA,Av,Ag,A5,A2,Aq,GC,Gc,Ns,Nt,Ax,KO],[3,Atx,ADV,Aoc,AnU,AnI,3163264249349302554393949117644190362367734986752,Ap2,An6,AnU,Anz,AnB,AnC,Anu,AnD,AnU,Aph]⟩,⟨[Agh,JY,AE,Ae,JD,AA,An,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[45,1599448760253444856868751142613254433777337713664,159944876025344485686875114261325443377733771366400,87789627313050901365786309580223310886805154342400,36010900177713152399000652701136594189683981824,AwV,124510776422592128144704168606363003704416780121600,49910568292306003055137957942756555304446242383360,AD3,AwW,AwX,AwY,AwZ,Aty,Aw0,47443299304937648420077524487880584100474871682560,-23739414542820561086714688448357032355932513030580]⟩,⟨[Agh,JV,Ag,A5,Ie,AA,Ak,Ae,Av,A2,Aq,GC,Gc,Ns,Nt,Ax,KO],[1,Ao3,1850534247440885651874808134831192018041253437184,An8,AwO,Am2,Atw,AwN,1299379210600880790052390760942872243020632208384,AnV,AmW,AmY,AmZ,Am0,Am1,AwN,Apg]⟩,⟨[Agh,JU,Ax,Az,AA,Ad,Io,Ak,Ay,Ap,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,104175993864221918620875146470942839147982064224,10720350061611144549267931062430339707605315499200,5293421074267891712300214421864539347273411043680,Aos,9622175868931061508888208198842646389542622968640,79542351749113035319930644825163752525558345376,1836239383583034556769439200164020694228545242880,11895617913328724860144184745841029112143629553280,AoD,Aot,Aou,Aov,Aow,Aox,9129503026628883842869318165927064657094148591680,Api]⟩,⟨[Agh,Il,Ag,VQ,Az,AA,Ax,Ad,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,AwS,AD1,AwR,4838823025209305190210280442461933046809318001920,Aos,ADZ,AD0,AoD,AD2,Aot,Aou,Aov,Aow,Aox,AwT,Api]⟩,⟨[Agh,Mu,Ag,Mv,Az,AA,Ak,Ad,Ap,Ay,Aq,GC,Gc,Ns,Nt,GY,KO],[15,AwL,Aq3,AwI,AwM,AoU,AwJ,AwK,AoV,Aq3,AoW,AoX,Ao4,AoY,AoZ,Atv,Aqp]⟩,⟨[Agh,JU,Ik,Az,Ax,AA,Ak,Ag,AR,A5,A2,Aq,GC,Gc,Ns,Nt,KO],[11,Ap1,293949352981335926305289266073770546677664655360,4611388460948592706923421457765024530493109068288,AD4,3277872109254256724591326382967426040071801975871,12821347592092316097244890871849242450323541538560,21274468449916416940326918439623645156821489857024,5493120547784829759820897063520838011551613459712,6628557909729125138184272949963525827581337978368,AD4,2214667149112677618300932596634167214630766430846,1101482030406942992118642090089655135863223022940,1552922085854431074936244789210300355578238046302,27191164394189544656616672942197217072460468126,330872531629123271682343903711933429526264192272,-5846981321795564340795702418455330413237561385260]⟩,⟨[Agh,Iq,Ax,Az,Ag,AA,Ad,JU,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[5,AD5,9106760195880234376960288079789592980098881389760,2815478660312774568897548386344478124583626496000,1666656470811092259428713183628180640495390913920,Aos,9829663499617419582743984358940939238267889300800,Aw1,AoD,12310593174701441007855737066037614809594162217600,Aot,Aou,Aov,Aow,Aox,Aw2,Api]⟩,⟨[Agh,MC,Ax,Az,Ag,AA,Ak,GY,AR,A5,A2,Aq,GC,Gc,Ns,Nt,KO],[3,Aq4,AnU,Atz,Ap2,AnI,AtA,AnV,AD6,An6,AnU,Anz,AnB,AnC,Anu,AnD,Aph]⟩,⟨[Agh,Ip,Ax,Az,Ad,AA,JU,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[65,Aw3,122724106636242719846396254012871000396257089680640,35958819015206858588866275840906913152183939764480,129873437093818889697777819506338943116542976131840,AD7,AwU,17490910922959329128361225706952882288319251438080,AD8,164213334468703603346336627538702458562844939271680,AD9,AEa,AEb,AEc,AEd,AEe,AEf]⟩,⟨[Agh,MA,Ax,GY,Az,AA,Ak,Ag,AR,A5,A2,Aq,GC,Gc,Ns,Nt,KO],[3,Atx,AnU,Aoc,Atz,AnI,AtA,Ap2,AEg,An6,AnU,Anz,AnB,AnC,Anu,AnD,Aph]⟩,⟨[Agh,JU,An,Ab,Ad,AA,AE,Io,Ay,Ap,Aq,GC,Gc,Ns,Nt,Br,KO],[5,AEh,1224159589055356371179626133442680462819030161920,8903622713584668414228442910245393058170655614720,AEi,Aos,15937261161563076488369418850954711525952537157760,AEj,6358434069646286466659713702563007326725306883840,AoD,Aot,Aou,Aov,Aow,Aox,10200642667052320667651491032689410062060799983360,Api]⟩,⟨[Agh,JU,Il,AE,Ae,AA,An,Az,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[5,Aw1,Aw3,19578827264356864766506125620301834685769975374080,15300021733928544935658251946997762910139044080640,Aos,AEk,7964635110194294518410889383615650562753178934080,ApD,AoD,Aot,Aou,Aov,Aow,Aox,7952230176045082843845004897189851426149583591040,Api]⟩,⟨[Agh,JU,Ik,Ae,AE,AA,An,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[5,AEh,AEj,AEi,AEl,Aos,AEk,8446437786838702623512279269794127413305582446720,ApD,AoD,Aot,Aou,Aov,Aow,Aox,Aw2,Api]⟩,⟨[Agh,Iq,AE,Ae,Ag,AA,An,JU,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[5,AD5,AEl,7014184839304645013846435972596461113684262804800,8285836894623899921811815974401301796454781275840,Aos,13633365263117452676229538763369582269643653166720,Aw1,ApD,AoD,Aot,Aou,Aov,Aow,Aox,Aw2,Api]⟩,⟨[Agh,Ip,AE,Ae,An,AA,JU,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[65,Aw3,252597543730061609544174073519209943512800065812480,93914618078612031108911543665432029964359036367360,181409371618111755035196049604018035543488321610240,AD7,AwU,104985664462459053054645731645538887867448536680960,78337502569526024360359589408659850689597630653440,AD8,AD9,AEa,AEb,AEc,AEd,AEe,AEf]⟩,⟨[Agh,JW,Ax,Az,AA,Ak,Io,Ay,Ap,Ad,Aq,GC,Gc,Ns,Nt,CJ,KO],[15,416703975456887674483500585883771356591928256896,37369849878044529578847550510838161080215049708800,10150583560271469612752510209691761888681219598720,AoU,AEm,134451061383117187338916788004548418428692971904,41937413371839489697685063025779657685309812513280,AoV,31991807422719842085290878990656224343067330832640,AoW,AoX,Ao4,AoY,AoZ,30513788895813309087234208891909479145721907701760,Aqp]⟩,⟨[Agh,JW,Il,Az,Ax,AA,Ad,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[15,AEn,AtB,5780688047182582278578059921344676984121983298560,34007157234641127421416702741528882785737437131520,AoU,29970793175496666853333342963001294565356071415040,4036364059144460568083359778527588220381365716480,AoV,37895384877393139233769990970469798129887293678080,AoW,AoX,Ao4,AoY,AoZ,AEo,Aqp]⟩,⟨[Agh,Mu,Az,Mv,Ak,AA,Ad,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,GY,KO],[15,AwL,AwM,AwI,AwJ,AoU,AwK,Aq3,AoV,Aq3,AoW,AoX,Ao4,AoY,AoZ,Atv,Aqp]⟩,⟨[Agh,JW,Ik,AR,Ax,AA,Ak,Ag,A5,A2,Aq,GC,Gc,Ns,Nt,Az,KO],[1,11023100736800097236448347477766395500412424576,25720568385866893551712810781454922834295657344,649689605300440395026195380471436121510316104192,AnV,Am2,1115472050477482839583861227087356606845720028160,Aqo,An8,AnV,AmW,AmY,AmZ,Am0,Am1,324017626450234860860075313397928814359448066688,Apg]⟩,⟨[Agh,Iq,Ag,Az,Ax,AA,Ad,JW,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[45,AEp,14126330134455297005653140512049513548827921154560,18350683120058704486435710352267405396207861898240,98995614768390509312145516459886525025686575386880,AwV,88903760547979042909298498300770509252226302242560,AEq,AwW,111668916675157502399906911734942645501978057029120,AwX,AwY,AwZ,Aty,Aw0,AEr,AEs]⟩,⟨[Agh,MC,Ag,AR,Ax,AA,Ak,GY,A5,A2,Aq,GC,Gc,Ns,Nt,Az,KO],[3,Aq4,Ap2,AD6,AnU,AnI,AtA,AnV,An6,AnU,Anz,AnB,AnC,Anu,AnD,Atz,Aph]⟩,⟨[Agh,Ip,Ad,Az,Ax,AA,JW,Ag,Ap,Ay,Aq,GC,Gc,Ns,Nt,CJ,KO],[25,AEt,49951321959161111422222238271668824275593452358400,9802583241722796739413688300280024047510290831360,56678595391068545702361171235881471309562395219200,AtC,AEu,6727273431907434280138932964212647033968942860800,AtD,63158974795655232056283318284116330216478822796800,AtE,AtF,AtG,AtH,AtI,Aw4,AtJ]⟩,⟨[Agh,MA,Ak,Az,Ax,AA,GY,Ag,A5,A2,Aq,GC,Gc,Ns,Nt,AR,KO],[3,Atx,AtA,Atz,AnU,AnI,Aoc,Ap2,An6,AnU,Anz,AnB,AnC,Anu,AnD,AEg,Aph]⟩,⟨[Agh,JW,An,Az,Ad,AA,AE,Io,Ay,Ap,Aq,GC,Gc,Ns,Nt,Br,KO],[25,AEv,AEm,15687767403953908006236981252969783674099542268160,55332196632136743863694765930241896680261747793920,AtC,63401148460224405069307010636108892230997043814400,AtB,73920724141606496939228373601262475025815413667840,AtD,AtE,AtF,AtG,AtH,AtI,52197993222535742070863659894836813759636199329280,AtJ]⟩,⟨[Agh,JW,Il,AE,Ae,AA,An,Az,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[15,AEn,AtB,63977950410137794274750045704530177351093508546560,45900065201785634806974755840993288730417132241920,AoU,41863701142641174238891396062465700510035766525440,21709960073471550232219472799336671149183044125440,18077885208352159467775289863536888620676376304640,AoV,AoW,AoX,Ao4,AoY,AoZ,AEo,Aqp]⟩,⟨[Agh,JW,Ik,Ae,AE,AA,An,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[25,AEv,AtB,39644429228182835857457784677272113006162205525760,AEw,AtC,AEx,36855679441459888820833475057716701544533014877440,AEy,AtD,AtE,AtF,AtG,AtH,AtI,Aw4,AtJ]⟩,⟨[Agh,Iq,Ag,Ae,AE,AA,An,JW,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[45,AEp,67147118177436565998061479574476762335232956381440,70553077427920338422862787948503103856018440344320,187899375316369552221444014760657034277912877629440,AwV,123573865470901607415271127010930352642423475571200,AEq,AD3,AwW,AwX,AwY,AwZ,Aty,Aw0,AEr,AEs]⟩,⟨[Agh,Ip,An,Ae,AE,AA,JW,Ag,Ai,A2,Aq,GC,Gc,Ns,Nt,Br,KO],[25,AEt,AEx,40148738717438314682808549971388800228083161527040,AEw,AtC,AEu,36351369952204409995482709763600014322612058876160,AEy,AtD,AtE,AtF,AtG,AtH,AtI,Aw4,AtJ]⟩,⟨[Agh,MX,AR,Ax,Ad,Ag,AA,Ak,C8,Av,Bf,BS,GC,Gc,Ns,NC,KO],[1,AmW,ADM,ADN,ADO,ADP,Am2,ADQ,AwH,ADR,ADS,Att,AmY,AmZ,Am0,Am1,ADT]⟩,⟨[Agh,MX,Ax,Ae,JG,AR,AA,Av,Ag,A2,JD,GC,Gc,Ns,NC,Ad,KO],[3,Anz,Aor,4222569828951893572815864001507115689694632404992,Aq5,AwP,AnI,229674959845564026986394853513156733184682464768,5187118171250797415565482020204698789573476508160,Aor,Am7,AnB,AnC,Anu,AnD,An6,-1227194578353938548699034531531967838444981376780]⟩]
theorem AIg:WidePrice73.allOkay73 17 AIf=true:=by decide +kernel
@[reducible] def AIh:List FQ.C:=[⟨[Agh,BH,AR,Ax,JG,BS,AA,Av,Ag,Ad,Aq,GC,Gc,Xf,NC,Ae,KU],[1,AEz,AEA,AEB,AtK,AtK,Am2,AEC,AED,AEE,AmW,AmY,AmZ,Am0,Am1,AEF,-333127943264467735270811783441598554923263756292]⟩,⟨[Agh,BH,AR,Ax,JG,BS,AA,Av,Ag,Ad,Aq,GC,Gc,Wv,NC,Ae,Op],[1,AEz,AEA,AEB,AtK,AtK,Am2,AEC,AED,AEE,AmW,AmY,AmZ,Am0,Am1,AEF,333127943264467735270811783441598554923263756292]⟩,⟨[Agh,JY,Ae,Af,Mi,AA,Ao,Ie,AK,A5,A2,Aq,GC,Jw,Gt,Nt,AP,Zu],[3,Ap1,AES,AtR,AET,AnI,AtR,ArS,AEU,An6,AnU,Anz,AnB,AnC,Anu,AnD,AEV,AtQ]⟩,⟨[Agh,AP,AK,Af,Mi,AA,Ao,JU,Ie,A5,A2,Aq,GC,Jw,Gt,Nt,Ae,Zu],[3,AEW,AEX,ArQ,AEY,AnI,ArQ,Ap1,Aq6,An6,AnU,Anz,AnB,AnC,Anu,AnD,AEZ,AE0]⟩,⟨[Agh,Az,Av,Af,Mi,AA,Ao,JW,Ie,A5,A2,Aq,GC,Jw,Gt,Nt,Ae,Zu],[1,AE1,AE2,AtS,AE3,Am2,AtS,Ao3,AE4,An8,AnV,AmW,AmY,AmZ,Am0,Am1,Aqo,AE5]⟩,⟨[Agh,AP,C8,GU,Ae,AA,MH,Bf,AK,Aq,GC,Jw,Gt,Nt,AW,Zu],[1,AE8,Am7,AE9,AFa,Am2,Ao5,Aoc,AFb,AmW,AmY,AmZ,Am0,Am1,Aoc,ArT]⟩,⟨[Agh,MX,Ae,Af,Mi,AA,Ao,Ie,AK,A5,A2,JY,GC,Gc,Gt,NC,AP,Zu],[3,Anz,AES,AtR,AET,AnI,AtR,ArS,AEU,An6,AnU,Ap1,AnB,AnC,Anu,AnD,AEV,AtQ]⟩,⟨[Agh,MX,AK,Af,Mi,AA,Ao,JU,Ie,A5,A2,AP,GC,Gc,Gt,NC,Ae,Zu],[3,Anz,AEX,ArQ,AEY,AnI,ArQ,Ap1,Aq6,An6,AnU,AEW,AnB,AnC,Anu,AnD,AEZ,AE0]⟩,⟨[Agh,MX,Av,Af,Mi,AA,Ao,JW,Ie,A5,A2,Az,GC,Gc,Gt,NC,Ae,Zu],[1,AmW,AE2,AtS,AE3,Am2,AtS,Ao3,AE4,An8,AnV,AE1,AmY,AmZ,Am0,Am1,Aqo,AE5]⟩,⟨[Agh,MX,C8,GU,Ae,AA,MH,Bf,AK,AP,GC,Gc,Gt,NC,AW,Zu],[1,AmW,Am7,AE9,AFa,Am2,Ao5,Aoc,AFb,AE8,AmY,AmZ,Am0,Am1,Aoc,ArT]⟩,⟨[AlF,Af,KO,An,AA,Ao,Ah,Bm,AB,Ai,A2,Ar,Jw,IL,Ww,AlH,Az,MX],[1,Aod,AFi,AtX,Am2,Aod,AtY,AtT,Am7,AnL,Ant,AmW,AmY,AmZ,Am0,Am1,AtZ,At0]⟩,⟨[AlF,AB,Af,Ah,HU,BJ,Ao,AA,Az,An,A2,Ar,As,IL,AaH,AlH,AO,Oe],[1,Am7,Aod,AtU,393197034711230786354731373919119125547765411304,1297500257561420015493455576377118000612155757080,Aod,Am2,148365116900159512118806147230583032983959378920,AFm,Ant,AmW,AmY,AmZ,Am0,Am1,AnL,61047573724720231936204692651542080672115034066]⟩,⟨[AlF,An,A1,AQ,Az,Ah,Lm,AH,AB,AM,A2,Ar,Jc,PD,OK,Aaa,AlQ],[1,4595682913878534321895883726300348278288055213080,280805363908454694019442122538299855502366741480,1192153061446782537699074226823268485876140213776,63519034171826582176186520425194822225942615056,Aok,ArZ,Axe,Am7,Axf,Ant,AmW,AmZ,Am2,AmY,Am0,Am1]⟩,⟨[AlF,NX,PD,AB,AN,Adk,Ah,Lm,Ao,Af,A2,Ar,Jw,IL,NC,AlL,Av,KX],[1,4409973063664992732968499496664642924309993930496,Am2,Am7,AnL,8157827314177025793360937639105217394450218286336,7546535730399223062428948170568581084066030234880,ArZ,Axi,Axi,Ant,AmW,AmY,AmZ,Am0,Am1,15042244231423289183213824455449730024346478946560,-733450744465299475264478282077589743735325824196]⟩,⟨[AlF,Az,NX,KX,AB,An,Lm,AK,AN,PD,A2,Ar,Jw,IL,NC,AlL,TG],[1,4606309431640909960986895004272790893144359581184,AoT,1605830224278800096035009496357803995091839228,Am7,Aqq,ArZ,Aok,AnL,Am2,Ant,AmW,AmY,AmZ,Am0,Am1,AnT]⟩,⟨[AlF,N9,Ao,AN,Lm,AZ,Az,An,AB,PD,Af,Ar,Jw,At,NL,AlJ,Ah,K3],[1,AtT,Aod,AoT,ArZ,Ant,1445865374461579527612261723607701033596115136000,AFm,Am7,Am2,Aod,AmW,AmY,AmZ,Am0,Am1,AtU,AFi]⟩,⟨[Aml,Ac,Az,Af,Au,Cj,AA,Ao,Ah,An,AB,Be,A2,Ko,DW,W3,Ka,EK],[15,Auh,Asb,Ar9,Apq,Aui,ApH,Asa,Ar8,Apq,Aqr,Asc,Aqs,157456721579869790315965213320133090416,Ap7,ApJ,ApI,Auf]⟩,⟨[Aml,Ac,Az,Af,Au,Cj,AA,Ao,Ah,An,AB,Be,A2,Yt,GZ,EK,Kb,I7],[15,Auh,Asb,Ar9,Apq,Aui,ApH,Asa,Ar8,Apq,Aqr,Asc,Aqs,ApJ,196988496245128115224207587648557258001,Auf,Ap7,ApI]⟩,⟨[Aml,Ac,Az,Af,Au,Kt,AA,Ao,Ah,An,AB,Be,A2,EK,Cj,Kb,Ka,Aab],[15,Auh,Asb,Ar9,Apq,98546092685953544340971838012368539521,ApH,Asa,Ar8,Apq,Aqr,Asc,Aqs,Auf,Aui,Ap7,ApI,ApJ]⟩,⟨[Aml,Ac,Az,Af,Au,Cj,An,Ao,Ah,Fb,AB,Be,A2,UR,DW,Kb,Ka,EV],[15,Auh,Asb,Ar9,Apq,Aui,Apq,Asa,Ar8,ApH,Aqr,Asc,Aqs,ApJ,37143250913073830773407322085895527514,21767377980842415201586053221869023381,ApI,6080399677052454982628537038877159208558]⟩]
theorem AIi:WidePrice73.allOkay73 17 AIh=true:=by decide +kernel
@[reducible] def AIj:List FQ.C:=[⟨[Af7,A5,Fh,NY,AK,AA,Bn,Af,An,AB,KB,A2,Aq,O6,O7,Gt,Af8,Fd,Ag1],[5,AsP,ApY,AAd,AAe,Aqb,AAf,Anp,AAg,Aof,ApY,Au5,ApT,ApU,ApV,ApW,ApX,ApY,AAh]⟩,⟨[Af7,MJ,A5,Fh,NY,AK,AA,Bn,Af,An,AB,KB,A2,O6,Nc,Gt,Aga,Fd,Ag1],[5,ApT,AsP,ApY,AAd,AAe,Aqb,AAf,Anp,AAg,Aof,ApY,Au5,ApU,ApV,ApW,ApX,ApY,AAh]⟩,⟨[Ag3,AM,Bm,AP,An,HM,AA,Bn,FR,Ag,AB,A2,Ar,O7,WB,Ag4,Ag5,Ai,MJ],[1,3289198973774715673871162995198976,6488424521844574464453849628863488,9777623534907934743887132472943616,6448099242360319050293337960452096,AA2,Am4,Am5,AA2,9193662303141151332107033300348928,299457714194033592195236367766528,AnK,AmS,AmT,AmX,AmU,AmV,2304930616290593960993813192658944,7168498243215735990532894913270401]⟩,⟨[Ag3,AG,Me,AP,Af,EH,AA,Bn,An,FR,AB,Ap,Av,Ar,O7,WB,Ag4,Ag5,MJ],[3,1453147510487164988255480439379200,13652683523585063440339627129073664,AoO,Aqd,AqI,AnH,ArA,ArB,Aop,Anr,AnA,ArC,Ani,Anj,Ann,Ank,Anl,AqJ]⟩,⟨[Ag3,Af,KM,AP,Av,An,AA,Bn,FR,Me,AB,Ap,Ay,Ar,O7,WB,Ag6,Ag7,MJ],[1,2613364479592021305871191542440960,510783872872241004916516461149860,AqL,3505759503226332779688451157761024,1805331586376959133171271955221504,Am4,1700427916849373646517179202539520,AA3,AA3,Anq,AnK,AqI,AmS,AmT,AmX,AmU,AmV,3293438215249962688518280408259201]⟩,⟨[Ag3,AT,HM,Ah,AP,LS,AA,Bn,FR,PC,An,Ai,A2,Ar,O7,WB,Ag8,Ag7,On],[1,Ary,Anq,Avb,Avc,AsJ,AqM,Am5,Anq,AqN,Avd,Ave,AnK,AmS,AmT,AmX,AmU,AmV,1421215171831746102858263484332800]⟩,⟨[Ag3,AT,HM,Ah,FR,AP,LS,AA,Bn,A2,PC,Ai,An,Ar,O7,WB,Af8,Ag7,OU],[1,Ary,Anq,Avb,Anq,Avc,AsJ,AqM,Am5,AnK,AqN,Ave,Avd,AmS,AmT,AmX,AmU,AmV,AA5]⟩,⟨[Ag3,AT,HM,Ah,FR,AP,LS,AA,Bn,Ai,PC,An,A2,Ar,O7,WB,Ag6,Ag7,OZ],[1,Ary,Anq,Avb,Anq,Avc,AsJ,AqM,Am5,Ave,AqN,Avd,AnK,AmS,AmT,AmX,AmU,AmV,AA5]⟩,⟨[Ag3,Af,Ac,Ag,Cp,AA,Bn,AP,AB,Ai,A2,Ar,Ahe,Aha,Ahb,Ahc,Ahf,Av,MJ],[3,Anp,AoK,AqK,Apa,AnH,Aoh,AoO,Anr,Ao2,AnA,Ani,9986429924827909431264248477373250,Ann,Ank,Anl,Anj,Au7,Au8]⟩,⟨[Ag3,Af,Ac,Ag,Cp,AA,Bn,AP,AB,Ai,A2,Ar,Ahg,Ahk,MJ,Ahi,Ahl,Av,Yc],[3,Anp,AoK,AqK,Apa,AnH,Aoh,AoO,Anr,Ao2,AnA,Ani,Ank,9519400956079963672305756140366680,Au8,Anl,Ann,Au7,Anj]⟩,⟨[Ag3,Af,Ac,AP,Ahf,Ahp,AA,Bn,Ahq,AB,A5,A2,Ar,MJ,Cp,Ahn,Ahl,Ag,Aho],[3,Anp,AoK,42435164896337519438322062002702336,Anj,14679741751702968727070964625751706,AnH,Aoh,AA6,Anr,AoH,AoI,Ani,54288481238993899947810274525835139,17928383410103534690733671889801216,Anl,Ann,Aqc,Ank]⟩,⟨[Ag3,Ac,Ag,Ahw,Ahf,Ahp,AA,Bn,AP,AB,AN,Ar,MJ,Cp,Ahn,Ahl,Ahz,Ahx,Aho],[1,AsZ,AoJ,Avg,AmT,Avh,Am4,Am5,AqL,Anq,Aop,AmS,Avi,Avj,AmV,AmX,AnK,Anp,AmU]⟩,⟨[Ag3,Ahx,Ac,Ag,Ahw,Ahf,Ahp,AA,Bn,AP,AB,Jh,Ar,MJ,Cp,Ahn,Ahl,AO,Aho],[1,Anp,AsZ,AoJ,Avg,AmT,Avh,Am4,Am5,AqL,Anq,AnK,AmS,Avi,Avj,AmV,AmX,AoN,AmU]⟩,⟨[Ag3,Ahx,Ac,Ag,Ahw,Ahp,AA,Bn,AP,AB,AO,Ar,MJ,Cp,Ahn,Ahl,Jh,Ahf,Aho],[1,Anp,AsZ,AoJ,Avg,Avh,Am4,Am5,AqL,Anq,AoN,AmS,Avi,Avj,AmV,AmX,AnK,AmT,AmU]⟩,⟨[Ag3,Af,Ac,Ag,AK,Cp,AA,Bn,AP,AB,AN,A2,Ar,AhG,PC,Zy,Aho,AhH,AhF],[3,Anp,AoK,AqK,AA6,Apa,Apc,Aoh,AoO,Anr,Ao2,AnA,Ani,Ann,Apd,Anj,Ank,Apa,Anl]⟩,⟨[Ag3,Af,Ac,Ag,AZ,Cp,AA,Bn,Ai,AP,AB,Ar,AhG,PC,Zy,Aho,AhH,Av,AhF],[3,Anp,AoK,AqK,AnA,Apa,Apc,Aoh,AqG,AoO,Anr,Ani,Ann,Apd,Anj,Ank,Apa,6362979327495432648831047733011456,Anl]⟩,⟨[Ag3,AW,AP,MH,A1,AA,Bn,Ai,Ag,AB,Pl,Ar,AhG,PC,Zy,Aho,Iy,Ac,AhF],[1,12782143465434926465229548252513536,9218689203885279836947340658072448,ABe,4252687197753954836694682369378816,AqM,Am5,9647324936869671370698471303582720,1851267986133768886544386084777984,Arx,AqC,AmS,AmX,AqN,AmT,AmU,As1,ABd,AmV]⟩,⟨[Ag3,Af,Ac,Ag,Cp,AA,Bn,AP,AB,Ai,A2,Ar,AhG,PC,Zy,Aho,AhH,Ab,AhF],[3,Anp,AoK,AqK,Apa,Apc,Aoh,AoO,Anr,Ao2,AnA,Ani,Ann,Apd,Anj,Ank,Apa,-3680094521442553267638394723936256,Anl]⟩,⟨[Ag3,Aj,Av,A2,FR,Ih,AP,AA,Ao,Af,MJ,Lx,AB,Ar,As,WB,AhR,Ag7,KS],[3,1756231847767378161440525155804160,5268695543302134484321575467412480,AnA,AoN,8409800292358144545336723286318080,20923070323080744578750706818571264,AnH,4011009280916974870361395741021184,132785885524870636853061403326464,10582807384856839330131051287099267,-14003929893138539072627732160234496,Anr,Ani,Anj,Ann,Ank,Anl,1883597988170198647037654414610412]⟩,⟨[Ag3,AhS,Lx,AP,Av,EH,AA,Ao,AB,MJ,Ih,FR,A2,Ar,O7,WB,Aga,Ahi,KV],[3,3346481338628668026814723557450240,-15660572326762264256428461263543808,24169962247565759627925634323526656,5135909657777263847468514064086016,1557053019480072206160933050814464,AnH,4077402223679410188787926442684416,Anr,13896092252104289697732509493717891,8509389706501797522976519338812928,AoN,AnA,Ani,Anj,Ann,Ank,Anl,1866999752479589817431021739194604]⟩,⟨[Ag3,AB,Af,Lx,An,AP,Ih,AA,Ao,KV,FR,MJ,AhT,A2,Ar,O7,WB,Aga,Ahi],[3,Anr,1010901809408559717573323981228544,-11808640083429316370827075715479296,6146811467185823565041838045314560,20044954399197055498030444240669184,6214510482648921843536066841562880,AnH,498545585382218547480345429412864,1225011045257431836497457481183852,AoN,6192227765438393926529738397588867,3073405733592911782520919022657280,AnA,Ani,Anj,Ann,Ank,Anl]⟩,⟨[Ag3,Ao,Lx,EH,Ih,An,AA,AP,AB,Ahn,FR,Av,A2,Ar,As,Aha,AhU,MJ,KY],[3,ABs,ABt,ABu,Aqd,ABv,AnH,ABw,Anr,Anl,AoN,ABx,AnA,Ani,Anj,Ann,Ank,AqJ,ABy]⟩,⟨[Ag3,EH,An,FR,Ih,Lx,AA,Ao,AB,MJ,AP,Av,A2,Ar,O7,At,AhV,Ahc,K1],[3,ABu,ABv,AoN,Aqd,ABt,AnH,ABs,Anr,AqJ,ABw,ABx,AnA,Ani,Anj,Ann,Ank,Anl,ABy]⟩,⟨[Ag3,Uu,AgI,AgJ,AP,Lx,AA,Bn,Pl,PC,HM,AN,Ar,As,WB,Af8,Ag7,K4,AK],[203,7912033377566275448566851316217725440,223631094652989605723558207553038848,283383143119777541860017998736247296,1326282487894032367146193942921285120,658575090417332463583722160842893824,1123868659034200542175863957628381945,875699856477603175334839261231037440,93538519764474990230925689719156224,2496245393330767753657529603610472373,190882491594957512429093712247112704,381764983189915024858187424494225408,180304361894711564662184190856477262,94111229333246983592492605031619470,125713522885191313282017253169064040,1786492661144475486477332849587460,27295419504760125690083468843706611,499290795071378696426395407424307852,2334214363369698372220300049837222912]⟩,⟨[Ag3,HM,PA,N4,AK,Lx,Ll,Bn,LH,Pl,PC,AN,FR,Ar,As,WB,Af8,Ag7,K4],[143,2833377316933936535294287434840064,96014217416667362831970054715288064,249679532160692518630456465797506048,1507994958671206553787846118290666496,2903700554337877842575341332579779584,304898170124815484194863578292641947,616872312691119478191537016532208640,945741874907134357977756392477903872,39989076323565247020932071191228416,2550129603390100819232390538212591958,311070892309609714367102661852848128,136303829318285402997882488244914176,127012432270658885451686400455548022,66295102436720781545450455761190070,88556816613706196055805257158503240,1258465273614088643183539889118260,19227807828476344697940571648522391,-519370984339619402946637628122062948]⟩,⟨[Ag3,FR,Ov,N4,Ah,AhW,Lx,AA,Bn,PC,LH,Ay,HM,Ar,As,WB,Af8,Ag7,K4],[1,6499958382557784379626348489457152,AnK,13560965082736532903949905409978368,4998634540445655877616508898903552,10335686373626102227427601852428288,Ary,1922681374593570612647912265595595,Am5,15910392774987553997368804784842111,915835278423024125358499594102272,13905745546892958611588036594455040,Anq,AmS,AmT,AmX,AmU,AmV,AzD]⟩,⟨[Ag3,HM,A4,AP,LH,Lx,AA,Aba,AhX,Pl,PC,AK,AN,Ar,As,WB,Af8,Ag7,K4],[39,4213526307490886319949552402742784,168237903461214403143146459054238720,116385656898432932279807837212579328,223401511367919103127363747453678080,626760555117902946534094338155283456,109049145851071274635300909037409517,12422547502146393531060118876660224,84984128720207886053961910903054848,7465324685372527377203090858912256,586440745982592585155351055929661017,448445123997134170032471438146067456,203240405059690331809943164364915712,34639754255634241486823563760604006,18080482482742031330577397025779110,24151859076465326197037797406864520,343217801894751448140965424304980,5243947589584457644892883176869743,-114120335778734062684674106487362308]⟩,⟨[Ag3,AP,AhX,Bw,Uu,K4,AK,PC,Bn,AA,Pl,Lx,Aba,AN,Ar,As,WB,Af8,Ag7],[1,8280334949650986926342907052699648,1746923679237034378824710289540608,21406030998315972449101523669832704,21506297087266481081540342012070400,1586098727235565058993533561753380,AoJ,5309080619656629744097856396568959,25719823394757367401489894414813184,12523993529924494865918860653868747,Anq,-249635090408391597138473973943808,AqB,As0,AmS,AmT,AmX,AmU,AmV]⟩,⟨[Ag3,Uu,PC,N4,Lx,AA,A4,AK,LH,AgP,HM,AP,Ar,As,WB,Af8,Ag7,AN,K4],[3,13561710405217736319088174550682624,23347126090544233054842617868853373,17668527301799691625042196052108288,7086364227091620021553823674509312,30152096358199140775207533282459745,ApB,34495778769010320771728572165082112,2062663691264811450847360628383744,AnA,Anr,8703306469077200379186131635039232,Ani,Anj,Ann,Ank,Anl,AqG,-794013806061246202308677871257364]⟩,⟨[Ag3,Uu,Ag,PC,N4,Lx,Bw,AA,Bn,Pl,K4,HM,AP,Ar,As,WB,Af8,Ag7,AN],[1,ABz,AoJ,7301561171355829844780183207053695,As0,AuW,18078626704417584718794330093303168,10531512978225294765236533843384011,22392419100858979671182700838283648,AqC,586355254885730717924695826144548,Arx,4035804187789483840209939589320192,AmS,AmT,AmX,AmU,AmV,ABf]⟩,⟨[Ag3,HM,PC,AK,Lx,AA,Bn,Ah,Pl,AP,AO,Bl,Ar,As,WB,Af8,Ag7,IZ,K4],[5,938354254234292910604433605372800,82515229739849825581487380016265083,32883853668249578146988570490270080,3733025927206042266013447156492800,6650141008055797468596205235923447,AqE,24609110946767623139225716451533440,As1,10282563973412035072085566412386944,26852779334713272894291438949134080,ABz,ApT,ApU,ApV,ApW,ApX,36477926797012356162479187733637632,-11445543689030932772122290863338700]⟩,⟨[Ag3,JQ,AP,Av,Ag,Lx,Ll,Bn,Is,PC,A5,A2,Ar,As,WB,Af8,Ag7,AeG,K4],[5,8133024001588542373105409335757312,179106475043512224397144437505254400,248933740723896569659644629959486464,306426705338913770945858916901289984,211548597366999499588052814021345280,362973577988460440817896064512784905,AqE,130218357351114075856998720663772160,Aqb,AsP,Au5,ApT,ApU,ApV,ApW,ApX,14768759414348441964524582355917824,-85309731850504271971149489907926220]⟩]
theorem AIk:WidePrice73.allOkay73 18 AIj=true:=by decide +kernel
@[reducible] def AIl:List FQ.C:=[⟨[Ag3,JQ,Lx,LH,FR,AhW,N4,Ll,Bn,PC,Ah,Ap,Ay,Ar,As,WB,Af8,Ag7,K4],[1,AoM,AzF,1252725210909468751237902765111552,8483865762755736065360611607622912,12506754827427634260872644510043648,11539625487817865148673486383922688,1521082379712307785230431260277045,Am5,Am4,3014727160247704191882245780737792,AnK,18963172752135853875059941612593920,AmS,AmT,AmX,AmU,AmV,An2]⟩,⟨[Ag3,Ag,Lx,Po,AK,PC,AA,Bn,AhX,T5,AP,A5,A2,Ar,As,WB,Af8,Ag7,K4],[3,5037463159237207823970950304099328,-3199225605216978216854860959309824,13066822397960106529355957712204800,16391493211813006418401664148777984,11026601190986282381414691114750077,42472621257757091448635460036563041,ApB,16266048003177084746210818671514624,Anr,3199225819518676065375514680479744,AoH,AoI,Ani,Anj,Ann,Ank,Anl,-2387695100771308944057237930211860]⟩,⟨[Ag3,JQ,AP,AS,Ab,Lx,AA,Bn,Ag,PC,Ai,A2,Ar,As,WB,Af8,Ag7,Hw,K4],[3,Ao9,AoO,19055976753274677656100902974592000,-75336148382262144905154581785836544,8779083105412164036635029565464576,ABA,ApB,16825631335832571470606515430801408,ABB,Ao2,AnA,Ani,Anj,Ann,Ank,Anl,4287217338926235691576320618674176,AuX]⟩,⟨[Ag3,JR,PC,EH,LH,AA,A4,AP,AX,AK,A5,A2,Ar,As,WB,Af8,Ag7,Lx,K4],[3,Ao9,ABB,748905271225174791415421921831424,14019854143123267173109160434086400,ABA,ApB,46661044673249030975862824062512896,4460188378329898548216572868182784,47939698680312076010062562926845696,AoH,AoI,Ani,Anj,Ann,Ank,Anl,36818791391658698382853350433637376,AuX]⟩,⟨[Ag3,JJ,Av,AP,Lx,LH,Ll,Bn,JB,PC,A5,A2,Ar,As,WB,Af8,Ag7,Ah,K4],[3,Anr,ABC,ABD,ABE,ABF,ABG,ApB,ABH,AnH,AoH,AoI,Ani,Anj,Ann,Ank,Anl,ABI,ABJ]⟩,⟨[Ag3,JJ,AP,PC,JB,Lx,Ll,Bn,Av,LH,A5,A2,Ar,As,WB,Af8,Ag7,Ah,K4],[3,Anr,ABD,AnH,ABH,ABE,ABG,ApB,ABC,ABF,AoH,AoI,Ani,Anj,Ann,Ank,Anl,ABI,ABJ]⟩,⟨[Ag3,HM,Av,LH,AP,A2,AA,Bn,FR,PC,AS,Lx,Ag,Ar,O7,WB,AhZ,Ag7,OZ],[3,Anr,ABK,ABL,ABM,AnA,ABN,ApB,AoN,ABO,ABP,ABQ,ABR,Ani,Anj,Ann,Ank,Anl,ABS]⟩,⟨[Ag3,O2,HM,LH,Ag,Av,Lx,AA,Bn,AP,PC,AS,FR,A2,Ar,O7,WB,Ag6,Ag7],[3,ABS,Anr,ABL,ABR,ABK,ABQ,ABN,ApB,ABM,ABO,ABP,AoN,AnA,Ani,Anj,Ann,Ank,Anl]⟩,⟨[Ag3,FR,Lx,Ih,Ba,AS,LH,Bn,AP,Ap,AB,An,A2,Ar,O7,WB,AhU,Ah0,Ln],[21,Avk,Avl,Avm,-374494557141203616810351058059191826,Avn,Avo,Avp,Avq,Avr,Avs,Avt,Avu,Avv,Avw,Avx,Avy,Avz,-386448965899761840718585102983850727]⟩,⟨[Ag3,FR,Bj,Ih,AS,LH,Lx,Bn,AP,Ap,AB,An,A2,Ar,O7,WB,AhU,Ah0,Lp],[21,Avk,124831519047067872270117019353063942,Avm,Avn,Avo,Avl,Avp,Avq,Avr,Avs,Avt,Avu,Avv,Avw,Avx,Avy,Avz,-261617446852693968448468083630786785]⟩,⟨[Ag3,FR,Lx,Ih,AS,OH,LH,Bn,AP,Ap,AB,An,A2,Ar,O7,WB,AhU,Ah0,OG],[21,Avk,Avl,Avm,Avn,374494557141203616810351058059191826,Avo,Avp,Avq,Avr,Avs,Avt,Avu,Avv,Avw,Avx,Avy,Avz,11954408758558223908234044924658901]⟩,⟨[Ah8,An,JF,AP,A3,Af,Aq,Ao,HN,Ag,Ar,Ai,A2,Pe,WL,Ah9,Ac8,Ah4,Wh],[1,808231623260900103084488780967763551282699236,489629850230710628159866051877519468519142712,ArF,243239555294285151708686671894601528822186016,ACa,An3,ACa,Am6,660034197144559875825071872891891084187988476,Apf,AnG,Ans,Ane,Anf,Ang,722574737647147229944602361689433657156783213,Am6,453904267501379556038592917886442308215967170]⟩,⟨[Ah8,AG,H4,AP,Af,Av,Aq,Ao,An,FS,Ar,Ap,Ay,Pe,WL,Ah9,Ac8,Ah4,Wh],[5,184005036291784026152761357965109352054024852,1712129105986417036188284827527159934379614152,As6,Ap0,As7,Aqf,Ap0,As8,As9,ArE,Ata,Atb,Aqg,Aqh,Aqi,Atc,Aqj,797481047172625570970873725711336724647637034]⟩,⟨[Ah8,Af,Rl,Ag,An,Aia,Aq,Ao,HN,AP,Ar,Ai,A2,Pe,WL,Aib,Aic,Ah4,Wh],[1,AoQ,28497348073352315312272974559215713905650374,ArG,ACb,Atd,AoR,AoQ,Am6,380076908547081226167955734456116173098346880,Apf,AnG,Ans,Ane,Anf,Ang,AoS,Am6,16856920962078329802682782081240968731902756]⟩,⟨[Ah8,Ar,Af,Ah,AP,Aia,Aq,Ao,HN,Aic,An,Ai,A2,Pe,WL,Aid,Yy,Ah4,Wh],[1,Apf,AoQ,ArG,715791698632594233048112044821871885523420668,Atd,AoR,AoQ,Am6,AoS,ACb,AnG,Ans,Ane,Anf,Ang,20269962941190429309057222657883460735182168,Am6,37126883903268759111740004739124429467084924]⟩,⟨[Ah8,AT,HN,Ah,FS,AP,Aia,Aq,A2,Aic,Ai,An,Pe,WL,Aie,Aif,Ah4,Wh],[1,AvD,AnS,ACc,Apf,ACd,ACe,AoR,Ans,AoS,ACf,ACg,Ane,Anf,Ang,AqS,Am6,385599878980879762561286653366829182236313692]⟩,⟨[Ah8,AT,HN,Ah,FS,AP,Aia,Aq,Ai,Aic,An,A2,Pe,WL,Aib,Aig,Ah4,Wh],[1,AvD,AnS,ACc,Apf,ACd,ACe,AoR,ACf,AoS,ACg,Ans,Ane,Anf,Ang,AqS,Am6,433683145199903396291514785187368802105987712]⟩,⟨[Ah8,AQ,AL,Av,Ac,Aq,AI,Af,Ao,Ar,AM,A2,Aiw,Aic,Aix,Aiy,Aco,Wh],[1,AqT,1316238000248971639040798817619885105484374516,1008585613685776614905961293418951509605779856,-266087542768087571509599604346320786971825384,AoR,678410361538240826881460359929904420090761044,AvI,AvI,AnS,AnG,Ans,Anf,AoS,Ane,Ang,Am6,AqU]⟩,⟨[Ah8,Af,AQ,AN,Ah,Aq,Ao,AP,Ac,Ar,Aiz,A2,Aiw,Aic,Aix,AU,Aiy,Wh],[1,Aqe,Atd,AnG,511722126560210716128804716913783060771927664,AoR,Aqe,891799043945430477827005707412255057035634544,Aqk,AnS,Am6,Ans,Anf,AoS,Ane,1149549782947218599348633686688475392496261136,Ang,AqU]⟩,⟨[Ah8,AL,Af,Ac,Aq,Ao,AK,AP,Ar,AN,A2,Aiw,Aic,Aix,XL,Aiy,Aco,Wh],[1,50338465793651653367800520449229265198346566,ACj,97209903695525376793158391420453100556485974,AoR,ACj,444604172168675178305070689648144040507465576,AqT,AnS,AnG,Ans,Anf,AoS,Ane,293744586458539579395768968620375710097633453,Ang,293744595296678114926014224662731533262993453,AqU]⟩,⟨[Ah8,AO,MH,AZ,Ah4,Aq,AP,Ah,Ar,F2,AL,Aiw,Aic,Aix,KH,Aiy,Ac,Wh],[1,AqR,1922406518768030980025572229847885599762863352,Ans,Am6,AoR,2134291960429975918494494764734362216276062728,As4,AnS,AqR,1418569107901226158572026643738095213927445752,Anf,AoS,Ane,Am6,Ang,ACk,AqU]⟩,⟨[Ah8,Ac,AQ,AK,AP,Aq,Aco,An,Ar,Al,A2,Aiw,Aic,Aix,BT,Aiy,Wh],[1,ACk,226756685632445859753031591850744025482918308,As4,AvI,AoR,Am6,965657854513054492848159733929436893527937196,AnS,AnG,Ans,Anf,AoS,Ane,As2,Ang,AqU]⟩,⟨[Ah8,BE,Ah,An,AP,Aq,Ao,FC,Af,Ar,Ai,A2,Aiw,Aic,Aix,Ac,Aiy,Ah4,Wh],[1,Atd,ACl,973542587882737458583909376818141214795167260,715791848880949337062281397541920879334540668,AoR,Aqe,Am6,Aqe,AnS,AnG,Ans,Anf,AoS,Ane,Aqk,Ang,Am6,AqU]⟩,⟨[Ah8,Aj,Av,A2,FS,Ii,AP,Aq,Ao,AA,Ac8,HD,Ar,At,WL,AiH,AiI,Ah4,Wh],[3,24963920940678249534570913245349163646182184,ArH,AnY,AnG,ArI,Ate,Aoj,ArJ,14225760729595759394084254602107990017748,1294485607117149664114380932133915747069503223,-1032270247779985871619885079165365793357004928,AnW,Anw,Anx,Any,ArK,Anv,111383970317424926758411670389992922168701411]⟩,⟨[Ah8,AA,HD,FS,A2,AiJ,Aq,Ao,Ar,Ac8,Ii,Av,AP,Pe,WL,Xa,AiK,Ah4,Wh],[3,AvJ,AvK,AnG,AnY,AvL,Aoj,ArJ,AnW,AvM,ArI,ArH,Ate,Anw,Anx,Any,ArK,Anv,45912687627956710805790843279936171731967792]⟩,⟨[Ah8,AiN,AiK,Ii,HD,An,Aq,Ao,FS,Ac8,Ar,AiO,A2,Pe,WL,Xa,AP,Ah4,Ap],[15,57672490403266086744945189158283024676166672,1273483243990506623662593906594994979092005046,4211233100114467895224726506962470470191586872,-5118880947967931518282481795650479565192906344,280043608349318989201712310417358882629918592,ACo,8422466200228935790449453013924940940383173744,907647715281385590104076448052671747520919472,6387487453721752640938017460316879932163279523,AvC,42742810626600154411486066409923942149409728,1659257532304874118727054590829078902598712172,AvN,AvO,AvP,9992893700192647624444767298992126120985920416,AvQ,41417609938469829420682348051501288523175138]⟩,⟨[Ah8,FS,HD,AiP,Ii,Ah4,AiQ,Aq,Ao,Av,Ar,AA,A2,Pe,WL,Xa,AP,Ac8,AiK],[3,AnG,-1034277824906685765751560570770746871137203216,26971498067378143666246404850730241426380472,ArI,Anv,22956343813978355402895421639968085865983896,Aoj,ArJ,ArH,AnW,2021802887429489891069575859983185770216036,AnY,Anw,Anx,Any,Ate,1298500761370549452377731915344677902629899799,ArK]⟩,⟨[Ah8,Ii,HD,A2,FS,An,Aq,Ao,AiT,AP,Ar,Av,Ah4,Pe,WL,Xa,AA,Ac8,AiK],[3,846045980967480259437077396184487333340487128,-1026625710302026313950595430224090842515208584,AnY,AnG,40811277891517076271814082915498819317304704,Aoj,1692091961934960518874154792368974666680974256,1086255483039846270625777153675196854266512,2005227621691556215575184625684413392975981152,AnW,9675095786550744312437399427772785405588996,Anv,Anw,Anx,Any,4572507755649307158057956042201861977547580,1283196532161230548775801634251365845385910535,256596329270394664928584828714995615469485886]⟩,⟨[Ah8,AP,HD,A2,Ao,AiU,AA,Aq,Ii,Ar,Ac8,FS,Av,At,Aal,WR,Rb,Ah4,Wh],[3,Ate,AvK,AnY,ArJ,AvL,AvJ,Aoj,ArI,AnW,AvM,AnG,ArH,Anw,Anx,Any,ArK,Anv,ACp]⟩,⟨[Ah8,Af,Rb,HD,A2,Ac8,FS,Aq,Ao,AP,AiV,Ar,Ii,At,Aal,WR,AiW,Ah4,Av],[3,31884466797094335511767317680102497168137288,247482085632208754261128510284419525683064669,-1008342671921435524226665506650686812490884214,AnY,1246630455400048969327941787104557785337261795,AnG,Aoj,1696555367482171889254178174986672827755557964,2020024407799537544411682370369290757877024454,72804846897049348561615974020105017388405864,AnW,832335450342538776871205428653285165293710338,Anw,Anx,Any,55826268416374278664380974449383586024275750,Anv,82370840475162156096018800023374101891030988]⟩,⟨[Ah8,Wh,Rb,AP,Ay,AiX,Ap,Aq,An,Ar,Ac8,FS,At,Aal,WR,AiY,Ah4,HD],[1,559317820200399468060564670107834573400267184,366360136450774970499346128677329762321396290,2915033420782332729376937694740120921644535008,3147752142450924433682840593459432522473441208,1687342760754227168383989673878983117553262064,Ans,An3,1141665067253812704673374555884482717559751072,AnS,2110325736960570667485758433472780183554186717,As4,Ane,Anf,Ang,1964246801401640622282641761732595613920956744,Am6,-1183505349887422346930444087769192731717844464]⟩,⟨[Ah8,Ar,Rb,A2,AP,Av,Aq,Ao,FS,AA,An,Ac8,AiZ,At,Aal,WR,Ii,Ah4,HD],[3,AnW,256582691494339922831330507036932652856615402,AnY,2005118519483118278797150052259909692073017280,9565993578112807534402826003269084502625124,Aoj,1692037410830741550485137505656722816229492320,AnG,4517956651430338769040669329950011526065644,ACp,1283032878848573643608749774114610294031464727,1222633243587267243168993934304822982971352,Anw,Anx,Any,846018705415370775242568752828361408114746160,Anv,-1026543883645697861367069500155713066837985680]⟩]
theorem AIm:WidePrice73.allOkay73 18 AIl=true:=by decide +kernel
@[reducible] def AIn:List FQ.C:=[⟨[Ah8,Ii,Av,AP,AA,HD,Aq,Ao,Ar,Ac8,Ai0,FS,A2,Pe,Au,Xv,Ai1,Ah4,Wh],[3,ArI,ArH,2046038899583073291846998708599912212293285856,AvJ,AvK,Aoj,ArJ,AnW,AvM,AvL,AnG,AnY,Anw,Anx,Any,ArK,Anv,35921435356716016447523157054829601173676082]⟩,⟨[Ah8,AK,Ai2,Aic,Ai3,Ar,Ah4,Aq,AP,HD,An,Ao,FS,A2,Pe,Au,Xv,Ai1,Af],[3,AvR,AvS,AvT,AvU,AnW,Anv,AvV,AvW,AvX,AvY,AqV,AnG,AnY,Anw,Anx,Any,AvZ,AqV]⟩,⟨[Ah8,Ar,Af,Ac8,Ao,FC,AP,Aq,An,HD,Wh,FS,Ab,A2,Pe,Au,Xv,Ai1,PZ],[15,AvC,ACq,6422500193704391821502762834178880408055151747,ACq,-4256351342636845404741232933229808914633373076,14261799290710381606414438995112879615853673960,ACo,4431027527845867139732580064038905172726159624,-5136387317959251108564854482581479803138842456,4859730198832335495619392556703860345105122,ACr,-52720500864913106644690105753564714445011028,ACs,AvN,AvO,AvP,1283524774093493247778237032151815675774562686,AvQ]⟩,⟨[Ah8,Af,HD,Av,Ai2,Ao,Ac8,Aq,Ai4,Ii,Ai1,Ar,FS,A2,Pe,Au,Xv,Ah4,AP],[3,68751301322640529908197635719464589786104532,-980692546027275878429342768121165243027408781,119237675000708350492449118062736194508998232,120343228836080118858134031018267248105718427,1678121950219398792055963015966991781446574342,1191330203611729677733296310045514646410310929,Aoj,128105098685368640156261451079148156315356730,804685324448379131073882690123763595830234905,238265377000822205662020930774579002528572858,AnW,AnG,AnY,Anw,Anx,Any,Anv,1927331304857617071350871077880545079234781460]⟩,⟨[Ah8,Av,HD,Ajc,Ii,AN,Aq,Ac8,AP,Ai1,Ar,FS,A2,Pe,Au,Xv,Ah4,Ao,Ajd],[1,Av0,Av1,Av2,Av3,Av4,An3,Av5,Av6,Av7,AnS,Av8,Ans,Ane,Anf,Ang,Am6,Av9,Awa]⟩,⟨[Ah8,Ajc,HD,FS,AZ,Ac8,Aq,Ah4,AP,Ai1,Ar,An,Av,Pe,Au,Xv,Af,Ao,AW],[1,Awb,Awc,ACt,Ans,Awd,An3,Am6,ACu,Awe,AnS,ACv,ACw,Ane,Anf,Ang,ArL,ArL,ACx]⟩,⟨[Ah8,Aje,HD,An,Ay,AP,FS,Aq,Ai1,Ar,Ap,Ajf,Pe,Au,Xv,Ag,Ah4,Ac8],[1,ACy,ACz,ACA,ACB,AqT,ACC,An3,ACD,AnS,Ans,ACE,Ane,Anf,Ang,ACF,Am6,ACG]⟩,⟨[Ah8,A2,HD,Av,Ah4,AN,Aq,Ao,Aji,Ai1,Ar,Ii,AP,Pe,Au,Xv,Ajj,FS,Ac8],[1,Ans,Av1,Av0,Am6,Av4,An3,Av9,Av2,Av7,AnS,Av3,Av6,Ane,Anf,Ang,Awa,Av8,Av5]⟩,⟨[Ah8,Av,HD,AZ,FS,Ah4,Aq,Af,Aji,Ai1,Ar,An,AP,Pe,Au,Xv,AW,Ao,Ac8],[1,ACw,Awc,Ans,ACt,Am6,An3,ArL,Awb,Awe,AnS,ACv,ACu,Ane,Anf,Ang,ACx,ArL,Awd]⟩,⟨[Ah8,HD,An,Ay,AP,FS,Aq,Ajk,Ai1,Ar,Ap,Ag,Pe,Au,Xv,Ajl,Ah4,Ac8],[1,ACz,ACA,ACB,AqT,ACC,An3,ACE,ACD,AnS,Ans,ACF,Ane,Anf,Ang,ACy,Am6,ACG]⟩,⟨[Ah8,HD,FS,AP,A2,An,Aq,Ao,Ajo,Ai1,Ar,Ah4,AK,Pe,Au,Xv,Ajp,Af,Aic],[3,AvX,AnG,AvW,AnY,AvY,AvV,AqV,AvS,AvZ,AnW,Anv,AvR,Anw,Anx,Any,AvU,AqV,AvT]⟩,⟨[Ah8,HD,FS,AP,An,Ac8,Aq,FC,Af,Ai1,Ar,Ab,A2,Pe,Au,Xv,Ajo,Ah4,Ao],[3,ACH,AnG,2850971363799552796855567972577803391643561900,887038602174687542602907908674644553461535660,ACI,Aoj,-850437145407439359701118922652030794514290880,Awf,ACJ,AnW,-9433304698963801787082159994894917667263892,AnY,Anw,Anx,Any,ACK,Anv,Awf]⟩,⟨[Ah8,Ajo,HD,Ajq,Ah4,AP,Aq,AN,Ii,Ai1,Ar,FS,A2,Pe,Au,Xv,Av,Ao,Ac8],[1,Av2,Av1,Awa,Am6,Av6,An3,Av4,Av3,Av7,AnS,Av8,Ans,Ane,Anf,Ang,Av0,Av9,Av5]⟩,⟨[Ah8,Af,HD,Ajq,AZ,Ao,AP,Aq,Ah4,Ai1,Ar,An,F8,Pe,Au,Xv,AO,Ajr,Ac8],[1,ACL,-342326134423974025996721183094012420509869392,27477495708607038665028599041850639435961840,Ans,ACL,AqT,An3,Am6,85593239966226895162116414412975936643150872,AnS,254036061466849846123225432089355036145387724,342326125585835490466475927051656597344509392,Ane,Anf,Ang,AqR,13987964787576972434853755549474235633114516,427967306033674025618312624122419561138236573]⟩,⟨[Ah8,HD,Ao,AP,Ajx,Ah4,Aq,An,Ajy,Ai1,Ar,FS,A2,Pe,Au,Xv,AK,Af,Aic],[3,AvX,AqV,AvW,AvS,Anv,AvV,AvY,AvU,AvZ,AnW,AnG,AnY,Anw,Anx,Any,AvR,AqV,AvT]⟩,⟨[Ah8,Ap,HD,Ao,An,Ajx,A2,Aq,AP,FS,Ai1,Ar,Ab,Ii,Pe,Au,Xv,Ah4,Ac8],[1,2225806105927917947690168162881464054192514,Awc,563990355463722349203825724217511910937270568,13684356326368006265723107449458895685209936,Awb,111152536710295011928825627762490548687266640,An3,668328610201323091016609795417178508412552016,60152935758778992220034882065365701936492968,Awe,AnS,-4628305636939879227487498773552615258549640,ArL,Ane,Anf,Ang,Am6,Awd]⟩,⟨[Ah8,Av,HD,An,Ah4,AP,Aq,Ajz,Ii,Ai1,Ar,FS,A2,Pe,Au,Xv,AjA,Ao,Ac8],[3,29375898688731029102941699828365909373377684,-1026978403271922077990163549282037261529608176,21110474989336791481309782514905695349516016,Anv,2001388676449050990648184327737940308838300492,Aoj,5306070268793389389115614137930639817414500,850971181693025330634703471284635614332434300,256779719898680685486349243238927809929452616,AnW,AnG,AnY,Anw,Anx,Any,9116838937946060164194492104567784144027424,1701942363386050661269406942569271228664868600,1283901918101022076854937872367258683414709719]⟩,⟨[Ah8,HD,Ah4,An,AjE,AP,Aq,A2,FS,Ai1,Ar,Av,AA,Pe,Au,Xv,Ii,Ao,Ac8],[3,ACH,Anv,41053068979104018797169322348376687055629808,ACK,2004985830603969273049829386251535525237656048,Aoj,AnY,AnG,ACJ,AnW,9433304698963801787082159994894917667263892,4451612211855835895380336325762928108385028,Anw,Anx,Any,Awf,1691971066391167047611477172652535732811811704,ACI]⟩,⟨[Ah8,H5,AK,AjF,AA,Ah,Aq,HG,Aic,HD,Ah4,FS,Pe,WL,AjG,Aig,AP,Wh],[3,AnW,ACM,ACN,Awg,ACO,ArM,ACP,ArN,ACQ,Anv,As5,Anw,Anx,Any,AqW,ACR,Atf]⟩,⟨[Ah8,HD,HG,AS,Av,Ag,Aq,AP,AjH,Aic,HN,FS,Pe,WL,AjG,Aig,Ah4,AdL],[3,1438803255576810571736090428659907834199996536,597061140567157565566409179965691489432182320,677313870063769678368801033001211786308757384,166901401495053487346259760730602920777434016,605398063690899207553896222185188298015845688,4863765293641206952849128928305901633300647762,2204914976488238273571124060445905395155010712,AnY,1259416837327812960331933363653865550315770425,AnW,AqR,Anw,Anx,Any,267194143386706429080662986599206128367841198,Anv,375317471540203642141754248502091660291828720]⟩,⟨[Ah8,H5,HD,X8,Aic,Ah4,HN,Aq,AK,AjK,HG,FS,Pe,WL,AjG,Aig,AP,Ah],[1,ACS,ACT,ACU,ACV,Am6,ACW,ACX,ACY,ACZ,AC0,AC1,Ane,Anf,Ang,AC2,AC3,AC4]⟩,⟨[Ah8,HG,HD,AjL,AK,HN,Aq,FS,AjM,Ay,Ag,Aic,Pe,WL,AjG,Aig,Ah4,AP],[1,AC5,AC6,AC7,Awh,AnS,Atg,AC8,Ans,AC9,ADa,Ath,Ane,Anf,Ang,AqS,Am6,ADb]⟩,⟨[Ah8,AjU,H5,AjV,Ah4,HG,Aq,AK,Aig,FS,HD,Aic,Pe,WL,AjG,Ah,AP,HN],[1,ACZ,ACS,ACU,Am6,AC0,ACX,ACY,AC2,AC1,ACT,ACV,Ane,Anf,Ang,AC4,AC3,ACW]⟩,⟨[Ah8,AjW,HG,AjX,AK,Ag,Aq,FS,Aig,Ay,HD,Aic,Pe,WL,AjG,AP,Ah4,HN],[1,Ans,AC5,AC7,Awh,ADa,Atg,AC8,AqS,AC9,AC6,Ath,Ane,Anf,Ang,ADb,Am6,AnS]⟩,⟨[Ah8,AjY,H5,HG,Aic,AjW,Ag,Aq,AK,Aig,HD,AjZ,Pe,WL,AjG,AP,Ah4,AA],[1,306333142241189326345565242249409589379227898,AnS,532548274671399575465229837835153348755576744,1360302112727306653490596215289563903664702995,Awg,455979756760386021722314957620977328706979160,680758597595699984236424548697025157540769734,727525584288897789677883874105859579845505304,223421357360050095414499818495679479012058426,1616905124299315464488192912282286009402753880,105392891698901000127556153952914851896501080,Ane,Anf,Ang,334265442898158394720141830820740227995431920,Am6,64712592687878863286175609532449944671185952]⟩,⟨[Ah8,Aj0,FS,Aic,HG,Ag,Aq,Ay,Aig,AP,HD,Aj1,Pe,WL,AjG,AjZ,Ah4,HN],[1,Ans,402560289300958575547397417596647401958533470,Ath,467326042591035430563615177011518497374590182,780945051748325235852801414130189506593950994,Atg,804916987205948726124436351068864002691588226,AqS,1213451889839582912449528432050721830301363114,1016212409996236007994987710265878613194390996,Awh,Ane,Anf,Ang,310840034782709257960023889712172073024806356,Am6,AnS]⟩,⟨[Ah8,AP,HD,Aic,Aj2,H5,Aq,AK,Aig,FS,Aj3,HG,Pe,WL,AjG,Ah,Ah4,HN],[8,5531766516389250652514560896974859377466346765,9706862222090832070492516762436923039209221424,8099641989987222309466762867418790638336689488,616929465113698337317675956849750417263030882,84664233757971209796100129125151473288594673,8228843692596830792349403244473921851307092344,6243404062892916274301884172272025267725821791,1389831585761653489250568997265761461956333912,791822902665234635393681974172370297528716914,692438084385547816877324586497451704993683540,3341890539177158510629827148494974419783442762,8849620316398461844416460319023379857704,294400479540228582451832411508219089820014648,130046162705447318990213859245597799042220112,2432815762836119581506024507370299703165337007,70705108284241962048338846585322880000,49692409139843409258178693837459296267516687]⟩,⟨[Ah8,Aj4,HD,Ag,AP,AK,HG,Aq,Ay,Aig,FS,Aj5,Aic,Pe,WL,AjG,Ah4,HN],[1,Ans,AvD,314684999574261348912765579561931397056741460,622086013818784478128907847981766500666877340,621680069565418515920047779424344146049612712,311906025199680801583603232155432460862187004,Atg,338656935031884839184400516500605893154378692,AqS,247140271909603946567385472740561365446130292,125105823846734547380584749500697220097276240,Ath,Ane,Anf,Ang,Am6,AnS]⟩,⟨[Ah8,Ah4,HD,Aj8,Aic,Aj9,H5,Aq,AK,Aig,FS,HG,Pe,WL,AjG,Ah,AP,HN],[351,3102186625971116084870866893931041360000,373449575459570898420856716619691212877946965008,32385741714035430061775063092337382412702715684,305708970369036662673781306281594530667348265285,19741742883638346794165630619192013352416988224,2210877684916347132592058020544754248458453503,410703338954338667168402981877698229815772662594,263711458993481072823171160023111117335551482097,53884171976485015961715441251263154344809295246,39753781758485968618603913766216968944334580518,132821650624478829356400666605703837081738235198,388277091381982513423772196497150791256763,12916821039827529055074147054923112565853142681,5705775388701501120695633074400603432977407414,111945133956331576359694716146791668622035984249,265725436573633241590242143494728267630462804099,3684020022225269278414425336939793265815932417]⟩,⟨[Ah8,Aig,FS,AP,AK,HN,Aq,Aka,Akb,Aic,HD,Ay,Pe,WL,AjG,H5,Ah4,HG],[108,6722975622506982496636885947084019811603833761,17214354650924210353689675480734049277134134880,68763411994906960229401249996678319270299958036,110604222182398441277531798345764336846534187232,1133544622223159777973669334443013312558748436,195367645346984592954437512412424264466292465001,36069439201570701220086377314609887653010608249,33352695978372598337358959099621029684913955036,25066911367900123920080730098127354143898589731,75480483275760494470853682746686416322941422436,14947265406477890797742336811848022652016638008,119469874271379234899622214306815628079004,3974406473793085863099737555360957712570197748,1755623196523538806367887099815570287069971512,680270056897337579259094775552232076448754924,954518961837266487652574428901858880000,29386647991497939662513567555930240269043971420]⟩,⟨[Ah8,Aig,Ah,Akc,AA,H5,Aq,HD,Akd,FS,Ah4,Aic,Pe,WL,AjG,AK,AP,HG],[3,AqW,ACO,Atf,Awg,AnW,2042275792787099952709273646091075472622309202,ACQ,ACN,As5,Anv,4080906338181919960471788645868691710994108985,Anw,Anx,Any,ACM,ACR,ACP]⟩,⟨[Ah8,Aig,AP,Ag,AS,H5,Aq,HD,HG,FS,HN,Aic,Pe,WL,AjG,AK,Ah4,Ake],[3,417321132002787885937364686000042792484572686,1742023428255320448262960487293325680795088624,786801508268664301255744108961199267156896236,276975233754219126750929834598980681997473416,18765873577010182107087712425104583014591436,3812876373328636754852217032500044984483527346,2739903823582849864494171823467158923211669432,984889194492034662446221903417852871733738664,340210968773559726827463526970729593135374064,31617867509670300038266846185874455568950324,2310305757640383158328845259459722199132890841,Anw,Anx,Any,1315602611088750899113669520852659137375289428,Anv,2349304062485511701968564124233543961731614]⟩]
theorem AIo:WidePrice73.allOkay73 18 AIn=true:=by decide +kernel
@[reducible] def AIp:List FQ.C:=[⟨[Ah8,JS,HD,Ah4,AP,Av,GG,Akf,Aic,Ah,A5,A2,Pe,WL,AjG,Aig,Akg,Wh],[5,654682590549398679009651322797151307684400984,17626658268806632690049533895097369098785168600,Aqj,26542276563709141530509962443095567873563977288,49110313984069277670850229461436662205487539928,11079832407503338577604246947337635137767958760,26331437800069602323339612680589819290950484610,Aqf,43948008281812358150246976672733211610482003488,Awi,Awj,Aqg,Aqh,Aqi,6824203674182895898079769676933593162178605970,1225392279287663221110378381242670884396232368,10214447423630415702529158667111425291173863600]⟩,⟨[Ah8,AS,HG,Akh,AA,HD,Aq,AP,Aic,Wh,FS,A2,Pe,WL,AjG,Aig,Ah4,Aki],[72,20247052968500221760615233111861059287738157096,20650943957924764325289244970607232125521306696,41547617402679331895318431482699942945490729908,151800539291713759978212469140265405929107052,57576858016589057279358480570743791437902640012,95925113619149690759776172319252177881605824056,47805692637485067385500062205934590030576328312,51031257524106787156569322687782234525188212432,34974140021324912707365201441346481872929023747,4224172681547547378353383436888020264826253024,8163240682768050951109137306626784917385059088,79646582847586156599748142871210418719336,2649604315862057242066491703573971808380131832,1170415464349025870911924733210380191379981008,14381144219790124128788500735728938965190866749,636345974558177658435049619267905920000,1209209786080331571488509406663496926005002240]⟩,⟨[Ah8,Aek,AP,GG,Akj,AA,AK,Aq,Aic,Aig,HD,FS,A2,Pe,WL,AjG,JS,Ah4],[15,2434516546843541650519572474279295946146349656,2427116096004641661576049310998437903729292680,5917341597352869972419194842057220856062190640,3004206785684051182019181325513752330902382592,5057028674835740557895067406450198071890348148,10955202543063981494760166084493661883719606940,24285895529051673707516983307025775694310523546,6330015125793425858388328152773060223771567389,1340675136812726582078837980782278137866736742,1239870341789657731380691010894490512774517112,ACr,ACs,AvN,AvO,AvP,AvB,AvQ]⟩,⟨[Ah8,JS,Ah4,An,Ab,AS,AP,Aq,HD,Aic,Wh,Ai,A2,Pe,WL,AjG,Aig,FC],[3,AqX,Anv,620606311589797726846643293390990797349030472,-3962826871450993036577715008158081987749211372,1746330327351350262121034643431897545075845784,2852359858142076321282887799022575923170734792,Awk,ADc,Awl,1707057739933315965603294053500752723156320,ADd,AnY,Anw,Anx,Any,AqY,520938048063687041010656262189226660679613416]⟩,⟨[Ah8,HD,Aic,AP,X8,FY,Akf,Akp,Aig,GG,A5,A2,Pe,WL,AjG,JS,Ah,Ah4],[5,ADe,Aqf,ADf,ADg,ADh,ADi,ADj,ADk,ADl,Awi,Awj,Aqg,Aqh,Aqi,ADm,ADn,Aqj]⟩,⟨[Ah8,HD,Aic,GG,JS,X8,FY,Aq,AS,Aig,Ah4,A5,A2,Pe,WL,AjG,Akq,Akr],[1029,ADo,ADp,ADq,ADr,ADs,ADt,ADu,ADv,ADw,ADx,ADy,ADz,ADA,ADB,ADC,ADD,Awm]⟩,⟨[Ah8,Aig,HD,X9,Akz,GG,JS,Aq,Ah,AS,FY,A5,A2,Pe,WL,AjG,Aic,Ah4],[33,6897129612736521960707564872258976502439539802,16544469843057079189506944824850755225068454040,14947815220253819358585669657667867731318734816,9181322318489181320094286342021603268545634176,10739750264062759607413987579738014921310857216,277110575976742651799450072360384712209479680,25795459981674017795598514073690954333554119014,Awm,6574545698158142966521811202564668996994610896,3033614110885464736596549970906635346119680024,2904118718563938822617951112860513932068048954,6645604031499295508542972378397790352536201036,36504683805143655108217898815971441913029,1214401978103442902613808697471403745507560423,536440421159970190834632169388090921049157962,41559543458985201249393171137866484686226481043,291658571672498093449397742164456880000]⟩,⟨[Ah8,Aig,HD,FS,AS,JS,Aq,GG,AkA,AP,Ap,Ay,Pe,WL,AjG,Ah4,Aic,AkB],[11,1115769357284508763666431288190557428617313240,2276256460598381725678008976237242341948469664,2038104914610006300978218343982339700389451256,1897448571106669803233302644048829809307315632,92370191992247550599816690786794904069826560,16881403589284995827852137042500694616555773196,3390659552505436411490758228817547056458615320,1672654615014267119579599229575871199268255384,3677333708176740355055738805447684272042130264,1247161770978452228641673755179092140156050694,1683912056163821897239340113015158866144219744,12168227935047885036072632938657147304343,404800659367814300871269565823801248502520141,178813473719990063611544056462696973683052654,97219523890832697816465914054818960000,5570264224268077187145091361351785056704426823,ADE]⟩,⟨[Ah8,Aig,HD,JS,GG,Ah4,AkN,Akf,Aic,FY,A5,A2,Pe,WL,AjG,AP,Ah,AjV],[5,ADk,ADe,ADm,ADl,Aqj,ADj,ADi,Aqf,ADh,Awi,Awj,Aqg,Aqh,Aqi,ADf,ADn,ADg]⟩,⟨[Ah8,Aig,AjV,GG,Aic,JS,AkO,Aq,Ah4,FY,HD,A5,A2,Pe,WL,AjG,AS,AkP],[1029,ADw,ADs,ADq,ADp,ADr,ADD,ADu,ADx,ADt,ADo,ADy,ADz,ADA,ADB,ADC,ADv,Awm]⟩,⟨[Ah8,Aig,JS,AP,HD,Aic,Akf,Ag,AkQ,FY,A5,A2,Pe,WL,AjG,Av,Ah4,AkR],[55,23994003297859776366231673110712398328095347670,3115729526591219188094501083924094268058865384,92455841159431464623599723399236476110853442080,71319871873307971160194968840733956592550491400,112258339067765365074986142019262398366301000095,44499077633635648696035931475813805212282604310,68069061417871507142933444951165409792686037168,40857789694521662810116634668445701164695454400,40162577093493398733413447083822584186056637560,4840197864273231371029918521434189886780081590,11076006719165492514238287297329650587560335060,60841139675239425180363164693285736521715,2024003296839071504356347829119006242512600705,894067368599950318057720282313484868415263270,2976267660160897515922509206189379822299391648,486097619454163489082329570274094800000,5307757133259962870190835259980239495419465168]⟩,⟨[Ah8,Aig,JS,Aic,AP,HD,Aq,FS,AkQ,AkS,Ap,Ay,Pe,WL,AjG,GG,Ah4,AS],[19,2091400097844669733090868020860449895419817126,159548513441154860126956102268100288847882240,10770500297844851857828928376599492728964306129,6023433989053333239762211799619753250638400124,2946743002186822678350731638676496205607882060,28009653198292274258984466139145699433939675722,4669497853890002145358874982961359840783893786,2232482230338933914060270031505829269321882272,ADE,2154188513508235667653800122582068242087723926,6355979828428393426239262816183593661855449862,21017848251446346880489093257680527162047,699201138908042883323101977332020338322534789,308859636425437382601757915708294772725272766,6020755889589908397514705463761613798054793446,167924632175074659864804760640141840000,2949086934114120468432549339021731905914629396]⟩,⟨[Ah8,Aig,HD,Aic,GG,Av,Aq,FS,AP,AkW,Ap,Ay,Pe,WL,AjG,JS,Ah,Ah4],[1,AqZ,257903418617546834376498311381268253487606792,Aq0,581825599493794534712744332135049056238089208,180887651634293764797066548133737523244516424,Aq1,407895073849243301714925029063056710557692016,160954210863676119455601640373145483887041352,853528869966657982801647026750376361578160,Ans,820921340850802904627019185468091928489063864,Ane,Anf,Ang,AoP,374672319340539739769596018662468665001219664,Am6]⟩,⟨[Ah8,JT,AP,X8,Ak6,Aq,HD,HG,A5,Ah4,Aig,A2,Pe,WL,AjG,AK,Aic,An],[1,AoP,Ati,Atj,Atk,Aq1,Atl,Atm,ApZ,Am6,AqZ,Ape,Ane,Anf,Ang,ArO,Aq0,Atn]⟩,⟨[Ah8,Aig,HD,Ak7,Ak8,Ah4,JT,Aq,AP,AK,HG,A5,A2,Pe,WL,AjG,AX,Aic],[3,AqY,Awn,As3,Awo,Anv,AqX,Awp,2852937509287004205176943686926871641556747852,4104827712430186592059236832161245962098763140,Awq,Aqm,Aqn,Anw,Anx,Any,50474278415530336405094750870944850605892148,Awr]⟩,⟨[Ah8,X9,Ald,HG,Aic,JT,Aq,HD,AK,An,A5,A2,Pe,WL,AjG,AP,Aig,Ah4],[1,Atj,Atk,Atm,Aq0,AoP,Aq1,Atl,ArO,Atn,ApZ,Ape,Ane,Anf,Ang,Ati,AqZ,Am6]⟩,⟨[Ah8,Aig,AI,Ale,Alf,Ah4,JT,Aq,AK,HG,A5,A2,Pe,WL,AjG,AP,Aic,HD],[3,AqY,ADF,As3,Awo,Anv,AqX,Awp,ADG,Awq,Aqm,Aqn,Anw,Anx,Any,ADH,Awr,Awn]⟩,⟨[Ah8,AjV,Aln,HG,Aic,Ah4,JT,Aq,HD,AK,An,A5,A2,Pe,WL,AjG,AP,Aig],[1,Atj,Atk,Atm,Aq0,Am6,AoP,Aq1,Atl,ArO,Atn,ApZ,Ape,Ane,Anf,Ang,Ati,AqZ]⟩,⟨[Ah8,Aig,AI,HG,Alo,Ah4,JT,Aq,AK,Alp,A5,A2,Pe,WL,AjG,AP,Aic,HD],[3,AqY,ADF,Awq,Awo,Anv,AqX,Awp,ADG,As3,Aqm,Aqn,Anw,Anx,Any,ADH,Awr,Awn]⟩,⟨[Ah8,AkW,Alw,HG,Aic,JT,Aq,HD,AK,An,A5,A2,Pe,WL,AjG,AP,Aig,Ah4],[1,Atj,Atk,Atm,Aq0,AoP,Aq1,Atl,ArO,Atn,ApZ,Ape,Ane,Anf,Ang,Ati,AqZ,Am6]⟩,⟨[Ah8,Aig,AI,Aic,Ah4,AA,JT,Aq,AK,HG,A5,A2,Pe,WL,AjG,AP,Alx,HD],[1,AqZ,ADI,Aq0,Am6,33222754508703561945329010400588045556472352,AoP,Aq1,ArO,375099083775523068760996842175843853182008744,ApZ,Ape,Ane,Anf,Ang,911579142849705585968996148238208378431847920,ADI,1008101586168592971898491995732955959851624280]⟩,⟨[Ah8,JK,GF,AP,HD,Ah4,HG,Aq,JC,Aic,A5,A2,Pe,WL,AjG,Aig,Ah,Wh],[3,AnW,Ato,Atp,Atq,Anv,Atr,ArM,ArD,ArN,Aqm,Aqn,Anw,Anx,Any,AqW,Ats,Atf]⟩,⟨[Ah8,JK,GF,Aic,JC,Ah4,AP,Aq,HD,HG,A5,A2,Pe,WL,AjG,Aig,Ah,Wh],[3,AnW,Ato,ArN,ArD,Anv,Atp,ArM,Atq,Atr,Aqm,Aqn,Anw,Anx,Any,AqW,Ats,Atf]⟩,⟨[Ah8,H5,FS,Ag,AS,AP,Aq,Aic,HD,HG,HN,Ah4,Pe,WL,Aib,Aly,Ai,Wh],[81,510202542673003184444321081664174057336566193,5227533353984513287107658605717926140047528643,17331289349570804274859621319883161445882393760,15366465268417288956319196009665221635606145034,50917617635795715065870795727436092849299552285,102797306619874119632083871773550267767504415046,62528610916289418023804810109363446190138876003,66258419172182530649840285375065362870285388070,22694927354007959853065317437020326805208394807,850158466667369833480252000832259984419061327,715889221377949865739430821676394160000,89602405703534426174716660730111721059253,2980804855344814397324803166520718284427648311,1316717397392654104775915324861677715302478634,11295862212825099060732469291491957924624241890,11839248847767515336172041405611815464396739045,6075978704504192875668179274529917942648959634]⟩,⟨[Ah8,JS,HD,AS,FY,AP,GG,Aq,Aic,Av,Ah4,FS,A2,Pe,WL,Aib,Aly,Wh],[3,AqX,ADc,1049385084223182080345654071372336706695138492,38169465769185227464368639334285020515838410,1572977769193295640125232572906309307956835438,658775777358982954311011932725275817864868882,Awk,Awl,1481807286168340982257756032904446096689063334,Anv,AnG,AnY,Anw,Anx,Any,AqY,ADJ]⟩,⟨[Ah8,JT,AP,Aic,Jt,Ah4,Ag,Aq,AS,An,Ai,A2,Pe,WL,Aib,Aly,HD,Wh],[3,AqX,2835259220945194101725777122943139648326538976,Awl,512387729465245931232100924149508523257515508,Anv,674313649531543673846859323306649133834721924,Awk,713004549822417289878277457093162361138716860,773981913057654359682846354508413270504138980,ADd,AnY,Anw,Anx,Any,AqY,-251918731947818017317508561181962662413788800,ADJ]⟩,⟨[Ah8,JK,HG,AP,HD,Ah4,JC,Aq,GF,Aic,A5,A2,Pe,WL,Aib,Aly,Ah,Wh],[3,AnW,Atr,Atp,Atq,Anv,ArD,ArM,Ato,ArN,Aqm,Aqn,Anw,Anx,Any,AqW,Ats,ADK]⟩,⟨[Ah8,JK,GF,Aic,JC,Ah4,AP,Aq,HD,HG,A5,A2,Pe,WL,Aib,Aly,Ah,Wh],[3,AnW,Ato,ArN,ArD,Anv,Atp,ArM,Atq,Atr,Aqm,Aqn,Anw,Anx,Any,AqW,Ats,ADK]⟩,⟨[Ah8,FS,HD,Ii,Hv,AS,HG,Ao,AP,Ap,Ar,An,A2,Pe,WL,WR,Alz,Ah4,Wh],[21,Aws,Awt,Awu,-42862274916783139392267436043718370285314927309,Awv,Aww,Awx,Awy,Awz,AwA,AwB,AwC,AwD,AwE,AwF,-42270123541404538358960467504835245810808738366,AwG,81970507803664148477038539114484921296232789975]⟩,⟨[Ah8,FS,Jb,Ii,AS,HG,HD,Ao,AP,Ap,Ar,An,A2,Pe,WL,WR,AlA,Ah4,Wh],[21,Aws,14287424972261046464089145347906123428438309103,Awu,Awv,Aww,Awt,Awx,Awy,Awz,AwA,AwB,AwC,AwD,AwE,AwF,-27982698569143491894871322156929122382370429263,AwG,81378356428285547443731570575601796821726601032]⟩,⟨[Ah8,FS,HD,Ii,AS,AlB,HG,Ao,AP,Ap,Ar,An,A2,Pe,WL,WR,Aic,Ah4,Wh],[21,Aws,Awt,Awu,Awv,42270123541404538358960467504835245810808738366,Aww,Awx,Awy,Awz,AwA,AwB,AwC,AwD,AwE,AwF,592151375378601033306968538883124474506188943,AwG,165918603511094624161652505585272288443344077764]⟩,⟨[Agh,AK,AP,Ul,Fh,AA,KB,An,AB,A5,A2,Aq,GC,Jw,Gt,Nt,Fd,Ri],[1,Aok,AoE,AoF,AnT,Am2,AnT,Aqq,Am7,An8,AnV,AmW,AmY,AmZ,Am0,Am1,AnT,AEG]⟩]
theorem AIq:WidePrice73.allOkay73 18 AIp=true:=by decide +kernel
@[reducible] def AIr:List FQ.C:=[⟨[Agh,MX,AP,Ul,Fh,AA,KB,An,AB,A5,A2,AK,GC,Gc,Gt,NC,Fd,Ri],[1,AmW,AoE,AoF,AnT,Am2,AnT,Aqq,Am7,An8,AnV,Aok,AmY,AmZ,Am0,Am1,AnT,AEG]⟩,⟨[AlF,An,Bm,Ah,AP,HM,AA,FR,AB,AM,A2,Ar,Jw,IL,UB,AlG,Ai,MX],[1,2719152200674059613608176945607089775358078236286,1446506997373769874103368179690068803471461032120,3804195115248806649077645776557449515051620347260,661822506631348880261427564983815372816368481706,AFh,Am2,AFh,67677396362106542220552778848746654190200602670,732570884696642783234456311818504968065380408792,Ant,AmW,AmY,AmZ,Am0,Am1,455191636877152196549921066074866325875397994674,1595513737186119732713280783003019606330766307160]⟩,⟨[AlF,AG,Me,Ah,Af,EH,AA,Ao,Az,An,AB,FR,A2,Ar,Jw,IL,UB,AlG,MX],[15,1620332332538172723729210035671224479158156241586,15216275630453857216633682552666134135439290515456,ArU,Apj,ArV,AoU,Apj,ArW,ArX,Aq5,ApD,AoV,AoW,AoX,Ao4,AoY,AoZ,AtW]⟩,⟨[AlF,Af,KO,Ah,Az,An,AA,Ao,FR,Me,AB,Ap,Ay,Ar,Jw,IL,Ww,AlH,MX],[5,AoF,Ap3,Ao5,AFj,AFk,Aos,AoF,Ao5,Ao5,Aoc,AoD,AFl,Aot,Aou,Aov,Aow,Aox,ArY]⟩,⟨[AlF,AT,HM,Ah,Az,BJ,FR,PD,An,Ai,A2,Ar,Jw,IL,AaH,AlH,AA,Op],[1,At1,Am7,Aw5,Aw6,Aw7,Am7,Aw8,Aw9,Axa,Ant,AmW,AmY,AmZ,Am0,Am1,Axb,318497513898373780249719635652119550396746307538]⟩,⟨[AlF,AT,HM,Ah,FR,Az,BJ,A2,PD,Ai,An,Ar,Jw,IL,Nt,AlH,AA,ZU],[1,At1,Am7,Aw5,Am7,Aw6,Aw7,Ant,Aw8,Axa,Aw9,AmW,AmY,AmZ,Am0,Am1,Axb,AFn]⟩,⟨[AlF,AT,HM,Ah,FR,Az,BJ,Ai,PD,An,A2,Ar,Jw,IL,Ww,AlH,AA,O1],[1,At1,Am7,Aw5,Am7,Aw6,Aw7,Axa,Aw8,Aw9,Ant,AmW,AmY,AmZ,Am0,Am1,Axb,AFn]⟩,⟨[AlF,Af,Ac,An,Cp,AA,Ao,Ah,AB,Ai,A2,Ar,G1,Pa,W2,AlJ,PL,Az,MX],[1,Aod,At3,AtX,Axd,Am2,Aod,AtY,Am7,AnL,Ant,AmW,745213916099330583458762376049059005274213036652,AmZ,Am0,Am1,AmY,AtZ,At0]⟩,⟨[AlF,Af,Ac,An,Cp,AA,Ao,Ah,AB,Ai,A2,Ar,Yo,G3,MX,AlL,PO,Az,Og],[1,Aod,At3,AtX,Axd,Am2,Aod,AtY,Am7,AnL,Ant,AmW,Am0,704173911058649848657162130674454894391029852710,At0,Am1,AmZ,AtZ,AmY]⟩,⟨[AlF,Ac,Ah,Af,Ku,AA,Ao,PL,Qr,AB,AO,A2,Ar,MX,Cp,AlO,PO,Av,Aaa],[1,-728816446028701534573663379978037512786306331536,At4,AFo,861183800801577813509862430593437504582820203602,Am2,AFo,AmY,1542867718679536693908188394108253007985227390592,Am7,AnL,Ant,AmW,3112472806103572717475043920287524923697838173416,1102493265916248183242124874166160731077498482624,Am1,AmZ,1812325040428310984308325965455801251416497155072,Am0]⟩,⟨[AlF,Af,Ac,An,Ku,AA,Ao,Ah,AB,Ai,A2,Ar,MX,Cp,AlO,PO,PL,A5,Aaa],[1,Aod,At3,2057156958239382258544251192144337343980303187456,604039181021655031191831031575395336585282305170,Am2,Aod,At4,Am7,244831917811071274235925226688536092563806032384,612457423547804178645260551840158320412258622208,AmW,At0,Axd,Am1,AmZ,AmY,480180214706203011807880382106961574407309527296,Am0]⟩,⟨[AlF,AlP,Ac,Az,AZ,MY,Lm,Ai,An,Fa,FR,Ar,PD,AlO,Og,FK,Aaa],[1,Am7,1476170085803794831910586368354283949368690633712,3503999357960900237342060256496151343103117123584,942103467430182640955246662552235197658575097344,AmZ,ArZ,3897760002782516377101724797709798640059153083904,Aqq,AoE,Aoc,AmW,Am2,Am1,AmY,Ao5,Am0]⟩,⟨[AlF,Ac,AK,Ci,Ah,Ku,AA,FK,An,AB,Ar,MX,Cp,AlO,PO,PL,AO,Aaa],[1,6423320897115200384140037985431215980367356912,1128634027274955955522887706398073663650197598720,Ant,At4,493563917338669446030960721611703140199483359378,Am2,AnT,2940959067703266939831213671853874915066694753792,Am7,AmW,1641993272251939247559437084360587466164490796520,AnV,Am1,AmZ,AmY,AnL,Am0]⟩,⟨[AlF,Aj,Av,A2,FR,Ah,Af,AA,Ao,EH,MX,Lx,AB,Ar,As,IL,Xm,AlH,KU],[3,6833589687871106448208814930657080486110679137024,15462113595838395716713662880599148844247904413184,Aor,AnL,9409688000202690988381346021711814479268108913152,AFJ,AnI,AFJ,3204780716441515435116813505762183682931568843520,4927445354645725419456632264197931846783520589752,-4409973063664992732968499496664642924309993930496,Aoq,Anz,AnB,AnC,Anu,AnD,1713031720404374552743018634763822352476689276916]⟩,⟨[AlF,AbX,AB,AN,TU,Ih,Lm,Ao,AK,Af,PD,Lx,A2,Ar,Jw,IL,NC,AlL,KX],[3,10326625375869395084779330224516768944844390990336,Aoq,3615577041670431893555057972707377724135275260928,13870488293242840662993917404063889547363684366848,916937375666704096397984202804954465576282077184,1164660900645145474250400219075783423391593487089,1885434749653518972829200796855425799083169777664,8921600586080299349225142764704150136191150907392,51559998320110780033232391245516867930605623296,AnI,-916937375666704096397984202804954465576282077184,Aor,Anz,AnB,AnC,Anu,AnD,-8072508907191294720203069322305804997375888140]⟩,⟨[AlF,NX,HM,KX,Ai,Ab,An,Lm,PD,Lx,A2,Ar,Jw,IL,NC,AlL,Hw,Ah],[1,Aok,Am7,-311081741790867540797915088486065763922438907140,AnL,-4415242352203041608888456981324840037803877555200,6471282379259113409051326886971460371778767018496,4088911166076693802110968857568827088210294495483,Am2,At1,Ant,AmW,AmY,AmZ,Am0,Am1,ArR,7475246698988750596020107370724392619831686371328]⟩,⟨[AlF,MX,Ai,AZ,Ag,Af,AA,Ao,BU,Iy,Lx,AW,Ar,Jw,IL,NC,AlL,AB,KX],[5,ArY,Axj,AoD,AFK,AoF,Aos,AoF,Atv,Ao5,At6,AFL,Aot,Aou,Aov,Aow,Aox,Aoc,Ap3]⟩,⟨[AlF,AB,Az,PD,FR,TG,An,Lm,Ai,Pl,Lx,Ar,Jw,IL,NC,AlL,AW,KX],[1,Att,3301909177786231788007173886070434092262222673024,Am2,569526871401338357216497953017930434187975269760,3051190075071267912195697146631538870070818999552,2861469671974930243945773365117150440758370865152,191151163294177425009244059859028448151141411579,3695669822607847927766838427284081389218258633344,AwH,-404180360349336898669772740851434501681788901120,AmW,AmY,AmZ,Am0,Am1,Aok,267997431363614483310203406875712361921725433148]⟩,⟨[AlF,Ao,Lx,Af,Az,An,AA,Ah,AB,AlO,FR,Ap,Ay,Ar,As,Pa,Nk,MX,K0],[5,AoF,At6,AoF,AFj,AFk,Aos,Ao5,Aoc,Aox,Ao5,AoD,AFl,Aot,Aou,Aov,Aow,ArY,Ap3]⟩,⟨[AlF,Ah,Ao,FR,Af,Lx,AA,EH,AB,MX,Ab6,Av,A2,Ar,Jw,At,NL,AlJ,K3],[3,4284495734299361152224734823719004114685099560384,AFM,AnL,AFM,-6118370485632769345020703229328913045837663714752,AnI,4913178138409292047169017238426453804459238627776,Aoq,8344240198581278643561039729526472089838860158264,5125192265903329836156611197992810364583009352768,3503331642063959432348236751949257993554215923392,Aor,Anz,AnB,AnC,Anu,AnD,858833009420486246716916768431687291712854384788]⟩,⟨[AlF,Ah,Lx,N9,AB,Az,PD,Lm,AN,An,A2,Ar,Jw,At,NL,AlJ,Ac0,K3],[1,Aok,AnT,AoF,Am7,ArP,Am2,2325215048188678244279233261126203808144306563323,AnL,5539339859884902526880547708620801312105215629312,Ant,AmW,AmY,AmZ,Am0,Am1,AnT,-164107065300199577645270455449180490583606579460]⟩,⟨[AlF,A2,Lx,AN,Af,Ah,AA,Ao,MX,AB,An,Wd,Ar,Jw,At,NL,AlJ,Az,K3],[5,AoD,At6,ApD,AoF,10144183753635904811089121701777422756959527010304,Aos,AoF,ArY,Aoc,Axj,Ao5,Aot,Aou,Aov,Aow,Aox,5538629580035246836213121667742268041820654511616,Ap3]⟩,⟨[AlF,HM,AP,Lx,Af,Ag,AA,Ao,Amc,MX,AN,A2,Ar,Jw,At,NL,AlJ,Av,K3],[1,Am7,7669007131109680315815573876539468327228236180480,-5366041229799288331849850116962481925157428160512,AFN,2475176622526224495273547825237954429731290829824,Am2,AFN,ArS,9434582202037156648206244657547845849702700563944,AnL,Ant,AmW,AmY,AmZ,Am0,Am1,9237477278986858477073521956050846451607626103296,1747296498023437781728270279588412786966237780476]⟩,⟨[AlF,Ao,Lx,Af,AB,Iy,Ah,AA,Az,MX,AZ,AW,Ar,Jw,At,NL,AlJ,Ai,K3],[5,AoF,At6,AoF,Aoc,Ao5,AFK,Aos,13667179375742212896417629861314160972221358274048,ArY,AoD,AFL,Aot,Aou,Aov,Aow,Aox,Axj,Ap3]⟩,⟨[AlF,HM,PD,Lx,Ah,An,Lm,LH,Pl,AS,Az,FR,Ar,As,IL,Nt,AlH,K6],[3,121254108104801069600931822255430350504536670336,AnI,8499532914830331300557822822880477143854653140480,8070354232852583839592484188770173932375242374400,2978047354563264268820074262516864357435333086848,7969210793142946175162399243564753489976786717425,3007097672124067523249903756720473288069169301248,ADU,896545526593074575231132261525000167366877198848,4963725080734980117279873048417031982985131616256,1139053742802676714432995906035860868375950539520,Anz,AnB,AnC,Anu,AnD,-1726908478422209623418026283857377767797011290892]⟩,⟨[AlF,Lx,Kj,Adp,Ag,FI,Lm,PD,L4,Po,A5,A2,Ar,As,IL,Nt,AlH,K6],[1,AFO,6829455906657498680714147146317805701159513390592,3030041657825354840288476612631714363088683411456,2418750074047552109356487144095078052704495360000,10145649291525812487867442712893592205249575210496,4692405123916119573602488013975764992918196300027,Am2,Am7,AFO,An8,AnV,AmW,AmY,AmZ,Am0,Am1,-921617479756538287717389608607109081355777432324]⟩,⟨[AlF,JQ,Kj,Ag,FR,AP,MX,AA,TS,Lx,Ap,Ay,Ar,As,IL,Nt,AlH,K6],[1,Ao3,7257338131012438011792334958282585517400790738944,269090937276297371205557318568505881358757714432,AFP,4120775464278207682331886284378647357644754434560,5959837873451017996298879381905467516788634981864,Am2,5761267412510812148387835669292298670403512321024,-3628669065506219005896167479141292758700395369472,Ant,10518570505291987109806890854831665092754105289216,AmW,AmY,AmZ,Am0,Am1,908773096600833551570076879281680993670190681596]⟩,⟨[AlF,JQ,Lx,Az,An,Ah,Lm,PD,I2,A5,A2,Ar,As,IL,Nt,AlH,Ac0,K6],[1,Ao3,AoE,At4,AFP,Aok,AFQ,Am2,Aok,An8,AnV,AmW,AmY,AmZ,Am0,Am1,Atw,Apg]⟩,⟨[AlF,Ami,Lx,AK,I2,Ah,AeP,Lm,Is,PD,A5,A2,Ar,As,IL,Nt,AlH,K6],[31,Axi,83779856991475486956012267984018129036921068301056,48230031108582828072730745982821652656551517053440,41135217740833162490070509236578858044308970270976,83991066405701946761752681806540713869041733942784,Aq6,198544582386729361804837011756455079070798432230501,54377594003892355941591736321060227127704361764096,9237639580625632587484647079271837022020532841091,18680481381963898116701132858988118241365588848128,22781074856053534288659918120717217367519010790400,6241334692953909651575355499605380332141250850566,3104176631146839341425264072070846291978173973740,4376416787407942120274871678683573729356852675942,76629645110897807668646987382555793567843137446,932458952772983765650241910460903301392199087312,-34489582011889317921423915781882497117308510500220]⟩,⟨[AlF,Is,Lx,AK,Az,Lm,Wd,Us,An,A5,A2,Ar,As,IL,Nt,AlH,PD,K6],[3,AoF,-806895182808766120561224470586699555073529602048,AFR,6614238071100184334924455971778655389250198286848,1384745286361021425923919683512293244397098437361,Aq6,Aoq,3822429497627148725691633984956368466096945178624,An6,AnU,Anz,AnB,AnC,Anu,AnD,AnI,-492321195900598732935811366347541471750819738380]⟩,⟨[AlF,Amj,AK,Is,An,Lx,Lm,PD,Amc,A5,A2,Ar,As,IL,Nt,AlH,I2,K6],[3,Ap1,16667026131215129000173680979994399996668899652096,6519178532854454997138756750426553618984252141312,6935599286546248176830671722471211408824122742272,3750052557346894575559919659114828642575296656128,10498640766672342818166207942915349639694750953713,AnI,ArP,An6,AnU,Anz,AnB,AnC,Anu,AnD,4852362631026904299204754406891468192616539113728,Aph]⟩,⟨[AlF,JQ,Ah,Ab,Lx,Lm,An,PD,I2,Ai,A2,Ar,As,IL,Nt,AlH,Hw,K6],[1,Ao3,7401759360743416614443785054205949983162270207488,-4341755013957707627312134664806397401134461391360,AoE,AFQ,7132668423467119243238227735637444101803512493056,Am2,Aok,AnL,Ant,AmW,AmY,AmZ,Am0,Am1,Atw,Apg]⟩]
theorem AIs:WidePrice73.allOkay73 18 AIr=true:=by decide +kernel
@[reducible] def AIt:List FQ.C:=[⟨[AlF,JR,PD,AK,LH,Lm,AI,AX,Lx,A5,A2,Ar,As,IL,Nt,AlH,K6],[9,AFS,AFT,53235986814329989866657545877910845451751058365440,AFU,AFV,1837561085153475532463505398079884005738147637248,8235356126167254959938509968532901740847498491904,25807245565121396624294022198018890505575507309568,AFW,AFX,AFY,AFZ,AF0,Axh,AF1,AF2]⟩,⟨[AlF,AK,PD,Ami,Lx,AX,Lm,An,Po,A5,A2,Ar,As,IL,Nt,AlH,Wd,K6],[9,43531261552276181268248037064127909066517980137984,AFT,AFS,Atu,17940081388221063558348018782315838126080576719360,AFV,7867164176900333065946003415703052379494930590208,AFR,AFW,AFX,AFY,AFZ,AF0,Axh,AF1,AFU,AF2]⟩,⟨[AlF,Amj,PD,LH,Lm,AP,AX,AK,A5,A2,Ar,As,IL,Nt,AlH,Lx,K6],[3,Ap1,AnI,3234908420684602866136502937927645461744359409152,7263732345987739952029705004987704177950391544561,918780542576737766231752699039942002869073818624,3051378889581330908723420889190947914572190770176,18051589118968909210963099525650262484873377394688,An6,AnU,Anz,AnB,AnC,Anu,AnD,8602415188373798874764674066006296835191835769856,Aph]⟩,⟨[AlF,JJ,Av,Az,Lx,LH,Lm,JB,PD,A5,A2,Ar,As,IL,Nt,AlH,Ah,K6],[1,Am7,AF3,AF4,AF5,AF6,AF7,AnV,Am2,An8,AnV,AmW,AmY,AmZ,Am0,Am1,AF8,AF9]⟩,⟨[AlF,JJ,Az,PD,JB,Lx,Lm,Av,LH,A5,A2,Ar,As,IL,Nt,AlH,Ah,K6],[1,Am7,AF4,Am2,AnV,AF5,AF7,AF3,AF6,An8,AnV,AmW,AmY,AmZ,Am0,Am1,AF8,AF9]⟩,⟨[AlF,HM,Av,LH,Ah,Lx,Lm,Az,PD,AS,FR,A2,Ar,Jw,IL,Xg,AlH,O1],[3,Aoq,AGa,AGb,AGc,AGd,AGe,AGf,AnI,AGg,AnL,Aor,Anz,AnB,AnC,Anu,AnD,AGh]⟩,⟨[AlF,O4,HM,LH,A2,Av,FR,Lm,Ah,PD,AS,Az,Lx,Ar,Jw,IL,Ww,AlH],[3,AGh,Aoq,AGb,Aor,AGa,AnL,AGe,AGc,AnI,AGg,AGf,AGd,Anz,AnB,AnC,Anu,AnD]⟩,⟨[AlF,An,Lx,Az,Ba,EH,LH,Ao,Ah,Af,AB,FR,A2,Ar,Jw,IL,Nk,Amk,Lo],[3,Axk,Axl,Axm,-893965120705706379433998104445661647292309629783,Axn,Ap3,Aq7,Axo,Aq7,Aoq,AnL,Aor,Anz,AnB,AnC,Anu,AnD,-1240967758442171816400407603674594604940606833999]⟩,⟨[AlF,An,Bj,Az,EH,LH,Lx,Ao,Ah,Af,AB,FR,A2,Ar,Jw,IL,Nk,Amk,Lq],[3,Axk,Am2,Axm,Axn,Ap3,Axl,Aq7,Axo,Aq7,Aoq,AnL,Aor,Anz,AnB,AnC,Anu,AnD,-942979384873603023255741568859374055843170290738]⟩,⟨[AlF,An,Lx,Az,EH,OL,LH,Ao,Ah,Af,AB,FR,A2,Ar,Jw,IL,Nk,Amk,OJ],[3,Axk,Axl,Axm,Axn,AnI,Ap3,Aq7,Axo,Aq7,Aoq,AnL,Aor,Anz,AnB,AnC,Anu,AnD,347002637736465436966409499228932957648297204216]⟩]
theorem AIu:WidePrice73.allOkay73 18 AIt=true:=by decide +kernel
@[reducible] def AIv:List FQ.C:=[⟨[Ag3,Ac,An,Af,EH,OP,AA,Bn,AP,FR,AB,Ap,Av,Ar,Ag9,Aha,Ahb,Ahc,Ahd,MJ],[3,AsY,ArB,Aqd,AqI,Avf,AnH,ArA,AoO,Aop,Anr,AnA,ArC,Ani,2022364536069955757732799318746946,Ann,Ank,Anl,Anj,AqJ]⟩,⟨[Ag3,Ac,An,Af,EH,OP,AA,Bn,AP,FR,AB,Ap,Av,Ar,Ahg,Ahh,MJ,Ahi,Ahj,Yc],[3,AsY,ArB,Aqd,AqI,Avf,AnH,ArA,AoO,Aop,Anr,AnA,ArC,Ani,Ank,1555335567322009998774306981740376,AqJ,Anl,Ann,Anj]⟩,⟨[Ag3,Ac,An,Af,EH,Ahm,AA,Bn,AP,FR,AB,Ap,Av,Ar,MJ,OP,Ahn,Ahj,Ahd,Aho],[3,AsY,ArB,Aqd,AqI,164529222495699896422199518218906,AnH,ArA,AoO,Aop,Anr,AnA,ArC,Ani,AqJ,Avf,Anl,Ann,Anj,Ank]⟩,⟨[Ag3,Pl,Ac,Ag,Ahw,Ahd,Ahm,AA,Bn,AP,AB,FR,Ahx,Ar,MJ,GK,Ahn,Ahj,Ahy,Aho],[25,Aop,132408627303109524222705739472559120,255022700394429234825961968657643520,709826469087102514252744752702046208,Az2,344062282063874926565071215509630894,AzZ,Az0,211998465781333971095619118156037120,Au6,32442122680656771605109466051374080,471535445440740661865489398890613760,Az1,1339328413523683248256338328895426201,371134295883879642928927109376710144,Az5,Az3,14775011452638419862451518636619264,Az4]⟩,⟨[Ag3,Pl,Ac,Ahd,Ahw,Ahm,AA,Bn,Ahx,Ah,Iy,AP,Ar,MJ,GK,Ahn,Ahj,J5,AO,Aho],[1,Anq,AA7,AmT,AA8,AA9,Am4,Am5,AsX,AoJ,Aof,ABa,AmS,ABb,ABc,AmV,AmX,AqB,As0,AmU]⟩,⟨[Ag3,Pl,Ac,Ahd,Ahw,Ahm,AA,Bn,Ahx,Ah,AO,AP,Ar,MJ,GK,Ahn,Ahj,AhB,J5,Aho],[1,Anq,AA7,AmT,AA8,AA9,Am4,Am5,AsX,AoJ,As0,ABa,AmS,ABb,ABc,AmV,AmX,Aof,AqB,AmU]⟩,⟨[Ag3,Ac,An,Af,EH,OP,AA,Bn,AP,FR,AB,Ap,Av,Ar,AQ,MJ,Ahj,Aho,Ahd,AhF],[3,5690661881145025668538998818547904,5854739352452743789973014580914928,7620721142115130722383975269697672,6506142097470909533628935845923224,3248641658400565963662707264049510,AnH,5320656047209054134781136965243768,28236009132134223147939433316763304,Aop,Anr,AnA,2475530335581556438829222123983392,Ani,1096861483304665976147996788126040,8564080865784288894177245079026355,Ann,Ank,Anj,Anl]⟩,⟨[Ag3,Af,Ac,Ag,Cp,AP,Bn,PC,AB,Ai,A2,Ar,AhQ,AhP,Ahl,AF,Ahf,GK,Al,Ob],[3,Anp,AoK,2834106689679745230399718612120872,4055402826028944062876996983567932,20250194019221895046022942729664808,Aoh,AnH,Anr,7699712206124189503808539246524712,AnA,Ani,Ank,Anl,Ann,5402582074774440810426092651288280,Anj,ABh,9082676596216994078064487375224536,52612597783957143372410001828496641]⟩,⟨[Ah8,Ac,An,Af,Av,Aih,Aq,Ao,AP,FS,Ar,Ap,Ay,Aii,Aam,Aij,Aik,Ada,Ah4,Ail],[5,AvE,As8,Ap0,As7,AvF,Aqf,Ap0,As6,As9,ArE,Ata,Atb,428026745483906510008418446594090593982492473,Aqh,Aqi,Aqg,Atc,Aqj,1122406563237693945577036170509373432612366706]⟩,⟨[Ah8,Af,Ac,Ag,An,Aim,Aq,Ao,HN,AP,Ar,Ai,A2,Aii,Aam,Aij,Aik,Ada,Ah4,Ail],[1,AoQ,Aqk,ArG,AvG,Aql,An3,AoQ,Am6,ArF,Apf,AnG,Ans,285353744795196622890316919196986777807453479,Anf,Ang,Ane,AvH,Am6,481300678545501344543649958230948676679415464]⟩,⟨[Ah8,Ac,An,Af,Av,Aih,Aq,Ao,AP,FS,Ar,Ap,Ay,Ain,Aio,Ada,Aip,Aiq,Ah4,Ail],[5,AvE,As8,Ap0,As7,AvF,Aqf,Ap0,As6,As9,ArE,Ata,Atb,Aqi,244031976783961395014675949689153052457394383,Atc,Aqh,Aqg,Aqj,1447337610315460069221851375595109530189507443]⟩,⟨[Ah8,Af,Ac,Ag,An,Aim,Aq,Ao,HN,AP,Ar,Ai,A2,Ain,Aio,Ada,Aip,Aiq,Ah4,Ail],[1,AoQ,Aqk,ArG,AvG,Aql,An3,AoQ,Am6,ArF,Apf,AnG,Ans,Ang,248554791055207599891568419815999269502433861,AvH,Anf,Ane,Am6,346538492262639248383979769369927237183888627]⟩,⟨[Ah8,Ac,An,Af,Av,Air,Aq,Ao,AP,FS,Ar,Ap,Ay,Ada,Aih,Aip,Aik,Ais,Ah4,Ail],[5,AvE,As8,Ap0,As7,244026445771263645976023189401453662844983318,Aqf,Ap0,As6,As9,ArE,Ata,Atb,Atc,AvF,Aqh,Aqg,Aqi,Aqj,1772257595367830694789361060105446848541826050]⟩,⟨[Ah8,Af,Ac,Ag,An,Air,Aq,Ao,HN,AP,Ar,Ai,A2,Ada,Aim,Aip,Aik,Ais,Ah4,Ail],[1,AoQ,Aqk,ArG,AvG,248553684852668050083837867758459391579951648,An3,AoQ,Am6,ArF,Apf,AnG,Ans,AvH,Aql,Anf,Ane,Ang,Am6,211774093574698052608848476393826041843397364]⟩,⟨[Ah8,Ac,An,Af,AF,Aih,Aq,Ao,AP,FS,Ar,Ap,Ay,AQ,Ada,Aip,Aik,Ais,Ah4,Ail],[3,636377506040772764660952522679126680067676840,1471868975420206178288971667371269825373191888,ACh,252366877066570160889640510489266627806154880,110403498435204367842628810488201792449952132,Aoj,ACh,2128620952123591898268435551906027899596956400,441613967226401864779779473825739700303728528,AnW,AnY,116550259588424592786070716313984491359149032,723738906018484423014452247116548023573778392,113173099038812863615641257708798499955110423,Anx,Anw,Any,Anv,331275219906907478945547067858907120590145676]⟩,⟨[Ah8,HN,Ac,An,AK,Aim,Aq,Ao,Af,AP,Ar,Ah4,A2,Ait,Abe,Aiu,Aiv,Ais,AO,Ail],[1,Am6,Aqk,67117574351578510023188017444338624153982088,511721985149994147644880620236089890126167664,Aql,AoR,AoQ,AoQ,ArF,Apf,Am6,Ans,Anf,AoS,Ane,Aql,Ang,AnG,ACi]⟩,⟨[Ah8,Af,Ac,Ag,FC,Aim,Aq,Ao,An,AP,Ar,Ai,A2,Ait,Abe,Aiu,Aiv,Ais,Ah4,Ail],[1,Aqe,Aqk,ACl,Am6,Aql,AoR,Aqe,402832885887265113187814434309087903335295876,AqT,AnS,AnG,Ans,Anf,AoS,Ane,Aql,Ang,Am6,ACi]⟩,⟨[Ah8,Ac,An,Af,Av,Aih,FS,Ao,AP,Abe,Ar,Ap,Ay,AiA,AQ,Aip,Aik,Yz,Ah4,Ail],[3,1026515994157114721631594100415920077194337176,886661243245693242833009300766079729683201384,ACm,860750954274056527617964501100243634331001416,ACn,1026821699400914800235741840430929795993719032,ACm,2851600295347876629805398985758744764607452360,Aoj,AnW,AnY,1872173456111963399153957816129554778429120544,Any,759562794199691477488813263831158563282432,Anx,Anw,7406770694356858647708628282878945874951509618,Anv,8323253646438279062110137717343043091231645798]⟩,⟨[Ah8,Af,Ac,Aco,An,Aim,AP,Ao,Abe,Ar,Al,A2,AiA,AF,Aip,Aik,Yz,Ai,Ail],[3,As2,341968176880227783747275694710588566867804488,Anv,936641524670309728699807317838374731411738264,ACn,2388929329637858816917918548070007231146532156,As2,Aoj,AnW,463430528504217504364969250952568692024202636,AnY,Any,735287661495703115228605236041457670618352000,Anx,Anw,6379948968441528240882150674320948609461710586,64591056689225917929203678658433841079078992,6269610194607618248457182500227048560252047734]⟩,⟨[AlF,Ac,Az,Af,EH,OP,AA,Ao,Ah,An,AB,FR,A2,Ar,AlI,Pa,W2,AlJ,AbE,MX],[15,At2,ArW,Apj,ArV,Axc,AoU,Apj,ArU,ArX,Aq5,ApD,AoV,AoW,2302047957058542042178454151680640166773609415764,Ao4,AoY,AoZ,AoX,AtW]⟩,⟨[AlF,Ac,Az,Af,EH,OP,AA,Ao,Ah,An,AB,FR,A2,Ar,Yo,AlK,MX,AlL,AlM,Og],[15,At2,ArW,Apj,ArV,Axc,AoU,Apj,ArU,ArX,Aq5,ApD,AoV,AoW,AoY,1686447881448331020154450471061578503525861656634,AtW,AoZ,Ao4,AoX]⟩,⟨[AlF,Ac,Az,Af,EH,AlN,AA,Ao,Ah,An,AB,FR,A2,Ar,MX,OP,AlO,AlM,AbE,Aaa],[15,At2,ArW,Apj,ArV,184426930893408758174483984575685136439648443534,AoU,Apj,ArU,ArX,Aq5,ApD,AoV,AoW,AtW,Axc,AoZ,Ao4,AoX,AoY]⟩,⟨[AlF,Af,Ac,An,Cp,Ah,Ao,PD,AB,Ai,A2,Ar,AlX,AlW,PO,AlY,PL,GK,Az,I3],[1,Aod,At3,AtX,837932874028819161472288927982064776605653183794,AtY,Aod,Am2,Am7,AnL,Ant,AmW,Am0,Am1,AmZ,536464766799762742343236683734444562924381415268,AmY,Anu,AtZ,Axg]⟩,⟨[AlF,A3,C6,An,AlW,AH,Az,Ah,AB,A1,A2,Ar,OR,Ba,AF,PO,AlX,GK,I3],[1,Axf,AmY,AFF,Am1,Axe,AFG,AFH,Am7,An8,Ant,AmW,AmW,-297988373568568793144666034815220549097436543261,AFI,AmZ,Am0,Anu,Axg]⟩,⟨[AlF,A3,C6,An,Bj,AlW,Az,Ah,AB,A1,A2,Ar,OR,AH,AF,PO,AlX,GK,Lq],[3,1930744858219703729438405237477578591121074812048,AnB,7643997434709797040923235719696545934013706164996,Am2,AnD,1747282163346048756765722438275165895493484869672,7662405836856642231615623583436648583774624043480,Aoq,An6,Aor,Anz,Anz,9634981345672800576210056978146823970551035368,2566592122585458311667192778734693443222038832916,AnC,Anu,Axh,-410082526491629442779246837463175098225355842370]⟩,⟨[AlF,A3,C6,An,OL,AlW,Az,Ah,AB,A1,A2,Ar,OR,AH,AF,PO,AlX,GK,PD],[1,Axf,AmY,AFF,Axg,Am1,AFG,AFH,Am7,An8,Ant,AmW,AmW,Axe,AFI,AmZ,Am0,Anu,61964740215169381170028410722421999989839081384]⟩]
theorem AIw:WidePrice73.allOkay73 19 AIv=true:=by decide +kernel
@[reducible] def AIx:List FQ.C:=[⟨[Ag3,Pl,Ac,Ahd,Ahw,Ahm,AA,Bn,Ahx,Ah,AB,AhC,AP,Ar,MJ,GK,Ahn,Ahj,AhD,AO,Aho],[1,AqC,ABd,AmT,19643735882916245927847136077235712,10865330987534911727716673468624094,Am4,Am5,ABe,AoJ,Arx,As1,20717282126888720094190198046433152,AmS,41984495360866988590708832548772481,11948211540335100382270909223307264,AmV,AmX,As1,ABf,AmU]⟩,⟨[Ag3,Ac,An,Af,EH,OP,FR,Bn,AP,PC,AB,Ap,Av,Ar,AhI,Aha,Ahj,AhJ,Ahd,ZJ,Ob],[3,AsY,ArB,Aqd,AqI,3333966772766707833590837838198036,Aop,ArA,AoO,AnH,Anr,AnA,ArC,Ani,Ank,721436053262236229286159145369896,1136399260312019632024440655158144,Anl,Anj,ABh,63379537094493261895604992376090721]⟩,⟨[Ag3,PC,Ac,Cp,Av,AhK,Af,Bn,Ap,AP,An,Ay,Ar,AhL,AB,Ahl,AhM,AhN,AhO,Vv,Ob],[1,Am4,ABi,ABj,ABk,ABl,ABm,ABn,AnK,AqL,ABo,ABp,AmS,AmU,Anq,317139608367402671781100421200300,AmT,302138829490682615322432845642380,AmV,ABq,ABr]⟩,⟨[Ag3,PC,Ac,Cp,Av,AhK,Af,Bn,Ap,AP,An,Ay,Ar,Ahl,AhP,AhM,AB,AhI,AhN,Vv,Ob],[1,Am4,ABi,ABj,ABk,ABl,ABm,ABn,AnK,AqL,ABo,ABp,AmS,74620588534462647541026829384286,AmV,AmT,Anq,AmU,544657849323622639562506437458394,ABq,ABr]⟩,⟨[AlF,Ac,Az,Af,EH,OP,An,Ao,Ah,PD,AB,FR,A2,Ar,AlR,Pa,AlM,AlS,AbE,ZJ,I3],[15,At2,ArW,Apj,ArV,3692832326000870712381352430675726736745211622894,ArX,Apj,ArU,AoU,Aq5,ApD,AoV,AoW,AoY,829189282434975574554431233038576468473864904996,1288431743730157709449538934066378561860096067234,AoZ,AoX,Aty,15439873001014946098035521981903806498157792823627]⟩,⟨[AlF,PD,Ac,Cp,VU,AhK,Af,Ao,Az,Ah,An,A2,Ar,UP,AB,PO,AlT,AlU,AlV,Vv,I3],[21,AFp,AFq,AFr,AFs,AFt,At5,At5,AFu,AFv,AFw,AFx,AFy,AFz,AFA,1502647350612320120620966975590023420987274401634,AFB,1462022086018866476984591258356913621480270959488,AFC,AFD,AFE]⟩,⟨[AlF,PD,Ac,Cp,VU,AhK,Af,Ao,Az,Ah,An,A2,Ar,PO,AlW,AlT,AB,AlR,AlU,Vv,I3],[21,AFp,AFq,AFr,AFs,AFt,At5,At5,AFu,AFv,AFw,AFx,AFy,395047080467844111776276651904316206029266530408,AFC,AFB,AFA,AFz,2569622356163342485829281582042620836438278830714,AFD,AFE]⟩]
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

set_option linter.all false
set_option Elab.async false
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
