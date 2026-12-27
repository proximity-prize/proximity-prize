import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.ProbePrices72
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Pay73J
namespace ProximityPrize.SubmissionBinaryLower.Pay73J9
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 8000
def AfT:FQ.R:=.le (.sub (.sub (.mul (2) xv2) xv3) (.mul (6) xv4)) (.mul (4) xv5)
def AfU:FQ.R:=.le (.add xv4 xv1) xv0
def AfV:FQ.R:=.eq xv5 (.sub xv3 xv2)
def AfW:FQ.R:=.le xv5 (.neg xk1)
def AfX:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1203194054513563335680) (.sub xv0 xv1)) (.mul (1203194054513563335680) xv1)) (.mul (-1654216438005960383104) xv2)) (.mul (490566397618663838720) xv3)) (.mul (857115552793981281280) (.sub xv4 xv5))) (.mul (-1347681950412645120000) xv6)) (.mul (435796180071011865165) xv7)) (.mul (22987988932093532160) xv8)) (.mul (81113957492979421696) xv9)) (.mul (214311452190166377060) xv10)) (.mul (50032562754714894860) xv11)) (.mul (21372023983669507420) xv12)) (.mul (35718575365027729510) xv13)) xk0
def AfY:FQ.R:=.le (.add xv6 (.mul (2) xv2)) (.add (.sub xv4 xv15) xv0)
def AfZ:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.k 512)
def Af0:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def Af1:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (6795913303973451082526313984) (.sub xv0 xv1)) (.mul (8308214524840706917287233120) xv1)) (.mul (-35455410786661863284835998720) xv2)) (.mul (6634832593518797804456265740) xv3)) (.mul (11092872799812133837961733620) (.sub xv4 xv5))) (.mul (-17727705393330931642417999360) xv6)) (.mul (-161080710454653278070048244) (.sub xv7 xv5))) (.mul (4924117959572970235033372064) xv8)) (.mul (410076131230431323514022528) xv9)) (.mul (1011163982689661791286364032) xv10)) (.mul (2474389439277498446747376300) xv11)) (.mul (661905162591064770278192083) xv12)) (.mul (461720077843636391380657122) xv13)) (.mul (412398239879583074457896050) xv14)) xk0
def Af2:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40979578859255115057885590436105856099673444048) (.sub xv0 xv1)) (.mul (40979578859255115057885590436105856099673444048) xv1)) (.mul (-139176617972496722615916846064710466135790816368) xv2)) (.mul (14475311248316126989739443914574776823595390812) xv3)) (.mul (55112997737932234318218979117780456244300017372) (.sub xv4 xv5))) (.mul (-69588308986248361307958423032355233067895408184) xv6)) (.mul (10449016039606792839542697059673502049384938364) (.sub xv7 xv5))) (.mul (34069780344872097864226705194637363602111960800) xv8)) (.mul (2492884960094763968894242762886529631730939160) (.add xv9 (.mul (25) xv10)))) (.mul (-9598037432841473892321288880344024592583487852) xv11)) (.mul (16353494565538606974828818493425934529013741184) xv12)) (.mul (2875919724123987263002199117161157708399176887) xv13)) (.mul (2725582427589767829138136415570989088168956864) xv14)) xk0
def Af3:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (37509918576056273123144591870246400) (.sub xv0 xv1)) (.mul (37509918576056273123144591870246400) xv1)) (.mul (-242298112333844351493334001953336320) xv2)) (.mul (37509918576056273123144591870246400) xv3)) (.mul (83639137590865902623522409106421760) (.sub xv4 xv5))) (.mul (-121149056166922175746667000976668160) xv6)) (.mul (16667744711099026186152191033516045) xv7)) (.mul (4181956879543295131176120455321088) xv8)) (.mul (6272935319314942696764180682981632) xv9)) (.mul (11558367163883244346779086023474962) xv10)) (.mul (5876637043933603481387340546799308) xv11)) (.mul (8260162920471966528181840975681920) xv12)) (.mul (1670363561590005912515032606721910) xv13)) xk0
def Af4:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.k 256)
def Af5:FQ.R:=.le xv15 (.add xv4 xv0)
def Af6:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv14) (.mul (12) xv15)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def Af7:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv14) (.mul (20) xv15)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def Af8:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add xv14 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv15))))
def Af9:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv15))))
def Aga:FQ.R:=.le (.sub (.sub (.mul (2) xv14) xv4) (.mul (6) xv0)) (.mul (4) xv3)
def Agb:FQ.R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv3) xv14)
def Agc:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv14)) (.k 34)) (.mul (31) xv0)) xv15) xv6) xv8
def Agd:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv14)) (.neg (.k 256))
def Age:FQ.R:=.le (.add (.sub xv15 (.mul (2) xv14)) xk1) xv3
def Agf:FQ.R:=.le (.add xv4 (.mul (2) xv14)) (.mul (2) xv15)
def Agg:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.neg (.k 256))
def Agh:FQ.R:=.le (.sub xv1 xv4) (.mul (2) (.k 32))
def Agi:FQ.R:=.le (.add xk7 xk1) xv1
def Agj:FQ.R:=.le (.sub xv1 (.mul (2) xv0)) (.mul (4) xk1)
def Agk:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (37509918576056273123144591870246400) (.sub xv0 xv1)) (.mul (37509918576056273123144591870246400) xv1)) (.mul (-242298112333844351493334001953336320) xv2)) (.mul (37509918576056273123144591870246400) xv3)) (.mul (83639137590865902623522409106421760) (.sub xv4 xv5))) (.mul (-121149056166922175746667000976668160) xv6)) (.mul (16667744711099026186152191033516045) xv7)) (.mul (-10112828540025129987189766113280) xv6)) (.mul (4181956879543295131176120455321088) xv8)) (.mul (6272935319314942696764180682981632) xv9)) (.mul (-73260772012460337741625578152404772) xv10)) (.mul (11558367163883244346779086023474962) xv11)) (.mul (5876637043933603481387340546799308) xv12)) (.mul (8260162920471966528181840975681920) xv13)) (.mul (1670363561590005912515032606721910) xv14)) xk0
def Agl:FQ.R:=.le xv16 (.sub (.add (.mul (2) xv4) xv0) (.mul (4) xv2))
def Agm:FQ.R:=.le (.mul (5) xv16) (.add (.add (.sub (.add (.mul (4) xv10) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def Agn:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (6) (.k 256))
def Ago:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv8
def Agp:FQ.R:=.le (.sub (.mul (2) xv15) (.mul (2) xv0)) xv14
def Agq:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (18) xv9)) (.mul (10) xv5)) xv8
def Agr:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (4) xv9)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv8
def Ags:FQ.R:=.le (.add xv6 (.mul (2) xv2)) (.add (.sub xv4 xv14) xv0)
def Agt:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv14)) (.k 512)
def Agu:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv14))))
def Agv:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.neg (.k 512))
def Agw:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.neg (.k 64))
def Agx:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1621743796222315910323200) (.sub xv0 xv1)) (.mul (1621743796222315910323200) xv1)) (.mul (-1983029732816835128374144) xv2)) (.mul (408318120319269723315060) xv3)) (.mul (1197026604348232255593100) (.sub xv4 xv5))) (.mul (-1605344724667501978908160) xv6)) (.mul (-309029249477267935616140) (.sub xv7 xv5))) (.mul (45178765484594939146915) xv8)) (.mul (29174078271799298432000) xv9)) (.mul (43676061785915276224000) xv10)) (.mul (62591895144679084053380) xv11)) (.mul (16233589777801752691510) xv12)) (.mul (37916440843400565362560) xv13)) xk0
def Agy:FQ.R:=.eq (.add (.sub xv3 xv4) xv14) xk0
def Agz:FQ.R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def AgA:FQ.R:=.le xv14 (.add xv4 xv0)
def AgB:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv14)) (.k 256)
def AgC:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (4) xv9)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv8
def AgD:FQ.R:=.le (.sub (.mul (2) xv14) (.mul (2) xv0)) xv15
def AgE:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (18) xv9)) (.mul (10) xv5)) xv8
def AgF:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (40) xv4)) (.mul (10) xv14)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def AgG:FQ.R:=.le xv3 (.sub xv14 (.mul (2) xv15))
def AgH:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def AgI:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def AgJ:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def AgK:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.sub (.add xv15 xk3) (.mul (4) xv14)))) (.mul (2) xv8)
def AgL:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def AgM:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def AgN:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv15) (.mul (12) xv14)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def AgO:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv15) (.mul (20) xv14)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def AgP:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) xk3))) (.mul (2) xv8)
def AgQ:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (10) (.add (.sub (.sub (.mul (7) xv15) (.mul (12) xv14)) (.mul (4) xv4)) xk3))) (.mul (2) xv8)
def AgR:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv14)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def AgS:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (40) xv4)) (.mul (10) xv15)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def AgT:FQ.R:=.le xv3 (.sub xv15 (.mul (2) xv14))
def AgU:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (10) (.add (.sub (.sub (.mul (7) xv14) (.mul (12) xv15)) (.mul (4) xv4)) xk3))) (.mul (2) xv8)
def AgV:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def AgW:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.sub (.mul (3) xv15) (.mul (5) xv14)) (.mul (2) xv4)) xk1))) (.mul (2) xv8)
def AgX:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv15)) (.k 34)) (.mul (31) xv0)) xv14) xv6) xv8
def AgY:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv15)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def AgZ:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def Ag0:FQ.R:=.le xk0 (.add (.add xv3 xv14) xv0)
def Ag1:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 31))
def Ag2:FQ.R:=.le xk0 (.add (.add xv3 xv15) xv0)
def Ag3:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.neg (.k 256))
def Ag4:FQ.R:=.le xk4 (.sub (.mul (2) xv3) xv14)
def Ag5:FQ.R:=.le xv14 (.neg xk1)
def Ag6:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.neg (.k 256))
def Ag7:FQ.R:=.le xv3 (.sub xv14 (.mul (2) xv16))
def Ag8:FQ.R:=.le (.add (.sub xv14 (.mul (2) xv15)) xk1) xv3
def Ag9:FQ.R:=.le (.add xv4 (.mul (2) xv15)) (.mul (2) xv14)
def Aha:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.sub (.add xv14 xk3) (.mul (4) xv15)))) (.mul (2) xv8)
def Ahb:FQ.R:=.le xv9 (.k 10)
def Ahc:FQ.R:=.le (.add (.k 10) xk1) xv9
def Ahd:FQ.R:=.le (.sub xv9 (.mul (2) xv5)) (.mul (4) xk2)
def Ahe:FQ.R:=.le (.mul (4) (.add xk2 xk1)) (.sub xv9 (.mul (2) xv5))
def Ahf:FQ.R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv3) xv15)
def Ahg:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (-2) (.k 256))
def Ahh:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv15)))) xv13
def Ahi:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv15)) (.k 34)) (.mul (31) xv0)) xv16) xv6) xv8
def Ahj:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv15)))) xv14
def Ahk:FQ.R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv3) xv16)
def Ahl:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv16)) (.k 34)) (.mul (31) xv0)) xv15) xv6) xv8
def Ahm:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv16)) xk0
def Ahn:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv16)))) xv14
def Aho:FQ.R:=.le (.add (.mul (2) xv10) xv15) (.add xv16 xv4)
def Ahp:FQ.R:=.le (.sub (.sub (.mul (2) xv16) xv4) (.mul (6) xv0)) (.mul (4) xv3)
def Ahq:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv16)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def Ahr:FQ.R:=.le xk0 (.mul (4) (.add (.sub xv3 xv4) xv16))
def Ahs:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv16)) (.k 256)
def Aht:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (2) (.k 256))
def Ahu:FQ.R:=.le xv6 (.sub (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv15) (.mul (4) xv0)) (.mul (4) xv2)) xv1) xv4) xv15)
def Ahv:FQ.R:=.le xv15 xv4
def Ahw:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def Ahx:FQ.R:=.le (.mul (3) xv16) (.sub (.add (.mul (2) xv4) (.mul (3) xv0)) (.mul (4) xv2))
def Ahy:FQ.R:=.le (.sub xv17 (.k 256)) xv12
def Ahz:FQ.R:=.le (.sub xv17 (.mul (2) (.k 256))) xv13
def AhA:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv15 (.mul (2) xv10)) xv16) xv4)) xv17
def AhB:FQ.R:=.le (.sub (.sub (.mul (2) xv15) xv4) (.mul (6) xv0)) (.mul (4) xv3)
def AhC:FQ.R:=.le (.mul (2) (.k 256)) xv12
def AhD:FQ.R:=.eq xv3 (.sub xv4 xv15)
def AhE:FQ.R:=.le (.sub xv16 (.mul (2) (.k 256))) xv13
def AhF:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv16)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def AhG:FQ.R:=.le (.mul (7) (.k 256)) xv14
def AhH:FQ.R:=.le (.sub xv16 (.k 256)) xv12
def AhI:FQ.R:=.le (.mul (4) (.k 256)) xv12
def AhJ:FQ.R:=.le (.mul (15) (.k 256)) xv14
def AhK:FQ.R:=.eq xv3 (.sub xv4 xv16)
def AhL:FQ.R:=.le (.mul (3) (.k 256)) xv13
def AhM:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (4) xv9)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv8
def AhN:FQ.R:=.le (.sub xv9 (.mul (2) xv5)) (.mul (4) xk1)
def AhO:FQ.R:=.le (.add xk7 xk1) xv2
def AhP:FQ.R:=.le (.sub xv2 (.mul (2) xv1)) (.mul (4) xk1)
def AhQ:FQ.R:=.le (.mul (4) (.add xk1 xk1)) (.sub xv9 (.mul (2) xv5))
def AhR:FQ.R:=.le xk4 (.sub (.mul (2) xv3) xv16)
def AhS:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv17)) xv14
def AhT:FQ.R:=.le (.mul (4) xv10) xv17
def AhU:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv16)) xv14
def AhV:FQ.R:=.le (.sub xv15 (.mul (2) (.k 256))) xv13
def AhW:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv15)) xv14
def AhX:FQ.R:=.le xk4 (.sub (.mul (2) xv3) xv15)
def AhY:FQ.R:=.le (.add xv4 xk1) xv16
def AhZ:FQ.R:=.eq xv16 (.sub (.add (.mul (2) xv10) xv15) xv4)
def Ah0:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (0) (.k 256))
def Ah1:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv8) xv7)) (.mul (3) (.k 256))
def Ah2:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (3) (.k 256))
def Ah3:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 256))
def Ah4:FQ.R:=.le xv7 (.k 231)
def Ah5:FQ.R:=.eq xv15 (.sub (.add (.mul (2) xv10) xv16) xv4)
def Ah6:FQ.R:=.le (.add (.k 231) xk1) xv4
def Ah7:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (3) (.k 256))
def Ah8:FQ.R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv15) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv16) xv0)
def Ah9:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (4) (.k 256))
def Aia:FQ.R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv16) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv15) xv0)
def Aib:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (5) (.k 256))
def Aic:FQ.R:=.le xv4 (.k 178)
def Aid:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (5) (.k 256))
def Aie:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (18) xv9)) (.mul (10) xv5)) xv8
def Aif:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 84))
def Aig:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (6) (.k 256))
def Aih:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv16) xv6)) (.mul (4) xv9)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv8
def Aii:FQ.R:=.le (.mul (5) xv15) (.add (.add (.sub (.add (.mul (4) xv10) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def Aij:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv16) xv6) xv15)
def Aik:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv16) xk1) xv6) xv15))) (.mul (2) xv8)
def Ail:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv15) xv6) xv16)
def Aim:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv16) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv15) xk1) xv6) xv16))) (.mul (2) xv8)
def Ain:FQ.R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv15) xk1) xv6) xv16)
def Aio:FQ.R:=.le (.add (.k 798) xk1) xv8
def Aip:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Aiq:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv16) xk1) xv6) xv15) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def Air:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv16))
def Ais:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv15)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def Ait:FQ.R:=.le xv15 (.sub (.add (.mul (2) xv4) xv0) (.mul (4) xv2))
def Aiu:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def Aiv:FQ.R:=.le (.k 512) xv10
def Aiw:FQ.R:=.le xv6 (.add (.add (.mul (2) xv7) xv2) xk1)
def Aix:FQ.R:=.le (.add xv6 (.mul (2) xv2)) (.add (.sub xv4 xv16) xv0)
def Aiy:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.k 512)
def Aiz:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6)) (.mul (40) xv4)) (.mul (10) xv14)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def AiA:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.sub (.add xv14 xk3) (.mul (4) xv16)))) (.mul (2) xv8)
def AiB:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def AiC:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add xv14 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv16))))
def AiD:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv16))))
def AiE:FQ.R:=.le (.sub (.mul (2) xv16) (.mul (2) xv0)) xv14
def AiF:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv14)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def AiG:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv14) (.mul (12) xv15)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def AiH:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv14) (.mul (20) xv15)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def AiI:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def AiJ:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.neg (.k 512))
def AiK:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv14)) (.neg (.k 512))
def AiL:FQ.R:=.le xv2 (.add xv3 xv14)
def AiM:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv14)) (.mul (-2) (.k 512))
def AiN:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv14)))) xv13
def AiO:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1203194054513563335680) (.sub xv0 xv1)) (.mul (1203194054513563335680) xv1)) (.mul (-1654216438005960383104) xv2)) (.mul (490566397618663838720) xv3)) (.mul (857115552793981281280) (.sub xv4 xv5))) (.mul (-1347681950412645120000) xv6)) (.mul (435796180071011865165) xv7)) (.mul (2089857558546158740480) xv6)) (.mul (22987988932093532160) xv8)) (.mul (81113957492979421696) xv9)) (.mul (-800024953445284044350) xv10)) (.mul (214311452190166377060) xv11)) (.mul (50032562754714894860) xv12)) (.mul (21372023983669507420) xv13)) (.mul (35718575365027729510) xv14)) xk0
def AiP:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv15)))) xv14
def AiQ:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv16)))) xv14
def AiR:FQ.R:=.le xk0 (.mul (4) (.add (.sub xv3 xv4) xv15))
def AiS:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv16)) (.k 512)
def AiT:FQ.R:=.le (.sub xv10 (.k 512)) xv7
def AiU:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (2) (.k 512))
def AiV:FQ.R:=.le xv16 xv4
def AiW:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv16))
def AiX:FQ.R:=.le (.mul (7) (.k 512)) xv14
def AiY:FQ.R:=.eq xv10 (.k 512)
def AiZ:FQ.R:=.le (.mul (15) (.k 512)) xv14
def Ai0:FQ.R:=.le (.mul (2) (.k 512)) xv10
def Ai1:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) xv17)) xv14
def Ai2:FQ.R:=.le xv17 (.sub (.mul (4) xv10) (.k 512))
def Ai3:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) xv16)) xv14
def Ai4:FQ.R:=.eq xv10 (.mul (3) (.k 512))
def Ai5:FQ.R:=.le (.mul (4) (.k 512)) xv7
def Ai6:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (0) (.k 512))
def Ai7:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (1) (.k 512))
def Ai8:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (2) (.k 512))
def Ai9:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (3) (.k 512))
def Aja:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (4) (.k 512))
def Ajb:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (5) (.k 512))
def Ajc:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (5) (.k 512))
def Ajd:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (6) (.k 512))
def Aje:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv5) xv4)) (.mul (6) (.k 512))
def Ajf:FQ.R:=.le (.sub xv5 xv0) (.mul (2) (.k 170))
def Ajg:FQ.R:=.le xv7 (.k 1653)
def Ajh:FQ.R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv16) xk1) xv6) xv15)
def Aji:FQ.R:=.le (.add (.k 1653) xk1) xv8
def Ajj:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (6) (.k 512))
def Ajk:FQ.R:=.le xv8 (.k 1679)
def Ajl:FQ.R:=.le (.add (.k 1679) xk1) xv8
def Ajm:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv16))
def Ajn:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def Ajo:FQ.R:=.eq xv10 (.mul (2) (.k 512))
def Ajp:FQ.R:=.le (.mul (4) (.k 512)) xv10
def Ajq:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (6795913303973451082526313984) (.sub xv0 xv1)) (.mul (8308214524840706917287233120) xv1)) (.mul (-35455410786661863284835998720) xv2)) (.mul (6634832593518797804456265740) xv3)) (.mul (11092872799812133837961733620) (.sub xv4 xv5))) (.mul (-17727705393330931642417999360) xv6)) (.mul (-161080710454653278070048244) (.sub xv7 xv5))) (.mul (4924117959572970235033372064) xv8)) (.mul (2404351405836921871089366016) xv6)) (.mul (410076131230431323514022528) xv9)) (.mul (1011163982689661791286364032) xv10)) (.mul (-10218754482088914372123180448) xv11)) (.mul (2474389439277498446747376300) xv12)) (.mul (661905162591064770278192083) xv13)) (.mul (461720077843636391380657122) xv14)) (.mul (412398239879583074457896050) xv15)) xk0
def Ajr:FQ.R:=.le (.sub xv17 (.mul (2) (.k 64))) xv14
def Ajs:FQ.R:=.le (.mul (7) (.k 64)) xv15
def Ajt:FQ.R:=.le xv17 (.sub (.mul (4) xv11) (.k 64))
def Aju:FQ.R:=.le (.add xk7 xk1) xv10
def Ajv:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv8) xv7)) (.mul (5) (.k 64))
def Ajw:FQ.R:=.le (.sub xv8 xv0) (.mul (2) (.k 21))
def Ajx:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 20))
def Ajy:FQ.R:=.le (.k 64) xv12
def Ajz:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.neg (.k 64))
def AjA:FQ.R:=.le (.sub xv5 xv1) (.mul (2) xk7)
def AjB:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40979578859255115057885590436105856099673444048) (.sub xv0 xv1)) (.mul (40979578859255115057885590436105856099673444048) xv1)) (.mul (-139176617972496722615916846064710466135790816368) xv2)) (.mul (14475311248316126989739443914574776823595390812) xv3)) (.mul (55112997737932234318218979117780456244300017372) (.sub xv4 xv5))) (.mul (-69588308986248361307958423032355233067895408184) xv6)) (.mul (10449016039606792839542697059673502049384938364) (.sub xv7 xv5))) (.mul (34069780344872097864226705194637363602111960800) xv8)) (.mul (2492884960094763968894242762886529631730939160) (.add xv9 (.mul (25) xv10)))) (.mul (-9598037432841473892321288880344024592583487852) xv11)) (.mul (-52387415310342466489080842702209467156131060508) xv12)) (.mul (16353494565538606974828818493425934529013741184) xv13)) (.mul (2875919724123987263002199117161157708399176887) xv14)) (.mul (2725582427589767829138136415570989088168956864) xv15)) xk0
def AjC:FQ.R:=.le (.add (.mul (2) xv12) xv16) (.add xv7 xv4)
def AjD:FQ.R:=.le (.sub xv12 (.k 64)) xv8
def AjE:FQ.R:=.le (.sub xv17 (.k 64)) xv14
def AjF:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv16 (.mul (2) xv12)) xv7) xv4)) xv17
def AjG:FQ.R:=.le (.sub xv16 (.k 64)) xv14
def AjH:FQ.R:=.eq xv12 (.k 64)
def AjI:FQ.R:=.le (.mul (4) (.k 64)) xv14
def AjJ:FQ.R:=.le xv17 (.sub (.mul (4) xv12) (.k 64))
def AjK:FQ.R:=.le (.mul (4) xv12) xv16
def AjL:FQ.R:=.eq xv12 (.mul (3) (.k 64))
def AjM:FQ.R:=.le (.sub (.sub (.mul (2) xv3) xv4) (.mul (6) xv1)) (.mul (4) xv5)
def AjN:FQ.R:=.le (.add xv4 xk1) xv3
def AjO:FQ.R:=.eq xv3 (.sub (.add (.mul (2) xv6) xv2) xv4)
def AjP:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv3)) (.mul (0) (.k 64))
def AjQ:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv12) xv16) xv4)
def AjR:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (5) (.k 64))
def AjS:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv12))) (.add (.mul (3) (.sub xv16 xv0)) xv6)
def AjT:FQ.R:=.eq xv12 (.mul (2) (.k 64))
def AjU:FQ.R:=.le (.neg xv1) xv2
def AjV:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 1023))
def AjW:FQ.R:=.le (.add xv1 xv3) xk1
def AjX:FQ.R:=.le (.add (.neg (.k 10246)) xk1) xv5
def AjY:FQ.R:=.le (.mul (4) (.add (.sub xv2 xv4) xv5)) (.mul (1024) (.neg (.k 49)))
def AjZ:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1621743796222315910323200) (.sub xv0 xv1)) (.mul (1621743796222315910323200) xv1)) (.mul (-1983029732816835128374144) xv2)) (.mul (408318120319269723315060) xv3)) (.mul (1197026604348232255593100) (.sub xv4 xv5))) (.mul (-1605344724667501978908160) xv6)) (.mul (-309029249477267935616140) (.sub xv7 xv5))) (.mul (45178765484594939146915) xv8)) (.mul (2758725259156971384169344) xv6)) (.mul (29174078271799298432000) xv9)) (.mul (43676061785915276224000) xv10)) (.mul (-640316317502726682551090) xv11)) (.mul (62591895144679084053380) xv12)) (.mul (16233589777801752691510) xv13)) (.mul (37916440843400565362560) xv14)) xk0
def Aj0:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 1023))
def Aj1:FQ.R:=.le xv9 (.k 40909)
def Aj2:FQ.R:=.le (.mul (2) (.add (.k 1023) xk1)) (.sub xv4 xv6)
def Aj3:FQ.R:=.le (.add (.neg (.k 10246)) xk1) xv2
def Aj4:FQ.R:=.le (.sub xv3 xv0) (.mul (2) (.k 1023))
def Aj5:FQ.R:=.le (.mul (4) (.add (.sub xv5 xv3) xv2)) (.mul (1024) (.neg (.k 49)))
def Aj6:FQ.R:=.le xv9 (.k 40910)
def Aj7:FQ.R:=.le (.add (.k 40910) xk1) xv9
def Aj8:FQ.R:=.le xv7 (.neg (.k 10241))
def Aj9:FQ.R:=.le (.add (.neg (.k 10241)) xk1) xv7
def Aka:FQ.R:=.le (.sub (.mul (2) xv0) xv1) xv2
def Akb:FQ.R:=.le (.sub xv2 xv3) (.mul (2) (.k 1023))
def Akc:FQ.R:=.le (.add xv1 xv4) xk1
def Akd:FQ.R:=.le xv1 (.k 716)
def Ake:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv5) xv3) xv1)
def Akf:FQ.R:=.le (.k 1024) xv5
def Akg:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv2)) xv6) (.sub (.mul (2) xv7) xv4)
def Akh:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv1) xv4)) (.mul (5) (.k 1024))
def Aki:FQ.R:=.le (.add (.k 716) xk1) xv4
def Akj:FQ.R:=.le (.add (.sub (.mul (4) xv4) (.mul (3) xv5)) xv6) (.sub (.mul (2) xv7) xv0)
def Akk:FQ.R:=.le (.mul (2) (.add (.k 358) xk1)) (.sub xv3 xv8)
def Akl:FQ.R:=.le xv3 (.k 718)
def Akm:FQ.R:=.le (.add xv5 xv4) xv8
def Akn:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv0)) (.mul (5) (.k 1024))
def Ako:FQ.R:=.le (.add (.k 718) xk1) xv4
def Akp:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 342))
def Akq:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv0))) (.add (.mul (3) (.sub xv4 xv1)) xv5)
def Akr:FQ.R:=.le (.add xv1 xv2) xv5
def Aks:FQ.R:=.le (.sub xv0 xv1) (.mul (2) (.k 341))
def Akt:FQ.R:=.le (.add (.k 682) xk1) xv0
def Aku:FQ.R:=.le xv2 (.k 1310)
def Akv:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv5)) xv1)
def Akw:FQ.R:=.eq xv3 (.k 1024)
def Akx:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv3) xv4) xv0)
def Aky:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv7) (.mul (4) xv6)) (.k 34)) (.mul (31) xv5)) xv4) xv1) xv2
def Akz:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv6)) (.mul (6) (.k 1024))
def AkA:FQ.R:=.le (.add (.k 1310) xk1) xv9
def AkB:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 341))
def AkC:FQ.R:=.le (.mul (4) (.add (.k 343) xk1)) (.sub xv0 (.mul (2) xv1))
def AkD:FQ.R:=.le xv10 (.k 1371)
def AkE:FQ.R:=.le (.add (.k 1371) xk1) xv10
def AkF:FQ.R:=.le xv1 (.k 853)
def AkG:FQ.R:=.le (.mul (2) (.add (.k 341) xk1)) (.sub xv2 xv3)
def AkH:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv7) xv4) xv2)
def AkI:FQ.R:=.eq xv7 (.k 1024)
def AkJ:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv7))) (.add (.mul (3) (.sub xv4 xv8)) xv3)
def AkK:FQ.R:=.le (.add xv8 xv0) xv3
def AkL:FQ.R:=.eq (.mul (4) (.add (.sub xv1 xv2) xv6)) (.mul (6) (.k 1024))
def AkM:FQ.R:=.le (.add (.k 853) xk1) xv0
def AkN:FQ.R:=.le xk3 xv1
def AkO:FQ.R:=.le xv4 (.k 684)
def AkP:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv4) xv2)) (.mul (6) (.k 1024))
def AkQ:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 342))
def AkR:FQ.R:=.le xv2 (.k 682)
def AkS:FQ.R:=.le (.sub xv3 xv6) (.mul (2) (.k 341))
def AkT:FQ.R:=.le xv9 (.k 3389)
def AkU:FQ.R:=.le (.add (.k 3389) xk1) xv9
def AkV:FQ.R:=.le xv6 (.k 853)
def AkW:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 682))
def AkX:FQ.R:=.le xv10 (.k 685)
def AkY:FQ.R:=.le (.add (.k 2731) xk1) xv7
def AkZ:FQ.R:=.le (.add (.k 685) xk1) xv0
def Ak0:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 683))
def Ak1:Int:=16667744711099026186152191033516045
def Ak2:Int:=11558367163883244346779086023474962
def Ak3:Int:=8260162920471966528181840975681920
def Ak4:Int:=1670363561590005912515032606721910
def Ak5:Int:=5876637043933603481387340546799308
def Ak6:Int:=62591895144679084053380
def Ak7:Int:=16233589777801752691510
def Ak8:Int:=37916440843400565362560
def Ak9:Int:=45178765484594939146915
def Ala:Int:=4181956879543295131176120455321088
def Alb:Int:=48700769333405258074530
def Alc:Int:=113749322530201696087680
def Ald:Int:=187775685434037252160140
def Ale:Int:=4924117959572970235033372064
def Alf:Int:=2492884960094763968894242762886529631730939160
def Alg:Int:=135536296453784817440745
def Alh:Int:=6272935319314942696764180682981632
def Ali:Int:=2474389439277498446747376300
def Alj:Int:=661905162591064770278192083
def Alk:Int:=461720077843636391380657122
def All:Int:=412398239879583074457896050
def Alm:Int:=410076131230431323514022528
def Aln:Int:=29174078271799298432000
def Alo:Int:=435796180071011865165
def Alp:Int:=214311452190166377060
def Alq:Int:=16353494565538606974828818493425934529013741184
def Alr:Int:=37509918576056273123144591870246400
def Als:Int:=50032562754714894860
def Alt:Int:=21372023983669507420
def Alu:Int:=35718575365027729510
def Alv:Int:=34069780344872097864226705194637363602111960800
def Alw:Int:=443998677435482159988480
def Alx:Int:=14587039135899649216000
def Aly:Int:=145870391358996492160000
def Alz:Int:=43676061785915276224000
def AlA:Int:=87522234815397895296000
def AlB:Int:=1512301220867255834760919136
def AlC:Int:=1985715487773194310834576249
def AlD:Int:=1385160233530909174141971366
def AlE:Int:=7423168317832495340242128900
def AlF:Int:=1237194719638749223373688150
def AlG:Int:=2875919724123987263002199117161157708399176887
def AlH:Int:=2725582427589767829138136415570989088168956864
def AlI:Int:=131028185357745828672000
def AlJ:Int:=41819568795432951311761204553210880
def AlK:Int:=-247949921438813922988765
def AlL:Int:=81113957492979421696
def AlM:Int:=490566397618663838720
def AlN:Int:=1011163982689661791286364032
def AlO:Int:=6795913303973451082526313984
def AlP:Int:=400322615649566883764480
def AlQ:Int:=14772353878718910705100116192
def AlR:Int:=4536903662601767504282757408
def AlS:Int:=-30287264041730543936666750244167040
def AlT:Int:=35546633476118008614997023870229248
def AlU:Int:=64116071951008522260
def AlV:Int:=642934356570499131180
def AlW:Int:=107155726095083188530
def AlX:Int:=-237581544065133620480
def AlY:Int:=717347369796537658931200
def AlZ:Int:=1307388540213035595495
def Al0:Int:=150097688264144684580
def Al1:Int:=114939944660467660800
def Al2:Int:=3033491948068985373859092096
def Al3:Int:=4026295208709334150196746854901274774210452448
def Al4:Int:=800645231299133767528960
def Al5:Int:=428557776396990640640
def Al6:Int:=12464424800473819844471213814432648158654695800
def Al7:Int:=1200967846948700651293440
def Al8:Int:=22987988932093532160
def Al9:Int:=1230228393691293970542067584
def Ama:Int:=9598037432841473892321288880344024592583487852
def Amb:Int:=-16083252612552851591906074793076342364553543503
def Amc:Int:=1331996032306446479965440
def Amd:Int:=83639137590865902623522409106421760
def Ame:Int:=242298112333844351493334001953336320
def Amf:Int:=12503306192018757707714863956748800
def Amg:Int:=27879712530288634207840803035473920
def Amh:Int:=11493994466046766080
def Ami:Int:=243341872478938265088
def Amj:Int:=68963966796280596480
def Amk:Int:=7478654880284291906682728288659588895192817480
def Aml:Int:=347443818904011218944
def Amm:Int:=10931792089357480559891685376
def Amn:Int:=2050380656152156617570112640
def Amo:Int:=3460141603468408215783552
def Amp:Int:=1393615256678423782703616
def Amq:Int:=31364676596574713483820903414908160
def Amr:Int:=5465896044678740279945842688
def Ams:Int:=4454732061989078488659478656
def Amt:Int:=32781006888769513578880838088726979146842477868
def Amu:Int:=-45178765484594939146915
def Amv:Int:=121159168995462200876654190742781440
def Amw:Int:=16397688134036220839837528064
def Amx:Int:=8909464123978156977318957312
def Amy:Int:=81767472827693034874144092467129672645068705920
def Amz:Int:=18255062825320479376000
def AmA:Int:=437611174076989476480000
def AmB:Int:=1983029732816835128374144
def AmC:Int:=1568233829828735674191045170745408
def AmD:Int:=23697755650745339076664682580152832
def AmE:Int:=12545870638629885393528361365963264
def AmF:Int:=-3709088804531856068684179075
def AmG:Int:=170348901724360489321133525973186818010559804000
def AmH:Int:=14379598620619936315010995585805788541995884435
def AmI:Int:=13627912137948839145690682077854945440844784320
def AmJ:Int:=851744508621802446605667629865934090052799020000
def AmK:Int:=408837364138465174370720462335648363225343529600
def AmL:Int:=62322124002369099222356069072163240793273479000
def AmM:Int:=52790574912865721972503895882710485416850818160
def AmN:Int:=28794112298524421676963866641032073777750463556
def AmO:Int:=10919015446478819056000
def AmP:Int:=2401935693897401302586880
def AmQ:Int:=20909784397716475655880602276605440
def AmR:Int:=2613723049714559456985075284575680
def AmS:Int:=2090978439771647565588060227660544
def AmT:Int:=1056432435348727139025520
def AmU:Int:=205038065615215661757011264
def AmV:Int:=68139560689744195728453410389274727204223921600
def AmW:Int:=1246442480047381984447121381443264815865469580
def AmX:Int:=1639050344438475678944041904436348957342123893400
def AmY:Int:=1009088152514530643251200
def AmZ:Int:=464538418892807927567872
def Am0:Int:=150550447663558624722340336391559168
def Am1:Int:=34675101491649733040337258070424886
def Am2:Int:=24780488761415899584545522927045760
def Am3:Int:=5011090684770017737545097820165730
def Am4:Int:=17629911131800810444162021640397924
def Am5:Int:=857115552793981281280
def Am6:Int:=208432071964192104272256
def Am7:Int:=2226526824400540861440
def Am8:Int:=13364196185967235465978435968
def Am9:Int:=-11127266413595568206052537225
def Ana:Int:=12371947196387492233736881500
def Anb:Int:=24523618697304382724944313344
def Anc:Int:=2265304434657817027508771328
def Ane:Int:=65562013777539027157761676177453958293684955736
def Anf:Int:=8627759172371961789006597351483473125197530661
def Ang:Int:=49060483696615820924486455480277803587041223552
def Anh:Int:=8176747282769303487414409246712967264506870592
def Ani:Int:=-743849764316441768966295
def Anj:Int:=1788769716458914006970880
def Ank:Int:=71093266952236017229994047740458496
def Anl:Int:=10454892198858237827940301138302720
def Anm:Int:=250917412772597707870567227319265280
def Ann:Int:=83338723555495130930760955167580225
def Ano:Int:=29383185219668017406936702733996540
def Anp:Int:=41300814602359832640909204878409600
def Anq:Int:=57791835819416221733895430117374810
def Anr:Int:=-151436320208652719683333751220835200
def Ans:Int:=8351817807950029562575163033609550
def Ant:Int:=24620589797864851175166860320
def Anu:Int:=3309525812955323851390960415
def Anv:Int:=2308600389218181956903285610
def Anw:Int:=2061991199397915372289480250
def Anx:Int:=35455410786661863284835998720
def Any:Int:=163905034443847567894404190443634895734212389340
def Anz:Int:=71897993103099681575054977929028942709979422175
def AnA:Int:=-80416263062764257959530373965381711822767717515
def AnB:Int:=47990187164207369461606444401720122962917439260
def AnC:Int:=158172259708582875990104340575457648602069973444
def AnD:Int:=1226512092415395523112161387006945089676030588800
def AnE:Int:=186966372007107297667068207216489722379820437000
def AnF:Int:=215693979309299044725164933787086828129938266525
def AnG:Int:=204418682069232587185360231167824181612671764800
def AnH:Int:=7293519567949824608000
def AnI:Int:=1566950801160227917139328
def AnJ:Int:=4748195531983946476337792
def AnK:Int:=9192145914772400701524480
def AnL:Int:=3514434819051441744005120
def AnM:Int:=6111965209393429657241005
def AnN:Int:=7516039999610733302261760
def AnO:Int:=-12503306192018757707714863956748800
def AnP:Int:=162968624962355127058428205529879040
def AnQ:Int:=18754959288028136561572295935123200
def AnR:Int:=56593027301361311555473387118888727
def AnS:Int:=34802670130955935059635718567377220
def AnT:Int:=-23283498435844021162618608440918350
def AnU:Int:=5746997233023383040
def AnV:Int:=1347917584959639698955345
def AnW:Int:=154750716600333169801980
def AnX:Int:=66103670181489786450060
def AnY:Int:=2295549155956957628144640
def AnZ:Int:=933083945970791063917168
def An0:Int:=46333950920107821070640
def An1:Int:=662865321624184604246580
def An2:Int:=65795174946766139091696
def An3:Int:=890761701357526908838592
def An4:Int:=1173214113650372396336970
def An5:Int:=1768891606733051959728
def An6:Int:=110477553604030767374430
def An7:Int:=3859549672808407620889347666
def An8:Int:=-2573033115205605080592898444
def An9:Int:=39591289572045892762201370112
def Aoa:Int:=42379044321610987471202126969071003739425965720
def Aob:Int:=887997354870964319976960
def Aoc:Int:=684385618631676382858752
def Aod:Int:=1228158429346524603788288
def Aoe:Int:=426017059562323513220992
def Aof:Int:=3079699719264354749397632
def Aog:Int:=1153380534489469405261184
def Aoh:Int:=2775124330711785315584384
def Aoi:Int:=778807200406176129416960
def Aoj:Int:=116674212977693183303065337234612315
def Aok:Int:=261372304971455945698507528457568
def Aol:Int:=158658974742978448869811592846914560
def Aom:Int:=3397839964628927294080597869948384
def Aon:Int:=15003967430422509249257836748098560
def Aoo:Int:=7841169149143678370955225853727040
def Aop:Int:=18818805957944828090292542048944896
def Aoq:Int:=256110275259155285539813911243429888
def Aor:Int:=33086479125626897629924024931691495
def Aos:Int:=-490566397618663838720
def Aot:Int:=422194427768735142208
def Aou:Int:=2084662913424067313664
def Aov:Int:=177530785568509057695880
def Aow:Int:=44288222172886582939514433024
def Aox:Int:=5055819913448308956431820160
def Aoy:Int:=32795376268072441679675056128
def Aoz:Int:=24742182698748964466669774592
def AoA:Int:=15323353987494009771328633344
def AoB:Int:=13197096524015297587400456704
def AoC:Int:=28955144809656973839139174483766571091519844048
def AoD:Int:=52724086569527625330034780191819216200689991148
def AoE:Int:=69588308986248361307958423032355233067895408184
def AoF:Int:=21854004592513009052587225392484652764561651912
def AoG:Int:=2872153654008666921831581939962875468764985681200
def AoH:Int:=72850140057714574656000
def AoI:Int:=304515789434978351336960
def AoJ:Int:=7317931889085413751645
def AoK:Int:=125183790289358168106760
def AoL:Int:=32467179555603505383020
def AoM:Int:=75832881686801130725120
def AoN:Int:=36394360876342355609065
def AoO:Int:=1785412656054395230212525
def AoP:Int:=73020251301281917504000
def AoQ:Int:=742297074755535170664960
def AoR:Int:=1259346315883161927560335
def AoS:Int:=247949921438813922988765
def AoT:Int:=1181460938393431245446295
def AoU:Int:=-51197048439447019592547352520772480
def AoV:Int:=41136459307535224369711383827595156
def AoW:Int:=57821140443303765697272886829773440
def AoX:Int:=80908570147182710427453602164324734
def AoY:Int:=11692544931130041387605228247053370
def AoZ:Int:=121149056166922175746667000976668160
def Ao0:Int:=60574528083461087873333500488334080
def Ao1:Int:=983396937954842544982979270977446655
def Ao2:Int:=346721585592082605401853092261159172
def Ao3:Int:=487349612307846025162728617565233280
def Ao4:Int:=681943662669111416459966075385022758
def Ao5:Int:=370103183839581619109086660295916288
def Ao6:Int:=98551450133810348838386923796592690
def Ao7:Int:=112529755728168819369433775610739200
def Ao8:Int:=712627656894899496960
def Ao9:Int:=1180206065581469803520
def Apa:Int:=720446286939599160320
def Apb:Int:=1654216438005960383104
def Apc:Int:=1203194054513563335680
def Apd:Int:=6831030777053167324751460096
def Ape:Int:=102519032807607830878505632
def Apf:Int:=6151141968456469852710337920
def Apg:Int:=73861769393594553525500580960
def Aph:Int:=9928577438865971554172881245
def Api:Int:=6925801167654545870709856830
def Apj:Int:=22684518313008837521413787040
def Apk:Int:=37115841589162476701210644500
def Apl:Int:=6185973598193746116868440750
def Apm:Int:=3777605655525072862269690464
def Apn:Int:=-2104223724203163749438723084
def Apo:Int:=13174685694409587634310843904
def App:Int:=20387739911920353247578941952
def Apq:Int:=28088806733647213663786837984
def Apr:Int:=-39591289572045892762201370112
def Aps:Int:=3968268606753694106901824497
def Apt:Int:=15704314575643747779876820919723365659066172536
def Apu:Int:=40979578859255115057885590436105856099673444048
def Apv:Int:=139176617972496722615916846064710466135790816368
def Apw:Int:=102209341034616293592680115583912090806335882400
def Apx:Int:=1381043659157451374494949331654313962298860090480
def Apy:Int:=2555233525865407339817002889597802270158397060000
def Apz:Int:=32757046339436457168000
def ApA:Int:=596256572152971335656960
def ApB:Int:=1154958543873527135411200
def ApC:Int:=3027264457543591929753600
def ApD:Int:=3646759783974912304000
def ApE:Int:=1750444696307957905920000
def ApF:Int:=1067436309058129240115200
def ApG:Int:=90357530969189878293830
def ApH:Int:=595137552018131743404175
def ApI:Int:=36492010160884712183645
def ApJ:Int:=5949089198450505385122432
def ApK:Int:=130189679366586532955171
def ApL:Int:=676267886881886123772416
def ApM:Int:=209740378635266147917220
def ApN:Int:=-676267886881886123772416
def ApO:Int:=1518698910431397980147200
def ApP:Int:=108645749974903418038952137019919360
def ApQ:Int:=96142443782884660331237273063170560
def ApR:Int:=100239271769205700090786398700062720
def ApS:Int:=146368490784015329591164215936238080
def ApT:Int:=29273698156803065918232843187247616
def ApU:Int:=209097843977164756558806022766054400
def ApV:Int:=16727827518173180524704481821284352
def ApW:Int:=37637611915889656180585084097889792
def ApX:Int:=-9377479644014068280786147967561600
def ApY:Int:=1025962780002968956927088177353136640
def ApZ:Int:=14066219466021102421179221951342400
def Ap0:Int:=42214620065542480145717727382482624
def Ap1:Int:=131603948365780413574607302114970880
def Ap2:Int:=223479306375899523403041459904391424
def Ap3:Int:=171204845381608334263339954212877824
def Ap4:Int:=165884289555217373536652778061069824
def Ap5:Int:=218600356683099012416669319373183488
def Ap6:Int:=192284887565769320662474546126341120
def Ap7:Int:=214418399803555717285493198917862400
def Ap8:Int:=288427331348653980993711819189511680
def Ap9:Int:=116977212115918905745478070287460352
def Aqa:Int:=29805753739442161990901560802428416
def Aqb:Int:=125458706386298853935283613659632640
def Aqc:Int:=106639900428354025844991071610687744
def Aqd:Int:=42110160527001254655859149523399900
def Aqe:Int:=-57685466269730796198742363837902336
def Aqf:Int:=6488417830283776606195011317129856
def Aqg:Int:=184031910025348575616
def Aqh:Int:=10139244686622427712
def Aqi:Int:=229879889320935321600
def Aqj:Int:=84881289697361517888
def Aqk:Int:=279791844569034740736
def Aql:Int:=1042331456712033656832
def Aqm:Int:=2137882970684698490880
def Aqn:Int:=694887637808022437888
def Aqo:Int:=3922165620639106786485
def Aqp:Int:=450293064792434053740
def Aqq:Int:=1928803069711497393540
def Aqr:Int:=192348215853025566780
def Aqs:Int:=321467178285249565590
def Aqt:Int:=163175912739689999952
def Aqu:Int:=701370864211709023633760
def Aqv:Int:=1029128058775049863092320
def Aqw:Int:=1085073648835709707835120
def Aqx:Int:=14762740724295527646504811008
def Aqy:Int:=51259516403803915439252816
def Aqz:Int:=15167459740344926869295460480
def AqA:Int:=851041900182670798809681072
def AqB:Int:=26394193048030595174800913408
def AqC:Int:=40270177613663319517512061
def AqD:Int:=3397956651986725541263156992
def AqE:Int:=2969821374659385659106319104
def AqF:Int:=161080710454653278070048244
def AqG:Int:=64114908269350275487145683456
def AqH:Int:=5294636522515944137089808384
def AqI:Int:=2647015872151685055977040052
def AqJ:Int:=483242131363959834210144732
def AqK:Int:=40326150112391902128032682068277837258196122360
def AqL:Int:=78812844011552253217024029741497163726138627248
def AqM:Int:=8309616533649213229647475876288432105769797200
def AqN:Int:=207740413341230330741186896907210802644244930
def AqO:Int:=3739327440142145953341364144329794447596408740
def AqP:Int:=117322613379983713563329620672225813371229164456
def AqQ:Int:=84318593598308143889194924055723518493154483714400
def AqR:Int:=50252926008686344349734390162090111313115142180000
def AqS:Int:=4241981593082881212928243697812707619888785908325
def AqT:Int:=101261712095558881554743724641069654812846866980920
def AqU:Int:=64088923238906674873368900718101372072096340579160
def AqV:Int:=28356526164892055630855915616982080282873692818800
def AqW:Int:=27240482874142325658135572443357925662616669248360
def AqX:Int:=24121404484169445287872507277803253430295268246400
def AqY:Int:=2295961656982325479624058743603317244504275170520
def AqZ:Int:=32234656773956688352566157453914862827728436570200
def Aq0:Int:=41148840976627447146460004492726294241313224347740
def Aq1:Int:=3110721107602129894472052031317333755840709477732
def Aq2:Int:=566284208537646959646956043940297450962425783268
def Aq3:Int:=4020234080694907547978751212967208905049211374400
def Aq4:Int:=3325111864988467013728715961139268880863661581600
def Aq5:Int:=16199716682262949152912637213616153756597041085770
def Aq6:Int:=17427400048880935558866529370830882167020360085600
def Aq7:Int:=546350114812825226314680634812116319114041297800
def Aq8:Int:=70508911633515130364162308900002308118070825714300
def Aq9:Int:=-10902329710359071316552545662283956352675827456
def Ara:Int:=12078885626128002450590240564703824322631357344
def Arb:Int:=218805587038494738240000
def Arc:Int:=291740782717992984320000
def Ard:Int:=3319005240261584914073600
def Are:Int:=152257894717489175668480
def Arf:Int:=1592569717950516611891200
def Arg:Int:=285353279359500300811520
def Arh:Int:=923143927083190478105216
def Ari:Int:=72984020321769424367290
def Arj:Int:=2136658368783136694981226
def Ark:Int:=2411549564132258884711552
def Arl:Int:=380441884204053466385920
def Arm:Int:=4841729916310681190070890
def Arn:Int:=228128539543892127619584
def Aro:Int:=712219456261045564993742
def Arp:Int:=1562276152399038395462052
def Arq:Int:=507200915161414592829312
def Arr:Int:=54765188475961438128000
def Ars:Int:=-135536296453784817440745
def Art:Int:=612477180478904584972590
def Aru:Int:=25006612384037515415429727913497600
def Arv:Int:=246607762553221029681950614636300800
def Arw:Int:=192370016458991576034101540944770048
def Arx:Int:=1045489219885823782794030113830272
def Ary:Int:=52274460994291189139701505691513600
def Arz:Int:=129640663265842149066459734114953728
def ArA:Int:=23064609507404814750188908618087680
def ArB:Int:=1983237184287230610872644910586432
def ArC:Int:=107741255484416954715415317074112
def ArD:Int:=45873832335142863385496832780888576
def ArE:Int:=36243626289375224470193043946116096
def ArF:Int:=13939856265144317103920401517736960
def ArG:Int:=6969928132572158551960200758868480
def ArH:Int:=5575942506057726841568160607094784
def ArI:Int:=58547396313606131836465686374495232
def ArJ:Int:=69002288512464369664405987512797952
def ArK:Int:=416693617777475654653804775837901125
def ArL:Int:=146915926098340087034683513669982700
def ArM:Int:=206504073011799163204546024392048000
def ArN:Int:=288959179097081108669477150586874050
def ArO:Int:=41759089039750147812875815168047750
def ArP:Int:=460015256749762464429373250085319680
def ArQ:Int:=204915887097621461427629902310733312
def ArR:Int:=1083403406221436702099892417178542925
def ArS:Int:=381981407855684226290177135541955020
def ArT:Int:=536910589830677824331819663419324800
def ArU:Int:=751293865652410882540640591525872530
def ArV:Int:=108573631503350384313477119436924150
def ArW:Int:=716713022577258126004544214441189935
def ArX:Int:=252695392889144949699655643512370244
def ArY:Int:=497009788046979506911500699009423366
def ArZ:Int:=269736218730542535960859769368210176
def Ar0:Int:=93269343636633541538826197941194240
def Ar1:Int:=355187005580294560711819161954322560
def Ar2:Int:=71825633148370254238146402089042130
def Ar3:Int:=-3125826548004689426928715989187200
def Ar4:Int:=279808030909900624616478593823582720
def Ar5:Int:=576854662697307961987423638379023360
def Ar6:Int:=865281994045961942981135457568535040
def Ar7:Int:=216929702153612250748489546061515776
def Ar8:Int:=2484499471093074024695689821880594100
def Ar9:Int:=33987710618985457122077681257749504
def Asa:Int:=42843775792013211251648485962433920
def Asb:Int:=37520031404596298253131781636359680
def Asc:Int:=13317081048981015782923599824811465
def Asd:Int:=112560094213788894759395344909079040
def Ase:Int:=726894337001533054480002005860008960
def Asf:Int:=62729353193149426967641806829816320
def Asg:Int:=31731794948595689773962318569382912
def Ash:Int:=137359064745976095386584721103334167
def Asi:Int:=1346508797310706488192
def Asj:Int:=12848744245471104448
def Ask:Int:=2178980900355059325825
def Asl:Int:=250162813773574474300
def Asm:Int:=106860119918347537100
def Asn:Int:=1071557260950831885300
def Aso:Int:=178592876825138647550
def Asp:Int:=1333431356630025183616
def Asq:Int:=198677887076055319040
def Asr:Int:=397355774152110638080
def Ass:Int:=413191803831331678912
def Ast:Int:=76626629773645107200
def Asu:Int:=298251859170864018112
def Asv:Int:=1915665744341127680
def Asw:Int:=5665350340923154247145
def Asx:Int:=650423315811293633180
def Asy:Int:=277836311787703596460
def Asz:Int:=2786048878472162901780
def AsA:Int:=-3088560072846737066240
def AsB:Int:=464341479745360483630
def AsC:Int:=405569787464897108480
def AsD:Int:=34481983398140298240
def AsE:Int:=1347681950412645120000
def AsF:Int:=730025617436814795264
def AsG:Int:=214278888198495320320
def AsH:Int:=245283198809331919360
def AsI:Int:=3000383723543225794432
def AsJ:Int:=1092686320122816537555
def AsK:Int:=-1823845647328317972755760
def AsL:Int:=-122641599404665959680
def AsM:Int:=8846293960125607700096426624
def AsN:Int:=-5759469460684012686254291715
def AsO:Int:=4095404197123281134416852224
def AsP:Int:=12712360068143371028934698368
def AsQ:Int:=19098197240886390787946989824
def AsR:Int:=2730269464748854089611234816
def AsS:Int:=3075570984228234926355168960
def AsT:Int:=4100761312304313235140225280
def AsU:Int:=1640304524921725294056090112
def AsV:Int:=36790785161137606188139843072
def AsW:Int:=7561506104336279173804595680
def AsX:Int:=-18545444022659280343420895375
def AsY:Int:=615114196845646985271033792
def AsZ:Int:=126395497836207723910795504
def As0:Int:=53183116179992794927253998080
def As1:Int:=-55636332067977841030262686125
def As2:Int:=17727705393330931642417999360
def As3:Int:=3690685181073881911626202752
def As4:Int:=20788749622615699613744233728
def As5:Int:=644975733272091353033609437184
def As6:Int:=6312671172609491248316169252
def As7:Int:=4357844394222078658004534276640
def As8:Int:=585786068893092321696199993455
def As9:Int:=408622268891618206371881552970
def Ata:Int:=13497053370662848372138694825984
def Atb:Int:=9764599309834184864856906898432
def Atc:Int:=3846894496161016529228741007360
def Atd:Int:=2189834653760586125371428025500
def Ate:Int:=298802467869581445822764253824
def Atf:Int:=894880124680350685288432168320
def Atg:Int:=3224878666360456765168047185920
def Ath:Int:=4971718791855556818490270323168
def Ati:Int:=364972442293431020895238004250
def Atj:Int:=1452614798074026219334844758880
def Atk:Int:=195262022964364107232066664485
def Atl:Int:=136207422963872735457293850990
def Atm:Int:=4495647243611983918075277061888
def Atn:Int:=3399799940796913145036681144064
def Ato:Int:=1484530961924937868000186475520
def Atp:Int:=729944884586862041790476008500
def Atq:Int:=96230276014228275969966871168
def Atr:Int:=298293374893450228429477389440
def Ats:Int:=876097305524518769436364135680
def Att:Int:=1657239597285185606163423441056
def Atu:Int:=121657480764477006965079334750
def Atv:Int:=4391561898136529211436947968
def Atw:Int:=6378772390436136551784529920
def Atx:Int:=2499050358259525105208756836
def Aty:Int:=106366232359985589854507996160
def Atz:Int:=76616769937470048856643166720
def AtA:Int:=32085124801640661898748909024
def AtB:Int:=-1658708148379699451114066435
def AtC:Int:=73224332993648785218782286848
def AtD:Int:=-17278408382052038058762875145
def AtE:Int:=13472747498404759779220161536
def AtF:Int:=37473982114038561205026954472
def AtG:Int:=25901623820865093195236848432
def AtH:Int:=22985232401323432319926101578
def AtI:Int:=1456169041834728597725453050
def AtJ:Int:=8496079848443468108958945560
def AtK:Int:=-17405543972421625086277902872
def AtL:Int:=7936537213507388213803648994
def AtM:Int:=3839984820359879307096282815702326316951670051200
def AtN:Int:=7852157287821873889938410459861682829533086268
def AtO:Int:=134709986026511533820204005281579668522073089120
def AtP:Int:=3619393101207121729892396810470821386439980506
def AtQ:Int:=2612819299029788192343210096745502692887367394
def AtR:Int:=41419569610130793683610388298199219250174539848
def AtS:Int:=18696637200710729766706820721648972237982043700
def AtT:Int:=511046705173081467963400577919560454031679412000
def AtU:Int:=43138795861859808945032986757417365625987653305
def AtV:Int:=245302418483079104622432277401389017935206117760
def AtW:Int:=40883736413846517437072046233564836322534352960
def AtX:Int:=12387671284423948509274572194354941979109835356
def AtY:Int:=-3618827812079031747434860978643694205898847703
def AtZ:Int:=42752546729148569454457809140273097673766234508
def At0:Int:=158302192239238828621215211108331669470902608504
def At1:Int:=72364213452508335863617521833409760290885804739200
def At2:Int:=290111910965610195173095417085233765449555929131800
def At3:Int:=150758778026059033049203170486270333939345426540000
def At4:Int:=9332163322806389683416156093952001267522128433196
def At5:Int:=1698852625612940878940868131820892352887277349804
def At6:Int:=12725944779248643638784731093438122859666357724975
def At7:Int:=12060702242084722643936253638901626715147634123200
def At8:Int:=14802534819922823152231780934810657287075817324630
def At9:Int:=18317634965470368624854137507572103554019099708
def Aua:Int:=327921635819393941943182037498384624670327622700000
def Aub:Int:=27680727344693377406396166502676142943342077537375
def Auc:Int:=487543415441173679917068183737381774917091435664400
def Aud:Int:=398600935126389527978972787970869524987914174783400
def Aue:Int:=364488117102933595344063275898074686722803736213200
def Auf:Int:=157402385193309092132727377999224619841757258896000
def Aug:Int:=22754279403347209915645892190416931256990993905600
def Auh:Int:=211997778653024236511100303605819338123464960332200
def Aui:Int:=284254802046935828408860772100947241591972199488100
def Auj:Int:=182244058551466797672031637949037343361401868106600
def Auk:Int:=413246112521631094987064800788638816139765169800
def Aul:Int:=88942480314784151938095395766512249929177260881000
def Aum:Int:=-394241837204491034183131941554856681484866828438800
def Aun:Int:=19902057061247369900875808165093304973771472028972
def Auo:Int:=4091960679664733299731278427689542731638817386028
def Aup:Int:=52158350459256407317084634047186726787526873213925
def Auq:Int:=26233730865551515355454562999870769973626209816000
def Aur:Int:=131312264566332837370971974908533314161583425348
def Aus:Int:=-48249757837658554775718224379229027093660630509
def Aut:Int:=11189060728300019171418605906191780001672970581600
def Auu:Int:=13076998343187696733564562384299224258798752735400
def Auv:Int:=1727814597152775238775941268077372936429101295100
def Auw:Int:=1958427972785372536502581435805921202885181771700
def Aux:Int:=8268576534347848872062784898486392117501463953700
def Auy:Int:=339182855995841353275520
def Auz:Int:=316468404523589818628480
def AuA:Int:=11599460420748190448000
def AuB:Int:=1252366194493271201527680
def AuC:Int:=1166409036881202445234176
def AuD:Int:=280128390116516202724480
def AuE:Int:=-247779810195246580140765
def AuF:Int:=3902486805697570882713600
def AuG:Int:=656416761115484214720000
def AuH:Int:=587323951299734208909895
def AuI:Int:=5771982806661268079850240
def AuJ:Int:=567788803216898590912000
def AuK:Int:=813694636880828092693940
def AuL:Int:=211036667111422784989630
def AuM:Int:=492913730964207349713280
def AuN:Int:=-3223348978704580998853945
def AuO:Int:=38325020150956101050880
def AuP:Int:=1126532456149653919504768
def AuQ:Int:=261392489894894538238912
def AuR:Int:=195933956503404451892480
def AuS:Int:=330065802868949085370880
def AuT:Int:=247779810195246580140765
def AuU:Int:=888921076436719199080585
def AuV:Int:=58348156543598596864000
def AuW:Int:=713122996483735872232960
def AuX:Int:=52435094658816536979305
def AuY:Int:=3381339434409430618862080
def AuZ:Int:=551391829636282705669760
def Au0:Int:=1140806305774694051340288
def Au1:Int:=160427686623416027692765
def Au2:Int:=1690669717204715309431040
def Au3:Int:=1038262230786329941683200
def Au4:Int:=1579949590068364364355200
def Au5:Int:=1204222532410658998957184
def Au6:Int:=332104381932515092078080
def Au7:Int:=186233990573518599918080
def Au8:Int:=-37509918576056273123144591870246400
def Au9:Int:=1783796149134965448032776112535909120
def Ava:Int:=1946764774097320575091204318065788160
def Avb:Int:=227852803265192893120378318701177600
def Avc:Int:=79329487371489224434905796423457280
def Avd:Int:=269672372060625844432139523254388480
def Ave:Int:=-93016617234879970904308557073983360
def Avf:Int:=89912072910180845320286589789403392
def Avg:Int:=188188059579448280902925420489448960
def Avh:Int:=501834825545195415741134454638530560
def Avi:Int:=-53604599950888929321373299729465600
def Avj:Int:=110694163968063937918726699838365440
def Avk:Int:=110885703977814012504887438179830528
def Avl:Int:=15778108303162394034990820878186624
def Avm:Int:=47773270765164436364924154667084032
def Avn:Int:=65706204178015169494223281886752896
def Avo:Int:=348496406628607927598010037943424
def Avp:Int:=174248203314303963799005018971712
def Avq:Int:=50311175894352924631553937691496448
def Avr:Int:=7318424539200766479558210796811904
def Avs:Int:=696992813257215855196020075886848
def Avt:Int:=10327198859024854770499808910659328
def Avu:Int:=42865058015318775094555234667041152
def Avv:Int:=25091741277259770787056722731926528
def Avw:Int:=156823382982873567419104517074540800
def Avx:Int:=1045489219885823782794030113830272000
def Avy:Int:=-757181601043263598416668756104176000
def Avz:Int:=41390598981930180103172050975971360
def AvA:Int:=991618592143615305436322455293216
def AvB:Int:=108347798848625524238257655155418112
def AvC:Int:=1099359847628032260151737772367328
def AvD:Int:=90323085847769547036423174147130560
def AvE:Int:=6083726819551144557945549727233356425
def AvF:Int:=2144972521035765270706379299581747420
def AvG:Int:=3014959465972267782786371956123900800
def AvH:Int:=3241016581646053726661493352873843200
def AvI:Int:=32786541935619433828420784369717329920
def AvJ:Int:=40230425181206499161914278780188866560
def AvK:Int:=4218804014817384186574366398568361130
def AvL:Int:=2289621391549954084318925949288295680
def AvM:Int:=15264142610333027228792839661921971200
def AvN:Int:=12561991922783850004530223509703242240
def AvO:Int:=-11054851375231648536883363839120969600
def AvP:Int:=609682699980352158067986901453497150
def AvQ:Int:=93048540569838316668668680130894208
def AvR:Int:=20115212590603249580957139390094433280
def AvS:Int:=407740795755471275289671744393806080
def AvT:Int:=-1968672162712485355883338765870857600
def AvU:Int:=432135544219473830221532447049845760
def AvV:Int:=180579664747709207063762758592363520
def AvW:Int:=16791674188089872053424727935106048
def AvX:Int:=7501983715211254624628918374049280
def AvY:Int:=126638096261148850229699271039950080
def AvZ:Int:=86554802183728149101746981637612544
def Av0:Int:=1198827638802411270937154530525378560
def Av1:Int:=5116140071541020015567854844055536640
def Av2:Int:=1408683661984836739399513475893065600
def Av3:Int:=5435337950752301719430907498656337920
def Av4:Int:=2164889827793261995016289583036076800
def Av5:Int:=37130385593773717924640906638084096
def Av6:Int:=26960253976540446307260175406739600
def Av7:Int:=171498141021538135973398584798246240
def Av8:Int:=186033234469759941808617114147966720
def Av9:Int:=3713082897342591717136813056943008
def Awa:Int:=93016617234879970904308557073983360
def Awb:Int:=234436991100351707019653699189040
def Awc:Int:=1912021544550987601545937057794481920
def Awd:Int:=39138008658931907105510867772699648
def Awe:Int:=3639260185251417137054028487836672
def Awf:Int:=2713483471459389970610459837422080
def Awg:Int:=70071720233568952770470109919311360
def Awh:Int:=239584628862384961522723542115914240
def Awi:Int:=233072268530882425593258438506101248
def Awj:Int:=60981550604179996368925069463947392
def Awk:Int:=4102148542147430720275812813043968
def Awl:Int:=542696694291877994122091967484416
def Awm:Int:=160287064825854082852177868749367808
def Awn:Int:=311335649528658561272554292008140000
def Awo:Int:=63710995743118559221715590829824896
def Awp:Int:=63647149073201867692995344716003200
def Awq:Int:=287126455449101391096036804620394624
def Awr:Int:=505761395745071944757429590638564864
def Aws:Int:=43910547235204598877349264780871424
def Awt:Int:=167911421325072329573520592174908672
def Awu:Int:=848043393168455230226669006836677120
def Awv:Int:=1009495659720288933477991367163290880
def Aww:Int:=126469611993313136473354177128476160
def Awx:Int:=-17741393403100658543138388878203776
def Awy:Int:=19515798771202043945488562124831744
def Awz:Int:=87693401130575814697258037334099456
def AwA:Int:=154604711203268536796075964619236864
def AwB:Int:=292736981568030659182328431872476160
def AwC:Int:=248826434332826060304979167091604736
def AwD:Int:=1071964305677945203370025502361668608
def AwE:Int:=11194449458726581368949818623404032
def AwF:Int:=787708290097181735586036429275174400
def AwG:Int:=4934709117861088254787822137278883840
def AwH:Int:=7118585216992827689731695693021676544
def AwI:Int:=4685089920710129941334566580940659712
def AwJ:Int:=1788345224366529719454093648145704960
def AwK:Int:=1991398916924914344627383038803305472
def AwL:Int:=1644903039287029418262607379092961280
def AwM:Int:=382816651986742819765505667710661504
def AwN:Int:=3403442509914116975725799466436237824
def AwO:Int:=22505286076155465003795919225128864
def AwP:Int:=2008126744443087525152087520624589824
def AwQ:Int:=1172278065228720376910985521527856640
def AwR:Int:=9361517976534895398606086439106176
def AwS:Int:=1225765612951428705096371703381982464
def AwT:Int:=17730752291447876621685014525900160
def AwU:Int:=86775605250523373971904499447912576
def AwV:Int:=28925201750174457990634833149304192
def AwW:Int:=31322112149963585798007406005693696
def AwX:Int:=55963628747688129949293156717939200
def AwY:Int:=25016725212577540545416917679610880
def AwZ:Int:=44945395343437640738689920542398080
def Aw0:Int:=11600890043651978353211906189125740
def Aw1:Int:=-16667744711099026186152191033516045
def Aw2:Int:=167890886243064389847879470153817600
def Aw3:Int:=839424092729701873849435781470748160
def Aw4:Int:=50375022564269616160274183805318144
def Aw5:Int:=379408835979939409420062531385428480
def Aw6:Int:=48459622466768870298666800390667264
def Aw7:Int:=363477506986386602629962572228344320
def Aw8:Int:=109891158018690506612438367228607158
def Aw9:Int:=74140304582286441993957380946448786
def Axa:Int:=213279800856708051689982143221375488
def Axb:Int:=131612864453473857801762570859381527
def Axc:Int:=89417261218326485972704682407285248
def Axd:Int:=22652266430859515293870652466322560
def Axe:Int:=231040214185612682359105368205275318
def Axf:Int:=117891017579101553250286592791533376
def Axg:Int:=120754004896812646912710478147396416
def Axh:Int:=50837910921165629743495968130525440
def Axi:Int:=179178633541409046698345925656545047
def Axj:Int:=67956799292578545881611957398967680
def Axk:Int:=415663103380967415811708949683848192
def Axl:Int:=139398562651443171039204015177369600
def Axm:Int:=164107223909202792653939261226365952
def Axn:Int:=40383018722307391915555666992222720
def Axo:Int:=97514285172639972919360
def Axp:Int:=115510426254879279744
def Axq:Int:=172409916990701491200
def Axr:Int:=194910554871673222848
def Axs:Int:=374878488944509125312
def Axt:Int:=2632293332699873349568
def Axu:Int:=2269631719396468172928
def Axv:Int:=231020852509758559488
def Axw:Int:=2658247365099536879040
def Axx:Int:=-1310549319730334062080
def Axy:Int:=2850978528781603445760
def Axz:Int:=643791688667219218816
def AxA:Int:=240781886840630187712
def AxB:Int:=8906041951572918440960
def AxC:Int:=3050573260497083056155
def AxD:Int:=350227939283004264020
def AxE:Int:=149604167885686551940
def AxF:Int:=1500180165331164639420
def AxG:Int:=250030027555194106570
def AxH:Int:=574699723302338304000
def AxI:Int:=3904913822878580956160
def AxJ:Int:=1737219094520056094720
def AxK:Int:=2398322000494844863040
def AxL:Int:=-1187907720325668102400
def AxM:Int:=7609716225444941611520
def AxN:Int:=835386231600066821120
def AxO:Int:=1034459501944208947200
def AxP:Int:=1285673329190971921920
def AxQ:Int:=149873095963627806592
def AxR:Int:=4043045851237935360000
def AxS:Int:=2550876004926208455680
def AxT:Int:=878720021188517007385024
def AxU:Int:=2110702802732062284192
def AxV:Int:=206891900388841789440
def AxW:Int:=68760470073404954526080
def AxX:Int:=2922472875717902210928
def AxY:Int:=2857410492519523718784
def AxZ:Int:=5138266694227924285312
def Ax0:Int:=101392446866224277120
def Ax1:Int:=1287667282830642940544
def Ax2:Int:=33075152990626405013536
def Ax3:Int:=1040018141773873335728
def Ax4:Int:=693848978408428599024
def Ax5:Int:=307663808638771784272
def Ax6:Int:=1020291465533671281232
def Ax7:Int:=1471699192855991516160
def Ax8:Int:=1823845647328317972755760
def Ax9:Int:=11766496861917320359455
def Aya:Int:=1350879194377302161220
def Ayb:Int:=577044647559076700340
def Ayc:Int:=3425111538258720066304
def Ayd:Int:=5786409209134492180620
def Aye:Int:=2190076852310444385792
def Ayf:Int:=964401534855748696770
def Ayg:Int:=29645886980341339028480
def Ayh:Int:=735849596427995758080
def Ayi:Int:=459286958400091152384
def Ayj:Int:=355061571137018115391760
def Ayk:Int:=455961411832079493188940
def Ayl:Int:=144306572607356419712
def Aym:Int:=4036575196326824317454520
def Ayn:Int:=1160496513609750931779900
def Ayo:Int:=1309456505897601821813960
def Ayp:Int:=95853892092743006493864
def Ayq:Int:=17694278283848062555320
def Ayr:Int:=351777762298920307706112
def Ays:Int:=1327150784181449884369280
def Ayt:Int:=3643929896898469199072
def Ayu:Int:=-885472347701688228889600
def Ayv:Int:=1756959496260313068884800
def Ayw:Int:=115729509871570382679300
def Ayx:Int:=1121653225744723545471225
def Ayy:Int:=193416085601625155296650
def Ayz:Int:=502561681074820693272600
def AyA:Int:=270926327316781155666900
def AyB:Int:=1340073253718361485382375
def AyC:Int:=2282189995010554382976000
def AyD:Int:=1077677023624463366854640
def AyE:Int:=29975344939502322954160
def AyF:Int:=659007715484761609459500
def AyG:Int:=65563897550347659211632
def AyH:Int:=746420951525489346704320
def AyI:Int:=1188119218455656990741670
def AyJ:Int:=1708056138613317393456
def AyK:Int:=-1824097975149952713558960
def AyL:Int:=178308689801876176921160
def AyM:Int:=153850130470748301694500
def AyN:Int:=65718973749783735316500
def AyO:Int:=109834619247460268243250
def AyP:Int:=1945369662647076956160
def AyQ:Int:=469751734205839751648
def AyR:Int:=1089973223167144878420
def AyS:Int:=10929884061698485230060
def AyT:Int:=22225605183621605123415
def AyU:Int:=2551660700490459637860
def AyV:Int:=1821647343616414205010
def AyW:Int:=1172387435536770140160
def AyX:Int:=552970402108423843840
def AyY:Int:=2198627124339664225235
def AyZ:Int:=-712744632195400861440
def Ay0:Int:=382539105392050299624
def Ay1:Int:=181266625565885394786640
def Ay2:Int:=93927635512452883890280
def Ay3:Int:=-6634832593518797804456265740
def Ay4:Int:=2799017019911524755119073152
def Ay5:Int:=38254427806573388039955071872
def Ay6:Int:=13649859932747508629113720192
def Ay7:Int:=3415515388526583662375730048
def Ay8:Int:=15700240588899665246683832832
def Ay9:Int:=9785721767984685694341771520
def Aza:Int:=24604567873825879410841351680
def Azb:Int:=73570856091913148174832940032
def Azc:Int:=38841165817289762805709955712
def Azd:Int:=-20324962703879969753087497993
def Aze:Int:=44992307785746232658420293632
def Azf:Int:=1724462597240224399048243840
def Azg:Int:=1365134732374427044805617408
def Azh:Int:=123102948989324255875834301600
def Azi:Int:=16547629064776619256954802075
def Azj:Int:=11543001946090909784516428050
def Azk:Int:=37807530521681395869022978400
def Azl:Int:=61859735981937461168684407500
def Azm:Int:=25279099567241544782159100800
def Azn:Int:=10309955996989576861447401250
def Azo:Int:=2870532918613019264598157696
def Azp:Int:=1710436251853807881549551552
def Azq:Int:=3755459792824932398396291136
def Azr:Int:=699272269164146090263187520
def Azs:Int:=5488591620270541214219854208
def Azt:Int:=17674808907582267991518345600
def Azu:Int:=8190808394246562268833704448
def Azv:Int:=32690023848833292952999617792
def Azw:Int:=20509163676702598276424499456
def Azx:Int:=681042163517360269854158704
def Azy:Int:=820152262460862647028045056
def Azz:Int:=9701563695666186589349617792
def AzA:Int:=960203002116729195831507552480
def AzB:Int:=129071506705257630204247456185
def AzC:Int:=90035415179509096319228138790
def AzD:Int:=294898738069114887778379231520
def AzE:Int:=482505940659112197115738378500
def AzF:Int:=197176976624484049300840986240
def AzG:Int:=80417656776518699519289729750
def AzH:Int:=16127875456669954691310428416
def AzI:Int:=21330651657441284727646069040
def AzJ:Int:=36481888783919524670323482912
def AzK:Int:=307557098422823492635516896
def AzL:Int:=22273660309945392443297393280
def AzM:Int:=175701165079396923469267072
def AzN:Int:=471855406674047627077294560
def AzO:Int:=758372987017246343464773024
def AzP:Int:=2067939392692014738682685696
def AzQ:Int:=-526055931050790937359680771
def AzR:Int:=21863584178714961119783370752
def AzS:Int:=44317061636156732115300348576
def AzT:Int:=5957146463319582932503728747
def AzU:Int:=286303320811884327883848932352
def AzV:Int:=13610710987805302512848272224
def AzW:Int:=22269504953497486020726386700
def AzX:Int:=9100475844206956121577276288
def AzY:Int:=4155480700592727522425914098
def AzZ:Int:=3711584158916247670121064450
def Az0:Int:=34468825717010791645233604448
def Az1:Int:=4633336138137453391947344581
def Az2:Int:=17320726074942489127231634100
def Az3:Int:=7078147878827632539004548224
def Az4:Int:=3232040544905454739664599854
def Az5:Int:=2886787679157081521205272350
def Az6:Int:=4135878785384029477365371392
def Az7:Int:=31400481177799330493367665664
def Az8:Int:=4920913574765175882168270336
def Az9:Int:=629140542232063502769726080
def AAa:Int:=39281502715975928708255993600
def AAb:Int:=32485589412002477625729679616
def AAc:Int:=290522959614805243866968951776
def AAd:Int:=39052404592872821446413332897
def AAe:Int:=27241484592774547091458770198
def AAf:Int:=167632528164678460035649078272
def AAg:Int:=231939951414610566983946822688
def AAh:Int:=142714179383442472733052593664
def AAi:Int:=21929187307937631059818557824
def AAj:Int:=59658674978690045685895477888
def AAk:Int:=876036785607188689839504112640
def AAl:Int:=778628694916902557656626945536
def AAm:Int:=163619873797228974109935570895
def AAn:Int:=145988976917372408358095201700
def AAo:Int:=24331496152895401393015866950
def AAp:Int:=34811087944843250172555805744
def AAq:Int:=1673381931321909112830967380
def AAr:Int:=11092872799812133837961733620
def AAs:Int:=5935526722967798258027139631072
def AAt:Int:=4597140142500276844263726195712
def AAu:Int:=702383543395403856921622935969
def AAv:Int:=15005520054845213821683922704
def AAw:Int:=15462400958673114614909228032
def AAx:Int:=1523735398494859005278449440138
def AAy:Int:=1077606538339018534023978295018
def AAz:Int:=468255695596935904614415290646
def AAA:Int:=583971521187676918242470209152
def AAB:Int:=14913277856263578447814610816
def AAC:Int:=7679235730286863006776889728
def AAD:Int:=-6312671172609491248316169252
def AAE:Int:=17267734829298791902884774976
def AAF:Int:=2126257463478712183928176640
def AAG:Int:=1167943042375353836484940418304
def AAH:Int:=51962178224827467381694902300
def AAI:Int:=103406477151032374935700813344
def AAJ:Int:=9696121634716364218993799562
def AAK:Int:=8660363037471244563615817050
def AAL:Int:=13900008414412360175842033743
def AAM:Int:=1286516557602802540296449222
def AAN:Int:=45970061962482029313985900032
def AAO:Int:=19136317171308409655353589760
def AAP:Int:=126753972271905943102086938112
def AAQ:Int:=79182579144091785524402740224
def AAR:Int:=26728392371934470931956871936
def AAS:Int:=33036997333754421596780128494
def AAT:Int:=52093151240165666131698853376
def AAU:Int:=15067670874741510037257056768
def AAV:Int:=56608743498945044623693222368
def AAW:Int:=54658960446787402799458426880
def AAX:Int:=-15328131723133371558184770672
def AAY:Int:=32057454134675137743572841728
def AAZ:Int:=14849106873296928295531595520
def AA0:Int:=18886463130462846302142436352
def AA1:Int:=26907300566935028662137917168
def AA2:Int:=4089055487944407821065176576
def AA3:Int:=36953283650545780907688843581204581325462991600
def AA4:Int:=23182969455928039686559549208382954554258990016
def AA5:Int:=-14475311248316126989739443914574776823595390812
def AA6:Int:=1465000554829500208161748323369406634890814314400
def AA7:Int:=703200266318160099917639195217315184747590870912
def AA8:Int:=85022083093747382117839132655398025369152588920
def AA9:Int:=6023119825993905833489944803203607872171124637776
def ABa:Int:=7390656730109156181537768716240916265092598320
def ABb:Int:=2375727188627628796891485952656065230722897197448
def ABc:Int:=616570097781050739350726237735209791196605354464
def ABd:Int:=107194053284074850662452438804120774164430383880
def ABe:Int:=-918064652881959707820306836976352054018305737716
def ABf:Int:=123664548137331452309094562037929781461164606141
def ABg:Int:=117200044386360016652939865869552530791265145152
def ABh:Int:=2089759960967068140834589099058444306267447259684
def ABi:Int:=6167266972970232901841351740846725279264863701780
def ABj:Int:=6679113552345322276275548046452136340338553132040
def ABk:Int:=184036510487394238645387924718141269605264651580
def ABl:Int:=1659181820482022349695025638710855331213176155640
def ABm:Int:=3988615936151622350230788420618447410769502656
def ABn:Int:=8475808864322197494240425393814200747885193144
def ABo:Int:=338609701471594895573493737904905516469796367800
def ABp:Int:=1703489017243604893211335259731868180105598040000
def ABq:Int:=87250973603316738911298496701028537110582870600
def ABr:Int:=77719424513813361661446323511575781734160209760
def ABs:Int:=17076692313125765799004017169003613487776305332
def ABt:Int:=26674729745967239691325306049347638080359793184
def ABu:Int:=191565012540186175264671543204135999355454480680
def ABv:Int:=31007554969084806940784751295926208037547018612
def ABw:Int:=1773451919684706638096086792800771109295459256
def ABx:Int:=40605592401926280833106040176270232630130506464
def ABy:Int:=15152795211813205161985431440086917820423576920
def ABz:Int:=56855026513674641444467537922556330833381391560
def ABA:Int:=311217994461113835846308311513726208377147911600
def ABB:Int:=319514031674404485817558346200497999922786345140
def ABC:Int:=623221240023690992223560690721632407932734790
def ABD:Int:=37393274401421459533413641443297944475964087400
def ABE:Int:=-241248789188292773878591121896145135468303152545
def ABF:Int:=143970561492622108384819333205160368888752317780
def ABG:Int:=10858179303621365189677190431412464159319941518
def ABH:Int:=4422515849633349057289408501980913386107357647
def ABI:Int:=9971539840379055875576971051546118526923756640
def ABJ:Int:=23835430103208748133364721398943914325330974112
def ABK:Int:=11917715051604374066682360699471957162665487056
def ABL:Int:=49779174091748947324790448488312593516774886520
def ABM:Int:=57670593934643987241276062332883275905229921128
def ABN:Int:=109270022962565045262936126962423263822808259560
def ABO:Int:=6232212400236909922235606907216324079327347900
def ABP:Int:=136279121379488391456906820778549454408447843200
def ABQ:Int:=38392149731365895569285155521376098370333951408
def ABR:Int:=4161204393162095892756791406484024901180303637
def ABS:Int:=28806248500933899247199478204479988431816095600125
def ABT:Int:=46845947974199134563311719642626374952903946100000
def ABU:Int:=3954389620670482486628023786096591849048868219625
def ABV:Int:=22486055027615584590389625428460659977393894128000
def ABW:Int:=36530943019717680498840275725444718025312744790500
def ABX:Int:=3747675837935930765064937571410109996232315688000
def ABY:Int:=30767859284414846503782464661276341759737251644
def ABZ:Int:=176129901623042503523605689645915047461253807968
def AB0:Int:=40365896717256320396103753541620366352320739496
def AB1:Int:=110859850951637342723066530743613743976388974800
def AB2:Int:=98343020666308540736642514266180937440527433604
def AB3:Int:=-8843335831882428167206209508480445230591316885
def AB4:Int:=401424673082652831246963550774526299310530639312
def AB5:Int:=127137132964832962413606380907213011218277897160
def AB6:Int:=208764926958745083923875269097065699203686224552
def AB7:Int:=8052590417418668300393493709802549548420904896
def AB8:Int:=49681996875238304508870698620294640812429769897100
def AB9:Int:=19144526725358963567063168667568408053715567665732
def ACa:Int:=25618621115868923684243015152346315571879268576900
def ACb:Int:=417529853917490167847750538194131398407372449104
def ACc:Int:=1211455843488485174114207968119136124871656538200
def ACd:Int:=19569577273220529767898259931890143119507244492
def ACe:Int:=311610620011845496111780345360816203966367395000
def ACf:Int:=682247351406063759731139771522613206132292015020000
def ACg:Int:=57590292475582844941619037321152183110693517162175
def ACh:Int:=291113656686932162261068823733050552244233452760800
def ACi:Int:=41303560363871647711612465506914129469117099635400
def ACj:Int:=1347345169743323021896156548733070020456221066787800
def ACk:Int:=1102392230762691272930798597489862989940372096123800
def ACl:Int:=1224868700253007147413477573111466505198296581455800
def ACm:Int:=39474725834343307644399540271282831726738296655596
def ACn:Int:=10445295491554340832707671055519924148673760023404
def ACo:Int:=247187908385436578837267944808759654385377105156575
def ACp:Int:=327478728674910604670947090330854338943500167209600
def ACq:Int:=54579788112485100778491181721809056490583361201600
def ACr:Int:=876353107009156839272425166744260098756361578950
def ACs:Int:=2524253324646630955730437450970101040793723334350
def ACt:Int:=5520383095939688252611467614870885953009814081295
def ACu:Int:=59210139279691292608927123739242629148303269298520
def ACv:Int:=452276334078177099147609511458811001818036279620000
def ACw:Int:=38177834337745930916354193280314368578999073174925
def ACx:Int:=923784801792446996363148065754515718976311543642600
def ACy:Int:=937332528308201803042265288719658915033591360910600
def ACz:Int:=42159296799154071944597462027861759246577241857200
def ACA:Int:=217092640357525007590852565500229280872657414217600
def ACB:Int:=23117712250292590645884924793900874218637232604200
def ACC:Int:=910237075276692189684030842789372522919031726374600
def ACD:Int:=730533697348557030637773324358583168989210840469500
def ACE:Int:=24804382578030240717068900959162305676937270181252
def ACF:Int:=8288665267227750970002171718156375184290947167748
def ACG:Int:=36182106726254167931808760916704880145442902369600
def ACH:Int:=7889962067541827312418626324644454210146618672600
def ACI:Int:=37498633703013577121214706909557197132546892051200
def ACJ:Int:=132189122535827048181586625623915639442443965750
def ACK:Int:=457940874136759215621353437689302588850477492700
def ACL:Int:=11040766191879376505222935229741771906019628162590
def ACM:Int:=98508222465209554117317777543264643656568386302300
def ACN:Int:=305056113610140331865884439978209030856672195533000
def ACO:Int:=256035023367164060166870509267786518533236992954200
def ACP:Int:=8158862294410663640525442285810018151644420101800
def ACQ:Int:=-52175681408106326186516636100034626860488769621500
def ACR:Int:=148025348199228231522317809348106572870758173246300
def ACS:Int:=65306350247542455247141856622959387808655864775
def ACT:Int:=1677385600653839933476604506736717585904111725600
def ACU:Int:=694880924214499641027308814073847997084514988700
def ACV:Int:=18476641825272890453844421790602290662731495800
def ACW:Int:=-10449016039606792839542697059673502049384938364
def ACX:Int:=8370728554393350027705994498157134342018501244320
def ACY:Int:=2302995626948670078248546251956426323133347593128
def ACZ:Int:=6813956068974419572845341038927472720422392160
def AC0:Int:=5219123173968627098096881727426642480092155613800
def AC1:Int:=2483739861712146856854792524497656403352001167900
def AC2:Int:=627338605511028977191245183636682426107077104778760
def AC3:Int:=18264622061604615701073059404584839419459485898920
def AC4:Int:=147426753508330541878081798718234799779058876773760
def AC5:Int:=18808823862098644837460864330893362408691932198660
def AC6:Int:=394172955516591548103217520745855318548807336132100
def AC7:Int:=1221511351051884114040244725509567407120828109580
def AC8:Int:=-106296896699226786569818638291934951671707628957700
def AC9:Int:=394997671935975637957555268813753612773638023855560
def ADa:Int:=17839654719961852944531906800680824651132815822772
def ADb:Int:=4633703195292444235049691706741239978921600704628
def ADc:Int:=135141190715969663388241648825048566464137303709280
def ADd:Int:=24571125584721756979680299786372466629843146128960
def ADe:Int:=25926416312977745175964825041207836741218579636305
def ADf:Int:=49142251169443513959360599572744933259686292257920
def ADg:Int:=55429925475818671361533265371806871988194487400
def ADh:Int:=-31347048118820378518628091179020506148154815092
def ADi:Int:=50651951714427702587097469947569844615845163394912
def ADj:Int:=34724039346986205250925865196649678951675783376
def ADk:Int:=196686041332617081473285028532361874881054867208
def ADl:Int:=368073020974788477290775849436282539210529303160
def ADm:Int:=73614604194957695458155169887256507842105860632
def ADn:Int:=396689319926766242717957702875414099959530569950500
def ADo:Int:=38179679834960865748204781192908501749763063112
def ADp:Int:=6665871196500307121770652662003135322780053423000
def ADq:Int:=234739494800979730202900289451300115147673902800
def ADr:Int:=-2141075805977000357728296645563174289240617947725
def ADs:Int:=2141075805977000357728296645563174289240617947725
def ADt:Int:=542824171811854762115229146796554130884827155450
def ADu:Int:=3464875631620581406233600
def ADv:Int:=2881394066184595437593600
def ADw:Int:=1533847566132954973764416
def ADx:Int:=403703067653016987597952
def ADy:Int:=254922150325959033206464
def ADz:Int:=1568560543953627008153600
def ADA:Int:=-1573601074381837997484695
def ADB:Int:=456773684152467527005440
def ADC:Int:=862447341436993585943040
def ADD:Int:=1056239311725201603248256
def ADE:Int:=5480242023943275095530240
def ADF:Int:=12534664417252912393625600
def ADG:Int:=10833907921209504278087808
def ADH:Int:=1604574304948961413760000
def ADI:Int:=587801869510213355677440
def ADJ:Int:=835791803511359925657216
def ADK:Int:=472757746289215634608256
def ADL:Int:=231580593755480105256960
def ADM:Int:=855507075832669439308608
def ADN:Int:=737062642117847172582592
def ADO:Int:=1069014318442186970265216
def ADP:Int:=43761117407698947648000
def ADQ:Int:=543050890713667950864768
def ADR:Int:=1458703913589964921600000
def ADS:Int:=8435974871274161039781120
def ADT:Int:=858396544207303843791385
def ADU:Int:=829845173932390248256000
def ADV:Int:=1189246007748902597014220
def ADW:Int:=308438205778233301138690
def ADX:Int:=720412376024610741888640
def ADY:Int:=801883357641722124379072
def ADZ:Int:=1344008592734766945556598
def AD0:Int:=691169200816479630978025
def AD1:Int:=3268666165737427433970243
def AD2:Int:=624409279574473398410755
def AD3:Int:=14635863778170827503290
def AD4:Int:=2310502983454308410269880
def AD5:Int:=778521324388310183426025
def AD6:Int:=955904460135854403959302
def AD7:Int:=1406789324719689843747115
def AD8:Int:=576240408097145284627029
def AD9:Int:=742029314227425471242380
def AEa:Int:=354606260428020437605980
def AEb:Int:=216916780069335726302286
def AEc:Int:=109476030482654136550935
def AEd:Int:=21953795667256241254935
def AEe:Int:=1012643313996041246931328
def AEf:Int:=888405801823086341598720
def AEg:Int:=1476304280986055922407552
def AEh:Int:=913547368304935054010880
def AEi:Int:=3014081003874484541114880
def AEj:Int:=569149693165437333696000
def AEk:Int:=568490731467327736923072
def AEl:Int:=1414539001349507391451072
def AEm:Int:=584889803022141668338112
def AEn:Int:=123601153896332277136286
def AEo:Int:=406608889361354452322235
def AEp:Int:=563327056302111756480420
def AEq:Int:=146102308000215774223590
def AEr:Int:=341247967590605088263040
def AEs:Int:=345823078900561774435672
def AEt:Int:=-90357530969189878293830
def AEu:Int:=1964679904553746635834208
def AEv:Int:=1191341352891434392418960
def AEw:Int:=177705944020681971296997
def AEx:Int:=1408803730881364763710793
def AEy:Int:=88278241766219377591480
def AEz:Int:=109183082629027066827195
def AEA:Int:=5792888998541689503573632
def AEB:Int:=1240732658061299957709184
def AEC:Int:=130984724281040443697870
def AED:Int:=640316317502726682551090
def AEE:Int:=72806678981009189681870
def AEF:Int:=1958080027857837616640384
def AEG:Int:=622236898745524292334720
def AEH:Int:=9412194959164177860527616
def AEI:Int:=1081323575116440365305897
def AEJ:Int:=829649198327365723112960
def AEK:Int:=700177878523183162368000
def AEL:Int:=3022099553268682235059200
def AEM:Int:=2336421601218528388250880
def AEN:Int:=-306238590239452292486295
def AEO:Int:=1759736686171425779676672
def AEP:Int:=3804017098625227292258816
def AEQ:Int:=5395566149114339847062016
def AER:Int:=4289315171504644407653519
def AES:Int:=3742766418988260908050816
def AET:Int:=1774238669685541757468672
def AEU:Int:=1591549050489112554803200
def AEV:Int:=298128286076485667828480
def AEW:Int:=653485708561730340268175
def AEX:Int:=131894917412602914896035
def AEY:Int:=740837832133560892716175
def AEZ:Int:=1968527749302719150582144
def AE0:Int:=723349663295760059865600
def AE1:Int:=2041836878609651863135375
def AE2:Int:=1300828935232523627571200
def AE3:Int:=3196795422483178998546575
def AE4:Int:=2906173659900025606479360
def AE5:Int:=1831560842791374817780672
def AE6:Int:=26651497714345949126769024
def AE7:Int:=34822424002975939852829440
def AE8:Int:=2758725259156971384169344
def AE9:Int:=29488998018889353543816000
def AFa:Int:=56907905301630704157950400
def AFb:Int:=132265074715823492361430225
def AFc:Int:=38592296873716955980143680
def AFd:Int:=12410001085136573396698880
def AFe:Int:=13763959000499946959642880
def AFf:Int:=1940348749485051605654780
def AFg:Int:=503241283111854333436810
def AFh:Int:=1175409666145417526239360
def AFi:Int:=-1181460938393431245446295
def AFj:Int:=2740726355496274635589120
def AFk:Int:=2493174704227316243061632
def AFl:Int:=4105370328013084411248640
def AFm:Int:=3775317167752408297113005
def AFn:Int:=1898119542732039266268672
def AFo:Int:=669276823454253253160960
def AFp:Int:=1555209036082038938899200
def AFq:Int:=743339430585739740422295
def AFr:Int:=226597589788040707676160
def AFs:Int:=967146543915950805343104
def AFt:Int:=1146932518089124613926016
def AFu:Int:=782490562726489935575040
def AFv:Int:=902003350985998528699264
def AFw:Int:=2208403862479921621760
def AFx:Int:=306724193297458272958720
def AFy:Int:=1047873742344995020859264
def AFz:Int:=473557965566551740994560
def AFA:Int:=1274803505340658730823680
def AFB:Int:=-2028803660645658371317248
def AFC:Int:=390569038099759598865513
def AFD:Int:=219060753903845752512000
def AFE:Int:=746640423554257412096140
def AFF:Int:=358673684898268829465600
@[reducible] def AFG:List FQ.C:=[⟨[F1,Acz,YX],[2,1,1]⟩,⟨[AJ,Agi,Agj],[2,1,1]⟩,⟨[AI,AkC,Ao],[1,1,2]⟩,⟨[AkZ,A4,AaX],[1,2,1]⟩]
theorem AFH:FQ.allOk 2 AFG=true:=by decide +kernel
@[reducible] def AFI:List FQ.C:=[⟨[An,EE,AhO,AhP],[2,2,1,1]⟩]
theorem AFJ:FQ.allOk 3 AFI=true:=by decide +kernel
@[reducible] def AFK:List FQ.C:=[⟨[Agg,Bs,Hz,Kw,Agh],[1,-4,4,4,4]⟩,⟨[Agw,Bs,Hz,Kw,Aa2],[1,-4,4,4,4]⟩,⟨[Aka,De,Akb,A7,Akc,MI],[1,1,1,-1,1,2]⟩,⟨[AkM,AkN,Lr,AkO,AkP,ML],[4,4,-4,8,1,8]⟩]
theorem AFL:FQ.allOk 5 AFK=true:=by decide +kernel
@[reducible] def AFM:List FQ.C:=[⟨[AJ,Ao,AfT,Act,AfU,AfV,AfW],[5,6,1,1,6,-2,6]⟩,⟨[An,CR,C1,Agv,PY],[4,4,4,1,4]⟩,⟨[AJ,Gb,BM,RU,Bs,C5,PR],[10,12,-6,1,-6,2,10]⟩,⟨[An,CR,C1,Ajz,AjA],[4,4,4,1,4]⟩,⟨[AJ,AjU,Aw,AjV,AjW,AjX,AjY],[4,4,4,4,4,4,1]⟩,⟨[AJ,Ao,Aj3,Aj4,Mk,Pg,Aj5],[4,4,4,4,4,4,1]⟩,⟨[BA,ML,Ax,Ao,EE,LJ,Ad4],[1,4,3,3,2,1,6]⟩,⟨[MI,BY,Av,Adw,Ax,Akq,Akr],[4,2,3,6,3,1,1]⟩,⟨[MI,BY,Av,Akq,AO,M0,AkB],[4,3,3,1,5,3,6]⟩]
theorem AFN:FQ.allOk 6 AFM=true:=by decide +kernel
@[reducible] def AFO:List FQ.C:=[⟨[An,AV,Av,AjM,EM,AjN,AjO,AjP],[12,12,1,2,2,11,-1,2]⟩,⟨[An,BX,XY,CQ,Adx,MM,XK,Acc],[3,3,2,1,8,4,3,3]⟩,⟨[An,AV,Ir,AkR,HF,VW,Hy,Ay],[3,3,1,9,1,6,-1,5]⟩,⟨[Dm,A7,Ab,Acr,VV,VJ,AkS,AP],[-1,-5,-1,1,2,1,3,3]⟩]
theorem AFP:FQ.allOk 7 AFO=true:=by decide +kernel
@[reducible] def AFQ:List FQ.C:=[⟨[An,AV,Av,Bc,F6,Bt,Ah3,IA,Ah4],[14,6,2,2,12,-6,1,6,10]⟩,⟨[An,Ao,Bg,Aw,By,Aiw,E8,Hj,Et],[1,53,45,2,2,2,3,-1,1]⟩,⟨[AJ,Ao,Bg,Aw,AdX,Aje,AaV,Ajf,Ajg],[80,242,82,10,40,-10,1,80,2]⟩,⟨[An,Akd,FT,Aw,Ake,Az,Akf,Akg,Akh],[14,10,6,6,-6,2,12,2,1]⟩,⟨[Aks,Akt,Aku,Akv,Akw,AN,Akx,Aky,Akz],[14,8,3,11,28,126,36,3,-6]⟩,⟨[Dt,AN,Si,Eb,Wb,AkV,Lw,RY],[4,6,8,14,6,12,12,-3]⟩]
theorem AFR:FQ.allOk 8 AFQ=true:=by decide +kernel
@[reducible] def AFS:List FQ.C:=[⟨[AJ,Ao,Bg,Aw,Ax,F6,Mj,Lz,Ah1,Acj],[8,16,8,4,4,12,2,-6,1,10]⟩,⟨[AJ,Ao,Bg,Aw,Ax,M8,Mj,Lz,Ajv,Ajw],[8,16,8,4,4,12,2,-6,1,10]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Bz,M9,Bv,AjR,Ajw],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[Dm,Akj,VV,Cf,Az,Akk,Akl,Ax,Akm,Akn],[-6,2,12,6,2,6,16,14,6,1]⟩,⟨[An,AkF,AkG,Qw,AkH,AkI,AkJ,AbW,AkK,AkL],[3,4,2,1,4,4,1,1,3,-1]⟩]
theorem AFT:FQ.allOk 9 AFS=true:=by decide +kernel
@[reducible] def AFU:List FQ.C:=[⟨[Af3,Bi,Aah,AP,An,Ap,AA,Gs,GC,Nr,AK,QG,Gp,BT],[1,Ak1,Ak5,Alr,Alr,Ak2,Ala,AlJ,Ak3,Ak4,Ame,AlT,Amd,Alr]⟩,⟨[Af3,Bi,Aah,WG,AP,An,AA,Gs,Wk,Nz,AK,QG,Gp,BT],[1,Ak1,Ak5,Ak3,Alr,Alr,Ala,AlJ,Ak2,Ak4,Ame,AlT,Amd,Alr]⟩,⟨[AfX,Bi,JA,An,A3,Ap,AA,Gs,DV,Nu,AK,QG,I0,AdK],[1,Alo,Als,Ao8,AlM,Alp,Al8,Al5,Alt,Alu,Apb,Aml,AsE,AlM]⟩,⟨[AfX,Bi,JA,AP,An,Ap,AA,Gs,DV,Nu,AK,QG,I0,BT],[1,Alo,Als,AlM,Apc,Alp,Al8,Al5,Alt,Alu,Apb,Aml,Am5,AlM]⟩,⟨[AfX,Bi,JA,AP,An,Ap,AA,DV,Nu,AK,AN,I0,Jg,BT],[1,Alo,Als,AlM,Apc,Alp,Al8,Alt,Alu,Apb,Aqn,Am5,AlL,AlM]⟩,⟨[AfX,Bi,JA,AP,An,Ap,AA,Ai,AM,DV,Nu,AK,I0,Ahc],[1,Alo,Als,AlM,Ao8,Alp,Al8,366549155175317442560,AlM,Alt,Alu,Ax1,Am5,AlL]⟩,⟨[Agx,Aa,AQ,Ak,Ad,AA,An,AB,Ap,Av,Aq,Ar,As],[1,-408318120319269723315060,Alw,AlY,Alw,Ak9,904396426425778251392000,Aln,Alz,339662361647204509465216,Ak6,Ak7,Ak8]⟩,⟨[Agx,Ae,Am,AA,An,AM,AB,Ai,A2,Aac,WA,Ch,A0,OD],[1,1605344724667501978908160,Aob,Ak9,1621743796222315910323200,619218320914291978641792,Aln,181426910384841788887168,Alz,Ak6,Ak7,Ak8,98129048882245680289408,185507328556856367810595]⟩]
theorem AFV:WidePrice73.allOkay73 14 AFU=true:=by decide +kernel
@[reducible] def AFW:List FQ.C:=[⟨[Af3,Bi,Aah,WG,Ao,Agb,AA,Gs,Agd,Wk,Nz,AK,QG,Gp,AdT],[1,Ak1,Ak5,Ak3,Amf,Amf,Ala,AlJ,Ar3,Ak2,Ak4,Ap6,AlT,AoZ,Aru]⟩,⟨[Agx,B6,Az,Ax,AA,Ad,Ak,Ap,Av,Aac,WA,WS,BK,KM],[1,Alx,Arg,Alw,Ak9,Alw,AmY,Alz,Arh,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,CG,B4,Ae,Ak,AA,Av,Ax,A5,A2,Aac,WA,WS,Az,KM],[1,Aly,Alx,Aly,Arf,Ak9,ADD,AoI,AlP,Alw,Ak6,Ak7,Ak8,ADC,AlK]⟩,⟨[Af3,Bi,Ap,AA,AB,Ay,Ad,Ags,Agy,Aq,Ar,As],[1,Ak1,Ak2,Ala,Alh,Amd,Amd,Alr,Au8,Ak5,Ak3,Ak4]⟩,⟨[Af3,Bi,AP,Ao,Agb,AA,AB,Ay,Ad,Agy,Aq,Ar,Wk,Nz],[1,Ak1,Aru,Amf,Amf,Ala,Alh,ApP,ApQ,AnO,Ak5,Ak3,Ak2,Ak4]⟩,⟨[Af3,Bi,Aah,AP,Ap,AA,Gs,AM,Ae,Ag0,Agd,GC,Nr,QG,Ag1],[1,Ak1,Ak5,Alr,Ak2,Ala,ArA,Alr,Ame,Ame,Ao0,Ak3,Ak4,AvW,Aol]⟩,⟨[Af3,Bi,Aah,Ao,Agb,Ap,AA,Gs,Ae,Agd,GC,Nr,AK,QG,Gp,AL],[1,Ak1,Ak5,AnQ,AnQ,Ak2,Ala,AlJ,AnQ,-4688739822007034140393073983780800,Ak3,Ak4,148523315893703668685472522277720320,AlT,102394096878894039185094705041544960,AnQ]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Gs,AM,Ae,Ag0,Agd,Wk,Nz,QG,Ag1],[1,Ak1,Ak5,Ak3,Alr,Ala,ArA,Alr,Ame,Ame,Ao0,Ak2,Ak4,AvW,Aol]⟩,⟨[Af3,Bi,Aah,WG,AP,Ao,Agb,AA,Gs,Ae,Agd,Wk,Nz,QG,AL,Ul],[7,Aoj,AoV,AoW,271188730471147268239245368457653760,Ar4,Ar4,ApT,AwB,Ar5,-69952007727475156154119648455895680,AoX,AoY,AwC,Ar5,Ar6]⟩,⟨[Af3,Bi,Aah,WG,AP,Ao,Agb,AA,Agd,Wk,Nz,AK,F4,AN,Gp],[1,Ak1,Ak5,Ak3,Aru,Amf,Amf,Ala,Ar3,Ak2,Ak4,Ap6,Alh,Amd,ApQ]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Bd,AM,Wk,Nz,Gp,Ahc,AcM,Ahd],[1,Ak1,Ak5,Ak3,Alr,Ala,Ame,Alr,Ak2,Ak4,Amd,346655494312676655186576274994898432,Ame,340382558993361712489812094311916800]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Bd,AM,Wk,Nz,AK,Gp,AcM,Ahe],[1,Ak1,Ak5,Ak3,Alr,Ala,AwE,Alr,Ak2,Ak4,231103662875117770124384183329932288,Amd,AwE,Alh]⟩,⟨[Agk,AP,An,Aq,AA,AQ,Gs,Aa4,Sn,AhL,AhJ,AK,OQ,QG,BT],[1,Asb,Alr,Ak2,Ala,Amd,AlJ,Ak1,Aor,Ak3,Ak4,Ame,Ak5,AlT,Alr]⟩,⟨[Agk,AP,Ag,Aq,AA,AQ,Gs,Aa4,Sn,AhL,AhJ,OQ,QG,Ez,AU],[1,Asb,Ame,Ak2,Ala,Amd,AlJ,Ak1,Aor,Ak3,Ak4,Ak5,AlT,Alr,Ar4]⟩,⟨[Agk,AP,Aq,AA,AQ,AO,AM,Aa4,Sn,AhI,AhL,AhJ,AK,AhQ],[1,Asb,Ak2,Ala,Amd,33583348376179744106849455870212096,Alr,Ak1,AnR,Ak5,Ak3,Ak4,Ame,Alh]⟩,⟨[Agk,GC,AP,Aq,AA,Gs,Aa4,Sn,As,IL,LV,AK,AN,TL,AU],[1,Ak5,Amv,Ak2,Ala,Alh,Ak1,AnR,Ak3,Ak4,Amd,Ame,Ank,Alr,Alr]⟩,⟨[AfX,Bi,An,Av,Ap,AA,AB,AQ,Ad,Ags,Agy,Aq,Ar,As],[1,Alo,Ao8,Aqg,Alp,Al8,AlL,Al5,Al5,AlM,Aos,Als,Alt,Alu]⟩,⟨[AfX,Bi,An,Av,AA,AB,AQ,Ad,Ags,Agy,Aq,Ar,Aiv,W9],[1,Alo,Ao8,Aqg,Al8,AlL,Al5,Al5,AlM,Aos,Als,Alt,Alp,Alu]⟩,⟨[AfX,Bi,JA,Ao,Agb,Ap,AA,Gs,AiK,DV,Nu,AK,QG,I0,AL,AdK],[3,AlZ,Al0,Apc,Apc,AlV,Amj,AxP,-300798513628390833920,AlU,AlW,AxQ,Aql,AxR,Aqm,268505138342428180480]⟩,⟨[AfX,Bi,JA,Av,Ao,Agb,Ap,AA,Gs,Ae,AiK,DV,Nu,QG,AL,TC],[3,AlZ,Al0,9283900556924888033408,AxS,AxS,AlV,Amj,AxP,AxR,-637719001231552113920,AlU,AlW,Aql,6180928821922633850880,5122222663308152299520]⟩,⟨[AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Ae,AiK,DV,Nu,AN,I0,Jg,AL],[7,AxC,AxD,426681194847495345664,AxY,AxY,AxF,160915922524654725120,AxQ,-714352623129880929696,AxE,AxG,4864213464656157065216,8857219362077392687744,567797702450855951872,AxZ]⟩,⟨[AfX,Bi,JA,An,Ap,AA,Gs,A0,AiK,DV,Nu,Ab,QG,A9,AiL],[1,Alo,Als,Ao8,Alp,Al8,Al5,AlM,AsG,Alt,Alu,-184031910025348575616,Aml,AsE,Am5]⟩,⟨[AfX,Bi,JA,IN,AP,Ao,Agb,AA,Gs,Ai,AM,Ae,Ag0,AiK,Aiv,W9],[1,Alo,Als,Alt,Ax3,Aqt,Aqt,Al8,AlL,Ax4,1038659399593838864,Ax5,Ax6,AsG,Alp,Alu]⟩,⟨[AfX,Bi,JA,IN,AP,Ao,Agb,Ap,AA,Gs,Ai,AM,Ae,Ag0,AiM,AiN],[1,Alo,Als,Alt,Ax3,Aqt,Aqt,Alp,Al8,AlL,Ax4,1038659399593838864,Ax5,Ax6,AsG,Alu]⟩,⟨[Af1,AA,Ao,Aq,AB,Ap,Ay,Ad,Ak,Aa,Ar,As,At],[1,Ale,AlB,Ali,Alm,AlN,Amm,Amm,AlO,Ay3,Alj,Alk,All]⟩,⟨[Af1,AA,Ao,AB,Ap,Ay,Ad,Ak,Aa,Ar,As,DM,DP],[1,Ale,AlB,Alm,AlN,Amm,Amm,AlO,Ay3,Alj,Alk,Ali,All]⟩,⟨[Af1,AA,DX,EN,Ag,Ao,AB,AQ,A2,BH,Ad,Ak,Ee,DM,DP],[79,389005318806264648567636393056,52290507844694116851977174557,36475886149647274919071912638,557027162353682578125969777920,119471796448513210946112611744,24623542334361992072129131648,278513581176841289062984888960,17702178369746621627793574016,2590824010947360828492882688,429648553225558025458885294464,692326591670744285229151766016,-156946183831469864922940075245,195476765702922377293042727700,32579460950487062882173787950]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AB,A2,AM,Ae,Am,La,E5,Gh,A5,PV],[1,Ale,Alj,AlO,AlB,Ali,Alm,AzP,AlO,Anx,Anx,8904122874279129140726511741,Alk,All,1056775410002352947396321664,Anb]⟩,⟨[Af1,AA,DX,Ao,Af,Aq,AB,A2,La,E5,Gh,AK,A5,I1,AdN],[1,Ale,Alj,Apm,Anc,Ali,Alm,Amr,AzQ,Alk,All,AqB,Ams,As2,4530608869315634055017542656]⟩,⟨[Af1,AA,DX,Ao,Aq,AB,A2,A0,La,E5,Gh,AK,A5,I1,AdN],[1,Ale,Alj,AlB,Ali,Alm,Amr,AlO,AqC,Alk,All,AzR,Ams,As2,AlO]⟩,⟨[Af1,AA,DX,Av,Ao,Af,Aq,AB,A2,Ae,La,E5,Gh,A5,AL,TJ],[3,AlQ,AlC,44911358609224735972523255296,29060522359906150229227070752,Anb,AlE,Al9,Amw,As0,-6010094141485105722683542153,AlD,AlF,Am8,As0,57318994965376824404619369472]⟩,⟨[Af1,AA,DX,AP,An,Ao,Aq,AB,A2,La,E5,Gh,AK,A5,I1,BT],[1,Ale,Alj,AlO,AlO,AlB,Ali,Alm,Amr,AqC,Alk,All,Anx,Ams,Amm,AlO]⟩]
theorem AFX:WidePrice73.allOkay73 15 AFW=true:=by decide +kernel
@[reducible] def AFY:List FQ.C:=[⟨[Af1,AA,DX,Ao,Af,Aq,AB,Ae,La,E5,Gh,AK,AN,I1,Ci,AL],[1,Ale,Alj,4910257872853981376024076128,AqD,Ali,Alm,AqD,-809218985383018065798277187,Alk,All,18465627526728235578520213760,Amx,14329748741344206101154842368,AlN,AqD]⟩,⟨[Af1,AA,DX,AP,An,Ao,Aq,AB,La,E5,Gh,AK,AN,I1,Ci,BT],[1,Ale,Alj,AlO,AlO,AlB,Ali,Alm,AqC,Alk,All,Anx,Amx,Amm,AlN,AlO]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AB,Ai,AM,La,E5,Gh,AK,I1,LR],[1,Ale,Alj,AlO,AlB,Ali,Alm,Az6,AlO,AqC,Alk,All,31319532001277833807470627328,Amm,AlN]⟩,⟨[Af2,AA,An,Ar,AB,Aq,Ad,Ak,MD,Aa,As,At,PE],[1,Alv,AA3,Alq,Alf,AA4,Ane,Al3,Alf,AA5,AlG,AlH,Amt]⟩,⟨[Af2,AA,Ar,AB,Ay,AaQ,Ad,Ak,YC,Aa,As,At,Ot],[43,AA6,AA7,AA8,AA9,ABa,ABb,ABc,ABd,ABe,ABf,ABg,ABh]⟩,⟨[Af2,AA,An,AB,Aq,Ad,Ak,MD,Aa,As,Ajy,DP,PE],[1,Alv,AA3,Alf,AA4,Ane,Al3,Alf,AA5,AlG,Alq,AlH,Amt]⟩,⟨[Af2,AA,AB,Ay,AaQ,Ad,Ak,YC,Aa,As,Ajy,DP,Ot],[43,AA6,AA8,AA9,ABa,ABb,ABc,ABd,ABe,ABf,AA7,ABg,ABh]⟩,⟨[Af2,AA,E5,AP,Ar,AB,Ok,AM,Ae,Am,MD,La,Gh,P6,PV],[1,Alv,AlG,Apu,Alq,Alf,ABY,Al3,Apv,ABZ,Alf,41420221395858927671015748146560386352967217401,AlH,AB0,110567887845503476365844013468461089167568852232]⟩,⟨[Af2,AA,E5,An,Ao,Af,Ar,AB,Ok,MD,La,Gh,AK,P6,I1,AdN],[3,Apw,Anf,AB1,Al3,Al3,Ang,Amk,AB2,Amk,AB3,Anh,AB4,AB5,AB6,AB7]⟩,⟨[Af2,AA,E5,An,Ao,Af,Ar,AB,Ok,MD,La,Gh,AK,P6,I1,AL],[1,Alv,AlG,28900693233127112607295349871402031777042086704,Al3,Al3,Alq,Alf,Amt,Alf,AtY,AlH,123071437137659386015129858645105367038949006576,Aoa,AoE,AB7]⟩,⟨[Af2,AA,E5,AP,An,Ar,AB,Ok,MD,La,Gh,AK,P6,I1,BT],[1,Alv,AlG,Al3,Apu,Alq,Alf,Amt,Alf,-2612254009901698209885674264918375512346234591,AlH,Apv,Aoa,Ane,Al3]⟩,⟨[Af2,AA,E5,AP,An,AH,Ar,AB,Ay,YC,La,Gh,AK,I1,Ot],[3,Apw,Anf,10065738021773335375491867137253186935526131120,AB1,2013147604354667075098373427450637387105226224,Ang,Amk,119658478084548670506923652618553422323085079680,Amk,AB3,Anh,ACb,198699188936971748548383401959812512268160093432,AnC]⟩,⟨[Af2,AA,E5,An,Ar,AB,Ok,Ae,A0,MD,La,Gh,Ab,P6,Bi],[1,Alv,AlG,Apu,Alq,Alf,Amt,AoE,AoE,Alf,13778249434483058579554744779445114061075004343,AlH,-69588308986248361307958423032355233067895408184,Aoa,Ane]⟩,⟨[Af2,AA,E5,AP,Ao,Af,AB,Ai,AaQ,Ae,Am,MD,YC,La,Ajy,DP],[20025,ACf,ACg,ACh,AqQ,AqQ,ACi,ACj,AoG,ACk,ACl,ACm,ACn,ACo,ACp,ACq]⟩,⟨[Af2,AA,E5,AP,Ao,Af,Ar,AB,Ai,AaQ,Ae,Am,MD,YC,E0,U0],[20025,ACf,ACg,ACh,AqQ,AqQ,ACp,ACi,ACj,AoG,ACk,ACl,ACm,ACn,ACo,ACq]⟩,⟨[Agx,BR,AR,Ax,Ag,Bd,AA,Ak,D0,Av,Ad,Aac,WA,WS,KM],[1,Amz,Auy,Auz,AuA,AoH,Ak9,AuB,AmO,AuC,AuD,Ak6,Ak7,Ak8,AuE]⟩,⟨[Agx,Cm,AR,Ad,Ag,Av,AA,D0,Ak,Ax,Bd,Aac,WA,WS,KM],[3,Amz,1163589070590087894834560,511794039493779979405440,472919889069936076368000,4083389121053862675734528,Alg,Apz,4049179588684941274599040,401753328811155074605440,AmA,Ald,Alb,Alc,-816359681887021657926295]⟩,⟨[Agx,Cm,CG,Ae,Ad,Ap,AA,CL,Ay,AQ,Aac,WA,WS,An,KM],[3,Aln,ADu,ADv,ADw,AlI,Alg,AuF,ADx,ADy,Ald,Alb,Alc,ADz,ADA]⟩,⟨[Agx,Cx,Ad,Av,Ak,AA,AR,Ap,Ay,Aac,WA,WS,BK,KM],[1,Alx,ApA,790048542441179352962176,936152956835032397171200,Ak9,AuG,Alz,AoI,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B4,Ak,Ag,AA,AR,Ax,Az,A5,A2,Aac,WA,WS,CG,KM],[1,Alx,1064450062087915810267072,Aly,Ak9,528119655862600801624128,AoI,188457294215396292158912,AlP,Alw,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,CY,Ap,Ak,AA,Ax,CG,B3,Ad,Av,Aac,WA,WS,Ag,KM],[1,7133831983987507520288,Alz,723734873155030342439680,Ak9,294934534397239326074240,288547031038746642565760,7453207151912141695712,Alw,355631120043436218236416,Ak6,Ak7,Ak8,3193751679246341754240,AlK]⟩,⟨[Agx,B2,A5,Av,Ad,BZ,AA,Ak,Az,A2,Aac,WA,WS,Ag,KM],[1,Alx,22871630535090286347520,1227659716518168829442176,377450985114476597416960,Arb,Ak9,ApB,AuG,66547692321005562571520,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Cc,Ag,CG,Ax,AA,Az,Ak,Ad,Av,Aac,WA,WS,Ap,KM],[3,AnH,AmA,Arc,ADB,Alg,1001930229437497394594560,ApC,Amc,3207042955326560910795648,Ald,Alb,Alc,AlI,Ani]⟩,⟨[Agx,Ca,Ag,CG,Ak,Av,AA,Az,Ap,Ax,Aac,WA,WS,Ad,KM],[3,ApD,AmA,Aly,Ard,3790524520762546879435648,Alg,1293671012155490378914560,AlI,ADB,Ald,Alb,Alc,Amc,Ani]⟩,⟨[Agx,Ax,Az,Ak,AA,Ad,B7,Ap,Av,Aac,WA,WS,BK,KM],[1,Are,1160575627513479253771520,Arf,Ak9,Alw,Alx,Alz,1798366275237169431065216,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B4,Ak,Ae,Ax,AA,Az,A5,Av,A2,Aac,WA,WS,CG,KM],[1,Alx,Arf,Aly,AoI,Ak9,ADC,AlP,ADD,Alw,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,CG,B3,A5,Ax,AA,AQ,Ak,Av,A2,Aac,WA,WS,Ae,KM],[1,Aly,Alx,AlP,583481565435985968640000,Ak9,12775006716985367016960,AmY,181016963571222650288256,Alw,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Cy,B5,Ak,AA,A5,AQ,Av,A2,Aac,WA,WS,Ax,KM],[1,AnH,AnH,AmY,Ak9,AlP,195112995915730982216960,35146572212226158128256,Alw,Ak6,Ak7,Ak8,547013967596236845600000,AlK]⟩,⟨[Agx,Cd,Ax,Az,Ak,AA,Ad,Cy,Ap,Av,Aac,WA,WS,BK,KM],[13,Aln,ADE,3344916653276012680149760,ADF,AuH,AuI,Alx,AuJ,ADG,AuK,AuL,AuM,ADH,AuN]⟩,⟨[Agx,Cc,Ak,Ag,AA,Av,CG,Az,Ad,A2,Aac,WA,WS,Ax,KM],[3,AnH,ApC,AmA,Alg,2944986584611069253451648,Arc,870902044079751565922560,Al7,AlI,Ald,Alb,Alc,ADI,Ani]⟩,⟨[Agx,Cb,Ax,Cy,Az,AA,Ad,Ak,Ap,Av,Aac,WA,WS,BK,KM],[1,1041931366849974944000,402321422761483162228480,2083862733699949888000,274933965691000551371520,Ak9,Alw,AmY,Alz,Arh,Ak6,Ak7,Ak8,104193136684997494400000,AlK]⟩,⟨[Agx,Ca,Ak,CG,AQ,AA,A5,Ag,Av,A2,Aac,WA,WS,Ax,KM],[3,ApD,Ard,Aly,AuO,Alg,Al7,AmA,AuP,Amc,Ald,Alb,Alc,ApE,Ani]⟩]
theorem AFZ:WidePrice73.allOkay73 15 AFY=true:=by decide +kernel
@[reducible] def AF0:List FQ.C:=[⟨[Agx,Ax,Ak,Az,BZ,An,AA,GX,B7,A5,A2,Aac,WA,WS,KM],[1,76923559343427073564896,1137385257767414056347072,AuQ,227592230091551277772064,455184460183102555544128,Ak9,601054851542099047704128,Alx,AlP,Alw,Ak6,Ak7,Ak8,AlK]⟩,⟨[Agx,B6,GX,Av,Ax,AA,Az,Ad,A2,Aac,WA,WS,Ak,KM],[1,Alx,Aly,ADJ,AuR,Ak9,241677217573585024587520,AlP,Alz,Ak6,Ak7,Ak8,AmY,AlK]⟩,⟨[Agx,Cy,B5,Av,Ax,AA,Az,Ad,A2,Aac,WA,WS,Ak,KM],[1,AnH,AnH,ADJ,341804347862400944052480,Ak9,205209619733835901547520,AlP,Alz,Ak6,Ak7,Ak8,AmY,AlK]⟩,⟨[Agx,Cd,GX,Ad,Av,AA,Cy,Az,Ap,AQ,Aac,WA,WS,Ak,KM],[13,Aln,ADH,AuI,ADG,AuH,Alx,5616010067321364948160000,AuJ,2271093414045352268010240,AuK,AuL,AuM,ADF,AuN]⟩,⟨[Agx,Cb,GX,AQ,Av,BZ,AA,A5,Ax,A2,Aac,WA,WS,Ak,KM],[3,ApD,AmA,AuS,105439716636678474384768,Aly,Alg,Al7,1312833522230968429440000,Amc,Ald,Alb,Alc,ApC,Ani]⟩,⟨[Agx,Cv,A5,Ae,Ax,Ak,AA,BZ,Av,AQ,A2,Aac,WA,WS,KM],[1,Alx,AlP,Aly,Aly,ApB,Ak9,Arb,ADK,ADL,Alw,Ak6,Ak7,Ak8,AlK]⟩,⟨[Agx,Ax,Az,Ad,AA,AR,B7,Ak,A2,Aac,WA,WS,BK,KM],[1,AuR,AuQ,AlP,Ak9,ADM,Alx,ADN,Alz,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B6,Ak,Az,AA,Ax,Ad,Ap,Av,Aac,WA,WS,BK,KM],[1,Alx,AmY,Arg,Ak9,Alw,Alw,Alz,Arh,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B3,Ak,CG,Az,AA,Ax,Ad,Ap,Av,Aac,WA,WS,Ag,KM],[1,Alx,AmY,Aly,Arg,Ak9,Are,Alw,Alz,ADO,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Cu,B5,Av,Ag,AA,Ak,Ax,AR,A5,A2,Aac,WA,WS,KM],[11,ADP,116696313087197193728000,2563977529775120211863936,1166963130871971937280000,496966420330544330616065,11605170729944167343349760,6558822293682684692226560,661762078587641669693440,4403548772145235721409280,4883985451790303759873280,688510846591469924587180,178569487555819279606610,417080849277406218988160,-2727449135826953152876415]⟩,⟨[Agx,Cd,Ax,Az,Ak,AA,Ad,Cu,Ap,Av,Aac,WA,WS,BK,KM],[1,2333926261743943874560,432329046126762440615680,270766240223600651595520,962409627279651765760000,Ak9,Alw,583481565435985968640,Alz,829786876613432723122816,Ak6,Ak7,Ak8,140035575704636632473600,AlK]⟩,⟨[Agx,Cc,Ag,Av,Ax,AA,Ak,CG,AQ,A5,A2,Aac,WA,WS,KM],[3,AnH,AmA,ADQ,ADR,Alg,ApC,Arc,AuS,Al7,Amc,Ald,Alb,Alc,Ani]⟩,⟨[Agx,Cb,Ax,Cu,Az,AA,Ad,Ak,Ap,Av,Aac,WA,WS,BK,KM],[13,Alx,ADE,Alx,3928398218711998648789760,AuH,AuI,13118145982688898362265600,AuJ,12000871052081476215367808,AuK,AuL,AuM,ApE,AuN]⟩,⟨[Agx,Ca,Ag,CG,Av,AA,Ak,Ax,AQ,A5,A2,Aac,WA,WS,KM],[3,ApD,AmA,Aly,AuP,Alg,Ard,ApE,AuO,Al7,Amc,Ald,Alb,Alc,Ani]⟩,⟨[Agx,Ax,Az,Ad,AA,A2,B7,AR,Ak,Aac,WA,WS,BK,KM],[1,AuR,AuQ,AlP,Ak9,Alz,Alx,ADM,ADN,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B3,Az,CG,Ax,AA,Ad,Ak,Ap,Av,Aac,WA,WS,Ag,KM],[1,Alx,Arg,Aly,Are,Ak9,Alw,AmY,Alz,ADO,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Cw,B5,AR,Ag,AA,Ak,Ax,A5,A2,Aac,WA,WS,Av,KM],[1,4376111740769894764800,10210927395129754451200,82040747666362352887040,Aly,Ak9,1072917796207164782524160,ApA,AlP,Alw,Ak6,Ak7,Ak8,308676250956490928834176,AlK]⟩,⟨[Agx,Cd,Ak,Az,Ax,AA,Ad,Cw,Ap,Av,Aac,WA,WS,BK,KM],[19,ADP,18297452549622103268812800,5057036329433014485018880,ADS,ADT,ADS,Alx,ADU,15789289918272661178079104,ADV,ADW,ADX,2771537435820933351040000,-4711048507337464536786535]⟩,⟨[Agx,Cc,Ax,AQ,Ag,AA,Ak,CG,A5,A2,Aac,WA,WS,Av,KM],[3,AnH,ADR,AuS,AmA,Alg,ApC,Arc,Al7,Amc,Ald,Alb,Alc,ADQ,Ani]⟩,⟨[Agx,Cb,Az,Cw,Ax,AA,Ad,Ak,Ap,Av,Aac,WA,WS,BK,KM],[1,1094027935192473691200,292646798927450125419520,1458703913589964921600,Alw,Ak9,Alw,AmY,Alz,Arh,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Ca,AQ,CG,Ag,AA,Ak,Ax,A5,A2,Aac,WA,WS,Av,KM],[3,ApD,AuO,Aly,AmA,Alg,Ard,ApE,Al7,Amc,Ald,Alb,Alc,AuP,Ani]⟩,⟨[Agx,BR,AR,Ax,Ag,Bd,AA,Ak,D0,Av,Ad,Aac,WA,Xb,KS],[1,Amz,Auy,Auz,AuA,AoH,Ak9,AuB,AmO,AuC,AuD,Ak6,Ak7,Ak8,AuE]⟩,⟨[Agx,Mg,AR,Ae,Cn,Ax,AA,Av,Ak,Cm,Aac,WA,Xb,Ad,KS],[27,65514092678872914336000,16056873018430366451575040,16343629100881477382304000,3938500566692905288320000,4438533620766572314728960,1219826668084063356966705,13740755582787991391514752,13809070806616877489647360,240728673553236047776000,1689981168906335269441260,438306924000647322670770,1023743902771815264789120,11660393827363653748008960,-5818574974476160253496655]⟩,⟨[Agx,Cm,CG,Ae,Ad,Ap,AA,CL,Ay,AQ,Aac,WA,Xb,An,KS],[3,Aln,ADu,ADv,ADw,AlI,Alg,AuF,ADx,ADy,Ald,Alb,Alc,ADz,ADA]⟩,⟨[Agx,Cx,Ak,Av,Ag,AA,AR,CG,A5,A2,Aac,WA,Xb,Ax,KS],[1,Alx,1532409528988003732828160,935918933800175845122176,Aly,Ak9,60160188962512879063040,Aly,AlP,Alw,Ak6,Ak7,Ak8,AoI,AlK]⟩,⟨[Agx,Cy,Ad,Av,Ak,AA,An,AP,Ap,Ay,Aac,WA,Xb,CG,KS],[1,Alx,Aob,644178151082182860802176,425606587078544674611200,Ak9,Aly,Arb,Alz,Aob,Ak6,Ak7,Ak8,AmA,AlK]⟩,⟨[Agx,Cv,A5,Ae,Ax,Ak,AA,BZ,Av,AQ,A2,Aac,WA,Xb,KS],[1,Alx,AlP,Aly,Aly,ApB,Ak9,Arb,ADK,ADL,Alw,Ak6,Ak7,Ak8,AlK]⟩,⟨[Agx,Cu,Cm,Ae,An,AA,Ad,Ap,Ay,AQ,Aac,WA,Xb,CG,KS],[3,39024868056975708827136,3157499567148825880576,2816352619422969256215040,2674265138901272091589120,Alg,1566368289513768064453696,AlI,468744514414643168976512,222401426945145942517184,Ald,Alb,Alc,3074626951050824317962240,-728062266480697639563415]⟩,⟨[Agx,Cw,Ak,Ae,An,AA,Ad,Ap,Ay,AQ,Aac,WA,Xb,CG,KS],[1,Alx,133865804360551690291200,802287152474480706880000,AuG,Ak9,456505485810625520455872,Alz,25013616750286720934784,139751086342345815201088,Ak6,Ak7,Ak8,1021092739512975445120000,AlK]⟩,⟨[Agx,BR,AR,Ax,Ag,Bd,AA,Ak,D0,Av,Ad,Aac,WA,Wr,On],[1,Amz,Auy,Auz,AuA,AoH,Ak9,AuB,AmO,AuC,AuD,Ak6,Ak7,Ak8,AuT]⟩,⟨[Agx,Cm,Ax,Ae,Cn,AR,AA,Ak,Av,A2,Aac,WA,Wr,Ad,On],[3,Aln,ADI,ApE,AmA,1308513218156741042402560,Alg,1718751239386850887351040,1640793670528555598086528,AlI,Ald,Alb,Alc,Al7,597979372957445276806295]⟩,⟨[AjZ,EB,AP,A3,AK,Ah,Bm,AA,PC,AM,A5,O6,Nc,UA,Zi],[3,Aln,AEe,AEf,AEg,4472784917464449462714880,AEh,41682080555474877809235,93854215898309939631510,AEi,AEj,Ald,Alb,Alc,AoN]⟩]
theorem AF1:WidePrice73.allOkay73 15 AF0=true:=by decide +kernel
@[reducible] def AF2:List FQ.C:=[⟨[AjZ,AK,Bm,Ah,EB,A2,Ag,AA,Xw,MJ,Aet,A5,O6,Nc,UA],[3,AEg,4816034174002505936724480,Amo,Aln,1507040501937242270557440,AEe,Alg,939227340548050365069335,7711119395496831825795690,AuF,2076190195102679604253440,Ald,Alb,Alc]⟩,⟨[AjZ,A5,Bm,Ah,Xw,AK,AA,Aj0,MJ,A3,A2,O6,Nc,UA,T9],[1,AlP,1472887157893105988315072,AEk,ApI,AEl,Ak9,AEm,2305457998283485294079054,AlY,Alw,Ak6,Ak7,Ak8,Aln]⟩,⟨[AjZ,A5,Bm,Ah,U7,AK,AA,Aj0,MJ,A3,A2,O6,Nc,UA,Aj7],[1,AlP,1326919117249567139580492,AEk,145968040643538848734580,AEl,Ak9,AEm,2013521916996407596609894,863315410440076507665780,Alw,Ak6,Ak7,Ak8,Aln]⟩,⟨[AjZ,PC,Ah,A3,An,AP,Ll,Aj2,EB,AM,A5,O6,Nc,UA,Zi],[3,Alg,ApJ,AEf,2389851649290990976418432,1575400226677162115328000,AoO,AEh,Aln,AEi,AEj,Ald,Alb,Alc,AoN]⟩,⟨[AjZ,Af,KM,An,AA,Ao,Ah,Bm,AB,Az,A2,O6,Nc,Ws,AO,MJ],[3,AlY,AuX,Ark,Alg,AlY,Aof,AuY,AlA,Arl,AlI,Ald,Alb,Alc,AmP,Arm]⟩,⟨[AjZ,AB,Af,Ah,LS,BJ,Ao,AA,Az,An,A2,O6,Nc,AaG,AO,Oa],[3,AlA,AlY,Aof,1460390481901250571208810,1920948952508180047653270,AlY,Alg,1840832366105304037594730,AEA,AlI,Ald,Alb,Alc,AmP,288812872931788551283735]⟩,⟨[AjZ,Ax,Ao,A1,Ah,Ll,AH,Af,An,AB,Ac,A2,YH,PC,Zx,Z9],[3,2132816351935223284270400,AEG,Al7,Amo,AoO,47555235525506683298240,AEG,4972363035797042318666112,AlA,ApM,AlI,Alb,Alg,Ald,Alc]⟩,⟨[AjZ,AB,Av,Af,AN,Adv,Uz,Ll,Ao,Ah,PC,A2,O6,Nc,Nx,KV],[3,AlA,8611549727865044092998656,Aoh,AmP,6173330882745742969959552,5439116395324678275515264,AoO,Aoh,Amo,Alg,AlI,Ald,Alb,Alc,-462009145569995377183991]⟩,⟨[AjZ,AB,Uz,An,AN,KV,Ll,Uk,AK,PC,A2,O6,Nc,Nx,Ah],[1,Aln,Aob,Aoh,Al4,77257312369316983904035,ApH,AlY,AEJ,Ak9,Alz,Ak6,Ak7,Ak8,Aog]⟩,⟨[AjZ,PC,Ll,Ah,Ao,N5,AB,AN,An,Az,A2,O6,As,NI,Af,K1],[3,Alg,AoO,Aof,AlY,AuY,AlA,AmP,AEA,3761781318613484085248000,AlI,Ald,Alb,Alc,AlY,AuX]⟩,⟨[AjZ,An,Ako,Af,Az,Ll,Ao,AB,PC,Ai,AZ,AW,O6,As,NI,K1],[3,2713189279277334754176000,AuY,AlY,Amo,AoO,AlY,AlA,Alg,Aof,AlI,415707654651461789466752,Ald,Alb,Alc,AuX]⟩]
theorem AF3:WidePrice73.allOkay73 15 AF2=true:=by decide +kernel
@[reducible] def AF4:List FQ.C:=[⟨[AfX,Bi,JA,IN,Az,Av,Ag,Ap,CG,AB,Gs,Ad,AfY,AfZ,Nu,Af0],[1,Alo,Als,Alt,804579612623273625600,1385967296800732839296,Al1,Alp,Al1,49911955248099419136,31202002244880002560,Asr,Ao9,AlX,Alu,Amh]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ao,Aq,CH,A2,Ad,Ak,Ee,Gh,A5,DD],[1,Ale,Alj,Alk,14352664593065096322990788480,18863502036599840881645036288,Aqx,AlB,Ali,Amn,2735626579929886190334607872,AsR,AsQ,AmF,All,Azf,AmU]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ok,Ad,Ak,MD,Ee,Gh,P6,DE],[1,Alv,AlG,ABy,AmM,34704903990082074215899423817643674814195206280,Alq,4154808266824606614823737938144216052884898600,26852746702260200325961013357781991984662120012,5928260186509313252919824730944987162180357856,37264761343306187068786650360055003197289641248,Alf,Amb,AlH,36450784135101674218282302238126016577245607864,103870206670615165370593448453605401322122465]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ag,Ap,CG,Gs,AfY,Af4,Nr,QG,Af0],[1,Ak1,Ak5,Ak3,ApS,Arw,Am0,Ak2,AmQ,AlJ,AnP,AlS,Ak4,AlT,AmS]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,Af4,Nr,Af6],[1,Ak1,Ak5,Ak3,Am0,Avs,Ak2,ArF,ArH,Alh,AlT,Avt,ArJ,AlS,Ak4,Avo]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,Af4,Nr,Af7],[1,Ak1,Ak5,Ak3,Am0,Avs,Ak2,ArG,ArH,Alh,AlT,Avt,82942144777608686768326389030534912,AlS,Ak4,Avp]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,CH,Ay,Ad,MD,Ee,Gh,P6,DC,DB],[5,AmG,AmH,114578509982964863069220271007073294651020826880,46789288491901306068975670785303143897855260440,ABu,Amy,AtO,223297296926503608095079977017449683752930082920,275553682907099371941944178952359737610677430800,Al6,AnA,AmI,AnB,AtP,AtQ]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,CG,AB,AQ,Ay,Ad,Af4,Nr,Af8,Af9],[1,Ak1,Ak5,Ak3,ArA,Avk,Ak2,Ao0,Alh,Avl,Avm,Avn,AlS,Ak4,ArB,ArC]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,CG,AB,Ay,Ad,Af4,Nr,Af8,Af9],[1,Ak1,Ak5,Ak3,7286501204242420715198087739901056,Avk,Avl,Ak2,Ao0,Alh,Avm,Avn,AlS,Ak4,ArB,ArC]⟩,⟨[Af3,Bi,Aah,Aga,Ao,Agb,Ap,AA,AB,Agc,Be,Ae,Agd,GC,Nr,Age,Agf],[43,ArW,ArX,AvY,ApY,ApY,ArY,AvZ,ArZ,Ar0,Av0,Av1,Av2,Ar1,Ar2,Av3,Av4]⟩,⟨[AfX,Bi,JA,IN,Ag,Ap,CG,AA,AQ,Gs,AfY,Agp,AfZ,Nu,Agq,QG],[185,80622293313137195055525,9256024109622255549100,3953824436978858872700,96806247918926406495360,39647618655180779756100,62357008484858949118080,1481355353110239044352,130852151273615892984320,65426075636807946492160,104611896556088132189440,76214121481494271144320,-50402921883133846593280,6607936442530129959350,2771422599327064405248,100305600288493912772864]⟩,⟨[AfX,Bi,JA,IN,AP,Ap,CG,AA,AQ,Ad,AfY,Agp,AfZ,Nu,Agq,Agr],[291,126816688400664452763015,14559475761622034404260,6219258979247826659220,26776642908688217752128,62364632587338415724460,135770446369323474657024,1250299227462357157184,Axo,Axo,143174206557227262822272,162966474128207778163904,-90080760944526401280640,10394105431223069287410,131952815953540636288,5307252735823320065088]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,CG,AB,AQ,Ad,AfY,AfZ,Nu,Af8,Af9],[1,Alo,Als,Alt,Aqi,Aqg,Alp,Aqi,AlL,313617831736522979840,Al5,AlM,AlX,Alu,AnU,AnU]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,Agu,CI],[1,Alo,Als,Alt,146141946905347663360,Axz,Al5,Alp,AlL,Al5,Apa,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af6],[1,Alo,Als,Alt,Aqj,Al1,Alp,Ast,Aqk,AlL,Aml,Aot,Asu,AlX,Alu,Asv]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af7],[1,Alo,Als,Alt,Aqj,Al1,Alp,38313314886822553600,Aqk,AlL,Aml,Aot,Axs,AlX,Alu,957832872170563840]⟩,⟨[Af1,AA,DX,EN,Az,Ax,Ao,Aq,CH,A2,Ae,Ad,Ak,Ee,Gh,DC,DB],[25,Azh,Azi,Azj,313287450029687466963266465280,109458184347438970773903776640,Azk,Azl,101310232874640665310857056640,Azm,319017801636551441291016034560,111368301549726962216486966400,172315432465270608198455000320,-92727220113296401717104476875,Azn,2502535823541837493580212032,2623415816838554050345069568]⟩,⟨[Af1,AA,DX,EN,Ag,Ax,Ao,Aq,CH,AQ,A2,Ad,Ak,AR,Ee,Gh,DF],[3,AlQ,AlC,AlD,Aow,Azs,AlR,AlE,AsT,AsU,Al2,Am8,Azt,15015214941251024961481272192,Am9,AlF,Ape]⟩,⟨[Af1,AA,DX,EN,Ag,Ax,Ao,Aq,CH,AQ,A2,Ad,Ak,AR,Ee,Gh,DE],[3,AlQ,AlC,AlD,Aow,Azs,AlR,AlE,Amn,AsU,Al2,Am8,Azt,19115976253555338196621497472,Am9,AlF,Aqy]⟩,⟨[Af1,AA,DX,EN,AP,An,Ag,Ao,Aq,CH,AQ,A2,Ad,Ee,Gh,D1,Df],[3,AlQ,AlC,AlD,30639643192681136335429505152,23047333878251596277616015360,79637839988051118922551124224,AlR,AlE,Azc,7128896145192266508275944320,Al2,Am8,Azd,AlF,Alm,Aze]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,CH,Ap,Ad,Ak,Ee,Gh,DE],[3,AlQ,AlC,AlD,Azw,44298936403248647140961179136,Aow,AsO,AlR,AlE,Amn,Al2,Amw,AsV,Am9,AlF,Aqy]⟩,⟨[Af2,AA,E5,Az,Au,Ar,AB,Ae,Ad,Da,AR,MD,YC,Ee,Gh,Vi],[625,21293612715545061165141690746648352251319975500000,1797449827577492039376374448225723567749485554375,36825549791612214376403992273325294846604187976500,6788818157568489356967636481837771946901747701500,10220934103461629359268011558391209080633588240000,175954501990434025985851558448317405237226322100,59830113602536494207077482863092953547262269424000,13577636315136978713935272963675543893803495403000,121674832775477915897614359941046126071305563000,85199000724019985286460748165777021357415560828000,322991173628659345958273383579330602509130108612,1235061926430568134600628343224750417322706866388,-16082753363237329387877289795209945024632886343375,ABp,1382098598068793454573050168355763614594610652900]⟩,⟨[Af2,AA,E5,Az,Ar,CH,AB,Ay,Ae,Ad,MD,YC,Ee,Gh,D1,Df],[975,33218035836250295417621037564771429512059161780000,2804021731020887581427144139232128765689197464825,23615707733226047324977850748344362662179395853800,15944657201400141800458098031090286165788397654400,29241441991721603475988142909720254021414882915800,742842558543728024368799045401598983167019562400,30168557882127214572755881304762261180929909470600,41605681207956538498945409335312833965123304645600,47045760657613883025786757788889935258636370656600,2056239376211577387871356427480949431826909654772,374323459880817481800530266333416959110756026228,-18574102220138846530385176903499515975053891949625,2657442866900023633409683005181714360964732942400,562573425849555615101029216137589135923548706200,37680043379464937702503581151784091060268113508800]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,CH,Ok,Ad,Ak,MD,Ee,Gh,P6,DD],[1,Alv,AlG,ABq,ABr,AmM,Alq,Al6,ABs,Apt,AqL,Alf,Amb,AlH,ABt,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ok,Ad,Ak,MD,Ee,Gh,P6,DF],[1,Alv,AlG,ABy,AmM,26395287456432860986251947941355242708425409080,Alq,AqM,18543130168610987096313537481493559878892322812,14237876720158526482567300607233419267950155056,AoC,Alf,Amb,AlH,28141167601452460988634826361837584471475810664,AqN]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,Ap,CG,AA,AO,Gs,Ae,Agp,Af4,Nr,Agz],[1,Ak1,Ak5,Ak3,Au9,Ava,Ak2,Avb,Ala,Ank,Alh,Avc,Avd,Ave,Ak4,AlJ]⟩,⟨[Af3,Bi,Aah,WG,AP,Av,Ag,Ap,CG,AQ,Gs,Agp,Af4,Nr,Agq,QG],[1,Ak1,Ak5,Ak3,58419702973772748779025194146851840,131923181715363871218208532684079360,374221294049208222711542534637415680,Ak2,123303881276610514840975307318150400,AlJ,AmQ,144213665674326990496855909594755840,AoU,Ak4,Ala,Avf]⟩,⟨[Af3,Bi,Aah,WG,Az,Ax,Ap,Agc,Be,Ae,Ad,Ags,AgA,AgB,Nr,AgC],[1,Ak1,Ak5,Ak3,70831894647264561284295540212000928,23523507447431035112865677561181120,Ak2,AmR,Anl,131208897095670884740650779285699136,18296061348001916198895526992029760,32021100171655698263475933772637472,130947524790699428794952271757241568,AlS,Ak4,AmC]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ag,Ap,AQ,Gs,Ags,AgD,AgB,Nr,AgE,QG],[1,Ak1,Ak5,Ak3,Avg,Avh,Anm,Ak2,AlJ,AmQ,Arv,AmQ,AoU,Ak4,Ala,Avf]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ap,CG,AA,AQ,Ae,Ad,Agp,Af4,Nr,AgF,Agr],[7,Aoj,AoV,AoW,801304804244154261005562798956865000,AoX,466701699017209729605114649739849640,6100848591805110060760392329321592,115896669962056849204290504269305200,419084387044706378276491512923715480,237848797524024910585641850896386880,582565946842199508892476904029479760,-216069434783432662285993313267470320,AoY,4065070918732268712711711554236056,10977636808801149719337316195217856]⟩,⟨[Af3,Bi,Aah,WG,AP,Av,Ag,Ap,CG,AB,Ad,Af4,Nr,AgF,AgG],[1,Ak1,Ak5,Ak3,72359559238917065882945595664588800,33711041716013127164289948097855488,Arw,Ak2,ApR,Alh,AlJ,Avi,Ak4,1393985626514431710392040151773696,AoZ]⟩,⟨[Af3,Bi,Aah,WG,AP,An,Ag,Ap,CG,AA,AB,Ad,Af4,Nr,AgH,AgG],[1,Ak1,Ak5,Ak3,74102041272060105520935645854305920,104293535308915612164522026927740416,179568759140694924525692195123520000,Ak2,Avj,AmS,Alh,AlJ,-44892189785173731131423048780880000,Ak4,Arx,ApR]⟩]
theorem AF5:WidePrice73.allOkay73 16 AF4=true:=by decide +kernel
@[reducible] def AF6:List FQ.C:=[⟨[Af3,Bi,Aah,WG,Az,Av,Ag,Ax,Ap,Gs,Ags,AgB,Nr,QG,AgI,CI],[1,Ak1,Ak5,Ak3,Ary,171460232061275100378220938668164608,Arz,AlJ,Ak2,AlJ,AnP,AlS,Ak4,AlT,AmS,AmQ]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ags,AgA,AgB,Nr,QG,Agf,AgJ],[1,Ak1,Ak5,Ak3,ApT,Am0,Anl,Ak2,AlJ,ArD,54365439434062836705289565919174144,AlS,Ak4,AlT,Amq,AmS]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,CG,AQ,Gs,AfY,Af5,Af4,Nr,QG,Af6],[1,Ak1,Ak5,Ak3,ArE,Am0,Ak2,ArF,AlJ,AlJ,ArD,33455655036346361049408963642568704,AlS,Ak4,AlT,Avo]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,AfY,Af5,Af4,Nr,QG,Af7],[1,Ak1,Ak5,Ak3,Am0,ArE,Ak2,ArG,ArH,AlJ,ArD,47395511301490678153329365160305664,AlS,Ak4,AlT,Avp]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgK,AgL,CI],[5,Ann,Ano,Anp,55178597716196255203018256007708800,364759572271276297552583839714117120,566887488115868895559429661721303040,Anq,Amq,ApU,247955636695906739732711365928092160,Anr,Ans,7086093601448361194492870771516288,3368798597409876633447430366786432,246270794017549602169260426813352960]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,Ax,Ap,AB,Ay,Ad,AgB,Nr,AgK,Agu,CI],[1,Ak1,Ak5,Ak3,24014328722415601239902569561185408,Avq,94632736067146225225039786830095040,Ak2,Alh,132362127571041125478160224716603520,108000632580953514050841316911512640,AlS,Ak4,ArB,ArC,Ao0]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,AQ,Gs,Ad,Ags,AgA,AgB,Nr,AgK,AgM],[1,Ak1,Ak5,Ak3,Arz,19864295177830651873086572162775168,Ak2,Avr,Alh,AlT,20782091057883092598440110048962048,ArI,AlS,Ak4,Arx,Arx]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,Agf,AgK,AgN,CI],[245,4083597454219261415607286803211431025,1439776075763732852939898433965830460,2023739915515631799404551039042070400,21829814911216000584739348776776079360,24652635804907724798283230084117813760,2831799955151394864960876075751365690,1536869153232160960707224267330499840,10245794354881073071381495115536665600,8520816950406859694182245735358993920,-7420379690223983264483353809820924800,409239072589551448566182988646867950,1108218573078973209761671920660088320,217461757736251346821158263676696576,49137993334633717791319415350022784,10705809611630835535810868365621985280]⟩,⟨[Af3,Bi,Aah,WG,AP,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgK,AgO,CI],[35,583371064888465916515326686173061575,205682296537676121848556919137975780,289105702216518828486364434148867200,287509535468601540268358281303324800,3024948809536316811550727129348920320,3631332557070094605571264595370478080,404542850735913552137268010821623670,219552736176022994386746323904357120,1463684907840153295911642159362380800,1264057653233964449446339310146544640,-1060054241460569037783336258545846400,58462724655650206938026141235266850,Avu,2526598948057407475085572775089824,1387015698381859551840079951014827520]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,Ap,Gs,Ad,Ags,AgB,Nr,QG,Agf,AgP],[1,Ak1,Ak5,Ak3,Arz,Am0,Ak2,Amq,Anl,ApR,AlS,Ak4,Avv,Amq,AmS]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgL,CI],[25,ArK,ArL,ArM,1197085156769268231299164480335661440,1540354117298447039983204367709934080,3401324928695213373356577970327818240,ArN,Avw,Avx,1523221927537468146443271660501112320,Avy,ArO,21258280804345083583478612314548864,31016180189946105556222893376964736,2010824266247067742240517918933556480]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ap,CG,Gs,Ae,AfY,Af4,Nr,QG,Af0],[1,Ak1,Ak5,Ak3,296918938447573954313504552327797248,Arw,Ak2,AmQ,AlJ,Am0,AnP,AlS,Ak4,AlT,AmS]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,AB,AQ,Ad,AgB,Nr,AgQ,AK,Agu,CI],[1,Ak1,Ak5,Ak3,Avq,139255572713608913969674297318289760,Ak2,Alh,Avz,AlJ,AlS,Ak4,AvA,AvB,AvC,AvD]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ags,AgA,AgB,Nr,QG,AgQ,AgM],[11,183345191822089288047674101368676495,64643007483269638295260746014792388,90861792125191631810000250732501120,Ank,1593325571105995444978101893477334528,ArP,127142038802715687814569946258224582,ArP,535976832283146210724286064004682496,503925803984967063306722514866191104,-333159904459035983303334252685837440,18373999177490065037665358673941010,391012968237298094764967262572521728,Alh,ApV]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgN,CI],[365,AvE,AvF,AvG,AvH,AvI,AvJ,AvK,AvL,AvM,AvN,AvO,AvP,ArQ,AvQ,AvR]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgO,CI],[65,ArR,ArS,ArT,507062271644624534655104605207681920,5617762074853159792879921811647994880,7478732886249926126253295414265879040,ArU,AvS,2718271971703141835264478295958707200,2347535641720219691828915861700725760,AvT,ArV,Avu,7754045047486526389055723344241184,3739366443124963063126647707132939520]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ag,Ap,Ay,AgR,Ad,AgB,Nr,AgS,A6,AgT],[1,Ak1,Ak5,Ak3,126812122774637054570134664093248800,350633939931860496069956610962412864,108335827598016144576622609009076544,Ak2,397820619417165329014763504458760064,Aok,Ame,Avi,Ak4,1132613321542975764693532623316128,104159856343777539276264011626926240,AoZ]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,Gs,Bd,AfY,Af4,Nr,AgU,Bq,AE,AgV],[5,Ann,Ano,Anp,195157987712020439454885621248317440,387992666046516826059117842243678720,Anq,Amq,118488778253726695383323412900764160,424527149387734756382369785152760320,Anr,Ans,3252633128533673990914760354138624,450722019239666253026759649073495040,729519144542552595105167679428234240,7202259070324563837025540784164096]⟩,⟨[Af3,Bi,Aah,WG,An,Ag,Ap,AB,Ad,AgB,Nr,AgQ,A6,A9,AE,Agu],[1,Ak1,Ak5,Ak3,AvB,Aol,Ak2,Alh,AlJ,AlS,Ak4,AvA,AvD,Avz,180646171695539094072846348294261120,AvC]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,AB,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgM],[5,Ann,Ano,Anp,68828040309150065700606982493826240,AvU,Anq,Amq,ApU,AvV,Anr,Ans,5285528833867220235236485575475264,267761405759647091037804379153197440,535522811519294182075608758306394880,5169363364991017592703815562827456]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,AB,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgN],[365,AvE,AvF,AvG,AvH,AvI,AvK,AvL,AvM,AvN,AvO,AvP,ArQ,AvR,AvJ,AvQ]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,Gs,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgO],[65,ArR,ArS,ArT,ArP,5889589272023473976406369641243865600,ArU,AvS,2310531175947670559974806551564901120,2619362838890533875355363691296596480,AvT,ArV,39728590355661303746173144325550336,3498903922551223593084020780951976960,7405548640857918461457713306297760000,8015417352457982334754230872698752]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgW,AgL,CI],[5,Ann,Ano,Anp,170327618739732124613527406044848480,329329104264034491580119485856535680,744039828152077925421751431009210240,Anq,Amq,ApU,283386104703148545705175719785673600,Anr,Ans,5314570201086270895869653078637216,5140321997771966932070648059665504,423423134053758632031582196101260160]⟩,⟨[Af3,Bi,Aah,WG,Az,Ax,Ap,AB,Ae,Ad,Ags,AgB,Nr,AgW,Agu,CI],[5,Ann,Ano,Anp,439686299696427001986155997871953280,641233388196638586780338469815900160,Anq,Amq,AvU,ApU,AvV,Anr,Ans,3601129535162281918512770392082048,6853762663695955909427530746220672,320616694098319293390169234907950080]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ad,Ags,AgA,AgB,Nr,AgW,AgM],[5,Ann,Ano,Anp,5227446099429118913970150569151360,752752238317793123611701681957795840,Amq,Anq,Amq,177733167380590043074985119351146240,51635994295124273852499044553296640,449560364550904226601432948947016960,Anr,Ans,3136467659657471348382090341490816,Avr]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,AB,AQ,Ad,Ags,AgB,Nr,AgW,AgN,CI],[275,4583629795552232201191852534216912375,1616075187081740957381518650369809700,2271544803129790795250006268312528000,34689332315811633113105919176888424960,24589906451714575371315588277287997440,3178550970067892195364248656455614550,1725057212811609241610149687819948800,33622933311528092854656008460781547520,11500381418744061610734331252132992000,9520655801302249033941299877806753280,-8328997611475899582583356317145936000,459349979437251625941633966848525250,ArQ,61683863973263603184847776715986048,16811466655764046427328004230390773760]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgW,AgO,CI],[25,ArK,ArL,ArM,54888184044005748596686580976089280,2160677721097369151107662235249228800,3206166940983192933901692349079500800,ArN,Avw,Avx,902898323738546035318813792961817600,Avy,ArO,21432529007659387547277617333520576,2570160998885983466035324029832752,1603083470491596466950846174539750400]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,CG,AgX,AO,Gs,Ae,Agp,Af4,Wk,Nz,Agz],[1,Ak1,Ak5,Ak3,Au9,Ava,Avb,Ala,Ank,Alh,Avc,Avd,Ave,Ak2,Ak4,ApW]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ag,AQ,AO,Ags,AgD,AgB,Wk,Nz,AgE,QG],[1,Ak1,Ak5,Ak3,Avg,Avh,Anm,AlJ,AlJ,Arv,AmQ,AoU,Ak2,Ak4,Ala,ArJ]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,CG,AA,AQ,Ad,AfY,Agp,Af4,Wk,Nz,Agr],[1,Ak1,Ak5,Ak3,44259043641833206804947274818814848,19690046974516347909287567143803456,25440237683888378714654732769869952,AmR,14288352671772925031518411555680384,33978399646289272940805978699483840,65041134699716299403387384867776896,33281406833032057085609958623596992,-25059817942301425022696599675015680,Ak2,Ak4,AmC]⟩,⟨[Af3,Bi,Aah,WG,Ag,AA,Gs,Bd,Ae,Ad,Agp,Af5,Af4,Wk,Nz,AgF],[13,216680681244287340419978483435708585,76396281571136845258035427108391004,107382117966135564866363932683864960,1305206831995272139706537930504627712,2426173456834278091369352325224448,81548159151094255057934348878761216,211619787438874071943255744262011392,1343695732843384349603392962786806784,144676554031223004080077693919963136,48076542447268721126345323707737088,1430261176138765280626593318776722944,-295038121962944749696620635558133120,150258773130482176508128118305174506,21714726300670076862695423887384830,17313088659076186204640071197983232]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,Ap,CG,AgX,AQ,AgY,Ae,Ad,Agp,AgZ,Nz],[1,Ak1,Ak5,Ak3,90364985224902375852145835659326048,189297395469250796214439696717100928,Ak2,43585328260316451402930511138592160,Aom,17773316738059004307498511935114624,Aok,56590096838972557159135641447648864,43387802625261686985952249723956288,46983168224945378697011109008540544,18786882622986482325932418992034048,Ak4]⟩]
theorem AF7:WidePrice73.allOkay73 16 AF6=true:=by decide +kernel
@[reducible] def AF8:List FQ.C:=[⟨[Af3,Bi,Aah,AP,Av,Ag,Ao,Agb,Ap,AB,Agc,Be,Agd,GC,Nr,Age,Agf],[1,Ak1,Ak5,116967099287378880615490880521347072,137625044042646184130308289793433600,203521901471107029717237862158959616,Av5,Av5,Ak2,Alh,Ala,Amg,35071330488960416123412969467334400,Ak3,Ak4,136990124380696862816923620105984512,56646184364975761870129468762915840]⟩,⟨[Af3,Bi,Aah,AP,An,Ag,Ao,Agb,Ap,AA,Gs,GC,Nr,QG,Gp,Age,AgQ],[1,Ak1,Ak5,Av6,Av7,Av8,ApZ,ApZ,Ak2,Av9,AlJ,Ak3,Ak4,AlT,Awa,AnQ,Awb]⟩,⟨[Af3,Bi,Aah,Aga,Ao,Agb,Ap,AA,AB,Be,Ae,Agd,GC,Nr,Age,Agf,AgW],[77,1283416342754625016333718709580735465,452501052382887468066825222103546716,349502878439100217668808362098807680,Awc,Awc,889994271619009814701989623807572074,135471992451566642022908879177335296,483016019587250587650841912589585664,2146737864832224834003741833731491840,8862130606669839824799228085497477120,3091089969153139442084357087886083520,636032544876341422670001755127507840,128617994242430455263657510717587070,13761342749575856386605502279216881920,2542875415089641822441963294800896640,Ar0]⟩,⟨[Af3,Bi,Aah,AP,Ap,AA,Bd,AM,Ae,Ag2,Ag3,GC,Nr,F4,Agr,Ag1],[1,Ak1,Ak5,Awd,Ak2,Awe,Awf,Awg,Awh,Awi,Awj,Ak3,Ak4,Awk,Awl,Awm]⟩,⟨[Af3,Bi,Aah,Ao,Agb,Ap,AA,Agc,Ae,AgD,Agd,GC,Nr,AK,AgE,AN,Gp],[17,283351660088683445164587247569772765,99902829746871259183584789295588236,Awn,Awn,196492241786015153895244462399074354,65157189323679452234238248897588208,11638715870230226589628197832080,355966799543599985893324251209071920,29633833279301904072420481423023120,-63016995742513688281928332290523440,140422769648023430979091296586592640,28396180547030100512755554314272470,2517758512017119744403136613965085520,5924438912686334769166170645038208,1362620949917856996908219248358787840,1673933322014775097727594283971263680]⟩,⟨[Af3,Bi,Aah,AP,Ap,AA,AM,Ae,Ag0,Agd,GC,Nr,AgC,AW,BD,Ag1],[1,Ak1,Ak5,Ap0,Ak2,AmR,Ap1,Ame,Ap2,Awo,Ak3,Ak4,AmC,Awp,Aoo,Ap3]⟩,⟨[Af3,Bi,Aah,AP,Ap,AA,Ai,AM,Ae,Agd,GC,Nr,AgC,AW,BD,Gp],[1,Ak1,Ak5,Ap0,Ak2,AmR,Ap2,Ap1,Aop,Aoo,Ak3,Ak4,AmC,Awq,Aoo,Ary]⟩,⟨[Af3,Bi,Aah,Ag,Ao,Agb,Ap,AA,Gs,Be,Agd,GC,Nr,A6,Ag4,A9,At],[7,Aoj,AoV,Awr,Aoq,Aoq,AoX,ApT,Aws,Ap4,ApS,AoW,AoY,Ap4,Awt,Awu,Awv]⟩,⟨[Af3,Bi,Aah,Az,An,Ag,Ap,Agc,Gs,Be,Agd,GC,Nr,A6,Ag5,XX],[1,Ak1,Ak5,ApW,Aww,Ap5,Ak2,Ala,Alh,AmD,Awx,Ak3,Ak4,Awy,Awz,AwA]⟩,⟨[Af3,Bi,Aah,WG,Aga,Ao,Agb,AA,AB,Agc,Be,Ae,Agd,Wk,Nz,Age,Agf],[43,ArW,ArX,Ar1,AvY,ApY,ApY,AvZ,ArZ,Ar0,Av0,Av1,Av2,ArY,Ar2,Av3,Av4]⟩,⟨[Af3,Bi,Aah,WG,AP,An,Ag,A3,AB,Bd,Ag3,Wk,Nz,Ag8,Ag9,Aha],[1,Ak1,Ak5,Ak3,Avj,77807808405141409667073264044040192,Ap7,86299415504061382986865997182325760,Alh,Amg,Amg,Ak2,Ak4,ApS,Amg,AmS]⟩,⟨[Af3,Bi,Aah,WG,Aga,Ao,Agb,AA,Agc,Gs,Be,Ae,Agd,Wk,Nz,Age,Agf],[43,ArW,ArX,Ar1,81333563399429819641957966107304960,AwD,AwD,82372845304184853970570861182291456,97451300516176836670002318396515328,ArZ,1019003492982049580296581350946571776,5111958114661476720436678723600215552,1508005137873989998764946336706941440,ArY,Ar2,5955294589442184747407138475267926528,2516871198488156001890279721358935040]⟩,⟨[Af3,Bi,Aah,WG,AP,An,Ag,Ao,Agb,AA,Gs,Wk,Nz,QG,Gp,Age,AgQ],[1,Ak1,Ak5,Ak3,Av6,Av7,Av8,ApZ,ApZ,Av9,AlJ,Ak2,Ak4,AlT,Awa,AnQ,Awb]⟩,⟨[Af3,Bi,Aah,WG,AP,An,Ag,Ao,Agb,AA,Gs,Wk,Nz,QG,Gp,Age,AgW],[1,Ak1,Ak5,Ak3,26256943003239391186201214309172480,164277481695647303397193250863223808,182282242612154314496302654960942080,Aon,Aon,3681824631862544822867525897051136,AlJ,Ak2,Ak4,AlT,93641782544480908789694300271820800,17504628668826260790800809539448320,250066123840375154154297279134976]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Bd,AM,Ae,Ag2,Ag3,Wk,Nz,F4,Agr,Ag1],[1,Ak1,Ak5,Ak3,Awd,Awe,Awf,Awg,Awh,Awi,Awj,Ak2,Ak4,Awk,Awl,Awm]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,AM,Ae,Ag0,Agd,Wk,Nz,AgC,AW,BD,Ag1],[1,Ak1,Ak5,Ak3,Ap0,AmR,Ap1,Ame,Ap2,Awo,Ak2,Ak4,AmC,Awp,Aoo,Ap3]⟩,⟨[Af3,Bi,Aah,WG,An,AM,Ae,Agd,Wk,Nz,AK,AgC,AW,BD,Ahb],[1,Ak1,Ak5,Ak3,50055789214686158516672953236209664,Ap8,ApR,AmQ,Ak2,Ak4,142058840564638651402547603253273600,Ala,Arv,AmQ,Anl]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Ai,AM,Ae,Agd,Wk,Nz,AgC,AW,Gp,T2],[1,Ak1,Ak5,Ak3,Ap0,AmR,Ap2,Ap1,Aop,Aoo,Ak2,Ak4,AmC,Awq,Ary,Aoo]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ao,Agb,AA,Gs,Be,Agd,Wk,Nz,A6,Ag4,A9,At],[7,Aoj,AoV,AoW,Awr,Aoq,Aoq,ApT,Aws,Ap4,ApS,AoX,AoY,Ap4,Awt,Awu,Awv]⟩,⟨[Af3,Bi,Aah,WG,Az,An,Ag,Agc,Gs,Be,Agd,Wk,Nz,A6,Ag5,XX],[1,Ak1,Ak5,Ak3,ApW,Aww,Ap5,Ala,Alh,AmD,Awx,Ak2,Ak4,Awy,Awz,AwA]⟩,⟨[Af3,Bi,Aah,WG,AP,At,Ao,Ahf,Ap,AA,AB,AgX,Ai,Ae,Ag2,Ahg,Ahh],[59,Ao1,Ao2,Ao3,925244658209388070370899932799411200,Amf,AwF,AwF,Ao4,234232149701035655031676242907195392,Ao5,Amf,AwG,6210046349447001540974738260867261440,5672404183190194959542999110727063040,1233677279465272063696955534319720960,Ao6]⟩,⟨[Agk,Ao,Ahf,Aq,AA,AQ,Gs,Aa4,Ah,AhD,Sn,AhL,AhJ,OQ,QG,AI,AL],[1,AwX,AwX,Ak2,Ala,139602766338554032572815565824360960,AlJ,Ak1,18443597343091831696161375081579520,-55963628747688129949293156717939200,Aor,Ak3,Ak4,Ak5,AlT,111937370323916285028573503201991680,130380967667008116724734878283571200]⟩,⟨[Agk,AP,Ao,Ahf,Aq,AA,AQ,Aa4,AhD,Sn,AhL,AhJ,AK,OQ,F4,AN],[1,AwY,Amf,Amf,Ak2,Ala,ApQ,Ak1,AnO,Aor,Ak3,Ak4,Ap6,Ak5,Alh,Amd]⟩,⟨[Agk,AP,An,Aq,AA,AB,Be,Aa4,Ah,Sn,AhL,AhJ,A6,OQ,BE,Ev],[1,251938431208152015538624980554222080,251928318379611990408637790788108800,Ak2,Ala,Alh,Amg,Ak1,Ap7,Aor,Ak3,Ak4,Amg,Ak5,Amd,Alr]⟩,⟨[Agk,AP,An,Aq,AA,AQ,Gs,AhV,AhW,OQ,ZN,Sr,Yw,AK,QG,BT],[3,Asd,Ao7,Am1,AmE,Anm,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Ase,Aqc,Ao7]⟩,⟨[Agk,AP,Ag,Aq,AA,AQ,Gs,AhV,AhW,OQ,ZN,Sr,Yw,QG,Ez,AU],[3,Asd,Ase,Am1,AmE,Anm,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,Ao7,Aw3]⟩,⟨[Agk,AP,Ag,Aq,AA,AQ,AM,A1,AhV,AhW,OQ,ZN,Sr,Yw,AK,AhQ],[3,162935116778058510919669528714397184,Aw4,Am1,AmE,200542390208328091710293043513947136,Ao7,Aw4,Am2,Am3,Am4,AnS,AnT,Ak1,676519314437263438319727822054690816,Aop]⟩,⟨[Agk,AP,An,Ag,Aq,AA,Gs,AhV,AhW,OQ,ZN,Sr,Yw,QG,BE,Ev],[3,Asd,Aw3,Ase,Am1,AmE,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,Anm,Ao7]⟩,⟨[Agk,GC,Gc,AP,Ao,Ahf,Aq,AA,Gs,Aa4,Sn,Ah2,NK,XO,AK,AN],[1,Ak5,Ak3,AwY,Amf,Amf,Ak2,Ala,Alh,Ak1,AnR,Ar3,Ak4,ApQ,Ap6,Ank]⟩,⟨[AfX,Bi,JA,IN,AP,An,Ag,Ap,CG,Gs,AgY,Ad,AfZ,Nu,AgH,AgG],[5,Ask,Asl,Asm,4526670963711627531520,3732567860312763768448,5197364118872875047040,Asn,6101390386848941678080,205921966472499431936,8318659208016569856,1986778870760553190400,-2559182062202298233600,Aso,44991983518208975616,5651470551666851921920]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,AgI,CI],[1,Alo,Als,Alt,318551863896049154560,Asp,Asq,Alp,AlL,Al5,Ao9,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Ag,Ax,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,Agf,AgJ],[1,Alo,Als,Alt,Al1,104037947140772794688,Alp,3343980437560454848,AlL,Aml,Aot,Ass,AlX,Alu,Axq,Amh]⟩]
theorem AF9:WidePrice73.allOkay73 16 AF8=true:=by decide +kernel
@[reducible] def AGa:List FQ.C:=[⟨[AfX,Bi,JA,IN,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af6],[1,Alo,Als,Alt,Al1,Aqj,Alp,Ast,Axr,AlL,Aml,Aot,Asu,AlX,Alu,Asv]⟩,⟨[AfX,Bi,JA,IN,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af7],[1,Alo,Als,Alt,Al1,Aqj,Alp,38313314886822553600,Axr,AlL,Aml,Aot,Axs,AlX,Alu,957832872170563840]⟩,⟨[AfX,Bi,JA,IN,AP,An,Ag,Ax,Ap,CG,AgY,Ad,AfZ,Nu,AgF,AgG],[3,AlZ,Al0,AlU,Axt,454450376582332291904,Axu,Axv,AlV,Axw,Aqh,Asi,Axx,AlW,Asj,Axy]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,AgL,CI],[1,Alo,Als,Alt,835781614868153628160,Asp,Asq,Alp,AlL,Al5,Ao9,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Av,Ax,Ap,CG,AB,AQ,Ad,AfY,AfZ,Nu,Af8,Af9],[1,Alo,Als,Alt,Aqg,Aqi,Alp,Aqi,AlL,83737942415587658240,Al5,AlM,AlX,Alu,AnU,AnU]⟩,⟨[AfX,Bi,JA,IN,Ax,Ap,Gs,Ad,Ags,Agt,Nu,QG,AgK,Bo,AgM],[1,Alo,Als,Alt,635513676070132589248,Alp,321895844333609609408,106661932063381031232,Apa,AlX,Alu,AxA,AnU,204488883593378861248,AnU]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,Agt,Nu,QG,AgK,AgN,CI],[13,Asw,Asx,Asy,6953866651958293478400,Asz,9066257401534997285824,3724886197695054279104,1846364895465824049216,AxB,AsA,AsB,2670404750286321797056,Amh,Al8,1264339391265144268800]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,AfZ,Nu,QG,Af6],[1,Alo,Als,Alt,383133148868225536000,Al1,Alp,Ast,578043703739898758848,379365816663843439808,49191959733147200832,Apa,AlX,Alu,Asu,Asv]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,Agt,Nu,QG,AgK,AgO,CI],[7,AxC,AxD,AxE,3735548201465198976000,AxF,5023295455793266428736,2253270910335267265856,746633524443667218624,5043124008577194122240,-1663070808455935343360,AxG,1685473207884411313984,Amh,AnU,AxH]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,AfY,AfZ,Nu,QG,Aha,Af7],[85,37042675306036008539025,4252767834150766063100,1816622038611908130700,36816220906217927396640,8946855194924813976960,18216473436164142050100,4354018566999833310720,54138071496423843763840,36427410993744204454400,65830771017790909293440,-20194431245536357740800,3036078906027357008350,29532724606840953610240,41152005060746859552,77986460379435688104]⟩,⟨[AfX,Bi,JA,IN,AP,An,Ag,Ax,Ap,AgR,Ad,Agt,Nu,AgS,D7,AgT],[3,AlZ,Al0,AlU,Axt,3112697741681869170944,Axu,Axv,AlV,Aqh,Asi,Axx,AlW,Asj,Axw,Axy]⟩,⟨[AfX,Bi,JA,IN,Ap,AQ,Gs,Bd,Ad,AfY,AfZ,Nu,QG,Aha,GX,AiG],[13,Asw,Asx,Asy,Asz,3218687716933705042624,1512292262981051808704,2212593934714002470400,740067928108822814016,AxB,AsA,AsB,457810815572319326656,Amh,3476933325979146739200,Al8]⟩,⟨[AfX,Bi,JA,IN,Ap,AQ,Gs,Bd,Ae,AfY,AfZ,Nu,QG,Aha,GX,AiH],[1145,498986626181308585613925,57287284354148554614700,24470967461301585995900,245386612757740501733700,311889334504281817690880,160349598199113626835520,220232703850293771131520,8007706858282930129920,832918705404123968696320,-272030867954577995449600,40897768792956750288950,67474116869652188993600,1708495376411586806016,309661326100014576497280,954344023934330029632]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,AQ,Gs,Ae,Ad,Ags,Agt,Nu,Agf,AgP],[1,Alo,Als,Alt,Al1,826383607662663357824,Alp,107381927578333249536,AlL,Al1,Aml,AxN,AlX,Alu,Axq,Amh]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,AB,Ay,Ad,Ags,Agt,Nu,AgL,CI],[1,Alo,Als,Alt,AxO,1730787130782135821696,Alp,AlL,Asr,627235663473045959680,Ao9,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,AB,AQ,Ad,Ags,Agt,Nu,Agu,CI],[1,Alo,Als,Alt,AxH,Axz,Alp,AlL,Al5,Al5,Apa,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Av,Ag,Ax,Ap,CG,AB,Ad,AfY,AfZ,Nu,Af8,Af9],[1,Alo,Als,Alt,393376766064317721216,41868971207793829120,271748860528729150720,Alp,188010918113141492480,AlL,Al5,574304340034251496960,AlX,Alu,3653548672633691584,7840445793413074496]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgM],[1,Alo,Als,Alt,151058833592782292288,83592687025794662400,Alp,Aqk,AlL,Aml,437868056586071641408,366170917379322181312,AlX,Alu,3134725763467299840,8359268702579466240]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgN,CI],[5,Ask,Asl,Asm,1750047143570867944000,Asn,2502382691585663247360,AsC,AxJ,AxK,1020005522746402681280,AxL,Aso,2298798893209353216,9195195572837412864,551711734370244771840]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgO,CI],[13,Asw,Asx,Asy,4283461901671971681344,Asz,6395852651248675488768,1054481447408732482048,4516769645752145846272,6235637201286596643904,3130164528928192440256,AsA,AsB,Amh,Amh,1379279335925611929600]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,AB,AQ,Ad,Ags,Agt,Nu,AgL,CI],[1,Alo,Als,Alt,AxO,Asp,Alp,AlL,Asq,Al5,Ao9,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgM],[1,Alo,Als,Alt,121278938839842943808,Al1,Alp,Aqk,AlL,Aml,Aot,Ass,AlX,Alu,3448198339814029824,8045796126232736256]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgN,CI],[19,8280127421349225438135,950618692339583002340,406068455689720640980,6746728699084091022272,4071917591613161164140,9683762943909431184384,1541165192366609012224,6601432559176213159936,9113623601880410479552,3885216182009167601728,-4514049337237538789120,678652931935526860690,Amh,AsD,2183858948548885555200]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgO,CI],[1,Alo,Als,Alt,339664833694731499328,Alp,509671733889970062336,AlL,Aml,479664400098968972608,AxA,AlX,Alu,1149399446604676608,862049584953507456,Al1]⟩,⟨[AfX,Bi,JA,IN,AP,CG,AA,AgX,AQ,Gs,Ad,AfY,Agp,AfZ,Aiv,W9],[3,AlZ,Al0,AlU,76904533692525352330,237345701946746069138,24765425662839842486,44198541133440753994,1440618119403028679020,Ami,Aql,1438993200296906917824,281544243080186823132,-456321880480879387028,AlV,AlW]⟩,⟨[AfX,Bi,JA,IN,At,Ap,CG,AgX,Gs,Al,AgY,Ae,Ad,Agp,AiI,W9],[227,98925732876119693392455,11357391745320281133220,4851449444292978184340,42984508005912881258496,48648699647167767592620,127586825631354132477056,4651940676025882495872,13882205858431534289408,6865203764730395016192,188777603853116434816,213306185178475322491264,81100473124438842236672,89254258301467133714432,39031300455442102187264,8108116607861294598770]⟩,⟨[AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Agc,Gs,Be,AiK,DV,Nu,Age,Agf,AgI],[2277,992307902021694016980705,113924145392485815596220,2997309625661549712753120,AxT,AxT,487987176637008840565620,22328821246951537376832,2449932300346908594560,184696481211514143201792,527419717096289030356992,792746751199366337323120,48664098610815468395340,81331196106168140094270,3101464053222474699182912,1219334891085569971817920,13782448625539263378464]⟩,⟨[AfX,Bi,JA,AP,An,Ag,A3,Ap,Agc,Gs,Be,AiK,DV,Nu,Age,Agf],[3,AlZ,Al0,3974081884441654763520,2814270403642749712256,4267761676209858711424,2925190465423100515328,AlV,Amj,Ami,Aqn,903747526888820404736,AlU,AlW,2713210569358417391616,1043643449173337775104]⟩,⟨[AfX,Bi,JA,AP,Aga,Ao,Agb,Ap,Agc,Gs,Be,Ae,AiK,DV,Nu,Age,Agf],[9,Aqo,Aqp,7561771835623637293056,407243831345519115568,AxU,AxU,Aqq,AxV,AsF,Aou,4360473817701326997504,3238918281349476785256,Aqr,Aqs,13175524976230414974368,5648876981597594725072]⟩,⟨[AfX,Bi,JA,AP,Ao,Agb,Ap,Gs,AgR,Ae,AiK,DV,Nu,QG,Age,Agf,AgQ],[243,105898471757255883235095,12157912749395719450980,194392037155670455287968,AxW,AxW,52077682882210429625580,110382132163247179199616,1040432083129742254016,126932714141828554989952,101480817757350161838720,5193401828031690303060,8679613813701738270930,115641810487566993823872,478522950051305772328960,189965773803462855107840,1232392530554750776416]⟩,⟨[AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Gs,Be,Ae,AiK,DV,Nu,Age,Agf,AgW],[9,Aqo,Aqp,10637801005428894661000,AxX,AxX,Aqq,55714691378064138064,AsF,Aou,1113393525757967290560,3923249772317301790100,Aqr,Aqs,17286695096616930314544,4955414933907822601360,75588604505388825688]⟩,⟨[AfX,Bi,JA,AP,Ap,AA,AM,Ae,Ag0,AiK,DV,Nu,AW,BD,AgC,PU],[1,Alo,Als,1264029522633297901952,Alp,2709499558848676736,1707275760013355164160,Apb,2123502222421921614976,632268002471704680864,Alt,Alu,1052945100951822437120,Ax0,20278489373244855424,1671956457092837442176]⟩]
theorem AGb:WidePrice73.allOkay73 16 AGa=true:=by decide +kernel
@[reducible] def AGc:List FQ.C:=[⟨[AfX,Bi,JA,An,Ap,AM,Ae,AiK,DV,Nu,AK,AW,BD,AgC,I0,Ahb],[1,Alo,Als,1272158021309843932160,Alp,1869845733544275768320,AxN,Al1,Alt,Alu,818830206405893561984,1242610070071229808640,Al1,Al8,Asr,10837998235394706944]⟩,⟨[AfX,Bi,JA,Ao,Agb,Ap,AA,Agc,Gs,Be,AiK,DV,Nu,A6,Ag4,A9,At],[93,40529044746604103460345,4653028336188485221980,Ax2,Ax2,19930965053685473066580,1729122064301402517408,408760906383295973472,7543598046847086217728,21541516772048695574528,19927936602460064789760,1987598230481264190060,3321827508947578844430,21132755865665399601056,31227101329094776960352,124925660481992700186528,142378957104028257239040]⟩,⟨[AiO,Bi,DV,DN,AP,An,AhB,Aq,AA,Ai,AM,Aiv,Ah,Ais,AiP,GH],[3,AlZ,Al0,AlU,1514804087851918827648,1634891851262513763648,Ax0,AlV,38546232736413313344,1221318401765421460224,Ax7,1728693987765792783430,3741330912252459689088,Aqh,AlW,2064384424050822458240]⟩,⟨[AiO,Bi,DV,DN,Az,AhB,Ao,Ahf,Aq,AA,AB,Ai,Aiv,Ah,AiR,EP,GH],[27,Ax9,Aya,Ayb,12217463671916312268928,494993020154627241088,Ayc,Ayc,Ayd,620675701166525368320,Aye,23142119925437494594560,32523775224679014606454,7821277747688555484032,1103774394641993637120,Ayf,27062224483850841901952]⟩,⟨[AiO,Az,An,Ao,Ahf,Aq,AA,Gs,AM,A1,AiT,AhD,AF,AiY,Jn,Je,AiZ],[3,Am7,1614941251489625962560,Ayl,Ayl,AlV,Amj,Ami,1038779475033922257024,522941719195072528320,AlZ,-144306572607356419712,2192711511794227735232,AsJ,Al0,AlU,AlW]⟩,⟨[AiO,DV,An,Ao,Ahf,Aq,AA,Gs,AiT,AiY,Ajb,As,Gd,Ew,AN,AK,Ki],[3,Al0,Aqm,AlM,AlM,AlV,Amj,Ami,AlZ,AsJ,AsL,AlU,AlW,5288439880401148544000,Aou,AsI,Am7]⟩,⟨[AiO,DV,Az,An,Ao,Ahf,Aq,AA,Gs,AiT,Ah,AiY,Ajb,As,Gd,AN,DQ],[3,Al0,2288056156857922749568,AxZ,AlM,AlM,AlV,Amj,Ami,AlZ,AsI,AsJ,AsL,AlU,AlW,Aou,3061913056000607682560]⟩,⟨[Af1,AA,DX,EN,Av,Ag,Ao,Aq,AB,A2,Ae,Da,AR,Ee,Gh,A5,Es],[1,Ale,Alj,Alk,199578119134523968752835236864,222771720572533640675199078912,AlB,Ali,Alm,Amr,12261809348652191362472156672,Amr,61454873750760853881984740864,-12590500237737180011005751811,All,Ams,Amr]⟩,⟨[Af1,AA,DX,EN,AP,Av,Ag,Ao,Aq,CH,AQ,A2,Da,Ee,Gh,A5,CV],[1,Ale,Alj,Alk,AsM,Ay4,Ay5,AlB,Ali,Ay6,Apd,Ay7,Ay8,AsN,All,Ay9,Alm]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,AO,Ak,Da,Ee,Gh,A5,CV],[1,Ale,Alj,Alk,11622395128316242233379553664,43748596818154050642460233728,Aza,Apd,AlB,Ali,Apd,27299719865495017258227440384,Amn,AsN,All,6370206379458102031966041472,Alm]⟩,⟨[Af1,AA,DX,EN,AP,An,Ag,Ax,Ao,Aq,CH,Ap,Ad,Ee,Gh,D1,Df],[3,AlQ,AlC,AlD,34735047389804417469846357376,16980349982113625529897831168,Azb,AsO,AlR,AlE,Azc,Al2,Amw,Azd,AlF,Alm,Aze]⟩,⟨[Af1,AA,DX,EN,AP,An,Ag,Ao,Af,Aq,CH,A2,Ad,Ee,Gh,CC,Df],[1,Ale,Alj,Alk,12247783003265774844973464384,8986116861731594299959480320,23748857586027121946464291328,3236763818107480233809162976,Azf,Ali,15975190105317874208372370944,AlN,Ams,-6328059868203173266860621731,All,AmU,13924809449165717590802258304]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,CC,CI],[1,Ale,Alj,Alk,7861578220310277734259889472,22284374540307456644744139392,AsP,Azg,AlB,Ali,AlN,Amr,AsQ,AmF,All,AmU,Amn]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ao,Aq,A2,Ad,Ak,AR,Ee,Gh,A5,B0,CZ],[1,Ale,Alj,Alk,Azo,Aqx,AlB,Ali,Azp,Azq,6590875238358235420769302720,6356180034071685514467349184,AmF,All,Azr,AsS,AmU]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,B0,Dd,CI],[1,Ale,Alj,Alk,117347602143274953150976768,1815685451865606711268159104,10456941346375998749607574464,AlB,Ali,AlN,22707933245438776013676154240,16819862667398128286783919808,AmF,All,1347575995834568923693044352,AmU,AsM]⟩,⟨[Af1,AA,DX,EN,Az,Ax,Ao,Aq,A2,Ae,Ad,Ak,AR,Ee,Gh,Dd,CZ],[1,Ale,Alj,Alk,11994726838490116212785158944,4426679371216245453662094080,AlB,Ali,AlN,AsP,Ams,6916793297270167639291171520,3979881319007596678375367744,AmF,All,Ape,Ape]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ao,Aq,CH,Ap,Ay,Ad,Ak,Ee,Gh,DF],[3,AlQ,AlC,AlD,20503806561521566175701126400,Aow,Aow,AlR,AlE,AsT,Al2,Azu,20493092331159501974254380288,Azv,Am9,AlF,Ape]⟩,⟨[Af1,AA,DX,EN,Av,Ag,Ao,Aq,A2,Ad,Ak,Ee,Gh,A5,B0,CA],[1,Ale,Alj,Alk,AsP,Aqx,AlB,Ali,Azp,Azq,12947055272429920935236651904,AmF,All,Azr,AsS,AmU]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,Cz,C0,CI],[75,369308846967972767627502904800,49642887194329857770864406225,34629005838272729353549284150,362391388186941101903708976480,507739514304603694275219589760,993760086540380294150186881280,113422591565044187607068935200,185579207945812383506053222500,75837298701724634346477302400,409942203350905520995938201600,763833556857255609753700055040,-278181660339889205151313430625,30929867990968730584342203750,5571093635076864161186034848,9806761286064310470589809952,543755103666792237600780887360]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,Cz,B9,CI],[5,Ant,Anu,Anv,9190442124684325739027324240,9078427259328033556340795520,65905550002227199145121046400,AsW,Ana,Aox,113539666227193880068380771200,84099313336990641433919599040,AsX,Anw,Azx,344148164558718038930897616,57924854726976001977641672480]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,CH,Ap,Ay,Ad,Ak,Ee,Gh,DC],[1,Ale,Alj,Alk,Azy,10661979411991214411364585728,Al9,AlB,Ali,Apf,AlN,8471335301974892618807550208,Azz,2695151991669137847386088704,AmF,All,AmU]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,A2,Ad,Ak,AR,Ee,Gh,Cz,B8],[11,54165297555302672585367092704,7280956788501712473060112913,5078920856280000305187228342,6971294230917332499738382976,156239005998794334258842583168,26139285865704977197011795840,16635313429539814182370110496,27218283832052482914221139300,11122803809586279704150004352,49002052681879863375254265216,67883203645363217561922436160,68383262382909442872970396864,-40799976849850416755525969825,4536380638675413819036856550,AsY,AsU]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,Cz,C3,CI],[5,Ant,Anu,Anv,9764022398948855803912153600,10225587807857093686110454240,64184809179433608950466558320,AsW,Ana,Aox,112392505678664819938611112480,83525733062726111369034769680,AsX,Anw,Azx,57358027426453006488482936,56777694178446941847872013760]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,Cz,C2,CI],[195,AzA,AzB,AzC,118449661256644785420099302880,1830074324067313749586241050880,2152278728418159104084534253440,AzD,AzE,AzF,1065849728712354354589439324160,1476015660953520440888950025600,-723272316883711933393414919625,AzG,10562138936774122630847766624,2451690321516077617647452488,943038727802572915173719429440]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,CH,Ap,Ad,Ak,Ee,Gh,Dg,C0],[3,AlQ,AlC,AlD,26930118322525334277661937024,19953466976426969677200180992,AzH,AlR,AlE,Apf,Al2,Amw,32959836526199559101526717440,Am9,AlF,24334755196459613262314252032,AsY]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ao,Aq,CH,Ay,BH,Ad,Ee,Gh,Dg,B9],[3,AlQ,AlC,AlD,12765628502740061982145216080,AzI,AzI,AlR,AlE,4255209500913353994048405360,72054110117878655487903393984,AsZ,As0,-10495288924414529586498559705,AlF,AzJ,425520950091335399404840536]⟩,⟨[Af1,AA,DX,EN,Az,Au,Ao,Aq,CH,Ap,Be,Ae,Ee,Gh,AK,Dg,B8],[3,AlQ,AlC,AlD,3460066139426302081018829952,27962049937551856609155989504,AlR,AlE,20440416121539927610916661120,Al2,Amm,25887472477136747744721138432,Am9,AlF,69546967793491361549895172352,57294591722659172363840969472,AsY]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,D1,Dg,C3],[15,Apg,Aph,Api,36616685186735786795956566400,57990991620266449932574076160,53600063683959104377128389760,Apj,Apk,Aqz,309863288839299290941590624000,236920085089830749669982952320,-51535570755673527795122460845,Apl,Azy,188054687117992344175839440640,AzK]⟩,⟨[Af1,AA,DX,EN,An,Ag,Ax,Ao,Aq,CH,Ap,AQ,Ad,Ee,Gh,Dg,C2],[3,AlQ,AlC,AlD,66073419080164171423458350080,Azb,Aza,AlR,AlE,Amn,Al2,16281621484435007911715343616,Amw,Am9,AlF,AsV,Aqy]⟩,⟨[Af1,AA,DX,EN,An,Ag,Ao,Aq,Ap,Ad,Ee,Gh,D1,Cz,A6,A9,AE],[25,Azh,Azi,Azj,540166477971271957227432046720,613090467432609568123607833600,Azk,Azl,Azm,136647401116968506998646067200,-88138577919180161198025841995,Azn,917728438823248103815726976,3749358982145519388201691136,286182791989292829498899386240,283209796611460946601716826240,606493952287946335117939207680]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,CB,C0,CI],[15,Apg,Aph,Api,54372223323388411856887182040,107118996495997603016229952800,215465298213306651313595480800,Apj,Apk,Aqz,81988440670181104199187640320,147195617736374257789553976160,As1,Apl,1392773408769216040296508712,1682797575459018886058660248,114322114368435311681342212320]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ao,Aq,Ap,Ay,Ae,Ad,Ee,Gh,CB,B9,CI],[15,Apg,Aph,Api,276359733881826284766363053120,477158359635446427253225322880,Apj,Apk,Aqz,817777358317028067458367636480,27235281777984100669022386560,490877119828695137928371458560,As1,Apl,2724168654069441079416634816,351402330158793846938534144,194205829086448814028549778560]⟩]
theorem AGd:WidePrice73.allOkay73 16 AGc=true:=by decide +kernel
@[reducible] def AGe:List FQ.C:=[⟨[Af1,AA,DX,EN,Av,Ag,Ax,Ao,Aq,CH,A2,Ad,Ak,Ee,Gh,DC,DB],[1,Ale,Alj,Alk,573035160686397432774956928,12875319097599337138195632768,4263720341760279344401159680,AlB,Ali,3937802282848347125879290880,AlN,Ams,7121831362885383301048182784,AmF,All,94371081334809525415458912,110666984280406136341552352]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,A2,Ad,Ak,AR,Ee,Gh,CB,B8],[5,Ant,Anu,Anv,512595164038039154392528160,73813703621477638232524055040,11881493575320444180459907200,AsW,Ana,Aox,AzL,29458014845970446652530576000,35277261516179158023652683520,AsX,Anw,AzK,717633229653254816149539424]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,CB,C3,CI],[45,221585308180783660576501742880,29785732316597914662518643735,20777403502963637612129570490,33392828509150880646876686080,85219868635540240476452501120,710466504500787733175759972160,68053554939026512564241361120,111347524767487430103631933500,45502379221034780607886381440,1018342972743156982146041599360,755136808382121803670583720640,-166908996203933523090788058375,18557920794581238350605322250,8172505962208323238249904448,AzM,579103463957758503616263994240]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,CH,Ap,Ad,Ak,Ee,Gh,DF],[3,AlQ,AlC,AlD,16408402364398285041284274176,36097413778640020670680728576,Aow,AsO,AlR,AlE,AsT,Al2,Amw,Azv,Am9,AlF,Ape]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,C2,CI],[3,AlQ,AlC,AlD,Azw,42248555747096490523391066496,42237841516734426321944320384,8196165509427594369557077504,AlR,AlE,Al2,Amw,AsV,Am9,AlF,Aqy,Amn]⟩,⟨[Af1,AA,DX,EN,An,Ag,Ao,Aq,Ap,BH,Ad,Ee,Gh,CB,A6,A9,AE],[15,Apg,Aph,Api,322346077513324360164338538112,365745866478612977792533495296,Apj,Apk,10950631778439400706033050752,AzM,83042647660657485740003242752,-54757826242580856412916350765,Apl,2812019236609139541151268352,196841346562639767880588784640,168812837056260791190510405888,407834472168037652188368215808]⟩,⟨[Af1,AA,DX,EN,AP,Av,Ag,Ao,Aq,CH,AQ,A2,Da,Ee,Gh,CV,A5],[1,Ale,Alj,Alk,AsM,Ay4,Ay5,AlB,Ali,Ay6,Apd,Ay7,Ay8,AsN,All,Alm,Ay9]⟩,⟨[Af1,AA,DX,EN,Ag,Ax,Ao,Aq,CH,AB,AQ,Ad,Ak,Da,Ee,Gh,BF],[3,AlQ,AlC,AlD,23953365313435851239487873728,4421005477318295220093591200,AlR,AlE,14852889469228895117910597440,AzN,8184817721631693902420071744,12605823198949989122513662944,28600610324324880184996398272,18644754404315126835234462560,-12559854315311561787989929545,AlF,AzO]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ax,Ao,Aq,Bb,BH,Ae,Ad,Ak,Da,EW,DP],[3,AlQ,AlC,AlD,65075709367802372714818786448,64679501192599898842380891296,6353501476481169464105662656,AlR,AlE,AqA,AsZ,63769833742639504989637319456,17156061121053467183302301088,AzJ,AqA,7942163223866517190069516489,AlF]⟩,⟨[Af1,AA,DX,AP,Ao,Af,Aq,AB,A2,Be,Ae,La,E5,Gh,H7,B0,CC],[109,536728857593453755618637554976,72147662722426059960322937047,656035324133363380214186826112,808321324550261873046073224928,643480491475730987057133039104,269708448881247330695464016700,19956115605368049796358680960,110216874113173135250213679488,323710529837873036842588782336,1214429106992835757642700667648,475476062686123398351145663289,50327488484956366660491626298,44951408146874555115910669450,1832983674461559869309445032448,692781115564971005066753688576,12371091349374482233334887296]⟩,⟨[Af1,AA,DX,AP,An,Ag,AH,Ao,Aq,AB,Ap,Be,La,E5,Gh,H7,B0],[9,AzS,AzT,159549348539978384781761994240,253507944543811886204173876224,AzU,15659766000638916903735313664,AzV,AzW,As3,AzX,Aoy,33157807866595411555332664677,AzY,AzZ,129705660805495158846495795712,48455142268711358583410369792]⟩,⟨[Af1,AA,DX,AH,Ao,Af,Aq,AB,Bb,Ai,BH,Ae,La,E5,Gh,H7,B0],[387,1905633650354739480957914988768,256157297922742066097660336121,430383254310777745345370887366,1213356190081353111848243447076,628095617605725103795767741444,957588713000391898891234628100,31760152687940130187149964128,78024252435624402859298894160,4426263769231794533291993680704,16305019220870796384492620016,6782597734783446142756466858160,1841272625689009357899295275744,178685670125487283464314306214,159598118833398649815205771350,8231441252313078071202832865924,4154732752374351237031065880042]⟩,⟨[Af1,AA,DX,AP,Ao,Af,Aq,AB,A2,Be,Ae,La,E5,Gh,H7,B0,Cz],[133,654907688623205041259438484512,88033386624611614446999547039,305072333667134996513578576384,799031517786393884680047475936,597895455411048858656845230848,329093795423907293417401047900,5055760056149437094025447040,134484809697725018241086416256,394986242829698292661140440832,1929001570152134089594666465536,808011763496547569395616141873,61408770353203640053627397226,54848965903984548902900174650,3908376186052051246928248432896,767007663661217898466763012352,Aoz]⟩,⟨[Af1,AA,DX,AP,Ao,Af,Aq,AB,A2,Be,Ae,La,E5,Gh,H7,B0,CB],[7,Az0,Az1,23924018638881227552616234976,43682065587359478434914983904,33095957041288687591588549952,Az2,808684360383938892375676480,Az3,As4,95015297718862593013753557504,41577399400633848217824706907,Az4,Az5,187798482839171209763765212224,47422516839268848561117067968,1030924279114540186111240608]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AB,Be,AM,Ae,Am,La,E5,Gh,AZ,CV,PV],[85,418550026563702469977836625440,56261938820240505473646327055,391538085495462015533294976000,128545603773716745954678126560,210323102338587367973526985500,30720592369202633021326543488,20679393926920147386826856960,825805357960785110656658972160,2993030522939338231824233034240,2744877795816296463182310750720,710321807978155645341393069825,39246206616709093267355855370,35053850389764561328921164250,11503120391708721666764257664,Az6,1898393043928591205138824921600]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AB,AM,Ae,Am,La,E5,Gh,AZ,BD,BF,PV],[35,172344128585053958226168022240,23166680690687266959736722905,244060783817146832104469046528,52930542730353954216632169760,86603630374712445636158170500,12284725200373081584308102784,361933329200591672209382131200,1240939377533165214969259955200,1216124104820861038105067726848,315780179385153549402793282327,16160202724527273698322999270,14433938395785407606026361750,27118981823370103740291998336,10339696963460073693413428480,AzP,874870169547189513282512452608]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AM,Ae,La,E5,Gh,AK,AW,BD,BF,I1,GU],[1,Ale,Alj,8026141697664745053068381568,AlB,Ali,Az7,Az8,2090650833765819937087624701,Alk,All,30534497211896687402667728384,24569450400746163168616205568,Amn,Alm,AsR,Az9]⟩,⟨[Af1,AA,DX,Ao,Af,Aq,AB,A2,Be,Ae,La,E5,Gh,A6,EJ,A9,Bi],[7,Az0,Az1,49867611262046719551582427552,AAa,Az2,Azo,Az3,As4,70273115020113628547083782912,19412527399671234216433033835,Az4,Az5,As4,22765466160682332040207004160,53820822733202892949842212608,138569513502160624667704795392]⟩,⟨[Af1,AA,DX,Az,An,Ag,Ao,Aq,Bb,A2,Be,La,E5,Gh,A6,Dg,N7],[1,Ale,Alj,As3,26569142647832557679321295232,AAb,AlB,Ali,Alm,AlN,AqE,-2478860410840562098142111491,Alk,All,2559745243428954335592296576,11716826878738626964694584320,21008314443174382230530179584]⟩,⟨[Af1,AA,DX,EN,AP,Au,Ao,Af,AB,Ap,Bb,Ai,Ae,Am,La,DM,DP],[59,AAc,AAd,AAe,AAf,Anc,AAg,AAh,AAi,AAj,Anc,As5,AAk,AAl,AAm,AAn,AAo]⟩,⟨[Af1,AA,DX,EN,AP,Au,Ao,Af,Aq,AB,Ap,Bb,Ai,Ae,Am,E0,U0],[59,AAc,AAd,AAe,AAf,Anc,AAg,AAh,AAn,AAi,AAj,Anc,As5,AAk,AAl,AAm,AAo]⟩,⟨[Ajq,AA,E5,DO,AP,An,Ag,A3,Ao,Af,Ar,AB,Ap,AO,DM,U1,Bm],[1,Ale,Alj,Alk,AoA,23718215145031116334594072124,AAp,As6,AAq,AqF,Ali,Alm,AlN,Amm,11966991117535353303800286792,All,AAr]⟩,⟨[Ajq,Ao,Af,Ar,AB,AQ,A2,D2,Ac,Do,Gy,Os,XA,AK,A5,AI,AL],[1,5903863119003785046197867104,Atv,Ali,Alm,AoA,Amr,Ale,-4230481187681875933366899724,AqH,Alj,Alk,All,17889163194115746439088206848,Ams,Atw,Atw]⟩,⟨[Ajq,AP,An,Ao,Ar,AB,AQ,A2,D2,Ac,Do,Os,XA,AK,C6,A5,BT],[1,Atv,AlO,AlB,Ali,Alm,Amm,Amr,Ale,AqF,AqI,Alk,All,Anx,Alj,Ams,AlO]⟩,⟨[Ajq,AP,Ag,Ao,Ar,AB,AQ,A2,D2,Ac,Do,Os,XA,C6,A5,Ez,AU],[1,Atv,Anx,AlB,Ali,Alm,Amm,Amr,Ale,AqF,AqI,Alk,All,Alj,Ams,AlO,42251324090635314367362312704]⟩,⟨[Ajq,AP,Ao,Af,Ar,AB,AQ,D2,Ac,Do,Os,XA,AK,C6,AN,Ci],[1,AAF,Apm,Anc,Ali,Alm,AoB,Ale,Apn,AqI,Alk,All,AqB,Alj,Amx,AlN]⟩,⟨[Ajq,AP,Ao,Af,Ar,AB,AQ,Ai,AM,D2,Do,Os,XA,C6,AW,Jh],[1,4230481187681875933366899724,AAq,AqF,Ali,Alm,AAr,AAp,As6,Ale,AqI,Alk,All,Alj,32214294993474584443553017684,AlN]⟩,⟨[Ajq,E5,AP,Ao,Af,Ar,AB,D2,Do,Dk,At,Ge,ET,AK,AN,Ci],[1,Alj,AAF,Apm,Anc,Ali,Alm,Ale,AqH,AzQ,Alk,All,AoB,AqB,Amx,AlN]⟩,⟨[Af2,AA,E5,Av,Ag,Ar,AB,Ok,Ae,Da,AR,MD,YC,Ee,Gh,Es],[5,AmG,AmH,ABi,ABj,Amy,Al6,Any,ABk,Any,ABl,ABm,ABn,-345904207948090294525982685780488262497919017195,AmI,Any]⟩,⟨[Af2,AA,E5,Az,An,Ax,Ar,CH,Be,Ae,AR,MD,YC,Ee,Gh,Vi],[25,AmJ,Anz,1712708643196459633237247183264791514193956231800,298311317502572339713570966369086909961711118600,ABo,AmK,26999081459749399461713392544089312503428972800,ABo,3140805747840823169824427413712856136924974041400,AtM,AtN,54469966714547225332417658612301557963740392732,-713691935325666785909432215187724763080205982575,AmV,AmL]⟩,⟨[Af2,AA,E5,Az,Ar,CH,AaQ,Ae,Ad,MD,YC,Ee,Gh,D1,CC,Df],[4025,137130865888110193903512488408415388498500642220000,11575576889599048733583851446573659776306686970175,184611803902442931037723017755900956440944877041325,65822815626292893073685994436039386479280308265600,213394354531819513143901441206187573491702018989200,289987356419702039414641682385102294175295585200,313984321860042068734173860142665807332932573182900,133683476865815504391483223401436704831092746929900,8210190075531033720297543595793195605902804813036,1823671888850391254501783524825086161814225305964,-111051669639049482140419768606554121150667393756000,10970469271048815512280999072673231079880051377600,2349120356628313985915967306651671935111713415750,1058269412618688449403750076753979539928001558075,238048465755057338438603450038422857119097704644700]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,CC,CI],[1,Alv,AlG,48237754314310315410182051705085233884413044832,99408384339591073414983144035150360551058124624,AqK,AtN,Alq,Amt,AqL,Alf,Amb,AlH,Ama,AmW,Al6]⟩]
theorem AGf:WidePrice73.allOkay73 16 AGe=true:=by decide +kernel
@[reducible] def AGg:List FQ.C:=[⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,B0,CZ],[1,Alv,AlG,35926836545936238236104121130807998084848069920,AmM,20163075056195951064016341034138918629098061180,Alq,ABv,ABw,AtR,Alf,Amb,AlH,ABx,AtS,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,Dd,C0,CI],[5,AmG,AmH,176470328403076851971709985894777556633955169160,91176990184636095734626583635666563456471584440,260168307193756199260765705710753659816683486060,Amy,Any,173156699303114436274046495296040572961675081520,Al6,AnA,AmI,AnB,2761344009433085372638420667643065570862725684,3470868390803824549597186239573258508464622216,117549004191030806675124482425024552210527992680]⟩,⟨[Af2,AA,E5,Az,Av,Ar,CH,Ok,Ae,Ad,Ak,MD,Ee,Gh,P6,DD],[1,Alv,AlG,140041548516182460883802392583739022527433688760,ABr,Alq,Al6,ABs,AmM,Apt,AqL,Alf,Amb,AlH,ABt,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ay,Ad,MD,Ee,Gh,P6,Dd,B9,CI],[5,AmG,AmH,68054031220091933697524517993441022302130228570,ABz,225459623285717953764793843315021074732037263900,Amy,ABA,ABB,Al6,AnA,AmI,AnB,AtP,AtQ,AtO]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,Dd,B8],[1,Alv,AlG,14114093145107053508279496955550863807202352270,AqK,32627499856669770908487554848571566787752756980,Alq,12310917768374077174077930574277235799564974912,20470089120395436404802907514449743347277502956,AoC,Alf,Amb,AlH,21908955201215551066399219454621260392148462764,ABC,ABC]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,Ay,Ad,MD,Ee,Gh,P6,Dd,C3,CI],[15,AtT,AtU,854412770527131780463522982957931264173628803470,1274373160743414076818466756987761367605602561580,196693272531321806256834714735124019429017848620,AtV,2181898951136457702433959590561484965808172622440,1582664578899771554900192366611647170106723479240,ABD,ABE,AtW,ABF,ABG,1306409649514894096171605048372751346443683697,378001765089236719537179914877283978637345593420]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,CH,Ay,Ad,Ak,MD,Ee,Gh,P6,DF],[1,Alv,AlG,41548082668246066148237379381442160528848986000,AmM,AmM,Alq,AqM,Apt,40633164176591387468819248548588661976375564136,AoC,Alf,Amb,AlH,Ama,AqN]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,Dd,C2,CI],[35,1192442312070523425247934681812307726073918628000,100657190344339554205076969100640519793971191045,541118620660773053882532653348791194744761740920,1124160506004988107085992158989922135380348201320,1474091311275910939865641316017949767870322180820,572372309793851244119008647269907708515480941440,1147335241106932975260829333105444270139486725380,726175320409265616974719393532027819546678460400,ABq,-562913841439349805716712617757671982759374022605,95395384965641874019834774544984618085913490240,335931310149451586231245110812040860740422074820,AtX,2603151293102868412197889679679943881348466662,475756190256833191766152753017846014627233727160]⟩,⟨[Af2,AA,E5,Av,Ag,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,B0,CA],[1,Alv,AlG,AqK,AmM,Alq,10844479912888855876768410261787289408448957432,21936526975880657702112427826939689738393520436,AtR,Alf,Amb,AlH,20442517345730329769089699142131314001032445284,AtS,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,Cz,C0,CI],[25,AmJ,Anz,1241326363241685358301544616267486307381930184720,345431190545857063767596091472610194447848894840,1521749056723427826114902181965213544752435485020,AmK,819525172219237839472020952218174478671061946700,976237256892895596275769303185925487642884434960,AmL,-402081315313821289797651869826908559113838587575,AmV,239950935821036847308032222008600614814587196300,8284032028299256117915262002929196712588177052,22877029972885293493262772533152423684048562448,891492861992793424365848685565859973847539788640]⟩,⟨[Af2,AA,E5,Az,Av,Ax,Ar,CH,Ok,Ae,Ak,MD,Ee,Gh,P6,DD],[1,Alv,AlG,124337233940538713103925571664015656868367516224,46310795362525866101692681672129050416027864688,Apt,Alq,Al6,Amt,AmM,AqL,Alf,Amb,AlH,Aoa,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ay,Ad,MD,Ee,Gh,P6,Cz,B9,CI],[5,AmG,AmH,113296444985180955321179478124326289632629984895,ABz,261653554297789171063717811419729288596437068960,Amy,ABA,ABB,Al6,AnA,AmI,AnB,1809696550603560864946198405235410693219990253,ABH,189000882544618359768589957438641989318672796710]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ay,Ad,MD,Ee,Gh,P6,DC,DB],[5,AmG,AmH,91183865737014210034732435614421722702093196660,ABu,23394644245950653034487835392651571948927630220,Amy,AtO,176508008434602302026104306232146539855074822480,252159038661148718907456343559708165661749800580,Al6,AnA,AmI,AnB,AtP,AtQ]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,Cz,B8],[11,374767583793593076506493757141010999623231568800,31635116965363859893024190288772734792390945757,245622104399612782463490766665696201029472419520,543303049640101482164129213266517395109394912360,371366923223841299837834317148719882823935022580,179888440220924676723117003427685279819151153024,284993193057800687048511802090241371699071073632,75597882718663962319177416885755398916196182916,418221991310017270986300629836893467275955850928,27421734561042403657836670391751825949040330760,-176915778738081367510966822723839766010088978533,29981406703487446120519500571280879969858525504,390571604819056899864045979774025642217489440004,AqO,ABI]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ay,Ad,MD,Ee,Gh,P6,Cz,C3,CI],[30,1022093410346162935926801155839120908063358824000,86277591723719617890065973514834731251975306610,724003828407419222499970953765766871656853485840,429580476074714829812593397574956252722435502300,1437245850297734554663624613458948329995401684350,490604836966158209244864554802778035870412235520,1778857649774016033932061699042738982540740316660,1872859031550093424332455992183178865675644494370,74786548802842919066827282886595888951928174800,-482497578376585547757182243792290270936606305090,Amy,287941122985244216769638666410320737777504635560,ABG,ABH,1045554978275043177465751574592233668189889627320]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,Cz,C2,CI],[65,2214535722416686361174735837651428634137277452000,186934782068059172095142942615475251045946497655,1305778026706017278149943109510660809732939234640,2087726654009263627445414009552712537134932373880,2949958228673959434195183681650848574258195513340,1062977146760009453363873202072685744385893176960,2130765447770018382627254475767253644544761061420,1348611309331493288667336016559480236300974283600,162037522406159657978125779587624426062511045400,-1045411419815935353473894861549962253695980327695,177162857793334908893978867012114290730982196160,623872433134695803000883777222361598517926710380,AtX,5719257493221323373315693133288105921012140612,1219784002482768815674593500879919595169272452960]⟩,⟨[Af2,AA,E5,Ag,Ar,Ae,Ad,Ak,MD,Ee,Gh,P6,Cz,Bi,A6,AE],[1,Alv,AlG,22291648200308168594892637749929497441903750776,Alq,9827223399834348750421423935496849283249054976,Amt,20747866297407589056420554100915080558476527440,Alf,Amb,AlH,Ama,AmW,91508119891541173973051090132609694736194249792,99715398403790558755769710515461185269237566400,115774834203861817428426741358174358631813969276]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ad,Ak,MD,Ee,Gh,P6,Dg,C0],[1,Alv,AlG,67036729536420873623817727920171147695121569124,15499638532844090886019109932849482513613211352,20214244066895865287480768780857389415461301476,Alq,Al6,Amt,41521907631530622130539243791636160822901020440,Alf,Amb,AlH,Ama,37290936380021631086484785949861002903237606808,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ay,Ad,MD,Ee,Gh,P6,Dg,B9],[1,Alv,AlG,25475559349817085466731280743825987313298600344,ABJ,ABK,Alq,Al6,ABL,ABM,Alf,Amb,AlH,Ama,AoC,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Au,Ar,CH,Be,Ak,MD,Ee,Gh,P6,Dg,B8],[5,AmG,AmH,130912831849800538501844460970979196285410109784,252125553361524869956935641817250751539106310872,105723119123195631986743953376821721604217341048,Amy,28026770078653379582611873122755263047205163608,ABN,167243756769196848929856230771939157658519755704,Al6,AnA,AmI,AnB,226820463288564417155263917935546660972173380536,ABO]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ay,Ad,MD,Ee,Gh,P6,Dg,C3],[1,Alv,AlG,29630367616641692081555018681970203366183498944,ABJ,ABK,Alq,AqM,ABL,ABM,Alf,Amb,AlH,Ama,AoC,AqN]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ay,Ad,MD,Ee,Gh,D1,P6,Dg,C2],[4,ABP,11503678896495949052008796468644630833596707548,93592620865619128637277647099015517147424604176,70412870811887352844516457966910360984014504848,85064134607838955800143084241185773126626035624,65413978262154427899315273973703738116054964736,224045545967943428988104221582115670384408937680,243146800539049768809575463145965751779574380312,ABI,-60178202183386799752800561234161153405329275412,10902329710359071316552545662283956352675827456,830961653364921322964747587628843210576979720,ABQ,165678278440523174734441553192796877000698159392,311610620011845496111780345360816203966367395]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,CB,C0,CI],[5,AmG,AmH,221342168556364489277084321743977372160474461525,77370270137470668871434480297451235602157956020,329201907429583333576726222401830299088251628160,Amy,Any,186963419350279863137238598634255900815988709940,Al6,AnA,AmI,AnB,2071008007074814029478815500732299178147044263,ABR,186582604426857940991084999116101191482096134780]⟩,⟨[Af2,AA,E5,Az,Ar,AQ,Ay,Ae,Ad,MD,Ee,Gh,P6,CB,B9,CI],[15,AtT,AtU,1358754456661058933761211426583075101450044995100,AtV,893542455929581165087925338573312507382510622060,933653983383341507538924934541178625131443734800,170565079541023924333402613767668992500144174680,958542095023213457452675038601493999768359035420,ABD,ABE,AtW,ABF,7238786202414243459784793620941642772879961012,11457850998296486306922027100707329465102082688,621293544151961905254155824472988288752618097720]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,CB,B8],[1,Alv,AlG,19099863065296581446067982481323923070664230590,AmM,38859712256906680830723161755787890867080104880,Alq,ABv,ABw,AtR,Alf,Amb,AlH,ABx,373932744014214595334136414432979444759640874,872509736033167389112984967010285371105828706]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,Ay,Ad,MD,Ee,Gh,P6,CB,C3,CI],[45,1533140115519244403890201733758681362095038236000,129416387585579426835098960272252096877962959915,3449989621377140165214206167439145032198681634380,5017519205628592401319891218418655160342001251720,626273748606036636069428112310080272151453350920,735907255449237313867296832204167053805618353280,7703902645795652060867445751035117741085311629240,5327096632892454141483360589510272932150567318680,112179823204264378600240924329893833427892262200,-723746367564878321635773365688435406404909457635,122651209241539552311216138700694508967603058880,431911684477866325154457999615481106666256953340,21716358607242730379354380862824928318639883036,5728925499148243153461013550353664732551041344,1749302122472920852693247202411891571606833466280]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ax,Ar,CH,Ad,Ak,MD,Ee,Gh,P6,DF],[1,Alv,AlG,33695925380424192258298968921580477699315899732,37086260337221974192627074962987119757784645624,AmM,AtN,Alq,AqM,Amt,AoC,Alf,Amb,AlH,Ama,AqN]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,CB,C2,CI],[50,ABp,143795986206199363150109955858057885419958844350,923448323683395166016237881429726002238850487780,1605943580007125867265703084271317336257640287600,2459778195663414157215903942721498010646455554200,817674728276930348741440924671296726450687059200,AmX,1037393314870379452821027705045754027923826372000,124644248004738198444712138144326481586546958000,-804162630627642579595303739653817118227677175150,ABP,479901871642073694616064444017201229629174392600,AtX,ABR,1033585165636160231359491709864206934584900620400]⟩,⟨[Af2,AA,E5,Az,Au,CH,AB,AaQ,Ae,Ad,Ak,MD,YC,Ee,Ajy,DP],[3925,133723887853622984117089817888951652138289446140000,11287984917186650007283631534857544005466769281475,57612497001867798494398956408959976863632191200250,ABS,ABS,6554893693983196655059524067543564427829184637925,1076559924796250640950126258928688125571583855025,115224994003735596988797912817919953727264382400500,135124811587197844642808047051825521904786228762050,80396804181959174996529806941208791023071057159900,7244184063611436561503339281544076342959608109412,2540389404760512016406563562785552461584328093588,-24969498410372706018183091930463381013868815784525,64187466169739032376203112586696793026378934147200,10697911028289838729367185431116132171063155691200]⟩,⟨[Af2,AA,E5,Av,Ag,Ar,AB,Ok,Ae,Da,AR,MD,YC,EW,DP,Es],[5,AmG,AmH,ABi,ABj,Amy,Al6,Any,ABk,Any,ABl,ABm,ABn,345904207948090294525982685780488262497919017195,AmI,Any]⟩,⟨[Af2,AA,E5,Ag,Ar,CH,AB,AQ,Ad,Ak,Da,MD,YC,EW,DP,Vi],[1375,ABT,ABU,90147768944116162341922304743999192653816814137000,ABV,38443236535531803024543944909496952357180480251000,1719128529662220322805408469658002583310908889400,ABW,ABW,14079097364315735128641403572044131116135034394000,46986177987872203696664821556051830658776142529000,1669641192187001696366506673446154415608174145108,1758075627943298760863077125522823828021867199892,22061771146289469996964687138744836136302240147625,ABX,1708588290468080134424175329310975660319132455600]⟩,⟨[Af2,AA,E5,Ag,Ar,AQ,Be,Ae,Ad,Da,AR,MD,YC,EW,DP,D1],[25,AmJ,Anz,1220356691303133205845993333540853820086772879600,AmK,92746150199737559449945465004342557921395625900,207115563991618575597029592984399025633863061600,1034239541554046331801945099609356927233599759400,508851826231809976076476562741575940220267354300,104495056020226920514750752376417178332504333400,1138109748224661497172538548062962328555722224400,AoD,Ama,298211108643206124427058421373303157791716122575,AmV,20774041334123033074118689690721080264424493000]⟩]
theorem AGh:WidePrice73.allOkay73 16 AGg=true:=by decide +kernel
@[reducible] def AGi:List FQ.C:=[⟨[Af2,AA,E5,AP,Ao,Af,Ar,AB,Ai,Ae,MD,YC,La,Gh,H7,B0,CC],[2725,92840151439776466680017771655386815815755093180000,7836881248237865291680992594264154755387757017075,138444070135083861773580244772544750676579229963850,AB8,AB8,44563272691092704006408530394585671591562444726400,2848130482487318159027498366543566141393499874700,178656487543793849004900567583562036350291504380600,41321619268015638650083175084817691670752483996800,5746925436078511160973791040908294565875209035132,1046186080179720654263020487957498680591600175868,74905445644869804726682930263340969581743158722600,7427212115182117334401421732430945265260407454400,318602632656082329060216571726435405647876721784900,149438863743613880389585002957412135061255087551700,1972490516885456828104656581161113552536654668150]⟩,⟨[Af2,AA,E5,AP,An,Ag,Ar,AB,Ok,AM,MD,La,Gh,P6,H7,B0],[1,Alv,AlG,AoE,ABZ,Apv,Alq,Alf,ABY,Al3,Alf,30168752878867815368995163823808603634496243277,AlH,AB0,131124027555078054315523352354907916587369911472,Ane]⟩,⟨[Af2,AA,E5,AH,Ar,AB,Bb,Ai,AaQ,Ae,MD,YC,La,Gh,H7,B0],[54825,1867875707407612765406229112295993459485788250860000,157672298875097601694095566598360471362984872829775,303310763171293817643629971431751128749098759679200,896580339555654127394989973902076860553178360412800,42782730316977229870792701749112418160777957979600,30963423132676714822159996916920777219879014081600,3846142463303743123530980539665796430167244767769400,20975421495847163300558053603073597226330589128600,3784215617038389693886660545831954875727486739606200,95487517210960805580230541501708887790835785024108,41184900726234629014396317973545099268812954422892,1114134627621410537680128518105006374993052302405725,149430056592609021232498328983679476758863060068800,5123628641884698792958061318767893231141687149970800,2577296032508687753890110657842407004180783082026200]⟩,⟨[Af2,AA,E5,AH,Ao,Af,Ar,Be,AaQ,Ae,MD,YC,La,Gh,H7,B0,Cz],[1422,48447227650408123162930374786774331042203208257600,4089557847704309887989127144603166261343629533314,2549469093550048895754570226064932516708630158470,AB9,AB9,23254669272195899118206579897651678900257539963648,31132839740846612802623974124003244341565562747440,14111302573278482461234903972517027589723432144,90198204114607872488957106309741406288666707464928,2985399193604383985609592789497060671009112201640,559483219650370378158020419327584465312283283880,40523267104171803174593826705301123655037245651727,3875778212032649853034429982941946483376256660608,204805453400504140186767743925375843263669413443748,16785336719130385364393714962544418390007421566394,1751274252767459458191954248453547026776112594544]⟩,⟨[Af2,AA,E5,AH,Ao,Af,Ar,AB,Be,Ae,MD,YC,La,Gh,H7,B0,CB],[1925,65584327163878788388636407499676924934065524540000,5536145468938675481279233300535228588668415507475,6079900800492848247487522005830889169682676011050,ACa,ACa,31480477038661818426545475599844923968351451779200,564424145968363981968415257502811459642220489400,42068958840587542426230408880532956571781179930600,123371546292992953872437459184649428452099067270200,4059754665853627150412678074770079647453129318396,739048882328793489708739243786489893628928564604,54030973656029145938643744861286057807084088971150,5246746173110303071090912599974153994725241963200,253119611387697021014447331873759650420064989871700,31423686734808747776430925428172580498944750582550,2117189701107028329076501030526879040719918696800]⟩,⟨[Af2,AA,E5,AP,Ar,AM,Ae,Am,MD,YC,La,Gh,AW,BD,Aau,PV],[25,AmJ,Anz,ACc,AmK,AtM,3479415449312418065397921151617761653394770409200,3655382052547633397421869412281917297012063451200,AtZ,ACd,1160149782901211390220105841808336140410727393025,AmV,2824155715945094620375801601987609767542280947800,ACe,AmL,3262774188156539702924948889288833155535409137800]⟩,⟨[Af2,AA,E5,An,Ar,Ai,Be,Ae,MD,YC,La,Gh,AK,MH,Aau,I1],[25,AmJ,Anz,ACc,AmK,80997244379248198385140177632267937510286918400,ACe,1035489240253269842090259707454980481254363496200,AtZ,ACd,246304269764303040864638488737856816157711530225,AmV,2051318344668054528810740921169697030663752599600,AtM,AmL,392607864391093694496920522993084141476654313400]⟩,⟨[Af2,AA,E5,An,Ag,Ar,AB,Be,MD,La,Gh,A6,P6,Dg,N7],[1,Alv,AlG,At0,AqP,Alq,Alf,AoF,Alf,AtY,AlH,AoF,Ama,Al3,AoE]⟩,⟨[AjB,AA,Pd,AP,Ag,AH,As,AB,Ai,Ajy,Vn,MD,YC,ME,Gj,GI],[13275,ACv,ACw,ACx,ACy,ACz,ACA,ACB,ACC,ACD,Aq4,ACE,ACF,39131761056079744639887477075025970145366577216125,ACG,712988317796676636640160755615206922743425334356600]⟩,⟨[AjB,Ao,Af,As,AB,AQ,Ok,AjD,Ah,Ac,MD,AjH,AjI,XA,AK,P6,AL],[1,ACV,ACV,Alq,Alf,84038655602811917611606097968056248956416451536,Amt,Alv,14450346616563556303647674935701015888521043352,-28925657864879683293387118850275792712116434164,Alf,At9,AlG,AlH,50819704054841604496891483966600287596343789816,Aoa,51403630267109337211336518516905597213984034952]⟩,⟨[AjB,AP,As,AB,AQ,Ok,Al,AjD,Ac,MD,AjH,AjI,XA,AK,P6,BT],[1,Al3,Alq,Alf,24582434918283912099876085741348102194011511688,12291217459141956049938042870674051097005755844,Apu,Alv,ACW,Alf,At9,AlG,AlH,Apv,21889254891983429942259331751018075689589243696,Al3]⟩,⟨[AjZ,A5,Bm,Ah,Bb,AK,AA,Be,Aj0,Xw,A3,A2,O6,Nc,UA,MJ],[1,356561498241867936116480,ADY,1151972296903313705563072,Aln,ADY,Ak9,Aln,30582315857954998130112,AoJ,ApF,400237560027783212340480,Ak6,Ak7,Ak8,963450397780717566207054]⟩,⟨[AjZ,Be,An,PC,A5,Ah,Bm,Bb,AK,Aj1,A3,A2,O6,Nc,UA,Aj2],[2,Ari,ADZ,ApG,AD0,AD1,ApH,Ari,AD2,AD3,AD4,AD5,AoK,AoL,AoM,AuU]⟩,⟨[AjZ,A3,PC,Bb,AK,Ah,Ll,Be,TP,Aet,AM,A2,O6,Nc,UA,AeI],[19,11705682465172310506151902,ADT,AD6,13851525847948239931227636,22870134615435773103921798,11307613488344503124679325,AD6,14098556970321083953605220,1050225068316179489880188,12344546014275978371172334,ADU,ADV,ADW,ADX,401596972971667733751302]⟩,⟨[AjZ,Ah,Ba,Au,AK,Bm,Bb,A3,Ln,AP,AM,A2,O6,Nc,UA,AeI],[1,AD7,Amu,ApI,AD8,AD9,ApI,AEa,-888921076436719199080585,AEb,Al4,Alz,Ak6,Ak7,Ak8,AoJ]⟩,⟨[AjZ,Ah,Bb,Au,AK,Bj,Bm,A3,Lp,AP,AM,A2,O6,Nc,UA,AeI],[3,4220367974159069531241345,AEc,AEc,1728721224291435853881087,Ak9,2226087942682276413727140,1063818781284061312817940,-2621584463825562658094840,650750340208007178906858,AmP,AlI,Ald,Alb,Alc,AEd]⟩,⟨[AjZ,Ah,Bb,Au,AK,OH,Bm,A3,OG,AP,AM,A2,O6,Nc,UA,AeI],[1,AD7,ApI,ApI,AD8,Ak9,AD9,AEa,843742310952124259933670,AEb,Al4,Alz,Ak6,Ak7,Ak8,AoJ]⟩,⟨[AjZ,Be,An,PC,A5,Ah,Bm,Bb,AK,Aj2,A3,A2,O6,Nc,UA,Aj6],[2,Ari,ADZ,ApG,AD0,AD1,ApH,Ari,AD2,AuU,AD4,AD5,AoK,AoL,AoM,AD3]⟩,⟨[AjZ,A5,PC,Ah,EB,AM,Bb,Bm,AK,Aj2,Aj8,A3,Au,O6,Nc,UA],[22,3184955185375882230013712,993932840661088661232130,28366390512358539871199249,172742856027750762789238,21608856079494224192963976,AEn,6546513072199449177445925,15260263609611832953031919,2868417599693880678316915,737964841982489692169144,5282606422468147704342992,AEn,1377021693182939849174360,357138975111638559213220,834161698554812437976320]⟩,⟨[AjZ,Be,An,PC,A5,Ah,Bm,Bb,AK,Aj2,A3,A2,O6,Nc,UA,Aj9],[2,AuV,1900171416305258390681618,ApG,AuW,3254030301959256606466953,ApH,AuV,653681007130815053417335,AuU,2193416073228941790243560,800475120055566424680960,AoK,AoL,AoM,58543455112683310013160]⟩,⟨[AjZ,Ah,Bm,CV,A3,AK,Bb,AA,Az,AB,Au,O6,Nc,UA,AM,MJ],[9,9276209134068774686364035,6678263828046829241181420,21838030892957638112000,2623667540635285347541820,8571058461282741469003261,219237936983174219092805,AEo,1432643767784412370639426,21490736570061828683195,328428091447962409652805,AEp,AEq,AEr,7773595884909102498672640,7593680798569118339403030]⟩,⟨[AjZ,Ab,PC,A3,Ah,Bb,Ll,A6,An,Xw,Ai,A2,O6,Nc,UA,Aj2],[1,-771471153027334469096960,Ak9,ApF,1953855654545035829942144,Aln,ApH,-29174078271799298432000,1603766715283444248758144,AoJ,Al4,Alz,Ak6,Ak7,Ak8,771301041783767126248960]⟩,⟨[AjZ,AM,Ln,Ba,A3,Bm,Ah,Be,Ag,EB,Ai,A5,O6,Nc,UA,Bb],[2,AEs,-1192407601746605298029570,AEt,AEu,AEv,2343155429855281166131433,AoN,AEw,AoJ,AEx,AEy,AoK,AoL,AoM,AoN]⟩,⟨[AjZ,AP,Bj,A3,Ah,Bm,Bb,AM,Be,EB,Ai,A5,O6,Nc,UA,Lp],[6,533117832062045913890991,ApG,5894039713661239907502624,7562584121627889412285290,3574024058674303177256880,AEz,1037469236701685323307016,AEz,AEd,4226411192644094291132379,264834725298658132774440,375551370868074504320280,97401538666810516149060,227498645060403392175360,-3486865274270626015794880]⟩,⟨[AjZ,AP,Bb,A3,Ah,OH,Bm,AM,Be,EB,Ai,A5,O6,Nc,UA,OG],[2,AEw,AoN,AEu,2520861373875963137428430,ApG,AEv,AEs,AoN,AoJ,AEx,AEy,AoK,AoL,AoM,1102050070777415419735740]⟩,⟨[AjZ,AG,BV,An,Af,Au,AA,Ao,Az,Av,AB,Be,A2,O6,Nc,UA,MJ],[3,49321070509154510602473,2028803660645658371317248,Aoc,Amp,Aod,Alg,Amp,Amo,Aoe,AlA,Al4,AlI,Ald,Alb,Alc,Arj]⟩,⟨[AjZ,Af,KM,Av,Az,An,AA,Ao,Be,BV,AB,Ap,Ay,O6,Nc,Ws,MJ],[1,AmZ,ApK,AuZ,Aog,Arn,Ak9,AmZ,ApL,ApL,Aln,Alz,Au0,Ak6,Ak7,Ak8,Aro]⟩,⟨[AjZ,AT,Bb,Ah,Be,LS,BJ,A2,Az,Ai,An,O6,Nc,Np,AA,OU],[1,ApF,Aln,AEB,Aln,AEC,AED,Alz,AEE,AuW,AEF,Ak6,Ak7,Ak8,Ak9,Au1]⟩,⟨[AjZ,AT,Bb,Ah,Be,LS,BJ,Ai,Az,An,A2,O6,Nc,Ws,AA,OZ],[1,ApF,Aln,AEB,Aln,AEC,AED,AuW,AEE,AEF,Alz,Ak6,Ak7,Ak8,Ak9,Au1]⟩,⟨[AjZ,Af,Ac,An,Co,AA,Ao,Ah,AB,Az,A2,P9,O7,W1,Abg,AO,MJ],[3,AlY,ApM,Ark,Au2,Alg,AlY,Aof,AlA,Arl,AlI,1502894031770678057270900,Alb,Alc,Ald,AmP,Arm]⟩,⟨[AjZ,Af,Ac,An,Co,AA,Ao,Ah,AB,Az,A2,Yd,Qc,MJ,Abj,AO,Yb],[3,AlY,ApM,Ark,Au2,Alg,AlY,Aof,AlA,Arl,AlI,Alc,1641968947871310051356510,Arm,Alb,AmP,Ald]⟩,⟨[AjZ,Af,Ac,An,AcS,AA,Ao,Ah,AB,Az,A2,MJ,Co,Abj,Abg,AO,Z9],[3,AlY,ApM,Ark,1454193262437272799196370,Alg,AlY,Aof,AlA,Arl,AlI,Arm,Au2,Alb,Ald,AmP,Alc]⟩]
theorem AGj:WidePrice73.allOkay73 16 AGi=true:=by decide +kernel
@[reducible] def AGk:List FQ.C:=[⟨[AjZ,Af,Ac,An,Co,Ah,Ao,Az,PC,AB,A1,A2,UN,AF,Abj,Abg,Ob],[3,AlY,ApM,1386626821387624114138332,577724422358047598497710,1029854233775085208251192,AlY,2430287369693323007532360,Alg,AlA,Al7,AlI,Alc,1024922742744634770573220,Alb,Ald,525485033377795163778315]⟩,⟨[AjZ,Aj,Av,A2,Be,Ah,Af,AA,Ao,Au,MJ,BN,AB,Ar,Nc,Xl,KS],[3,3453772685083403832201920,AEH,AlI,Al4,Amo,Aoh,Alg,Aoh,1918912966363205370228672,3518167442816498227861994,-2719558197662339137757632,AlA,Ald,Alb,Alc,AEI]⟩,⟨[AjZ,Ah,BN,AdW,Au,Af,AA,Ao,AB,MJ,Av,Be,A2,O6,Nc,Nx,KV],[3,Amo,-6173330882745742969959552,6907545370166807664403840,5372685651446609202430592,Aoh,Alg,Aoh,AlA,10425712812983305892265834,AEH,Al4,AlI,Ald,Alb,Alc,AEI]⟩,⟨[AjZ,Ab,Af,AB,AN,An,KV,AA,Ao,A6,MJ,BN,A2,O6,Nc,Nx,Ah],[1,-1028504477243865987158528,AmZ,Aln,Al4,1381509074033361532880768,ApK,Ak9,AmZ,ApN,Aro,ApN,Alz,Ak6,Ak7,Ak8,Aog]⟩,⟨[AjZ,AB,Af,AZ,Az,An,AA,Ao,KV,BD,MJ,BN,Av,O6,Nc,Nx,Ai],[1,Aln,AmZ,Alz,Aog,Arn,Ak9,AmZ,ApK,ApL,Aro,ApN,763121297625360901874304,Ak6,Ak7,Ak8,Aob]⟩,⟨[AjZ,Ao,BN,Af,Az,An,AA,Av,AB,MJ,Be,Ap,Ay,Ar,O7,Ni,KY],[1,AmZ,ApN,AmZ,Aog,Arn,Ak9,AuZ,Aln,Aro,ApL,Alz,Au0,Ak6,Ak7,Ak8,ApK]⟩,⟨[AjZ,CX,BN,Aki,Ab2,Be,AA,Ao,A2,MJ,AB,Af,Av,O6,As,NI,K1],[9,2868816071967301479970560,-5270751765864702782557440,14608672909159646679645056,13249240882372526127321216,AmP,AEo,6777775436645148717616640,393084556073237486016000,4778656674204865422155070,262566704446193685888000,1040143292710545757675520,190505557257274097803904,AEp,AEq,AEr,1035763911620566741364155]⟩,⟨[AjZ,Akp,PC,AK,L3,Ab1,Ll,An,BF,BP,AN,BN,Ar,Nc,Np,K4],[1,AoP,Ak9,AmB,2669481389583270257308544,2073224817430298921651584,2434826117899790776184975,AEK,Aln,773973891581833024230400,AoQ,2467792066104495564851200,Ak6,Ak7,Ak8,-393820312797810415148765]⟩,⟨[AjZ,PC,PA,L3,Ab1,BN,BP,Ll,AK,BF,AdB,AN,Ar,Nc,Np,K4],[1,Ak9,AoP,2902874015757664644764544,2306617443604693309107584,3167969944627678727219200,1007366517756227411686400,2901611370248579551096975,AmB,Aln,AEK,AoQ,Ak6,Ak7,Ak8,-568864782428606205740765]⟩,⟨[AjZ,Uv,PA,MJ,BN,An,AA,Be,BF,AP,Ay,Ar,Nc,Np,Ab1,K4],[1,4304951407562334201065344,AoP,3034002365412950589877198,-1837159341457838636214144,AEL,Ak9,AmB,Aln,2070551967632233023670144,5206792123694970214457472,Ak6,Ak7,Ak8,3369802893480698921091328,682417539092773135117571]⟩,⟨[AjZ,PC,Ab1,AK,BN,BP,Ll,AU,BF,L3,AN,Bb,Ar,Nc,Np,K4],[3,Alg,5197390934072949919898752,ApJ,4774647151467337664409600,ApO,5259911317263478638442925,183752038910899152624000,Apz,7424282158339555431893632,AEM,Arr,Ald,Alb,Alc,-743339430585739740422295]⟩,⟨[AjZ,Ab1,Ov,L3,BN,AI,AK,Ll,AN,BP,Bb,PC,Ar,Nc,Np,K4],[3,4585926069070136052762752,AlI,7074873664052233222101632,3202308927174387720345600,962744582969376848256000,ApJ,4036981587257850904170925,AmP,Au3,AlA,Alg,Ald,Alb,Alc,-481283059870248083078295]⟩,⟨[AjZ,L3,Ov,Ah,AU,Ll,Ag,BP,AN,BN,AkA,Ar,Nc,Np,PC,K4],[3,2663992064612892959930880,AlI,4177488973264945874714752,8662278477727840139298432,3220107395647470548074925,1771600225185559510407680,AlY,AmP,2152042109389612976793600,AlA,Ald,Alb,Alc,Alg,AEN]⟩,⟨[AjZ,Av,PC,AdB,BN,Ll,Ah,BF,Bb,AN,IZ,Ar,Nc,Np,BP,K4],[1,AEO,Ak9,AEP,AEQ,AER,AES,AmO,Amz,Aoi,AoQ,Ak6,Ak7,Ak8,AET,-1198784084851553403205469]⟩,⟨[AjZ,Uv,AkE,PC,An,IZ,BN,Ll,AK,Az,Bb,Ar,Nc,Np,AN,K4],[1,Au3,Alz,Ak9,AlY,AEJ,Aln,AEW,AmB,2012203811088634426806144,Aln,Ak6,Ak7,Ak8,Aob,99137871073166457728035]⟩,⟨[AjZ,Av,PC,AdB,Bl,Bb,BN,Ll,BF,Un,AO,Ar,Nc,Np,Ah,K4],[3,3341963354422143243173888,Alg,9474804591783547780920320,2806180264615548344272384,Arr,218550420173143723968000,13447234554862876055238061,Apz,5033071488882153856267264,AEM,Ald,Alb,Alc,9291052552872648628296320,-3112040578531626685652375]⟩,⟨[AjZ,Bb,AkQ,K4,PC,Ai,An,BF,Ll,Uv,AW,Ar,Nc,Np,Un,BN],[1,Amz,1226230674547183979917184,AEX,Ak9,AmB,Au4,AmO,AEY,ApO,Au5,Ak6,Ak7,Ak8,AEZ,AoH]⟩,⟨[AjZ,Bb,Uv,K4,Az,BN,XZ,Ai,BF,Ll,AW,Ar,Nc,Np,An,PC],[1,Amz,ApO,AEX,AEZ,AoH,AoQ,AmB,AmO,AEY,Au5,Ak6,Ak7,Ak8,Au4,Ak9]⟩,⟨[AjZ,Cr,BN,L3,C9,Ah,PC,Ll,AK,A5,A2,Ar,Nc,Np,Ab1,K4],[1,Alx,AE0,3336204531093734951874944,577479271936763567705600,Aly,Ak9,AE1,1259680069521075068508544,AlP,Alw,Ak6,Ak7,Ak8,2162468687004000048512384,AlK]⟩,⟨[AjZ,Cr,Ah,Az,An,BN,Ll,PC,IZ,A5,A2,Ar,Nc,Np,CI,K4],[1,Alx,AmB,2076524461572659883366400,2992117885331365771625344,AE2,AE3,Ak9,AE4,AlP,Alw,Ak6,Ak7,Ak8,ApB,AlK]⟩,⟨[AjZ,JM,Ah,AK,AkT,IZ,BN,Ll,BC,PC,A5,A2,Ar,Nc,Np,K4],[31,AE5,AE6,AE7,AE8,AE9,AFa,AFb,AFc,1400541730022443113554365,AFd,AFe,AFf,AFg,AFh,-21480073860388088533498435]⟩,⟨[AjZ,BC,BN,AK,Az,Ll,F3,AkU,An,A5,A2,Ar,Nc,Np,PC,K4],[3,2322692094464039637839360,-170649985074426661045760,ApJ,1137449509004368577944192,1444112685905541908121005,2493342079538466298885120,AlA,4865231388666947730969600,Al7,Amc,Ald,Alb,Alc,Alg,AEN]⟩,⟨[AjZ,JN,AK,BC,BN,PC,Ll,An,GD,A5,A2,Ar,Nc,Np,IZ,K4],[1,Alx,2566242101697648708680192,1160691640817577148011648,AE0,Ak9,AE1,2175512890276157803863296,291471586162820595986048,AlP,Alw,Ak6,Ak7,Ak8,1173735844089734903362560,AlK]⟩,⟨[AjZ,Cr,Ah,Ab,BN,Ll,An,PC,IZ,Ai,A2,Ar,Nc,Np,A6,K4],[1,Alx,4059554194389495011740544,-2877169692871793650895360,AE2,AE3,5068642346904025654991744,Ak9,AE4,Al4,Alz,Ak6,Ak7,Ak8,ApB,AlK]⟩,⟨[AjZ,Cs,BN,GD,AP,MJ,AA,Uv,AK,A5,A2,Ar,Nc,Np,An,K4],[1,Alx,-450386180793974843496960,AoI,39132609816473266052736,260456044085223004442830,Ak9,2347471688179469806725120,2579286304969806464031104,AlP,Alw,Ak6,Ak7,Ak8,2201601296820473314565120,338918000606053528692515]⟩,⟨[AjZ,Cq,Av,Az,BN,BP,Ll,DZ,PC,A5,A2,Ar,Nc,Np,Ah,K4],[3,AlA,AnI,AnJ,AnK,AnL,AnM,Anj,Alg,Al7,Amc,Ald,Alb,Alc,AnN,AFi]⟩,⟨[AjZ,Cq,Az,PC,DZ,BN,Ll,Av,BP,A5,A2,Ar,Nc,Np,Ah,K4],[3,AlA,AnJ,Alg,Anj,AnK,AnM,AnI,AnL,Al7,Amc,Ald,Alb,Alc,AnN,AFi]⟩,⟨[AjZ,Bb,PC,Az,Ah,BN,Ll,An,BF,AS,Be,BP,O6,Nc,Xc,OZ],[3,Arr,Alg,AFj,AFk,AFl,AFm,AFn,Apz,AFo,Aoi,AFp,Ald,Alb,Alc,AFq]⟩,⟨[AjZ,Cr,BN,An,BC,Az,Av,Ll,PC,A5,A2,O6,Nc,Xc,AS,OZ],[1,Alx,Au6,AFr,Au7,AFs,AFt,AoR,Ak9,AlP,Alw,Ak6,Ak7,Ak8,AFu,AoS]⟩,⟨[AjZ,Cs,An,PC,Bl,AS,Ll,Ah,A5,BP,A2,O6,Nc,Xc,BN,OZ],[1,Alx,AFv,Ak9,AFw,AFx,AoR,AFy,AlP,AFz,Alw,Ak6,Ak7,Ak8,AFA,AoS]⟩,⟨[AjZ,Cq,Av,Az,BN,BP,Ll,DZ,PC,A5,A2,O6,Nc,Xc,Ah,OZ],[3,AlA,AnI,AnJ,AnK,AnL,AnM,Anj,Alg,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Cq,Av,PC,DZ,Az,Ll,BN,BP,A5,A2,O6,Nc,Xc,Ah,OZ],[3,AlA,AnI,Alg,Anj,AnJ,AnM,AnK,AnL,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩]
theorem AGl:WidePrice73.allOkay73 16 AGk=true:=by decide +kernel
@[reducible] def AGm:List FQ.C:=[⟨[AjZ,Bb,PC,Az,Ah,BN,Ll,An,BF,AS,Be,BP,O6,Nc,Ws,O2],[3,Arr,Alg,AFj,AFk,AFl,AFm,AFn,Apz,AFo,Aoi,AFp,Ald,Alb,Alc,AFq]⟩,⟨[AjZ,Cr,BN,BC,Az,Av,Ll,PC,An,AS,A5,A2,O6,Nc,Ws,O2],[1,Alx,Au6,Au7,AFs,AFt,AoR,Ak9,AFr,AFu,AlP,Alw,Ak6,Ak7,Ak8,AoS]⟩,⟨[AjZ,Cs,Ah,PC,Bl,An,Ll,AS,A5,BP,A2,O6,Nc,Ws,BN,O2],[1,Alx,AFy,Ak9,AFw,AFv,AoR,AFx,AlP,AFz,Alw,Ak6,Ak7,Ak8,AFA,AoS]⟩,⟨[AjZ,Cq,BP,Az,BN,DZ,Ll,Av,PC,A5,A2,O6,Nc,Ws,Ah,O2],[3,AlA,AnL,AnJ,AnK,Anj,AnM,AnI,Alg,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Cq,Av,PC,DZ,Az,Ll,BN,BP,A5,A2,O6,Nc,Ws,Ah,O2],[3,AlA,AnI,Alg,Anj,AnJ,AnM,AnK,AnL,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Av,BN,Az,Ba,Au,Zp,Ao,An,Af,AB,Be,A2,O6,Nc,Ni,Ln],[3,Aoe,AFB,Amo,Ars,Aod,AFC,Amp,Aoc,Amp,AlA,Al4,AlI,Ald,Alb,Alc,-2272194665236921512421971]⟩,⟨[AjZ,Af,An,Be,Ba,BN,Az,Ao,AB,Ln,Av,Ap,Ay,Ar,Nc,Ni,Q0],[1,AmZ,Arn,ApL,Amu,ApN,Aog,AmZ,Aln,-757398221745640504140657,AuZ,Alz,Au0,Ak6,Ak7,Ak8,ApK]⟩,⟨[AjZ,Ba,Au,Av,AS,AkW,Ag,Bb,BF,BP,AP,Be,O6,Nc,Ni,Xx],[12,-542145185815139269762980,3115210847231056068841735,61208657924512249583745287,19098588605869350657638400,22651903006514449782678030,5495431493212163976013575,AFD,AlI,AoO,6151722255893846793459297,3115228801624704517667840,751102741736149008640560,194803077333621032298120,454997290120806784350720,2973357722342958961689180]⟩,⟨[AjZ,Av,Ba,Py,Adl,Ah,BN,Ln,X8,BF,BP,AN,O6,Nc,Ni,Xx],[1,2371281290819661838772672,Amu,AoP,5054488902159680129514816,4354311023636496967146816,7522280968264175694366016,5804485386006244195861519,ApA,Aln,2458803525635059734068672,AoQ,Ak6,Ak7,Ak8,1657442538337730447527469]⟩,⟨[AjZ,Py,Ba,AN,X8,BN,An,BF,Az,Ah,TH,O6,Nc,Ni,BP,Ln],[3,AFD,Ars,2226891224266605511994880,Anj,2677532444739761712768420,12775466587593779854011612,AlA,484073719108063726208140,ApJ,4725843753573724981785180,Ald,Alb,Alc,AFE,4153915851316889007364805]⟩,⟨[AjZ,Ln,Ba,Av,X8,BP,Ah,BF,Adl,AN,Bb,O6,Nc,Ni,BN,Xx],[1,AER,Amu,AEO,AoQ,AET,AES,AmO,AEP,Aoi,Amz,Ak6,Ak7,Ak8,AEQ,1198784084851553403205469]⟩,⟨[AjZ,Ln,Ba,Az,BN,An,TH,AkX,Ah,BF,X8,AN,O6,Nc,Ni,Aek],[1,886878334736124727724175,Amu,659118188738859516800140,Aly,5005129286085517363433344,1575281251191241660595060,AoP,AmB,Aln,1342896995707228747753100,ApA,Ak6,Ak7,Ak8,AFE]⟩,⟨[AjZ,TH,Ba,AS,AkY,BP,An,Ah,BF,AN,Bb,O6,Nc,Ni,BN,Ln],[1,991119240780986320563060,Amu,100052043040300661512178,642245031715234509152782,356590886108448502408248,1992946449358350677943710,1582821560655632482325432,AmO,Aoi,Amz,Ak6,Ak7,Ak8,1142622798383060081880744,1454019604350457897532671]⟩,⟨[AjZ,Az,Ba,BN,Ln,AN,Ah,Xx,Ou,Bb,X8,O6,Nc,Ni,An,Aek],[1,ApF,Amu,Aln,AEW,Al4,AmB,Au1,Alz,Aln,1867911429113695664796160,Ak6,Ak7,Ak8,2700377102613372787305344,Au3]⟩,⟨[AjZ,TH,Ba,AS,Ou,AkY,BP,AN,Ah,An,Bb,BN,O6,Nc,Ni,Ln],[1,641710746493664110771060,Amu,117522467754666772001778,Alz,712126730572698951111182,330385249036899336673848,Al4,1512939861798168040367032,1121609016729340917274910,Aln,1020329825382497308453544,Ak6,Ak7,Ak8,1314256206635529013615871]⟩,⟨[AjZ,BN,Ba,BD,Ah,Ak0,Ln,Bb,BF,BP,AW,O6,Nc,Ni,Ai,Xx],[1,AEU,Amu,951004274656306823064704,889753595019340438856704,1159711474557078475464448,485298072879417115394703,Amz,AmO,823234395029234934403968,314468937391318560100480,Ak6,Ak7,Ak8,1093276137797494689517440,AuT]⟩,⟨[AjZ,Bb,Ba,Ai,Bl,BN,Ln,An,BF,Ah,Az,O6,Nc,Ni,X9,Xx],[1,Amz,Amu,Aoi,303739782086279596029440,AoH,1955796960478679276833935,1265473212047625383165184,AmO,Au5,1675524563150898939713280,Ak6,Ak7,Ak8,1046036856841814766694400,AuT]⟩,⟨[AjZ,Cr,Be,BP,Ba,BN,BC,Ag,AP,Ap,Ay,O6,Nc,Ni,AkW,Xx],[2,Aln,3133392750497589817780781,950281006721713908489969,AEt,1305424461425296073575763,1296233409039751181566637,832666715136080438967507,1817230280988584245235305,87352123571830552448000,7624183541750840813388423,AoK,AoL,AoM,3778038947649485782681005,495899842877627845977530]⟩,⟨[AjZ,Cr,Ah,AK,Ba,BN,KL,BC,Ln,A5,A2,O6,Nc,Ni,X8,Xx],[31,AE5,AE6,AE7,-1400541730022443113554365,AFa,AE8,AFc,AFb,AFd,AFe,AFf,AFg,AFh,AE9,21480073860388088533498435]⟩,⟨[AjZ,Xx,Az,Ba,HR,An,Ln,Ah,X8,A5,A2,O6,Nc,Ni,BC,BN],[1,102079530079817430828765,AuV,Amu,Aln,3604773529039151038697344,1312484921814669402335375,AmB,1246671039769233149442560,AlP,Alw,Ak6,Ak7,Ak8,AFF,AFF]⟩,⟨[AjZ,Cr,An,AS,Ba,BN,Ab,Ah,Ln,Ai,A2,O6,Nc,Ni,A6,Xx],[1,Alx,1193744133703991513019264,968724553300008535493120,Amu,Au6,-3845894246171802186388480,Aog,AoR,Al4,Alz,Ak6,Ak7,Ak8,Au7,AoS]⟩,⟨[AjZ,Cs,Ba,Ln,Au,BP,An,AX,AK,A5,A2,O6,Nc,Ni,BN,Xx],[1,Alx,Amu,AoR,Are,630232668009000759906560,501959471965170463190016,400043879020828065509248,2674814394555656178203392,AlP,Alw,Ak6,Ak7,Ak8,Arf,AoS]⟩,⟨[AjZ,Cq,Av,Az,BN,BP,DZ,Ba,Ln,A5,A2,O6,Nc,Ni,Ah,Xx],[3,AlA,AnI,AnJ,AnK,AnL,Anj,Ars,AnM,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Cq,Ba,Ln,DZ,BN,Az,Av,BP,A5,A2,O6,Nc,Ni,Ah,Xx],[3,AlA,Ars,AnM,Anj,AnK,AnJ,AnI,AnL,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Av,Bj,Az,Zj,Au,BN,Ao,An,Af,AB,Be,A2,O6,Nc,Ni,Lp],[3,Aoe,Ak9,Amo,AFC,Aod,AFB,Amp,Aoc,Amp,AlA,Al4,AlI,Ald,Alb,Alc,-2227015899752326573275056]⟩,⟨[AjZ,AB,Bj,An,Be,Az,BN,AS,Ao,Av,Au,Ap,Af,Ar,O7,Ni,Lp],[3,AlA,Ak9,1725903053564368646500120,Aob,Amo,-987286225712966107675880,1301896793665865329551710,Art,2596404052999538592951728,99288870842001787698920,AlI,Art,Ald,Alb,Alc,-143981029886942045992320]⟩,⟨[AjZ,XB,Lp,Ah,BP,BN,Av,Bb,Az,PC,AS,Be,A2,O6,Nc,Ni],[3,481283059870248083078295,2377683190603119457945005,1763389814268510615784960,1009258263758097986099200,2314651794790558086064640,165574376652457535315328,AlA,2793532287773393481393792,Alg,887657132383829634280960,Al4,AlI,Ald,Alb,Alc]⟩,⟨[AjZ,An,BN,Az,Au,OH,BP,Ao,Ah,Af,AB,Be,A2,O6,Nc,Ni,OG],[3,3773489901967189259427377,314610567952899221875830,1412554755065587602856295,837589391246765004922775,Alg,650948396832932664775855,Art,2698535245235753277703112,Art,AlA,Al4,AlI,Ald,Alb,Alc,53623498917752167698490]⟩]
theorem AGn:WidePrice73.allOkay73 16 AGm=true:=by decide +kernel
@[reducible] def AGo:List FQ.C:=[⟨[Agk,Gc,Az,Av,Ag,Aq,CH,AB,Be,Aa4,Agl,Agm,Sn,Agn,Ar,NB,Ago],[1,Ak3,146908168724202370402934701039144960,277108735587311610541139299789232128,345708435375579064177225957639876608,Ak2,ArG,Alh,Amg,Ak1,36454675003822065912351635266804480,50394531268966383016272036784541440,258171152377226843620561534257054487,AoU,Ak5,Ak4,Ala]⟩,⟨[Af3,Bi,Aah,An,Ao,Agb,Ap,AA,Gs,D5,Agd,GC,Nr,AK,QG,Gp,AgT,D3],[1,Ak1,Ak5,Aon,AvX,AvX,Ak2,Ala,AlJ,Aon,ApX,Ak3,Ak4,212290177472999332994818328457139200,AlT,AoZ,Aon,Aon]⟩,⟨[Af3,Bi,Aah,WG,AP,An,AA,Gs,Kl,Ag6,Wk,Nz,AK,QG,Ag7,J8,Ul],[1,Ak1,Ak5,Ak3,AoZ,Alr,Ala,AlJ,Alr,-18754959288028136561572295935123200,Ak2,Ak4,Ame,AlT,Alr,Alr,Aol]⟩,⟨[Agk,Bi,GC,Gc,AP,Av,Ag,A3,Ao,Ahf,Aq,Ahi,Gs,Ai,Bf,Wk,Ahj,GH],[1,Ak1,Ak5,Ak3,Ap9,150805834343225390837221320846845952,263463283411227593264095588685228544,Alr,ApV,ApV,Ak2,Ala,Alh,ArI,Ala,94017503169271467505419240060438748,Ak4,Amd]⟩,⟨[Agk,Bi,GC,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Be,Wk,Ahm,Ahn,Aho],[59,Ao1,Ao2,Ao3,AwH,AwI,AwJ,AwK,AwK,Ao4,Ar7,Ao5,Aqa,AwL,Ar8,AwM,Ao6,AwN]⟩,⟨[Agk,Bi,GC,Gc,AP,Ag,Au,Ahp,Aq,AA,Ahl,Ai,Wk,Ahq,Ahr,NB,GH],[41,683377533155060073632239832374157845,240942118801277742736880962418771628,338666679739350627655455480002958720,4945020642737794770939025901228910176,6376422790416160078378609602722373504,AwO,408490994126992400752134636231211008,473893053719213018217942526962473442,116806152473630554053508593442754880,AwO,3557799815271458332848084477364415616,3205705589125307996359433721128145212,10716264503829693773638808666760288,128158888468192266504077355556675200,68484906025190242413116336875598310,3104698620818090921883041212688370432]⟩,⟨[Agk,Bi,GC,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,Ahl,Gs,Be,Wk,Ahs,NB,Aho],[59,Ao1,Ao2,Ao3,7114403260113284394600519572566355456,4864914066530491631975139760519466496,2039262637139127427324660875464970240,AwP,AwP,Ao4,212747745274068955617313425606194688,Ar9,Ao5,1398167583393975005523216272229017088,Ar8,AwM,Ao6,AwN]⟩,⟨[Agk,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Ai,Aa4,GV,HU,Aht,Ar,NB],[59,Ao3,4706329648347488855913575846091557453,4671767248920846975674941891856532480,ApP,AwQ,AwQ,Ao4,138089705918150994700438969844024832,Ao5,ApP,AwG,Ao1,3338988610780317381772929840014434893,2333415572409877577770069270712628147,-184423766332276676188794243362044800,Ao2,Ao6]⟩,⟨[Agk,GC,Gc,AP,Ag,Ao,Aq,AB,Ahi,Ai,Bf,Aa4,Ahu,GV,HU,Ahv,Ahw,NB],[1,Ak5,Ak3,87935893391517704404921357242999319,129576816595925457537739488001132032,AwR,Ak2,Alh,Ala,Ank,Ala,Ak1,AwR,AnR,19679800747866305941950626605354857,50247329224436233102833691577674752,13060634414833210843835345658650688,Ak4]⟩,⟨[Agk,Bi,AP,Av,Ag,Ao,Ahf,Aq,AA,Ai,AgY,Wk,AhD,AhE,Kp,AhC,NK,Ps],[1,Ak1,Amv,57283099235359979793786646141421856,141882597152889450828476090543244960,AwT,AwT,Ak2,Aom,AwU,Aok,98114331155592507264968365697330908,AnO,Ak3,34583612871541244723466644986752000,Ak5,Ak4,Asa]⟩,⟨[Agk,Bi,AP,An,Ag,Ao,Ahf,Aq,AA,AB,Ai,Wk,AhD,AhH,AhE,Kr,AhG,Ps],[1,Ak1,Amv,Amf,ApP,Amf,Amf,Ak2,Ala,Alh,Amd,119024115553308982920848967973936348,AnO,Ak5,Ak3,33934421927036760156049455009104052,Ak4,48071221891442330165618636531585280]⟩,⟨[Agk,AP,Aq,Be,AM,Aa4,Ah,AhK,Sn,AhI,AhL,AhJ,AK,AhM,AW,AhN],[1,150432867152265266794887033930029056,Ak2,AmQ,Ap8,Ak1,50183482554519541574113445463853056,Amd,AnR,Ak5,Ak3,Ak4,Ap3,Ala,Ap8,Anl]⟩,⟨[Agk,An,Aq,AA,Gs,Be,Aa4,Ah,AhK,Sn,AhL,AhJ,A6,AhR,OQ,BE,G7],[1,Aoq,Ak2,Ala,Alh,AmD,Ak1,Ap5,-256120388087695310669801101009543168,Aor,Ak3,Ak4,AmD,256120388087695310669801101009543168,Ak5,339759525678561213293323510115964928,730851245687029658886258711158383104]⟩,⟨[Agk,Ao,Ahf,Aq,AA,AQ,Gs,Ah,AhD,AhE,AhU,OQ,ZO,Sr,Yw,QG,AI,AL],[3,Aw2,Aw2,Am1,AmE,418808299015662097718446697473082880,Aqb,55330792029275495088484125244738560,-167890886243064389847879470153817600,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,335812110971748855085720509605975040,391142903001024350174204634850713600]⟩,⟨[Agk,AP,Ao,Ahf,Aq,AA,AQ,AhD,AhE,AhU,OQ,ZO,Sr,Yw,AK,F4,AN],[3,75050175637732621636250753038832640,Alr,Alr,Am1,AmE,Ap8,Au8,Am2,Am3,Am4,AnS,AnT,Ak1,Ar5,Aop,Anm]⟩,⟨[Agk,AP,An,Ag,A3,Aq,CH,AA,Gs,Be,Aa4,AF,AhE,AhU,OQ,ZO,ZF],[1,Amv,122415348453603224399618548900798464,146113104104348563476283231480951296,Alr,Ak2,AmD,Ala,Alh,AmD,3350663662118010403228591208704580,ArE,Ak3,Ak4,Ak5,Aw0,Asc]⟩,⟨[Agk,Bi,AP,Ag,Au,Ahp,Aq,AA,AB,Be,Wk,AhY,AhZ,Ah0,Ar,Jw,NB],[1,Ak1,Amv,Ap7,34933882796778649637973550750079360,41988053063268665068106298464684800,Ak2,Ala,Alh,Amg,52366418641674229950003129418701788,151604804476488433439678845132309120,-62813595327067283845814353785553280,32610573419254596787320150497123200,Ak5,Ak3,Ak4]⟩,⟨[Agk,Bi,Gc,AP,Av,Ag,Au,Ao,Ahk,Aq,AB,Ahl,Be,Wk,AhZ,Aht,Ar,NB],[1,Ak1,Ak3,Ap9,Ar7,237509612090092486839315543416709120,Ar9,Aw6,Aw6,Ak2,Alh,Ala,Amg,Aqd,Aqe,Aqf,Ak5,Ak4]⟩,⟨[Agk,Bi,GC,Gc,AP,Ag,Ao,Ahf,Aq,AA,Gs,Ai,Ah5,Ah2,NK,AK,DJ,Ah6],[3,50003234133297078558456573100548135,Am4,Am2,Aw7,Aw8,Aw9,Aw9,Am1,AmE,Aop,Axa,-109891158018690506612438367228607158,8937713359101016154620246570539593,Am3,107162159796988728201751971624231170,Aw8,105275401317503136639647873808499750]⟩,⟨[Agk,GC,Gc,AP,An,Aq,AA,Gs,Be,Aa4,Ah,AhZ,Sn,Ah7,NK,A6,NX],[1,Ak5,Ak3,181100550935582764423511917269050368,Aoq,Ak2,Ala,Alh,AmD,Ak1,Ap5,Alr,Axb,ApX,Ak4,61207674226801612199809274450399232,Aol]⟩,⟨[Agk,Bi,AP,Av,Ag,Ao,Ahf,Aq,AB,Ahi,Bf,Wk,Ah8,Ah5,Ah9,Ar,Jw,Jc],[1,Ak1,82989501496933448623400389029710848,Anm,271497322709077943961393224674458624,82447333085754327420744481648416768,14471911847783413176589119132917760,Ak2,Alh,Ala,Amg,Aqd,Ar9,Aqe,Aqf,Ak5,Ak3,Ak4]⟩,⟨[Agk,Bi,GC,Av,Ag,Au,Ao,Aq,AA,AB,Be,Wk,Aia,AhZ,Aib,As,IL,Aic],[1,Ak1,Ak5,717345033584085616604595735154142720,447126757405792530383472171100879360,176928706884579494422322986579842560,242318337990924401753308381485562880,Ak2,Ala,Alh,Amg,578674404808200321272010382563791068,Amv,-325967588410330329506817980358097920,51202104853717032157540947403829120,Ak3,Ak4,447136870234332555513459360866992640]⟩,⟨[Agk,Bi,GC,AP,Ao,Aq,AA,AB,Gs,Be,Wk,Aia,AhZ,Aib,As,IL,AK,AI],[1,Ak1,Ak5,89427374046866511102691872173398528,63463589897191379547924637138765824,Ak2,Ala,3383873505584651022173044032549888,2889061813730291674591136650431744,25953671321135106424780045268519424,Aqd,Asg,Aqe,Aqf,Ak3,Ak4,Axc,Axc]⟩,⟨[Agk,Bi,GC,AP,An,Ag,Ao,Ahf,Aq,AA,Bf,Wk,Ah5,Aid,As,IL,F4,DJ],[1,Ak1,Ak5,Amv,Aqa,87491220009172958189643924640330752,Asg,Asg,Ak2,Ala,Amg,Aqd,Aqe,Aqf,Ak3,Ak4,Alh,Aqa]⟩,⟨[Agk,GC,AP,An,Ag,Aq,AA,Gs,Ai,Aa4,Ah5,Sn,Aid,As,IL,Br,LW],[1,Ak5,Amv,208714763957664607386484546083124224,Ap3,Ak2,Ala,Alh,Ank,Ak1,Alr,Axb,ApX,Ak3,Ak4,Alr,Aol]⟩,⟨[Agk,Gc,Az,Av,Ag,Au,Aq,Be,Aa4,Te,Agm,Sn,Agn,Ar,NB,Aie,QG],[1,Ak3,24735792320004333209834866515945728,51401889838763071580524808802617088,279760145907463105969938409238216448,35812661267437556651331382677819648,Ak2,ArF,Ak1,9614244378288466033123727306317056,57685466269730796198742363837902336,248877914867130632217947933245229847,AoU,Ak5,Ak4,Ala,ArJ]⟩,⟨[Agk,Bi,Gc,AP,Av,Ag,Au,Aq,Ahl,Be,Te,Agl,Agn,Ar,NB,AhM,Aif],[1,Ak1,Ak3,323429297979101560972412863271652845,618383130051451810081119435532505115,186154476105016138046869962900002715,42748204777343975840288832286283739,Ak2,AmR,Axd,18315193003115084435406394538101193,AnP,AlS,Ak5,Ak4,AmC,Axe]⟩,⟨[Agk,Gc,AP,Aq,Ahi,Aa4,Ah,Tf,Ah5,Sn,Aig,Ar,NB,Aih,AK,N8,AN],[1,Ak3,Axf,Ak2,AmR,Ak1,Axg,Axh,AnP,Axi,AlS,Ak5,Ak4,AmC,121544107437031704580623523805939904,Asf,Axj]⟩,⟨[Agk,Bi,Gc,AP,Av,Ag,Aq,Ahi,Bf,Tf,Aii,Aig,Ar,NB,Aih,DJ,Kj],[1,Ak1,Ak3,225648123001688484737355939953725421,64289805179444378082463536730916379,283935651082429214281926886217930139,Ak2,AmR,Axd,50908917995586109847092035644077001,32593724992471025411685641105975808,AlS,Ak5,Ak4,AmC,140529379754757052075345755604211163,Axe]⟩,⟨[Agk,Gc,AP,Aq,Ahi,Ai,Aa4,Ah,Tf,Ah5,Sn,Aig,Ar,NB,Aih,AK,I2],[1,Ak3,Axf,Ak2,AmR,Axj,Ak1,Axg,Axh,AnP,Axi,AlS,Ak5,Ak4,AmC,53587308144453158699011566406972224,Asf]⟩,⟨[Agk,Gc,AP,Aq,Be,Aa4,AhZ,Agl,Agm,Sn,Agn,Ar,NB,AhM,A6,AhR,QG],[25,ArM,694691767174048822296889975486812160,ArN,348496406628607927598010037943424000,ArK,61963193154149128622998853463955968,1427239100429375214933835002722496000,905771423884797154111224868083793920,5161837764381519662577731857235305791,-1081155565868035588025377599163916928,ArL,ArO,104548921988582378279403011383027200,-112285010160154835176006165507756032,397541290236279803576612427710790144,261372304971455945698507528457568000]⟩,⟨[Agk,Bi,Gc,AP,Ag,Au,Aq,AB,Be,AhZ,Agl,Agn,Ar,NB,Aij,Aik,Aif],[5,Ann,Anp,2385786902861933346612257483778270568,Axk,773092276324848982027722630624656308,Anq,Amq,Axl,-183151930031150844354063945381011930,Axm,Anr,Ano,Ans,624789986956558930433459689037986778,Anl,1155201070928063411795526841026376590]⟩]
theorem AGp:WidePrice73.allOkay73 17 AGo=true:=by decide +kernel
@[reducible] def AGq:List FQ.C:=[⟨[Agk,Gc,AP,Aq,Gs,Aa4,Ah,Ah5,Sn,Aig,Ar,NB,QG,Ail,Aim,N8,AeA],[7,AoW,2891420442535419963613522464539814400,AoX,AwB,Aoj,1696086786336910460453338013673354240,1297151510474116225166333545810790400,2990454212057761631220980801453801889,-531989075691266185659634025478902400,AoV,AoY,AwC,830804792290948517472202556104819200,46634671818316770769413098970597120,483585319060674420448597440437829120,63995645479830475620593354753946624]⟩,⟨[Agk,Gc,Az,Ag,Aq,AB,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aik,N8,D6],[5,Anp,113373044964302375121581272373676544,Axk,Anq,Amq,Axl,Ann,441638056925408086079395743656974848,Axm,1166241250357622729936158422908393331,Anr,Ano,Ans,Anl,719168889941613379504852226087583744,476487697588268878839196747451317248]⟩,⟨[Agk,Gc,Aq,Gs,Aa4,Ah5,Sn,Aig,Ar,NB,QG,Ail,Ain,N8,AK,Aio,FH],[1,Ak3,Ak2,AlJ,Ak1,14068747673156108703676019392870720,84730522647673528962825425904630167,ApX,Ak5,Ak4,AlT,4686211614872027857896276542252480,AnQ,88335462034277955611405875414787520,223543153045816214931761706018213120,Ala,9372423229744055715792553084504960]⟩,⟨[Agk,Gc,AP,Ag,Aq,Gs,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aik,Ab,A6],[1,Ak3,Amv,131077213338967708462665271675941888,Ak2,Alh,AmD,Ak1,Axn,80766037444614783831111333984445440,Ash,AlS,Ak5,Ak4,AmS,-235541006434327831370441288240540160,43170989975336255336339747295770112]⟩,⟨[Agk,Gc,AP,Aq,Gs,Aa4,Te,AhZ,Sn,Agn,Ar,NB,QG,AX,Aip,AK],[1,Ak3,369331174961642173012250835167713792,Ak2,AlJ,Ak1,61292803120023867571436269268828160,AnP,Ash,AlS,Ak5,Ak4,AlT,75275223831779312361170168195779584,AmS,359392904961056615166265374702326784]⟩,⟨[Agk,Gc,AP,Aq,Gs,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aiq,Aip,Ab,A6],[1,Ak3,383313595673397617801984734094665216,Ak2,Alh,AmD,Ak1,Axn,211843250783582492293776605660387328,Ash,AlS,Ak5,Ak4,89257644543534757150904067122731008,AmS,-497695433112263248295771831592423936,174248203314303963799005018971712000]⟩,⟨[Agk,GC,Gc,AP,Ag,Au,Aq,AA,Ahl,Gs,Be,Aa4,Te,Agm,Sn,Air,NB],[211,1239970416269990334572728855374653988,1742894376219584937446368445868885120,14406460407461322901892217870636628992,46124675260133891619917226387741715968,4788191651513933978296310680410395136,2438815471579364557170387150953216982,17243921433333103715193137908009728,865148980150302168962968278164739840,1323589352375452909017242124109124352,5000226442307266545176248024412247552,3516894134041894525278112308071885495,2974423037890299451503196808885967616,3659276116270299931307825644519773696,14680541074107238657423400024620745717,3708946165187572745171813777484977280,352446711495491247540671880018323010]⟩,⟨[Agk,GC,Gc,AP,Ag,Aq,AA,Ahi,Bf,Aa4,Tf,Ais,Ait,Aii,Sn,NB,Aiu],[65,ArS,ArT,5842280908344356700410997635169987712,9256315956318623529897482576850514368,ArU,132204838639423442701677535071615696,88654759061456831413561326475029264,1880138113761339769391264154704772480,ArR,597161118233294312659234276076581072,16989199823144636470402989349741920,1153230807904979886944490848852893488,673624599532967606249364580279597776,3984400699787178425466291379539834071,ArV,956737693215274465782252164338981728]⟩,⟨[Agk,GC,Gc,AP,An,Ag,A3,Ao,Aq,AA,Gs,Be,Aia,AhZ,Agl,Sp,S3,Ns],[1,Ak5,Ak3,108613298356832315483125829376818176,24836354597593004672175738276639744,73625851525598114535897143588719104,12418177298796502336087869138319872,Avv,Ak2,Ala,Alh,AmD,AmE,-36243626289375224470193043946116096,AmD,-15894225277389137384912700773343465,Aw1,Ak4]⟩,⟨[Agk,GC,Gc,AP,An,Ag,Au,Ahp,Aq,AA,AO,Gs,AhZ,Agl,Sr,Yw,Ns],[3,Am4,Am2,Aw7,393095965843330155889465292035954560,504867542366238263355346145045061120,111771576522908107465880853009106560,28132438932042204842358443902684800,Am1,AmE,Axa,Aop,-111771576522908107465880853009106560,55506698658823697781163965203736960,-37096326430633254079189353628030894,Ak1,Am3]⟩,⟨[Agk,GC,Gc,AP,Ag,Au,Ahp,Aq,AA,Ahl,Gs,Be,Aa4,AhZ,Agl,ZF,Ns],[119,699319808228098814285093525069117652,982959387536164016853639076106148480,14095938411568907765662377454095495296,18065053455131673466064223177870560256,1720907179267024292243333690421538560,1759925475419862402732494096730822528,1375445692502106077266711236793520478,175650169774557981950487089887713408,322002698891094138659471244295496064,746479302998478180914937501274814208,2820032922438695350123097227038187008,280157063853529183839524453807708860,-4218937402814625503706959673164229504,1987097247539277252879856456884568704,1703304556767254932312586279180700495,198773263829210703589288880199907290]⟩,⟨[AfX,Bi,JA,IN,AP,Ap,CG,Abf,VT,AhF,Ae,Ad,Aix,Aiy,Nu,Aiz,Ag7],[3,AlZ,Al0,AlU,474376375339692042848,AlV,2546532603063250012832,Axp,Axp,Aqh,2046202195323894440512,Asi,111714762036286866208,-1282620629221262345528,AlW,Asj,2739263766745316579552]⟩,⟨[AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,Bd,VT,Aix,Aiy,Nu,QG,AiA,GX,AiB],[45,19610828103195533932425,2251465323962170268700,961741079265127833900,9644015348557486967700,AxI,6080638661788796537600,10434821556572442196800,5900185587528091088000,AxI,37489617659651817333760,-10691169482931012921600,1607335891426247827950,6784693469388368220480,195245691143929047808,14977396920127716780160,321984059828175425792]⟩,⟨[AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,VT,Kl,Ad,Aix,Aiy,Nu,GX,AiC,AiD],[5,Ask,Asl,Asm,Asn,601954717101575469280,878769487141309730240,AsC,561072226402719721360,40882490698855747920,AxJ,AxK,AxL,Aso,1135771949705058025360,30097735855078773464,27372236475155056936]⟩,⟨[AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,VT,Ad,Aix,AiE,Aiy,Nu,AiA,GX,AiF],[105,45758598907456245842325,5253419089245063960300,2244062518285298279100,22502702479967469591300,AxM,30032263530930339744000,8516965536762839278080,AxM,36481600984921177989120,50364762010391742123840,5031332833688143243360,-24946062126839030150400,3750450413327911598550,793677615103578759488,16445907171855555660640,Ass]⟩,⟨[AfX,Bi,JA,An,Ap,AA,Gs,Kl,AiJ,DV,Nu,AK,QG,I0,Ag7,J8,TC],[1,Alo,Als,Apc,Alp,Al8,Al5,AlM,-245283198809331919360,Alt,Alu,Apb,Aml,AsE,AlM,AlM,AlM]⟩,⟨[AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,Ahm,AiQ,Aho],[3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,Aov,An6,Ax8]⟩,⟨[AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AiS,EP,Aho],[3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,Aov,An6,Ax8]⟩,⟨[AiO,DN,Az,Ao,Ahf,Aq,AA,AB,Ahi,Gs,Ai,Bf,AiT,GV,Ex,AiU,Ar,EP],[129,2756991093893366457180,182555286062652974768015,Ayg,Ayg,27646177332531462640740,827567601555367157760,4722816622769017900352,Aqm,5740883893825327498432,92672489610718834815616,Aqm,56217707229160530606285,46985511765281111114865,84676749642745019235215,-5273588774400636266240,6454200595358221436940,4607696222088577106790]⟩,⟨[AiO,DV,DN,Az,An,Ag,Au,Aq,AB,Ahl,Ai,AiT,GV,Ex,AiV,AiW,EP],[1,Als,Alt,1166098420756942126095,Ax1,797100885211979101824,Al8,Alp,AlL,Al8,Am5,Alo,364228773374272179185,400934823691334973455,766422264803786224640,168617577268853024000,Alu]⟩,⟨[AiO,Bi,Az,An,Ag,AhB,Aq,AA,AO,Gs,Aiv,AhD,Kb,GZ,I7,EQ,Ps],[3,AlZ,Am7,4283902427511303876992,4962649314017881149312,AsH,AlV,Amj,Aou,Ami,3233184854046699393350,Aos,AlU,1344198856644629359340,Al0,AlW,1408314928595637881600]⟩,⟨[AiO,Bi,Az,An,Ag,Ao,Ahf,Aq,AA,AO,Gs,Aiv,AhD,Ka,Kb,Kt,AiX,Ps],[3,AlZ,Am7,2076353638227316602752,AsI,AlM,AlM,AlV,Amj,Aou,Ami,3723751251665363232070,Aos,Al0,AlU,1316742767785150634440,AlW,1530956528000303841280]⟩,⟨[AiO,Az,An,Ao,Ahf,Aq,AA,Gs,A1,Ah,AhD,AF,Kb,Ai3,Ps,OQ,Ai4,Yw],[3,2151596202869763521184,613627087221092375664,AlM,AlM,AlV,Amj,Ami,Aql,74930621530777340256,Aos,1462726551006224227088,AlU,AlW,278427524141174899320,Al0,-185618349427449932880,Alo]⟩,⟨[AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Aiv,Ahq,AhZ,Ai6,Ar,DW,EP],[3075,AyB,AyC,AyD,AyE,Aqw,Aqw,AyF,AyG,Am6,AyH,AyI,AyJ,AyK,AyL,AyM,AyN,AyO]⟩,⟨[AiO,Bi,DV,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Aiv,Ahq,AhZ,Ai7,As,EP],[3075,AyB,AyM,AyC,AyD,AyE,Aqw,Aqw,AyF,AyG,Am6,AyH,AyI,AyJ,AyK,AyL,AyN,AyO]⟩,⟨[AiO,Bi,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,Ai8,Ar,EP],[3093,AnV,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,AnW,An6]⟩,⟨[AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,Ai9,EQ],[3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,An6]⟩,⟨[AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,Aja,Ar,DW,Jf],[3093,AnV,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,AnW,AnX,An6]⟩,⟨[AiO,Bi,DV,AP,An,Aq,AA,AB,Be,Ah,AhZ,Ajc,As,Gd,A6,AhR,DQ],[6,2614777080426071190990,300195376528289369160,1634312528871922869814,15430231849529179750144,1285868713140998262360,137927933592561192960,486683744957876530176,1714231105587962562560,8211067522447799736064,-2400074860335852133050,154729277913310102815,128232143902017044520,Alp,-685843754747889570490,1781157748682611721790,2123701344774795143370]⟩,⟨[AiO,Bi,DV,Av,Ao,Ahf,Aq,AA,Bf,Aiv,Ah,Ah5,Ajb,As,Gd,F4,DJ,Kz],[3,AlZ,Al0,5902471713764948818048,AyP,AyP,AlV,Amj,Am5,2116641460693168666950,Am7,-2258358160514510400000,78247124466858360960,AlU,AlW,Ami,1401242607720529118720,2106051634570728952320]⟩,⟨[AiO,Bi,DV,An,Ao,Ahf,Aq,AA,Bf,Aiv,Ah,Ah5,Ajb,As,Gd,F4,DJ,HX],[3,AlZ,Al0,4426853785323711613536,AyQ,AyQ,AlV,Amj,Am5,641023532251931462438,Am7,-1520549196293891797744,262699365522013011524,AlU,AlW,Ami,663433643499910516464,1582993186532364058960]⟩,⟨[AiO,DN,Az,Au,Aq,Be,AiT,Ah,Te,Agl,Agm,AiY,Ajd,Ar,EP,Aie,QG],[51,AyR,34745986871593518494720,11332302684112949463424,AyS,10663006279041781314560,AyT,50132607416037214141824,5377790595156960025728,5892356160806246020480,17893955249990363632768,68640326061421495566595,-17978595925005665345280,AyU,AyV,AyW,16966162007519912016384]⟩]
theorem AGr:WidePrice73.allOkay73 17 AGq=true:=by decide +kernel
@[reducible] def AGs:List FQ.C:=[⟨[AiO,DN,Az,Au,Aq,Ahl,Be,AiT,Te,Agl,Agm,AiY,Ajd,Ar,EP,Aie,AhM],[10167,217289367841967881939140,14035893449427107058645440,527270807402895081656128,2178904534417421555569020,64058161208856743676096,2339228867539675236275840,4430739762781977633132555,651379300805007528427584,3619797414416730994685632,2463226484100559409074240,10950502672078432768360519,-3071620686202334277364992,508681065527186336041620,363150755736236925928170,10431622626869213514624,159229099636868984280000]⟩,⟨[AiO,Bi,DN,Au,Aq,AB,Be,Aiv,Te,Agl,Ajd,Ar,EP,Aij,Ajh,Kh,Aji],[51,AyT,AyR,30503654684776537313984,AyS,4136811832141950506496,14570964397497681781760,7779923091507715658278,12145298929304300480032,16380163984190538119072,-6254721569637963943680,AyU,AyV,4365304290317172375392,4273418004044145280256,54177786661884613309632,AyW]⟩,⟨[AiO,DN,Az,Aq,Gs,AiT,Ah5,AiY,Ajj,Ar,EP,QG,Ail,Aim,IW,AK,Ajk],[21,448812503657059655820,21553173834341759580160,4500540495993493918260,8999713304336803453440,9151719781491249168465,20190872856415512002560,48030549953690739768005,-8591443860065801831680,1050683817849012792060,750090082665582319710,7296320196984235597824,14174902583847695324160,601597027256781667840,20142388647385668874240,34738545198125168045184,Apa]⟩,⟨[AiO,DN,An,Aq,Gs,AiT,Ah,Ah5,AiY,Ajj,Ar,EP,QG,Ail,IW,AK,Ajl],[1,Alt,2802485215441058237440,Alp,Al5,Alo,1599291160927494901760,AsH,854795170992936017905,AsL,Als,Alu,Aml,AsH,1102398751603313200640,54925277078465481344,Al8]⟩,⟨[AiO,DN,An,Aq,Gs,Be,AiT,Ah,AhZ,Agl,AiY,Ajd,Ar,EP,Aik,Ab,A6],[3,AlU,2089857558546158740480,AlV,Ami,Aqn,AlZ,Am7,AyX,2298008126673179601920,AyY,AyZ,Al0,AlW,AsD,-7150797654883400557696,903038205935043299328]⟩,⟨[AiO,DN,An,Aq,Gs,Be,AiT,Te,AhZ,AiY,Ajd,Ar,EP,QG,AX,Aip,AK],[9,Aqr,1859582285957136611840,Aqq,1174868512046168958720,1788100983684497871360,Aqo,4481471691953978350080,10621854590233228231680,6595881373018992675705,-2138233896586202584320,Aqp,Aqs,444842894609354163456,2341071385792921715200,103445950194420894720,17509837348050485186176]⟩,⟨[AiO,DN,An,Aq,Gs,Be,AiT,AhZ,Agl,AiY,Ajd,Ar,EP,Aiq,Aip,Ab,A6],[3,AlU,976594146345888309760,AlV,Ami,Aqn,AlZ,AyX,3411271538873450032640,AyY,AyZ,Al0,AlW,423623744237464465920,AsD,-8264061067083670988416,2016301618135313730048]⟩,⟨[AiO,DN,Az,Av,Ag,Aq,AB,Be,AiT,Te,Agl,Agm,AiY,Ajd,Ar,EP,Ago],[9,Aqr,20909613523369524449280,12458714141785532539264,11881482175879824368640,Aqq,AsF,2571346658381943843840,Aqo,512295718812578298880,3223458312394351943680,2721030657900825994240,12112998716721440394105,-3172693398530411531520,Aqp,Aqs,AxV]⟩,⟨[AiO,DN,Az,Au,Aq,AB,Be,AiT,Ah,Te,Agm,AiY,Ajd,Ar,EP,Ago,Aip],[261,5578098259737741436620,244327990481346049813120,50092351117082780097024,55935289021633424412660,21170742905667629062656,74569053093076371471360,113742802998534096808065,364676216624702968172544,34052286017333590584448,93109079652076987314048,331290884389658625685685,-88260718858270094587200,13058498878980587558460,9322548170272237402110,5250387171454043928384,374738969911183982688]⟩,⟨[AiO,DV,DN,Az,Au,Aq,AA,AB,Ahl,Be,AiT,AhZ,Agl,Agm,AiY,Ajm,EP],[1137,56887023852110835455820,24299991269432229936540,1109259303107338136030080,20436625864819952084864,243672121140219170717220,15066528522557920581312,92226569669517602468352,11070814893232425484608,324846794508918905605120,495500256740740490692605,-334212605480506432205376,388999323875964512496032,127167410883150362029856,254372547898136051442017,161585128309570047125376,40612020190036528452870]⟩,⟨[AiO,DV,DN,Az,Ao,Ahf,Aq,AA,AB,Ahi,Bf,AiT,Tf,Ait,Aii,AiY,EP,Ajn],[27,Aya,Ayb,25407521049525213951008,Ay0,Ay0,Ayd,346225540189943109120,Aye,274450160976582259200,7714039975145831531520,Ax9,2479863271389749757440,8854911857361724403448,1307233098777007090704,5143656190654378171051,Ayf,3668953953183120279948]⟩,⟨[AiO,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Ahq,AhZ,Agl,Ajo,S3,Gg],[1053,52684288580714784287580,22504741254803991313260,781510915364589842365440,129113729232037095303528,53140055520198167522600,Ay1,Ay1,225669959156245195044180,19816823106486206552616,50296763328041068550976,306700264682698473478432,1463176413002760937288,-435813993914735568781960,Aov,-488095089466362532882115,-458893377614775494018745,37611659859374199174030]⟩,⟨[AiO,DV,DN,Az,AhB,Ao,Ahf,Aq,AA,AB,Bf,Ah8,Ais,Ah5,Ait,Ai4,Yw,Gg],[1275,63791517512261490946500,27249330579178621960500,1118425539346279326516704,61523224136672184614752,380108198376517068566560,35804920424418147757152,273247101542462130751500,26569646509632186472896,81499980773252226413568,367927495775824800585472,172151638976049460404704,913346459595689010368,-540079134751874260990176,227343056269976063806176,-430553206921371450824352,185213376530180042695125,45541183590410355125250]⟩,⟨[AiO,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Ahq,AhZ,Agl,Ajp,Ai5,Gg],[525,26267095446225319801500,11220312591426491395500,389642194270094650752000,81792315976272034398420,24688207772803879434740,Ay2,Ay2,112513512399837347956500,9889138436874896619636,25148381664020534275488,136135708299565311726160,726518584158069254788,-217928024275837346124580,89154344900938088460580,15842947992900568965410,228792994537281229211625,18752252066639557992750]⟩,⟨[Af1,AA,DX,An,Ao,Aq,AB,A2,D5,La,E5,Gh,AK,A5,I1,Df,D3,TJ],[1,Ale,Alj,AlO,AlB,Ali,Alm,Amr,AlO,-3357686474373062221745644931,Alk,All,Anx,Ams,As2,AlO,AlO,AlO]⟩,⟨[Ajq,AA,E5,DO,AP,Ag,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,DM,AG,U1,CT],[885,As7,As8,As9,Ata,Atb,Atc,AAs,AAt,Atd,Ate,Atf,AqG,Atg,Ath,AAu,Ati,7007658254252123018909642509824]⟩,⟨[Ajq,AA,E5,DO,AP,Ag,Bh,AH,Ao,Ar,AB,BS,Ai,DM,EB,ME,Gj,Bm],[123,605666509027475338909104763872,81414334998700966744217626209,56791569574767276139820826006,1869767020406917988051737978608,2954218514833024875004039153344,AAv,221149416953991341638583438720,186013050166672467675593053728,304349901031132308949927284900,19887197852644288929513001248,AAv,1406797011926384309030788689216,1132702876800082721024785023520,5182215411284516680342615664,64704879519247285295240734833,50724983505188718158321214150,1194804839048509594397968109312]⟩,⟨[Ajq,AA,E5,DO,AP,Ag,Bh,Ao,Af,Ar,AB,BS,A2,Bf,DM,Ow,Gj,CT],[295,Atj,Atk,Atl,Atm,Atn,Ato,1991991094091794909892864730784,1545862233935954438638393585664,Atp,Atq,Aoz,Atr,Ats,Att,234127847798467952307207645323,Atu,2335886084750707672969880836608]⟩,⟨[Ajq,DO,AP,Ag,Ao,Af,Ar,AB,Ap,BS,Ai,Bf,D2,BJ,Ey,Dh,As,Gj],[57,26318044437087274308697455954,407528556243022295683115918336,664883241222943928441096805376,277173126199621611609009268576,190971956610188029027636877824,141040198038817411464600449100,7911938521461470825390056064,57636347013310722103322749824,AAw,576724946217357048069098382336,AAw,280674723695659303396902207648,301794281783408815814119077888,450440220085463146667706954240,-29985188069895083429501803947,37728594267690691905856948731,23506699673136235244100074850]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Ar,Ap,BS,Ai,Bf,D2,Bp,BJ,Ey,AT,EZ,Gj],[1,Alj,Alk,6059595765444935962677830432,15630108861967582659190371392,3940716745316671512956415888,Ali,AlN,Alm,Azz,Alm,Ale,2428415524449415678195496752,AqH,6425266566369226806941283632,2003164780940964251912597312,1264652648615854259044363115,All]⟩,⟨[Ajq,AA,AP,An,Ag,A3,AH,Ao,Ar,AB,AO,A2,DM,Abw,D9,EX,Gk,BG],[1,Ale,AoA,24443078342077056085909289222,Anx,As6,80540355227326639035024122,AlB,Ali,Alm,Amx,AlN,11805910407080700025730238548,Alk,5044446144448767208082697627,Alj,All,5506166222292403599463354749]⟩,⟨[Ajq,AA,AP,Ag,Ao,Af,Ar,AB,Ap,Ai,BH,DM,Ac,GO,Abw,Fj,Ajs,BG],[89,438246498401994350917970113696,1363778504886966869648248367616,1306684349325734145216652307456,351308932906116931592060926816,216714124248931162298339123712,220220660095697361760516490700,34231471244850570765239233664,71871158982117363204416228224,981990713691447037940395083776,755101478219272342502923776,1379205914111267804038084331360,-187275911454081573700046354476,58909559470604764554759095387,41093086928083638832878483858,472166119355606892401624268563,36703443349282893626752748450,572168765754295295789261847808]⟩,⟨[Ajq,AP,Ao,Ar,AQ,Bf,AM,D2,Ah,Ac,Do,Gy,Os,XA,AK,C8,AW,J5],[1,15463617441358174946315556224,AlB,Ali,AsR,Amn,Az7,Ale,Az8,8362603335063279748350498804,AqH,Alj,Alk,All,28484116555744530785097615744,Alm,29462311284738506015787091328,Az9]⟩,⟨[Ajq,AP,Ag,Ao,Af,Ar,AB,Bf,A1,D2,Ac,Do,Os,XA,C6,C8,Aju,J5],[97,1420379854166842459881875150848,1438483521117667437026649780736,630369679066238019388169109088,483676460642114203416359952896,240015775609917349334495501100,26580288205336540793459728512,65985482620076487937002283520,1280118362829483865977844300288,477639442078578112798237090208,-204109701247706883695556139148,256760539598713450429772885044,44786847550832729963923740834,40002629268319558222415916850,64204800771333282716984632051,AoB,960184673270673282070778752640,914890153045837278665603268352]⟩,⟨[Ajq,Ao,Af,Ar,Ap,BS,Bf,D2,Ah,Ac,Do,Os,XA,Br,EJ,C6,BE,G7],[21,109443425616330721985370459488,77685099978118349455391157632,AAH,21234443636482897617013644672,8611598755839057793794473088,76522544625502363919241797632,AAI,357300681981923367240749544960,-437529188167403704047659966076,55587333315185386175517841092,AAJ,AAK,67910945869663306125447324544,397673178132189304606917713920,AAL,670479516963458514644856372096,1180021469877411795928340343936]⟩,⟨[Ajq,AP,An,Ag,Ao,Ar,AB,Ap,Bf,D2,Ac,Do,Os,XA,Br,C6,BE,Ev],[3,Apo,115822180182548462542195252736,95434440270628109294616310784,AlR,AlE,Al9,Al2,Amm,AlQ,AqJ,7941047616455055167931120156,AlD,AlF,Amm,AlC,Aoy,App]⟩,⟨[Ajq,AP,An,Ag,Ao,Af,Ar,AB,AO,A2,D2,Ac,GO,Abw,DR,US,BG,G0],[1,AoA,AoB,AqB,Apm,Anc,Ali,Alm,Amx,AlN,Ale,Apn,Alj,Alk,Atx,All,6598548262007648793700228352,4650126541813781483125587047]⟩,⟨[Ajq,AP,Av,Ao,Af,Ar,AB,A2,Ai,Ac,AF,Abw,DR,US,C6,GA,Ba],[1,AoA,Amx,Apm,Anc,Ali,Alm,AlN,Amx,Apn,AoB,Alk,Atx,All,Alj,AAM,-4924117959572970235033372064]⟩,⟨[Ajq,Ao,Af,Ar,AB,AQ,A2,Ac,Abw,US,C6,GA,Dq,Bj,AK,A5,AI,AL],[3,17711589357011355138593601312,Apo,AlE,Al9,AAN,Amw,-12691443563045627800100699172,AlD,AlF,AlC,An7,An8,Ale,53667489582347239317264620544,Am8,AAO,AAO]⟩,⟨[Ajq,AP,An,Ao,Ar,AB,AQ,A2,Ac,Abw,US,C6,GA,Dq,Bj,AK,A5,BT],[3,Apo,App,AlR,AlE,Al9,Aoy,Amw,AqJ,AlD,AlF,AlC,An7,An8,Ale,Aty,Am8,App]⟩,⟨[Ajq,AP,Ag,Ao,Ar,AB,AQ,A2,Ac,Abw,US,C6,GA,Dq,Bj,A5,Ez,AU],[3,Apo,Aty,AlR,AlE,Al9,Aoy,Amw,AqJ,AlD,AlF,AlC,An7,An8,Ale,Am8,App,AAP]⟩,⟨[Ajq,AP,Ao,Af,Ar,AB,AQ,Ac,Abw,US,C6,GA,Dq,Bj,AK,AN,Ci],[3,Atw,11332816966575218586809071392,AlO,AlE,Al9,An9,AAD,AlD,AlF,AlC,An7,An8,Ale,AAQ,AAR,Al2]⟩]
theorem AGt:WidePrice73.allOkay73 17 AGs=true:=by decide +kernel
@[reducible] def AGu:List FQ.C:=[⟨[Ajq,AP,Ag,AH,Ao,Ar,AB,Ai,AM,Abw,US,C6,GA,Dq,Bj,AK,F2,Jh],[3,AAN,AAS,241621065681979917105072366,AlR,AlE,Al9,7790378854105997187008364180,18938013517828473744948507756,AlD,AlF,AlC,An7,An8,Ale,65538856172125171070719503486,AAS,Al2]⟩,⟨[Ajq,AP,An,Ag,Ao,Ar,AB,A2,Ac,Abw,US,C6,GA,Dq,Bj,A5,BE,Ev],[3,Apo,AAP,Aty,AlR,AlE,Al9,Amw,AqJ,AlD,AlF,AlC,An7,An8,Ale,Am8,Aoy,App]⟩,⟨[Ajq,AA,AP,Bh,AH,Ao,Ar,AB,Ap,Bf,DM,Ah,Aj,BO,QY,As,Pd,Gj],[9,AzS,424213506699330415825806632448,45353233179673336475386341248,57911090091274231271097626368,AzV,AzW,As3,AzX,Aoy,64328428556691326961014170720,AzU,208154711364138549728787534976,-78148609447745778155061397376,42982716755856936211071028453,AzT,AzY,AzZ]⟩,⟨[Ajq,AA,DO,AP,Ag,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,DM,BO,Dh,As,Gj],[885,As7,As9,Ata,Atb,Atc,AAs,AAt,Atd,Ate,Atf,AqG,Atg,Ath,-7007658254252123018909642509824,AAu,As8,Ati]⟩,⟨[Ajq,AA,E5,DO,AP,An,Ag,Bh,Ao,Ar,AB,Ap,AO,DM,B1,BO,Di,Gk],[5,Ant,Anu,Anv,AAT,AAU,AAQ,AAU,AAV,Ana,Amn,Aox,AAW,Apq,Anb,Apr,Aps,Anw]⟩,⟨[Ajq,AA,AP,Ag,Ao,Af,Ar,AB,Ap,Bf,B1,BO,AS,Dj,As,Pd,YU],[3,AlQ,41573722328706138315692814736,19724471356909262556477855968,17327432999689665063190392164,3997850069536115562321464164,AlE,Al9,Al2,Amm,4396339633775890998293085296,AAX,10533302525117705123920064244,-779029593483095073034924575,AlC,AlD,AlF]⟩,⟨[Ajq,AA,E5,AP,Ag,Ao,Af,Ar,AB,Bf,DM,BO,Dk,At,Ge,AZ,Fa],[5,Ant,Anu,Atz,An9,AtA,Anb,Ana,Amn,An9,Apq,Apr,Aps,Anv,Anw,37113274048123446700004661888,AAY]⟩,⟨[Ajq,AA,E5,AP,Bh,Ao,Ar,AB,A2,Bf,DM,B1,BO,Dk,At,Ge,AK,AI],[5,Ant,Anu,AAT,218564001444581741725461248,AAV,Ana,Amn,Aox,AAZ,Apq,Anb,Apr,Aps,Anv,Anw,64333472270794857228871144704,AqG]⟩,⟨[Ajq,E5,Ao,Ar,AB,A2,D2,Ah,BO,Do,Dk,At,Ge,ET,AK,AN,CJ,AU],[1,Alj,AlB,Ali,Alm,AlN,Ale,9200264709810372953615680000,AlO,AA0,AtB,Alk,All,Anb,26255146076851490331220318720,Amx,AlO,15996178013783824036141993984]⟩,⟨[Ajq,AA,E5,AP,Ag,Ao,Af,Ar,AB,A2,DM,BO,Dk,At,Ge,AK,A5,DI],[5,Ant,Anu,Atz,An9,AtA,Anb,Ana,Amn,27329480223393701399729213440,Apq,Apr,Aps,Anv,Anw,An9,AzL,An9]⟩,⟨[Ajq,AA,E5,AP,An,Ag,Ao,Af,Ar,AB,A2,Ai,BO,Dk,At,Ge,ET,E7],[3,AlQ,AlC,42144413077747336854215661488,AA1,AA1,21551571448664132958932251840,17014667786062365454649494432,AlE,Al9,Al2,AAR,AAX,3531209447892084373982547911,AlD,AlF,34481912331001435576139779888,15328131723133371558184770672]⟩,⟨[Ajq,AA,E5,AP,Ag,Ao,Af,Ar,AB,A2,Bf,DM,BO,Dk,At,Ge,AK,DJ],[5,Ant,Anu,Atz,An9,AtA,Anb,Ana,Amn,Aox,AAZ,Apq,Apr,Aps,Anv,Anw,Aoz,Aoz]⟩,⟨[Ajq,E5,AP,An,Ao,Ar,AB,A2,Bf,D2,Ah,BO,Do,Dk,At,Ge,Br,EU],[1,Alj,23285324702192104672113999616,AAa,AlB,Ali,Alm,AlN,AqE,Ale,AAb,AlO,AA0,AtB,Alk,All,9765734678632836741632633088,Anb]⟩,⟨[Ajq,DO,AP,Av,Ao,Ar,Bf,D2,Ah,BQ,AS,Bl,Do,Dl,As,Gj,Dy,A5],[3,AlD,84962411902452721290043186304,60529455792917798577382172800,AlR,AlE,Apd,AlQ,74493592430074335704565177216,226629602865565824013707392,21392766236443971350643382912,14561735459390804025891922816,AtC,AtD,AlC,AlF,Al9,19110619138374306095898124416]⟩,⟨[Ajq,DO,AP,An,Ag,Bh,Ao,Ar,BS,Bf,D2,BQ,BO,Do,Dl,As,Gj,C8],[3,AlD,15232131132868627459108718080,60701844445645597535896069792,97962350227352263772832220864,3730085659642615413760593088,AlR,AlE,AzN,8403882132633326081675775296,AlQ,26474210487853122510476022272,71552384013043705380392858112,53091835642222753130151052288,-13503565128659657042144518665,AlC,AlF,AzO]⟩,⟨[Ajq,AA,DO,AP,Ag,Bh,Ao,Ar,Ap,Bf,BO,AS,Dl,As,Gj,Ce,Dc,Ajx],[15,Apg,Api,855394596246275803812847494208,117222665693015389829834220032,264352221640528536177230604128,Apj,Apk,Aqz,AAW,-76640658615666857790923853360,89987383915031289160811833472,As1,Aph,Apl,211614813629366731922213488048,AsS,413929472804498925320704506000]⟩,⟨[Ajq,DO,AP,Ao,Ar,A2,D2,Ah,BO,Do,Dl,As,Gj,A5,Ce,Dc,IY,AeB],[21,AAJ,1259299667287119386095355007488,31758325638212372529979301856,AAH,114783816938253545878862696448,AAI,744563626519899128981555973120,599498640824662665958555205632,1310184648622160158795996387328,-246089491569150260310206958655,AAL,AAK,93549373301770648261849051776,388242020371486094121743642112,21125662045317657183681156352,195296413341640042205845907968,33639725334796256573567839616]⟩,⟨[Ajq,DO,Ao,Ar,Ap,Bf,D2,BO,AS,Do,Dl,As,Gj,Dc,IY,AK,Eu,Fi],[249,114968299383065461453783623378,376563003995946702855468864864,616122970380097113240096698700,251779831689725786030304643968,907338743416670886471009886208,1226105371933669588523309643936,1376059449859527576157481220096,987371474956460561029366679040,4070483393825525242450324727808,-580830456978194867736851471595,164814385485175127799269828667,102687161730016185540016116450,16781212803164970440944892928,3815515142886008433060829702656,3971572642636290827335687078912,68546531070047458673101823616,2115586065244548758219042177024]⟩,⟨[Ajq,DO,Ao,Ar,A2,D2,BO,Do,Dl,As,Gj,A5,Ce,Cl,IY,AK,Eu,FH],[1,Alk,AlB,Ali,Amr,Ale,1947379637530813688175026240,9189395797577571513439860864,AtB,Alj,All,Ams,1450577014455911853088130752,AqD,9978017697976470541890450112,AAY,Alm,2901154028911823706176261504]⟩,⟨[Ajq,DO,AP,Ag,Ao,Ar,A2,Bf,D2,BO,AS,Do,Dl,As,Gj,Dc,Ab,Br],[1,Alk,AoA,12724065892503276443009747072,AlB,Ali,AlN,AqE,Ale,AA2,10908380440637669731741587968,AtE,AmF,Alj,All,AmU,-23871998243051477744246419328,5008496206451636862601383040]⟩,⟨[Ajq,DO,AP,Bh,Ao,Ar,A2,D2,BQ,BO,Do,Dl,As,Gj,A5,Ct,AK,AI],[1,Alk,16020305735631644758168177280,Azg,AlB,Ali,Amr,Ale,7504570876470991483440906624,AsQ,AtE,AmF,Alj,All,Ams,AmU,39556172098966176519976224000,AzH]⟩,⟨[Ajq,DO,AP,Ao,Ar,A2,Bf,D2,BO,AS,Do,Dl,As,Gj,E7,Ct,Ab,Br],[1,Alk,40771485772500562657348127488,AlB,Ali,AlN,AqE,Ale,AA2,23632446333140946174751335040,AtE,AmF,Alj,All,8623304580198963207869521792,AmU,-49320130028058030630265913472,17732562098954913305611130112]⟩,⟨[Ajq,DO,Az,Av,Ag,Ao,Ar,Ap,AO,Bf,D2,AS,Bl,Do,Dl,As,Gj,Db],[3,AlD,31909285498220205911453234176,89537066500552893494957495552,99648499888994811613907474304,AlR,AlE,Al2,14341950362703032121544042368,Apf,AlQ,22525914250771800470711919872,14335105856525238201878215424,AtC,AtD,AlC,AlF,Al9]⟩,⟨[Ajq,DO,Az,Av,Ag,Ao,Ar,A2,D2,BO,AS,Bl,Do,Dl,As,Gj,A5,Db],[3,AlD,25758143529763736058742896256,114141634374378772905798847232,93497357920538341761197136384,AlR,AlE,Amw,AlQ,Apf,31752627203456505249777426752,11259534872297003275523046464,AtC,AtD,AlC,AlF,Am8,Al9]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Ar,AB,BS,A2,Bf,D2,BQ,AS,Bl,Do,DT,Gj],[195,AzB,AzC,2477499107723151367367884562176,2156256166591382926561432084224,AzD,AzE,42413869434391186108193920128,37550976155542921977040472832,AzF,579115168058580203525732225280,AzA,180521397301012427182897250816,1044608442187275052613963860224,146241273190812594440630608128,895333625449809775763446064128,398550041245127236921323900489,AzG]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Ar,AB,A2,Ai,Bf,D2,BQ,EB,AS,Do,Gj,DU],[1725,1141786405469586728729881343175,796467134280272775131633535450,25329534447998173383765016513280,4232253722752816697211561918720,2608719605996016314962585509600,4268321782753684820639224117500,694509230817156782616838620288,1641281105696968586410176031104,5697006901108124548780322127360,3309753541286980415330628015360,8494103480263373655432566810400,1103251180428993471776876005120,4290698518445750148283413504,11980392360460948126254896432640,4720243279624029749372415441920,711386963792280803439870686250,2904178541139439054654598735415]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Af,Ar,AB,A2,Bf,B1,BO,AS,Dp,Ba,Gi],[3,AlC,AlD,AtF,AtG,AtH,AtI,AlE,Al9,Al2,Amx,AtJ,AtK,AtL,-18927178377295417761286380592,-14772353878718910705100116192,AlF]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Af,Ar,AB,A2,Bf,B1,BO,AS,Dq,Bj,Gi],[3,AlC,AlD,AtF,AtG,AtH,AtI,AlE,Al9,Al2,Amx,AtJ,AtK,AtL,-14003060417722447526253008528,Ale,AlF]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Af,Ar,AB,A2,Bf,B1,BO,AS,E2,DS,Gi],[3,AlC,AlD,AtF,AtG,AtH,AtI,AlE,Al9,Al2,Amx,AtJ,AtK,AtL,4154824498576507056186264400,AlQ,AlF]⟩,⟨[Af2,AA,E5,An,Ar,AB,Ok,D5,MD,La,Gh,AK,P6,I1,Df,D3,TJ],[1,Alv,AlG,Apu,Alq,Alf,Amt,Al3,Alf,-4625401614256365284984047692369012899451460815,AlH,Apv,Aoa,AoE,Al3,Al3,Al3]⟩,⟨[AjB,AA,Pd,AP,Ag,A3,Ao,As,BS,Ok,Bf,Ajy,Bp,Vn,MD,YC,U1,GI],[1375,ABT,ABU,92283318424435709003439969051774084328806101339700,185338183959499735284065525221029749500893202855850,50391053289371668598179002630130968965764966025400,ACr,ABV,ACs,43094431476055473740363788891542199171390458088275,ACs,53682981634009919234093947578232991725663636132600,ACr,301154498494556500499715449332959067612106003550,886939183727026203057634523528728219274709426201,2540777636403274254171949275440250024355331918799,ABX,62857838842865405328290053146885504532671922165550]⟩,⟨[AjB,AA,Pd,AP,Ag,Bh,Ao,Af,As,AB,BS,Bf,Ajy,MD,YC,AG,U1,AjC],[1475,AqR,AqS,AqT,AqU,AqV,AqW,AqW,AqX,AqY,Apx,AqZ,Aq0,Aq1,Aq2,ACt,Aq3,ACu]⟩]
theorem AGv:WidePrice73.allOkay73 17 AGu=true:=by decide +kernel
@[reducible] def AGw:List FQ.C:=[⟨[AjB,AA,Pd,AP,Ag,Bh,Ao,Af,As,AB,BS,Bf,Ajy,MD,YC,Ow,Gj,AjC],[1475,AqR,AqS,AqT,AqU,AqV,AqW,AqW,AqX,AqY,Apx,AqZ,Aq0,Aq1,Aq2,ACt,Aq3,ACu]⟩,⟨[AjB,AP,Ag,Bh,Ao,Af,As,AB,BS,Ai,AjD,GW,Ey,MD,YC,Dh,At,Gj],[4425,85043143520357089595641335368320864600308732256900,175750088750633493917477799112881258671130865091800,ACH,ACI,ACI,At1,3141053880877503249938397901128439410262787110400,ACH,At2,At3,81055534722206381164979558471006558226534516207900,214995161676250081879656060225206587514981830284700,At4,At5,-13043920352026581546629159025008656715122192405375,At6,At7]⟩,⟨[AjB,Pd,AP,Ag,Ao,As,BS,Ai,Bf,AjD,Bp,GW,Ey,AT,MD,YC,EZ,Gj],[25,Anz,481186381289945770680167065030492901700671309400,1436252862735372392172244882830076619869417610800,ACJ,AmK,AmL,1452083972431368381276973697219859234962303456400,AmL,AmJ,ACJ,ACK,1064010096828067114614850816082309044760996450450,319766378102854351696844997742828201104767196200,AoD,Ama,149020382038800468039790349798461017012796167700,AmV]⟩,⟨[AjB,AA,AP,Ag,AH,As,AB,Ai,AaQ,Ajy,Ac,MD,YC,AjG,D8,Ge,AaN],[13275,ACv,ACx,ACy,ACz,ACA,ACB,ACC,Aq4,ACD,-156527044224318978559549908300103880581466308864500,ACE,ACF,ACw,318316324560592387403726184527289092792713594003375,ACG,356494158898338318320080377807603461371712667178300]⟩,⟨[AjB,AP,Ag,As,Ok,Ai,AM,AjD,Ac,YC,AjH,XA,Jp,Aav,AW,DJ,F2],[1,57123884185774541463487209217922584909240712384,8665650446235134498918890493157139914374450856,Alq,AtZ,130510967526261588116997955571553326221416365512,153599392814395172283851312628093052678066802048,Alv,39408683162288486538342158198057090585233844836,Alf,ACZ,AlH,AlG,Alf,328982289622362511840945637931603912270640072440,Al6,Apt]⟩,⟨[AjB,An,As,BS,Bf,AjD,Ah,Ac,MD,AjH,XA,Br,EJ,P6,Jp,BE,G7],[1,81022758476301145585493685458849250887243494544,Alq,Alf,AoF,Alv,AqP,-129305039668205076584174821823914060563093616108,Alf,ACZ,AlH,19361119632418245083692982629598123132830712752,128827563468977339620209095815786677040632434384,Ama,AlG,184418037406137310902393800941694516807393633480,352541775677085517083699627437820400766915580784]⟩,⟨[AjB,AP,An,Ag,As,AB,Bf,AjD,Ac,MD,AjH,AjI,XA,Br,P6,BE,Ev],[1,Al3,At0,AqP,Alq,Alf,AoF,Alv,ACW,Alf,At9,AlG,AlH,AoF,Ama,Ane,Al3]⟩,⟨[AjB,Ao,Af,As,AB,AQ,Ok,Ah,Ac,MD,US,Jp,AjK,AjL,Oj,AK,P6,AL],[3,ADg,ADg,Ang,Amk,252115966808435752834818293904168746869249354608,AB2,43351039849690668910943024807103047665563130056,-86776973594639049880161356550827378136349302492,Amk,Anh,Anf,Alq,Aq9,Alv,152459112164524813490674451899800862789031369448,AB5,154210890801328011634009555550716791641952104856]⟩,⟨[AjB,AP,As,AB,AQ,Ok,Al,Ac,MD,US,Jp,AjK,AjL,Oj,AK,P6,BT],[3,Ara,Ang,Amk,73747304754851736299628257224044306582034535064,36873652377425868149814128612022153291017267532,122938736577765345173656771308317568299020332144,ADh,Amk,Anh,Anf,Alq,Aq9,Alv,ACb,65667764675950289826777995253054227068767731088,Ara]⟩,⟨[AjB,AP,An,Ag,As,AB,Ai,Ac,MD,US,Jp,AjK,AjL,Oj,P6,BE,Ev],[3,Ara,343782549162638431548122280970087091825337914040,220843812584873086374465509661769523526317581896,Ang,Amk,ADk,ADh,Amk,Anh,Anf,Alq,Aq9,Alv,AmN,ADk,Ara]⟩,⟨[AjB,AA,Pd,AP,Ag,Ao,As,AB,Bf,Ajy,B1,Vn,Aj,AjQ,MD,YC,QZ,Gj],[9625,Aua,Aub,Auc,Aud,Aue,Auf,Aug,Auh,Aui,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Auq]⟩,⟨[AjB,AA,AP,Ag,Ao,As,AB,Bf,Ajy,B1,Vn,Aj,AjQ,MD,YC,Dh,At,Gj],[9625,Aua,Auc,Aud,Aue,Auf,Aug,Auh,Aui,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Aub,Auq]⟩,⟨[AjB,AA,Pd,AP,Ag,Ao,As,AB,Bf,Ajy,B1,Vn,Aj,AjQ,MD,YC,Di,Gk],[9625,Aua,Aub,Auc,Aud,Aue,Auf,Aug,Auh,Aui,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Auq]⟩,⟨[AjB,AA,AP,Ag,Ao,Af,As,AB,BS,Bf,B1,AjQ,AS,MD,YC,Dj,At,YU],[100,3406978034487209786422670519463736360211196080000,6401682980190527775241559895436166621020943012200,2067920174435058252777659235473692603811261083600,1168049446604137428244134993974417522763964951050,176931221904006653494532990313052755644979310650,1635349456553860697482881849342593452901374118400,187699689925233428709942870319978660963988930000,61588806084242968179481405968674302209104986000,2185400459251300905258722539248465276456165191200,495559112350065387374801001830682383559492820200,-2619370765517123324454042135110473357806553025400,1743594956636756235019491715793487044123441709650,210896346278110501320139120767276864802759964592,ABQ,-148815226249353090667781913729850455405858676875,287591972412398726300219911716115770839917688700,272558242758976782913813641557098908816895686400]⟩,⟨[AjB,AA,Pd,AP,An,Ao,As,AB,Bf,AjD,B1,AjQ,MD,Ge,AK,PE,ET,AN],[1,17055708362059344043970700526349677368346167832,AlG,24924327287922919829282140974248278872980329176,12028956362622861078406702606956302452482662424,14475311248316126989739443914574776823595390812,Alq,Alf,10449016039606792839542697059673502049384938364,17014071982812753820256004668287686233765792968,7237655624158063494869721957287388411797695406,-17686671663764856334412419016960890461182633770,Alf,AlH,99776979436257675796895261175887410439215096380,Ama,37426326074167377983806560100819565783117383602,53411040524401596423776162759121501330697116348]⟩,⟨[AjB,AA,Pd,AP,Ag,Ao,Af,As,AB,Bf,Ajy,AjQ,MD,YC,Dk,Ge,AK,DJ],[25,AmJ,Anz,1739707724656209032698960575808880826697385204600,79729591442987555425187787406201215139751808280,ADl,ADl,AmK,AmL,Aq7,697437982654702494007796686317394817649376683860,-1003561682706632078117408876936315748276326598280,AoD,Ama,93565815185418444959516400252048914457793459005,AmV,Apx,457211567893806851802728242124199429162285300480]⟩,⟨[AjB,AA,Pd,AP,Ag,Ao,As,AB,Ay,Bf,Ajy,B1,AjQ,YC,Dk,Ge,AK,Ot],[5,AmG,AmH,274326940736284111081636945274519657497371180288,89560522483555206543192727368496750870056222288,147229208389915390916310339774513015684211721264,Amy,Al6,580723993846687278007519237530942295977953509872,127097732346368720165326605500006641813159459024,139487596530940498801559337263478963529875336772,ADm,-200712336541326415623481775387263149655265319656,Al6,18713163037083688991903280050409782891558691801,AmI,184766418252728904538444217906022906627314958000,263620432847638126650173900959096081003449955740]⟩,⟨[AjB,Pd,AP,An,As,AB,Bf,AjD,Ah,AjQ,MD,AjH,Dk,Ge,Br,P6,EU],[1,AlG,113296318171274379413132873817324538597018712008,At0,Alq,Alf,AoF,Alv,AqP,Al3,Alf,26370225382889036925247631217374653102440004604,AtY,AlH,25880299801222343202783972247385927538772104360,Ama,ADm]⟩,⟨[AjB,Ag,Bh,As,AB,Bf,AjD,AjS,AS,GB,MD,YC,AjH,Dl,At,Gj,Mh],[141375,15997871152554409993753799007274607880796438442919000,2661300261556492490815267486979619094299782576123000,2311975294203020561066424214508091494039317659888000,52988421533514018219452161730981152102850244418800,2091465933600249195199614293622177869312865941305000,4816615196256292835555050446891857279248578458100000,1085183415552441832200008245413762363565697373599000,ADn,3627823909439502029148878383212474419246229780891500,82555612966762789965607267596824245915061778827076,269875998266634466136816303006258880770899744917924,12760217618791614152134234241327854362671579850388500,-3506043678931505492123317559576772014190062387273625,406583150998028699306935900188658671024933632399625,385329215700503426844404035751348582339886276648000,299443189699883237882971408872101974583111279326200]⟩,⟨[AjB,AA,AP,Ag,Bh,As,Bf,AjQ,AS,MD,Dl,At,Gj,P6,Ce,Dc,Ajx],[5,AmG,1226182461185245082537596345623858135489196253656,162806634590923426718903651010270878037934277704,378457541567290668770796053096232102590713814076,Amy,ABN,-130968538275856166222702106755523667890327651270,105951608077248785274436113087714547204552886144,Al6,AnA,AmH,AmI,AnB,294436902251630448588674004230968457729920943366,ABO,583804014002372827409130226231113512419798269370]⟩,⟨[AjB,AP,As,Ok,AjD,Ah,AjQ,MD,AjH,Dl,At,Gj,P6,Ce,Dc,IY,AK],[1,AqK,Alq,Amt,Alv,11371005302734928288893507584511266166676278312,33174209605539216686276407963532257783741965724,Alf,84666054176548801997406953434636619121503031156,Amb,AlG,AlH,Aoa,20709784805065396841805194149099609625087269924,AmW,61342948981656784310624442697688271601462834060,127805612669761794327023338480199199969114538056]⟩,⟨[AjB,AP,Ag,As,Bf,AjD,AjQ,AS,MD,AjH,Dl,At,Gj,P6,Dc,Ab,Br],[3,AB6,157585319305057759702720547898520898976753478768,Ang,Ane,Apw,ADo,123472303396852974836040025144987100476724643832,Amk,Aur,Aus,Anf,Anh,AmN,AqO,-299506692752518518356891786461791860769964560728,66348419211078433372552815927064515567483931448]⟩,⟨[AjB,AP,As,Ok,Bf,AjD,AjS,AjQ,MD,AjH,Dl,At,Gj,P6,Ct,AK,AI],[3,259208598464582975106096180854465982393216164836,Ang,63008312871110108231919667196803364707628545398,23556471863465621669815231379585048488599258804,Apw,99129426099847946951433654015791494714326409316,236438532034656759651072089224491491178415881744,Amk,Aur,Aus,Anf,Anh,91802425169634529908883533837835438485379008954,AqO,468759930856867465244762589701142238870701365100,181928196602062787587326919027716504739151713284]⟩,⟨[AjB,AP,As,Bf,AjD,AjQ,AS,MD,AjH,Dl,At,Gj,P6,E7,Ct,Ab,Br],[3,523935565568860603329316364894107497157193182088,Ang,Ane,Apw,ADo,281057622701910734538760573043507999453478122600,Amk,Aur,Aus,Anf,Anh,AmN,82798770502214840635893265011925010024825303968,AqO,-614677331362634037762332882258833658723471518264,223933738516136193075273363825585414544237410216]⟩,⟨[AjB,AP,Av,As,Bf,AjD,Ah,AjS,AS,GB,MD,YC,AjH,Dl,At,Gj,Db],[75,ADp,Aut,AnD,AmX,Apy,Auu,ADq,Auv,Auw,AnC,AmN,Aux,ADr,AnF,AnG,AnE]⟩,⟨[AjB,AP,Av,Bh,As,Bf,AjD,Ah,AjS,GB,MD,YC,AjH,Dl,At,Gj,Db],[75,ADp,5314491097980583359580405594728712017814026178260,1036688758291665143265564760846423761857460777060,AnD,AmX,Apy,14113687101479361876830127145145648020656213512460,580302414231534777958088543066774702433494161820,2303990892215927584257769689421395790171002030720,AnC,AmN,Aux,ADr,AnF,AnG,AnE]⟩,⟨[AjB,Pd,Ag,Bh,As,AB,Bf,AjD,AjS,Vn,GB,MD,YC,AjH,DT,Gj,Mh],[5121375,14728663377135485269057887503651224058852834529659625,633621054404750458243647126568601742839672647994218000,91577118550698039503948759186956252657925425268008000,83752378230585283295713940311769245448527748756208000,1270516977061993443805363028186881107197844383241600,79154597464144944543444010946054820666513044182448000,174484121313719340199404042316185928017766143242100000,39733215712175945267070062722728895632096819071065500,ADn,132561270671978303940146462034887499846424007390004000,2999353088593504746524743698500016353177885027305692,9767645623911817074671008831277984339528153513239308,465123697610495243808417955726476498696273320042812500,125564405241984210135063952102904263269626541328975625,13958729705097547215952323385294874241421291459368000,10306413775663029649236516392964877285629602447451900]⟩,⟨[AjB,Pd,AP,Av,Ag,As,Ok,AjD,AjQ,AS,MD,YC,AjH,DT,Gj,Ce,Dc],[15,AtU,1047756661961422450693332044233381282387426001320,1150063259036412300625872057681425580536423632160,783994569357591767439647040744551708514772515280,AtV,491715103331542703683212571330904687202637168020,AtT,190898399174804328741023905964542508748815315560,613429489816567843106244426976882716014628340600,11965847808454867050692365261855342232308507968,25427426592966592482721276181442602243655579432,656561322831664186854859874542666570807917126740,241248789188292773878591121896145135468303152545,AtW,3932027167697031073955698748052786368994878560,AtS]⟩,⟨[AjB,Pd,AP,As,AB,Ok,AjD,AjS,AS,GB,MD,YC,AjH,DT,Gj,AX,Ct],[840,2415772568264149300921847258415372475055308585080,92076365296083194905152097775871549958698443869430,13736935435052429858856207534477785004371542594560,963125367412836321151940235842118867906142017330,27536045786566391406259903994530662483347681409120,28618615489692562205950432363495385425774047072000,1884829998444609021198706141637610037913078128450,33263280984384362643069774892440679008577385458770,809149392586888084934440603030674496838960181930,670087477273472554838772454663899165009276446208,1423935889206129179032391466160785725644712448192,11084090947564225899820413351932824821079571968640,8694305357480213731441401646973533246694266455870,2289489239175404976476034589079630834061923765760,4835784849972549447716712025580264252766787315260,565448999533382706359611842491283011373923438535]⟩,⟨[AjB,Pd,Az,Av,Ag,As,GY,Bf,AjD,AS,GB,MD,YC,AjH,DT,Gj,Db],[75,AnF,6176387651886409881591009432844788820871025409600,Aut,Auu,AnD,704218484402939190608700868353900345443021708400,AmX,Apy,Auv,Auw,AnC,AmN,9207534513551767792874386056291592578092159564900,ADs,AnG,AnE]⟩,⟨[AjB,Pd,Az,Av,Ag,As,Bf,AjD,AjS,AS,GB,MD,YC,AjH,DT,Gj,Db],[75,AnF,6411127146687389611793909722296088936018699312400,Aut,Auu,AnD,AmX,Apy,ADq,Auv,Auw,AnC,AmN,Aux,ADs,AnG,AnE]⟩,⟨[AjB,Pd,AP,Ag,As,AB,BS,Bf,AjD,AjS,Vn,AS,GB,MD,YC,Gj,DU],[173200,498109296218274593951980887092312515094737436828400,9769041911997840581029037914642114761972445842537000,10833527080725936737323970625744666669896440678895500,2832425258751286728040351363061371860425179973068800,158528765965370199729486097226131818211763921725025,209603811367900655297780380751404678246773656922325,3869960392430109520421729262717555773165092889644600,5900885955731847350084065339711191375885791610560000,1220118860354069621707982960655383698306106410907425,21211699251714088128405456184803478585753694621550,2350475689920096524832774462486407572914358956599375,426965266349202660251798806577511614417079393551025,344909240472041863683211719231512190396056711836656,86858434616371255729271127300434741819741950675344,472070876458547788006725227176895310070863328844800,1258105592305030490535333244851931978812764682219750]⟩]
theorem AGx:WidePrice73.allOkay73 17 AGw=true:=by decide +kernel
@[reducible] def AGy:List FQ.C:=[⟨[AjB,Pd,AP,Ag,Ao,Af,As,AB,Bf,B1,Aj,AjQ,AS,MD,YC,AjT,LC,Gi],[75,AnF,4903959022191768943262235232913807019313172314400,421714465464902943228892714401790812626940912200,857988323588712916949875641309389591663810454850,227660020034996607280582652283718670105843856050,AnD,AnE,AmX,315164151776858154834646494512835460778983299400,923832091263644522692221089530114533136574790000,-1954214496215333833778688398949184418121107192800,1551546212696614131389978062207232166668984450050,AnC,AmN,-2534606370020390020693316484830461069690781907500,-2555233525865407339817002889597802270158397060000,AnG]⟩,⟨[AjB,Pd,AP,Ag,Bh,Ao,Af,As,AB,Bf,Aj,AjQ,AS,MD,YC,AjL,Oj,Gi],[75,AnF,AC0,169583144043416419361175518791522444003754272680,283647736599172339351181845061551914701084969460,ADt,ADt,AnD,AnE,AmX,1018381336796701969142615037883965171370269779820,-1922698081037648018295223749497900872043208862860,1614579043051985762356907361109799258824781109930,AnC,AmN,-1619829031043215943120719556061959887482186227620,AmJ,AnG]⟩,⟨[AjB,Pd,AP,Ag,Ao,Af,As,AB,Bf,B1,Vn,Aj,AjQ,AS,MD,YC,DS,Gi],[475,1366061868958893949926044580651549911489609021325,31017840400719335913050906545745006761397114857950,3663712049284552267603092807346031595811835117600,5598255724293819783034580752939285644262800262300,1525042988796548366575891963691827752556392203400,7767909918630838313043688784377318901281527062400,1165555915784497298013447548080494494651342463750,10405404768457700082927355747151019503727922841200,2036606367748635708229344394623728945853204029450,6188146753505195737105921430202360140284545750,5407452727335209615891475864526222899811247891250,-12442011136206335791156700141774748449581126870650,9448294823253238648202276973244548380330623721150,995817023937659893363039139071570842078436667892,188303332107352991861726173299530732993759433108,16183145663814246485507684967452747711003181380000,1294651653105139718840614797396219816880254510400]⟩,⟨[AjZ,Ac,Az,Af,Au,Cj,AA,Ao,An,Av,AB,Be,A2,Qf,O7,W1,Abm,MJ],[3,Arp,Amo,Amp,Aod,Arq,Alg,Amp,Aoc,Aoe,AlA,Al4,AlI,319425229727377340669172,Alb,Alc,Ald,Arj]⟩,⟨[AjZ,Ac,Az,Af,Au,Cj,AA,Ao,An,Av,AB,Be,A2,Yd,Qi,MJ,Abr,Yb],[3,Arp,Amo,Amp,Aod,Arq,Alg,Amp,Aoc,Aoe,AlA,Al4,AlI,Alc,458500145828009334754782,Arj,Alb,Ald]⟩,⟨[AjZ,Ac,Az,Af,Au,Ql,AA,Ao,An,Av,AB,Be,A2,MJ,Cj,Abr,Abm,Z9],[3,Arp,Amo,Amp,Aod,270724460393972082594642,Alg,Amp,Aoc,Aoe,AlA,Al4,AlI,Arj,Arq,Alb,Ald,Alc]⟩,⟨[AjZ,Ac,Az,Af,Au,Cj,Av,Ao,An,PC,AB,Be,A2,UO,O7,Ar,Abm,Ob],[3,Arp,Amo,Amp,Aod,Arq,Aoe,Amp,Aoc,Alg,AlA,Al4,AlI,Alc,Alb,21822737863227747593868,165952947570809504566272,2272194665236921512421971]⟩,⟨[AjZ,Bb,Az,D3,AK,D5,BN,Ll,IZ,BF,K4,AN,Ar,Nc,Np,An,PC],[1,Amz,5005925570165515110876544,ApO,AmB,ApO,AEU,3778235652996356853010575,3779694895618331130959360,AmO,AuE,Aoi,Ak6,Ak7,Ak8,Au4,Ak9]⟩,⟨[AjZ,AkD,Uv,K4,Fc,BN,Ll,AK,BF,PC,Az,AN,Ar,Nc,Np,An,Gn],[1,AoP,2620049960821984740519680,261192177407685769981155,AEV,-152257894717489175668480,290621762583153392067215,AmB,Aln,Ak9,1299250925848465897421184,ApA,Ak6,Ak7,Ak8,AEL,AEV]⟩]
theorem AGz:WidePrice73.allOkay73 17 AGy=true:=by decide +kernel
@[reducible] def AGA:List FQ.C:=[⟨[Agk,Bi,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Be,Wk,Ahx,Ahy,Ahz,G1,IL,AhA],[59,Ao1,AwH,AwI,AwJ,AwS,AwS,Ao4,Ar7,Ao5,Aqa,AwL,Ar8,765633303973485639531011335421323008,Ao2,Ao3,16789429578600613366868156782667004,Ao6,850860627478529243931449866609059456]⟩,⟨[Agk,Bi,AP,Av,Ag,A3,AhB,Aq,Ahi,AO,Gs,Bf,Wk,Jw,Ahy,G1,IL,AaL],[1,Ak1,Ap9,16983214197839946639585466276571136,255099369652141003001743347774586368,Alr,8363913759086590262352240910642176,Ak2,Ala,ArI,Alh,Ala,77289675651098286980714758239154396,Ak3,Ak5,31760974871956052699197743551090484,Ak4,ApW]⟩,⟨[Agk,Bi,AP,Ag,Au,Ahp,Aq,AA,Ahl,Gs,Be,Wk,Ahx,Ahz,G3,AhC,NK,AhA],[67,1116738895643634754472196799245575015,7914104290574771293800051659511642240,11996760901048597494743702455490535424,1859489923358420849304445671922297600,1035411200391334904684230154336055680,774410599980177371234198763572822454,76631078808204608853020950251798656,203560032121196164935779120254714240,420286666394101160683200105759769344,1587749628599937718136533732870239744,1578887314839482176321486832864526484,662365749179759084293285485628189568,553430915671621757388183345370688640,257488964287668843238116725763767136,393734681943551433252951816635553636,111914358626530396138507184650367970,810919879959290600626300071134455776]⟩,⟨[Agk,Bi,AP,An,Ag,Au,A3,Aq,AA,Be,AhF,Wk,Ahx,Ahy,Ahz,AhC,AhG,AhA],[1,Ak1,Amv,52628943026224486898117038802627808,150643557390520466535057361974215808,12894367045258493321126371403906688,47964810774914510951084893008549120,Ak2,Aom,AwV,Aok,10378365578405564881896830954016988,15682338298287356741910451707454080,2194729278386271299758460162620800,Ak3,3681907765547332181628880384178508,Ak4,Anl]⟩,⟨[Agk,Bi,AP,An,Ag,Au,A3,Aq,AA,Be,AhF,Ahx,AF,Ahy,Ahz,AhI,AhJ,AhA],[6,100006468266594157116913146201096270,726955013972773205259925144456688640,284638561422130226743011739953715884,841591150872689409918963186121192920,46231105536334265281067735561389164,287788864649487065706509358051294720,69350202983299466080674516140849772,20387039787773563764483587219690304,173551210501046747943808998895825152,AmC,83715664211318575569565879290707492,51891827892027824409484154770084940,5384601486513454137128137760212059,49560977522831799169091045854091520,29875220777088166751195905520583789,10022181369540035475090195640331460,54945579009345253306219183614303579]⟩,⟨[Agk,AP,Av,Ag,Au,Ao,Ahk,Aq,Ahl,Ai,Aa4,AhF,AhK,Sn,AhI,AhL,AhJ,AaL,Ac7],[1,117761329030833273582573592872833056,257755657148466690144541920468376512,287989715631933324473941798951025472,Aom,AwW,AwW,Ak2,Aom,AwU,Ak1,Aok,AnO,AnR,Ak5,Ak3,Ak4,Asa,Asa]⟩,⟨[Agk,AP,An,Ag,AhB,Aq,AA,AB,Bf,Aa4,AhD,Sn,AhI,AhL,AhJ,AaL,Br,Ac7],[1,Amv,124527609116680435808113357833066240,Ap7,6251653096009378853857431978374400,Ak2,Ala,Alh,Amg,Ak1,AnO,AnR,Ak5,Ak3,Ak4,AwZ,Amg,AwZ]⟩,⟨[Agk,AP,An,Ag,Au,A3,Aq,AA,AB,Be,Aa4,Ahx,Ar,Ahy,Ahz,Yn,AhS,AhA],[1,Amv,97323607176343453612561826168871936,147507089730862995186675271632724992,22303770024230907366272642428379136,Alr,Ak2,Ala,Alh,Amg,Ak1,ApV,4931656448955696441070885369961784,944980594977907040316455176837524,Ak3,43773937807677771592753503808817385,Ak4,AmE]⟩,⟨[Agk,AP,Av,Ag,AhB,Aq,AB,Ahi,AO,Bf,Aa4,AhD,Ahy,Ahz,Yn,AhS,AaL,Ac7],[1,Ap9,23234867293849325493442898254945536,261351022748150381855600779752960768,14615566855095969116209672889016576,Ak2,Alh,Ala,Ank,Ala,Ak1,AnO,Ak5,Ak3,Asc,Ak4,40763438463894345607513800087076992,23285911376308763772914553351151944]⟩,⟨[Agk,AP,Av,Ag,A3,AhB,Aq,GY,Ahi,AQ,Bf,AgY,Ahz,Yn,AhS,OQ,AhT,S3],[1,105041210188889084225246226487898080,14456615249782539164499893501481312,227829525833452432667199062305513440,Alr,9409402978972414045146271024472448,Ak2,25527361785545530696554235279355808,Aom,12720118841944189357327366384934976,AwV,Aok,Ak3,Asc,Ak4,Ak5,Aw0,Aw1]⟩,⟨[Agk,AP,Ag,Aq,Be,AM,AhK,Ahz,AhS,OQ,AhT,Sr,Yw,AK,AhM,AW,AhN],[3,300748153793237175662320765398528000,Am0,Am1,Asf,Ar6,Anm,Am2,Am3,Am4,AnS,AnT,Ak1,513614536144825002790019862638633472,AmE,Ar6,Amq]⟩,⟨[Agk,Ao,Ahf,Aq,Ahi,Gs,Bf,Ah,AhD,Ahz,AhS,OQ,AhT,Sr,Yw,Br,AhX,BE,G7],[21,Aw5,Aw5,242725710441548131282360806492974202,87821094470409197754698529561742848,131731641705613796632047794342614272,497652868665652120609958334183209472,3072972146425321623069805581295139328,-3773071711451434688630874466096949760,173463421329911297091818660489320320,35077634793390124162815684741160110,123409377922605673109134151482785468,243618690916691545417450029971640540,-162984489050908148138330259086428450,Aoj,409831774195242922855259804621466624,3744947253353132070229606052958492672,5529493600859618643724845057331806720,10531506844257122330306586969015674880]⟩,⟨[AiO,Bi,Az,An,Av,Au,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahx,Ar,DW,G2,Gd,AhA],[3,AlZ,Am7,300735137084333881344,306262274051241632896,980032280806383328256,Ayh,Ayh,AlV,Amj,Ami,Am5,1274220806864877086022,367099412390789617152,Al0,AlU,Ayi,AlW,Ayi]⟩,⟨[AiO,Bi,Az,An,Ag,A3,AhB,Aq,Ahi,AO,Gs,Bf,Aiv,DW,Aby,G2,Gd,AaL],[1,Alo,765163597065607152640,544233006958950248064,1631228449073866850944,AlM,45975977864187064320,Alp,Al8,625923671011741841408,AlL,Al8,822254196414304389570,Alt,Als,355537224710182213620,Alu,AsC]⟩,⟨[AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,AhF,Aiv,Ahx,AbA,G4,I7,EQ,AhA],[3093,AnV,AnY,AnZ,An0,Aqu,Aqu,An1,An2,Am6,An3,An5,An4,Ayj,AnX,389857741650589706738880,AnW,An6,Ayk]⟩,⟨[AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,AhF,Aiv,Ahx,Aby,AbA,Qp,AiX,AhA],[3093,AnV,AnY,AnZ,An0,Aqu,Aqu,An1,An2,Am6,An3,An5,An4,Ayj,AnW,AnX,235107025050256536936900,An6,Ayk]⟩,⟨[AiO,Bi,DV,Az,An,Ag,Au,A3,Aq,AA,AB,Be,Ahx,Aby,AbA,Ai0,Ai1,AhA],[3,AlZ,42823213648028007324,Am7,2643531410173876977536,2048456434518344792960,685692442235185025024,Ax7,AlV,Amj,Ami,Am5,514269331676388768768,107274474616116677256,AlU,685541129722480479558,AlW,385701998757291576576]⟩,⟨[AiO,Az,An,Ag,AhB,Aq,AB,Ahi,AO,Bf,AiT,AhD,Aby,AbA,Ai0,Ai1,AaL,Ai2],[3,2295490791196821457920,1387415822067518824832,4893685347221600552832,383211132401893112320,AlV,Ami,Amj,2364454757993102054400,Amj,AlZ,Aos,Al0,AlU,621414529498461798045,AlW,1339350961799357285120,910825749394037701220]⟩,⟨[AiO,Az,Ao,Ahf,Aq,GY,AA,Ahi,Gs,Bf,AgY,AhD,AF,AbA,Ai0,Ai1,AaL,OQ,S3],[5415,Aym,Aqv,Aqv,Ayn,Ayo,Ayp,Ayq,Ayr,Ays,Ayt,Ayu,Ayv,Ayw,Ayx,Ayy,Ayz,AyA,-2359836315084529249868475]⟩,⟨[AiO,Az,Ao,Ahf,Aq,GY,AA,Ahi,Gs,Bf,AiT,AgY,AhD,AF,AbA,Ai1,AaL,OQ,Ai5],[5415,Aym,Aqv,Aqv,Ayn,Ayo,Ayp,Ayq,Ayr,Ays,1238183089339805704397250,Ayt,Ayu,Ayv,Ayw,Ayy,Ayz,AyA,Ayx]⟩,⟨[Ajq,AA,AP,Ag,Bh,Ao,Af,Ar,AB,BS,A2,Bf,DM,Bk,GP,Ajr,Fk,Ge,Ck],[295,Atj,Atm,Atn,Ato,AAx,AAy,Atp,Atq,Aoz,Atr,Ats,Att,AAz,Atk,Atl,252502075259440075553109693677,Atu,AAA]⟩,⟨[Ajq,AA,AP,An,Ag,AH,Ao,Ar,BS,AO,A2,Bf,DM,Ac,Pd,GP,Fk,Ge,Cp],[1,Ale,AAB,6167768968297358623600981504,35045334655431431961321976192,1952804479789771160782430720,AlB,Ali,Alm,AAC,AlN,Alm,12269829606362138481112871520,Apn,Alk,Alj,4960240859521698443030820909,All,5622146022112763213309012992]⟩,⟨[Ajq,AA,AP,Ag,Bh,Ao,Af,Ar,AB,BS,A2,Bf,DM,Bk,Ajr,Fl,EX,Gk,Ck],[295,Atj,Atm,Atn,Ato,AAx,AAy,Atp,Atq,Aoz,Atr,Ats,Att,AAz,Atl,447764098223804182785176358162,Atk,Atu,AAA]⟩,⟨[Ajq,AA,AP,Ag,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,DM,Bk,GP,Ajr,Fm,Ajs,Ck],[885,As7,Ata,Atb,Atc,4530759636176990544183893759134,3192373055709469130420480323774,Atd,Ate,Atf,AqG,Atg,Ath,1404767086790807713843245871938,As8,As9,757506225778320226659329081031,Ati,1751914563563030754727410627456]⟩,⟨[Ajq,AA,AP,An,Ag,Ao,Af,Ar,GY,AB,Ap,AQ,Bf,D2,GP,Ajr,Gy,XA,Ck],[6,6108207900561282667358165208,50172041965692704094819632092,89387305240315683815974061936,111250889419030644935757432688,28978305105759928421934312036,19904497780556393413368797220,14846336635664990680484257800,2925570660886487374834862996,2460456787382587941084135168,6066983896137970747718184192,41768081959271354533152167972,AzR,23436499856876538742842067176,1964182912395300087953184207,2770320467061818348283942732,2007248063151088533715968291,Ali,4734503379457118436237126939]⟩,⟨[Ajq,AP,Av,Ag,Bh,Ao,Af,Ar,BS,Ai,D2,BH,Ac,Do,Gy,Os,XA,Cp,Ajt],[3,45119020062299358515176218960,77163156729071588331427268832,98305303401237088795406869408,AqA,17264894524030056260263705760,12727990861428288755980948352,AlE,AqA,34312122242106934366604602176,AlQ,AsZ,AAD,15883909567547832411269425152,AlC,AlD,AlF,AAE,AAE]⟩,⟨[Ajq,AP,Ag,Ao,Af,Ar,AB,Ap,BS,Bf,D2,Ac,Do,Gy,Os,XA,Cp,Br,Ajt],[177,2683574158303751317322858417152,3568244476506309397669197280256,783274190958691545430973951072,515596874865187262678291264000,437966930752117225074285605100,43923977745097932059672302720,178976024936070137057686433664,28659497482688412202309684736,As5,871568878844415731600906855328,-372447599183959983650653985868,937150664485322112264896083968,117157213778618464339239998691,81724453778323641274376310594,72994488458686204179047600850,AAG,616316235789402940831299752448,AAG]⟩,⟨[Ajq,AP,Av,Ag,Bh,Ao,Af,Ar,Ap,BS,Bf,D2,BH,Bk,GP,Ajr,DR,UT,Ck],[30,447865477064033763347469732489,607882046013943909732219483846,776200201826144235442279713978,135704972922307254911720826659,195346371612788494032771351564,149977334986770818989943777484,74231683178324953402421289000,26597788471678574434339656888,11835142560786529792389267831,109940776061743352149625397772,147723538787189107051001161920,155713792042136637677136003,46373512944707236181404805940,19857154877731943108345762490,13851602335309091741419713660,308782117171049830425219661680,Ana,58452651605816019317239239150]⟩,⟨[Ajq,AP,Ao,Ar,AQ,Bf,AM,Ah,Ac,Ajr,UT,C6,OR,Dq,Bj,AK,C8,AW,J5],[3,46390852324074524838946668672,AlR,AlE,Azu,Apf,94201443533397991480102996992,Aqx,25087810005189839245051496412,AlD,AlF,AlC,An7,An8,Ale,85452349667233592355292847232,Al9,88386933854215518047361273984,1887421626696190508309178240]⟩,⟨[Ajq,AP,Av,Ag,Ao,Af,Ar,BS,A2,Ai,Bf,D2,Ac,AF,Ajr,UT,C6,OR,DS],[1,AAB,32283803604112742417618241408,17633273642908546911102968704,5417910180446798156325780576,3905608959579542321564861440,Ali,Alm,AlN,AAC,Alm,2425067601313445129824615228,Apn,AoB,Alk,All,Alj,AAM,Atx]⟩,⟨[AjB,AA,AP,Ag,Bh,Ao,Af,As,AB,BS,Bf,Ajy,Bk,MD,YC,AjE,Fk,Ge,AjF],[1475,AqR,AqT,AqU,AqV,Aq5,Aq5,AqX,AqY,Apx,AqZ,Aq0,ACL,Aq1,Aq2,AqS,10560553226839941939303537236997949667187031416305,Aq3,At8]⟩,⟨[AjB,AA,AP,Ag,Bh,Ao,Af,As,AB,BS,Bf,Ajy,Bk,MD,YC,Fl,I9,Gk,AjF],[1475,AqR,AqT,AqU,AqV,Aq5,Aq5,AqX,AqY,Apx,AqZ,Aq0,ACL,Aq1,Aq2,At8,AqS,Aq3,At8]⟩]
theorem AGB:WidePrice73.allOkay73 18 AGA=true:=by decide +kernel
@[reducible] def AGC:List FQ.C:=[⟨[AjB,AA,AP,Ag,Bh,AH,As,AB,BS,Ai,Ajy,Ac,MD,YC,Fl,I9,Gk,JH],[3075,104764574560481700932497118473509893076494279460000,210658938267725244008243434863353072802914718584200,226364907899494913533827147403313761614475521443400,Aq4,8713700024440467779433264685415441083510180042800,50286995789031216447598616867284748676717254140800,4340509387302932190621080534736809736708976335400,Aq4,201603192365932508510117154245670921753081238888200,232941587781535132015347518863764463121170534147100,-36257676910717955485545458984769825445424399228500,6485062648051897915594277963593763592684868911204,1180558604239501288755518532282315024887769005796,ACM,8843453151681260833731762285270559953327468927525,8381165964838536074599769477880791446119542356800,ACM]⟩,⟨[AjB,AA,AP,Ag,Bh,AH,As,AB,BS,Bf,Ajy,Bk,MD,YC,AjE,Fm,Ajs,AjF],[20100,684802584931929167070956774412211008402450412080000,1354095646723671585587121469717628542650995918484700,1885966939123164797866616986799489461021955005931600,315029164392963490634760516618871060520596921085000,161997166822629491529126372136161537565970410857700,328705240767326000194059251717861284033176197798400,5477623797984279071931446301307603584090091102300,44629363899920476702842833232711642013701786013700,439265492309511481957003230388941520567689203431200,366343537867225415347316889235791588310934360794200,118054397453626961189077097178062346934937799908500,42390165601900210765347963274222649825354752882992,7716822096004545009426316259796595772437124233008,57805986454892143986344202254939269938823455428700,119610336745746479985886026188835964829822629196925,54784206794554333365676541952976880672196032966400,177416323200638623972230228443775234768646084625625]⟩,⟨[AjB,AA,AP,Ag,Bh,Ao,Af,As,AB,BS,Ai,Ajy,Ac,MD,YC,AjE,Fm,Ajs,JH],[4425,At3,ACN,ACO,AoG,Aq6,Aq6,At1,ACP,AoG,At2,360287080048647511875088508435149399317152750237300,ACQ,At4,At5,At6,135299403419979587883533078254668450011091815521325,At7,ACR]⟩,⟨[AjB,AA,Pd,AP,An,Ag,A3,As,GY,AB,AQ,Bf,AjD,MD,YC,AjE,XA,AjF],[25,64509927843580426355781415294372513618769425500,6591642855557226327913121306069554901323557400,1193357609843383806384279940996764507583343906800,3310547310950412135460780971523643548303262603600,2933065334499592839083240516805645334280729111400,361882781207903174743486097864369420589884770300,AmK,285124713822655405326113208320278767879417838700,AmL,Aq7,Aq7,787234580778222020249886214571561576434029594500,AoD,Ama,ACS,AmV,ACS]⟩,⟨[AjB,AP,Av,Ag,Bh,A3,As,BS,Ai,AjD,Ac,MD,YC,AjH,AjI,XA,JH,AjJ],[25,ACT,1305415984393283639469828261539188119090568268600,3145781089267226025923707508720600815143214784400,AmL,848522868246162544423191500238490758874543059200,AmK,AmL,AmX,AmJ,-11936904980693424099143150203184588061529543100,AoD,Ama,ACK,Anz,AmV,ACU,ACU]⟩,⟨[AjB,AP,Ao,Af,As,AB,Kc,AQ,Ay,Bf,F0,AjD,Ac,YC,AjH,XA,Jp,Aav,Ot],[255,3283338073964662805795721715373437861329818905856,ACX,ACX,4170141114212344778581348715823613304898504001920,234260991741511980821068353761538756780858846488,ACY,12454557352115405171498858404004515074430856984504,16995190079591735124286890835743987985741252641104,2007123365413264156234817753872631496552653196560,ACY,8687793987942384955377809824632527718538550004000,-3006734182840025576850111232883351378401047740900,635685664824164812068031904536065056091389485800,1737558797588476991075561964926505543707710000800,695023519035390796430224785970602217483084000320,733359529651616752065560774876095215641790106185,AB4,11838943382898933134171014745815794933933825185492]⟩,⟨[AjB,AP,An,Ag,AH,As,AB,Bf,AjD,Ac,MD,YC,AjH,AjI,XA,JH,Br,AjJ],[75,AC0,6603212553865418371616799770011966795547909368400,8799196003498778517249721550416936002842187334200,50328690108866676877459335686265934677630655600,AnD,AnE,AmX,Apy,-884333583188242816720620950848044523059131688500,AnC,AmN,1373822622410277646864060313067907766551432478100,AnF,AnG,AC1,AmX,AC1]⟩,⟨[AjB,Pd,AP,Av,Ag,Bh,A3,As,BS,Bf,AjD,Bk,MD,YC,AjE,I8,UT,AjF],[25,309682467272851928726311995583227396149245920,ACT,747134065173984736283856372808301620019344486380,2587488968899487628282031827420885499863296884820,347441737250804757320617381108027600568344259020,860459773226855968522334650441675346936072602300,AmK,AmL,Aq7,AmJ,273177607693522486771266265548265363609194178240,AoD,Ama,71588310635826829646328665933445715313830176255,1204998581985762553204530456006658768927746662940,AmV,207867432015315221103235486711995169722278019455]⟩,⟨[AjB,AP,Ag,Bh,Ao,Af,As,AB,BS,Ai,AjD,Ac,MD,YC,AjE,I8,UT,JH,AjJ],[4425,ACN,ACO,AoG,Aq6,Aq6,At1,ACP,AoG,At2,At3,ACQ,At4,At5,At6,66333862331465974541649395013958946933311987677600,At7,ACR,111177998935810142595660570976865196580796547274925]⟩,⟨[AjB,AP,AH,As,GY,AB,Ai,Bf,AaQ,Ac,AF,MD,YC,I8,UT,Jp,Jq,LC],[9015,AC2,AC3,AC4,Aq8,AC5,AC6,Aq8,AC7,AC8,AC9,ADa,ADb,ADc,ADd,ADe,ADf,-307139069809021962246003747329655832873039326612000]⟩,⟨[AjB,Ao,Af,As,AB,BS,AQ,Ay,Bf,Ac,AF,YC,UT,Jp,Jq,AjL,Oj,Aav,Ot],[1653,ADi,ADi,27032326516835317329392036969633069776459714177152,1068056818498554376263137141261045210846369859048,788761084770809363502616280330532699552640459536,102921108990661326374470507664853389707417308704136,106784760586942524253702089146632078503165746201520,12108365763607214867584765607629810553813801024016,-19490712173468871680522485756690901288223262414540,7671388443609528634067950573528605752633882426320,4120738839036644840582183287051433481251242431480,4505387752805886221565339494938844962743285696192,4753895303976950945742635140667393691983839394211,9010775505611772443130678989877689925486571392384,-6007183670407848295420452659918459950324380928256,18772448970024525923188914562245187344763690400800,2263920935767281100816429865459855570852232112896,78097231356360040267281772195237742096331626916060]⟩,⟨[AjB,AP,Ag,As,Ai,Bf,Ac,MD,YC,UT,Jp,Jq,AjL,Oj,AK,Aav,F2,MH],[75,4284291313933090609761540691344193868193053428800,649923783467635087418916786986785493578083814200,AnD,242991733137744595155420532896803812530860755200,934831860035536488335341036082448611899102185000,2955651237171636490375661864854281793892538362700,128257640187445708363373427420819293021298703524,58708731819661589303694779795670429358521733476,AnG,AnF,AmK,-272558242758976782913813641557098908816895686400,AmJ,8610498971296338025284085098887247042176264473200,AnE,1177823593173281083490761568979252424429962940200,11519954461079637921288848447106978950855010153600]⟩,⟨[AjB,Ao,Af,As,BS,Bf,Ah,Ac,MD,UT,Jp,Jq,AjL,Oj,Br,EJ,P6,BE,G7],[3,ADj,ADj,Ang,Amk,Ane,213071682752006319686285401230078724306984359864,-249018961616670408748821004685143465882577714820,Amk,Anh,Anf,Alq,Aq9,Alv,58083358897254735251078947888794369398492138256,212862493672000992605997961464111636363518386272,AmN,414357954830467111703477942038484834615477766936,640936854867422088239988499953665054880637341840]⟩,⟨[AjB,AP,AH,As,GY,AB,Ai,Bf,AjD,AaQ,Ac,AF,MD,YC,UT,Jp,Jq,DS],[9015,AC2,AC3,AC4,Aq8,AC5,AC6,Aq8,171997879093052298857762098504607266408902022902720,AC7,AC8,AC9,ADa,ADb,ADd,ADe,ADf,ADc]⟩]
theorem AGD:WidePrice73.allOkay73 18 AGC=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.Pay73J9
open ProximityPrize.SubmissionBinaryLower.Pay73J9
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
theorem A256Other73x289c6b4m0:Rules53 .a 256 ⟨37509918576056273123144591870246400,37509918576056273123144591870246400,-242298112333844351493334001953336320,37509918576056273123144591870246400,83639137590865902623522409106421760,-121149056166922175746667000976668160,0,0,16667744711099026186152191033516045,-10112828540025129987189766113280,4181956879543295131176120455321088,6272935319314942696764180682981632,-73260772012460337741625578152404772,11558367163883244346779086023474962,5876637043933603481387340546799308,8260162920471966528181840975681920,1670363561590005912515032606721910⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.hv.2
  have u2:=h.pay.pos
  have u5:=h.q.he.1
  have u6:=h.pay.pole.1
  have u7:=h.q.hr
  have u8:=h.q.he.2
  have v1:=h.limit
  have v3:=h.q.hv.1
  have v4:=hz.hw
  have v5:=h.q.hi
  have v6:=h.pay.floor
  have v8:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,l,d,y0⟩|⟨s,l,d,y0,f1⟩|⟨s,l⟩|⟨s,l,d⟩|⟨s,l⟩|⟨s,l,d⟩|⟨s,l,d⟩|⟨s,l⟩
  ·exact w15 AFX 3 J m h.cz u2 u6 un ezr erz s l d y0
  ·exact w15 AFX 4 J m u8 h.b0 h.so u2 u6 un ezr s l d y0 f1
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0
   ·exact w16 AF5 25 J m n t v3 y h.cz v1 u2 um ut ez az s l c0
   ·rcases h.cash67 with x|⟨x,f0⟩;exact w16 AF5 26 J m n t u8 v3 y h.cz v1 re ut az s l k0 x;exact w16 AF5 27 J m n t u5 u7 h.cz v6 av ez ezr erz v4 s l f0
   ·rcases h.zeros60 with ⟨x,f0⟩|⟨x,f0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩
    ·rcases h.cash67 with o|⟨o,j0⟩;exact w16 AF5 28 J m n t u5 v3 y h.cz re ut erz az s l f0 o;exact w16 AF5 29 J m n t y h.cz v1 u2 re ez ezr az s l c0 j0
    ·exact w16 AF5 30 J m n t u8 v3 y h.cz v1 u6 ezr s l c0 f0
    ·rcases h.zero67plus with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 x o;exact w16 AF5 31 J m n t u8 v5 y h.cz v1 u2 u6 ezr s l l0 o;exact w16 AF7 0 J m n t u5 v3 y u7 h.cz ut erz s l x l0 o;exact w16 AF5 3 J m n t u5 v3 y h.cz v1 ut erz s l x o;exact w16 AF5 7 J m n t u5 y h.cz v1 u6 re un ezr s l o j0;exact w16 AF7 1 J m n t u5 y u7 h.cz ut erz v4 s l x o0 o;exact w16 AF7 2 J m n t u5 y h.cz v1 re ut erz v4 s l x o;exact w16 AF7 3 J m n t y u7 h.cz v1 re ut erz v4 s l x o
    ·rcases h.alignedZero73 x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w16 AF7 4 J m n t u5 y u7 h.cz u6 ezr erz s l l0 o j;exact w16 AF5 3 J m n t u5 v3 y h.cz v1 ut erz s l x j;rcases alignedPay with j|⟨j,h0⟩;exact w16 AF7 5 J m n t v3 y u7 h.cz u6 un ezr s l l0 j0 j;exact w16 AF5 7 J m n t u5 y h.cz v1 u6 re un ezr s l j h0;exact w16 AF7 6 J m n t y u7 h.cz re ut ezr erz v4 s l l0 o;rcases alignedPay with j|j;exact w16 AF7 7 J m n t y u7 h.cz u6 ezr erz s l o0 l0 o j;exact w16 AF5 4 J m n t y u7 h.cz v1 re ut ezr erz v4 s l j;rcases alignedPay with j|j;exact w16 AF7 8 J m n t u8 y u7 h.cz u6 ezr erz s l l0 o j;exact w16 AF5 5 J m n t y u7 h.cz v1 re ut ezr erz v4 s l j
    ·exact w16 AF7 9 J m n t v3 y h.cz ut ezr erz s l x o0 l0
    ·rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩
     ·rcases h.alignedZero73 x f0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with d0|d0;exact w16 AF7 10 J m n t u5 y u7 h.cz u6 ezr erz s l l0 j d0;exact w16 AF7 11 J m n t u5 v3 h.cz v1 ut ez erz s l x d0;rcases alignedPay with d0|⟨d0,u0⟩;exact w16 AF7 12 J m n t y u7 h.cz u6 re ezr s l l0 o h0 d0;exact w16 AF5 8 J m n t u5 y u7 h.cz v1 u6 un ezr s l d0 u0;exact w16 AF7 13 J m n t u5 y u7 h.cz ut erz v4 s l x l0 j;rcases alignedPay with d0|d0;exact w16 AF7 14 J m n t u5 y u7 h.cz u6 ezr erz s l l0 j d0;exact w16 AF5 4 J m n t y u7 h.cz v1 re ut ezr erz v4 s l d0;rcases alignedPay with d0|d0;exact w16 AF7 15 J m n t u5 y u7 h.cz u6 ezr erz s l l0 j d0;exact w16 AF5 5 J m n t y u7 h.cz v1 re ut ezr erz v4 s l d0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
      rcases h.zero67 with j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 x j;exact w16 AF7 16 J m n t u5 v3 y h.cz un rb ezr s l c0 j0 j;exact w16 AF7 17 J m n t u5 y h.cz ut av erz s l l0 j0 vr j;exact w16 AF7 18 J m n t v5 y h.cz u6 ezr s l l0 j0 ve vr h0;exact w16 AF7 19 J m n t u5 y h.cz u6 ezr erz s l l0 j0 vr j;exact w16 AF7 20 J m n t u5 y h.cz u6 ezr erz s l l0 j0 vr j;exact w16 AF7 21 J m n t u5 y h.cz ut ezr erz s l l0 j0 vr j
    ·rcases h.alignedZero73 x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w16 AF7 22 J m n t u5 y u7 h.cz u6 ezr erz s l l0 o j;exact w16 AF5 3 J m n t u5 v3 y h.cz v1 ut erz s l x j;rcases alignedPay with j|⟨j,h0⟩;exact w16 AF7 23 J m n t u5 u7 h.cz u6 ez ezr erz s l l0 j0 j;exact w16 AF5 8 J m n t u5 y u7 h.cz v1 u6 un ezr s l j h0;exact w16 AF7 24 J m n t u5 y u7 h.cz ut ezr erz v4 s l l0 o;rcases alignedPay with j|j;exact w16 AF7 25 J m n t u5 y h.cz u6 re ezr erz s l l0 o j;exact w16 AF5 4 J m n t y u7 h.cz v1 re ut ezr erz v4 s l j;rcases alignedPay with j|j;exact w16 AF7 26 J m n t u5 y u7 h.cz u6 ezr erz s l l0 o j;exact w16 AF5 5 J m n t y u7 h.cz v1 re ut ezr erz v4 s l j
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0;exact w16 AF7 27 J m n t v3 y v1 v6 um ut ez az s l d c0;rcases h.cash67 with x|⟨x,f0⟩;exact w16 AF7 28 J m n t u5 v3 y re um erz az s l d k0 x;exact w16 AF7 29 J m n t y u7 v1 u2 re ezr erz az s l d f0;exact w16 AF7 30 J m n t y u2 ut av ez ezr az v4 s l d c0
  ·exact w16 AF7 31 J m n t v3 y h.cz v1 v6 re rb ez ezr az s l
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with x|⟨x,f0,o0⟩;rcases splitGap53 v8 (by decide) (31) with o|o;exact w15 AFX 5 J m n u8 h.cz u2 ut uk ez kwz s l d x o;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 x j;rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0;exact w17 AGp 1 J m n v5 h.b0 h.so h.cz u2 ut ay s l d c0 x o h0 d0;rcases step53 k (0) with e0|e0;exact w15 AFX 6 J m n h.b0 h.so h.cz u2 ut ez s l d c0 x o e0;exact w14 AFV 0 J m n u8 v5 h.cz u2 ut l d c0 x o e0;exact w16 AF5 9 J m n h.q.hs h.b0 h.so h.cz u2 u6 v6 av ez s l d h0 n0;exact w16 AF9 0 J m n u8 v3 y h.b0 h.so h.cz u6 v6 av s l d h0 n0;exact w16 AF5 9 J m n h.q.hs h.b0 h.so h.cz u2 u6 v6 av ez s l d h0 n0;exact w16 AF9 1 J m n u8 v5 y h.b0 h.so h.cz u2 ut l d x o h0 q0;exact w16 AF9 2 J m n h.q.hs h.b0 h.so h.cz u2 u6 av ez s l d h0 n0 q0;rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 x o;rcases h.uCases with j|⟨j,h0,n0,q0,a1⟩;rcases splitGap53 v8 (by decide) (31) with d0|d0;exact w16 AF9 3 J m n u8 h.cz u2 av uk ez kwz s l d x j0 d0;exact w16 AF9 4 J m n h.b0 h.so h.cz u2 v6 ez az s l d c0 o0 j d0;rcases splitGap53 v8 (by decide) (31) with d0|d0;exact w16 AF9 5 J m n u8 h.cz u2 uk ez kwz s l d j0 j n0 d0;exact w16 AF9 6 J m n u8 h.cz u2 uv uk ez s l d j0 j n0 d0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with x|⟨x,f0⟩;exact w16 AF9 7 J m n y h.b0 h.so h.cz u2 ut av s l d k0 m0 ve x;rcases splitGap53 v8 (by decide) (32) with o|o;exact q5 AFL 0 s c0 ve f0 o;exact w16 AF9 8 J m n u5 v5 y h.cz v6 ut av s l d k0 x o
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with x|⟨x,f0,o0⟩;rcases splitGap53 v8 (by decide) (31) with o|o;exact w15 AFX 7 J m n t u8 u2 ut uk ez kwz s l d x o;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 x j;rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0;rcases step53 r (64) with e0|e0;exact w15 AFX 0 J m n t h.b0 h.so u2 ut s l d c0 x o e0;exact w17 AGp 2 J m n t u8 v5 u2 ut ay s l d c0 x h0 d0 e0;rcases step53 k (0) with e0|e0;rcases step53 r (64) with g0|g0;exact w15 AFX 0 J m n t h.b0 h.so u2 ut s l d c0 x o g0;exact w15 AFX 8 J m n t u8 h.b0 h.so u2 ut ez s l d x e0 g0;exact w14 AFV 1 J m n t u8 v5 u2 ut l d c0 x o e0;exact w16 AF9 9 J m n t h.q.hs h.b0 h.so u2 u6 v6 av ez s l d h0 n0;exact w16 AF9 10 J m n t u8 v5 y h.q.hK u6 av s l d h0 n0 q0;exact w16 AF9 11 J m n t h.q.hs h.b0 h.so u2 v6 ut av ez s l d h0 n0;exact w16 AF9 12 J m n t u8 v5 y h.b0 h.so u2 ut l d x o h0 q0;exact w16 AF9 13 J m n t u8 v5 y h.b0 h.so u2 ut l d x o h0 q0;rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 x o;rcases h.uCases with j|⟨j,h0,n0,q0,a1⟩;rcases splitGap53 v8 (by decide) (31) with d0|d0;exact w16 AF9 14 J m n t u8 u2 av uk ez kwz s l d x j0 d0;exact w15 AFX 9 J m n t u8 h.b0 h.so u2 s l d c0 x j d0;rcases splitGap53 v8 (by decide) (31) with d0|d0;exact w16 AF9 15 J m n t u8 u2 uk ez kwz s l d j0 j n0 d0;rcases step53 T (10) with e0|e0;exact w16 AF9 16 J m n t v5 uk ez s l d c0 j0 j n0 e0;rcases step53 a (3) with g0|g0;rcases splitGap53 h.modT (by decide) (2) with r0|r0;exact w15 AFX 10 J m n t u8 u2 av uk l d d0 e0 g0 r0;exact w15 AFX 11 J m n t u8 u2 av uk l d c0 d0 g0 r0;exact w16 AF9 17 J m n t u8 u2 uv uk ez s l d j0 j d0 g0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with x|⟨x,f0⟩;exact w16 AF9 18 J m n t y h.b0 h.so u2 ut av s l d k0 m0 ve x;rcases splitGap53 v8 (by decide) (32) with o|o;exact q5 AFL 0 s c0 ve f0 o;exact w16 AF9 19 J m n t u5 v5 y v6 ut av s l d k0 x o
  ·exact w16 AF9 20 J m n t u8 h.q.ha h.b0 h.so h.cz u2 u6 v6 uv ez kwz s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  have y:=h.pay.floor
  have o:=h.pay.pos
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨s,l⟩|⟨s,l,m⟩|⟨s,l,m⟩|⟨s,l⟩;rcases hf with j|j;exact w17 AGp 3 J h.q.hc h.q.hL n t h.q.hv.1 x h.q.hK h.b0 h.so h.cz y ut uv av hg l j;exact w17 AGp 4 J h.q.hc h.q.hL n t x h.q.ha h.b0 h.so h.cz o d y av hg s l j;rcases hf with j|j;exact w17 AGp 5 J h.q.hc h.q.hL n t x h.q.ha h.q.hs h.cz o y uv hg lf s m j;exact w17 AGp 6 J h.q.hc h.q.hL n t x h.q.ha h.b0 h.so h.cz o y ut av hg l m j;exact w17 AGp 7 J n t x h.q.ha h.b0 h.so h.cz o d y uv cm gr her s l m;exact w17 AGp 8 J h.q.hL n t x h.b0 h.cz d y uv av cm ef gr her hw s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have s:=h.pay.pos
  have u2:=h.q.hv.2
  have u4:=h.q.hi
  have u5:=h.q.hv.1
  have u6:=h.q.hc
  have u7:=h.pay.floor
  have u8:=h.q.ha
  have u9:=h.pay.pole.1
  have v0:=h.q.hK
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with n|n;exact w18 AGB 0 J u6 l u2 u8 h.b0 h.so h.cz s u9 u7 av hg hs lmu xmu wax0 wax1 n;exact w18 AGB 1 J u6 l u5 u2 v0 h.q.hs h.cz u7 um ut av hg hX lmu wax0 wax1 n
   ·rcases nu with n|n;exact w18 AGB 2 J u6 l u2 u8 h.q.hs h.cz s u7 ut av hg hs xmu wax0 wax1 wax3 n;exact w17 AGp 9 J u6 l u5 u2 h.b0 h.so h.cz s uv rb hg hk xmu wax0 wax1 wax3 n
   ·rcases nu with n|n;exact w18 AGB 3 J u6 l u4 u2 u8 v0 h.cz s av rb hg hs lmu xmu wax1 wax3 n;exact w17 AGp 10 J u6 l u4 u2 h.b0 h.so h.cz s u9 uv hg hk lmu xmu wax0 wax3 n
   ·rcases nu with n|n
    ·exact w18 AGB 4 J u6 l u4 u2 u8 v0 h.cz s av rb hs rv lmu xmu wax0 wax2 n
    ·rcases h.vCases with d|⟨d,f0,o0,l0,w0,c1⟩
     ·rcases nearDiv53 nuq with o|⟨o,j0⟩;exact w18 AGB 5 J l u5 u2 u8 h.b0 h.so h.cz u7 uv cm rb hk g0x0 wax0 wax1 wax2 n o;rcases h.cash67 with j|⟨j,h0⟩;rcases step53 k (-1) with m|m;exact q6 AFN 0 l u5 h.q.hs re ie hk m;rcases step53 i (0) with x|x;rcases step53 k (0) with g0|g0;exact w16 AF9 21 J h.b0 h.so h.cz s re ut cm ie hk g0x0 wax1 wax2 o j x g0;exact w15 AFX 12 J l u4 h.cz s re ut cm g0x0 wax1 wax2 d o j g0;exact w15 AFX 13 J l u2 h.cz s re ut cm g0x0 wax1 wax2 o j m x;rcases h.uCases with m|⟨m,u0,h1,k1,m1⟩;exact w16 AF9 22 J l h.b0 h.so h.cz s re cm hk g0x0 wax1 wax2 d o j m;rcases step53 T (7) with x|x;rcases splitGap53 h.modT (by decide) (1) with g0|g0;exact w17 AGp 11 J l h.cz av uk cm ie hk g0x0 wax0 wax1 wax2 d h0 m g0;exact q2 AFH 0 m x g0;rcases splitGap53 h.modT (by decide) (1) with g0|g0;exact q3 AFJ 0 u5 uv x g0;exact w15 AFX 14 J l h.cz s re um uk cm g0x0 wax0 wax1 wax2 d g0
     ·have vr:=hv d
      rcases nearDiv53 nuq with o|⟨o,j0⟩;exact w18 AGB 6 J l u4 u2 h.q.hs h.cz s u9 av cm hk g0x0 wax0 wax1 wax2 n f0 o;rcases splitGap53 h.q.hp (by decide) (0) with j|j;exact q2 Afy 1 l vr j;rcases step53 k (2) with m|m;exact w17 AGp 12 J u4 h.cz s ut av cm ie hk g0x0 wax1 wax2 f0 l0 o j m;exact w16 AF9 23 J l u4 h.cz s u9 av cm ie g0x0 wax1 wax2 f0 o j m
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with n|n
   ·exact w18 AGB 7 J l u4 u2 u8 v0 h.cz s u9 av cm hs hL lmu xmu g0x0 y n
   ·rcases nearDiv53 nuq with d|⟨d,f0⟩
    ·exact w18 AGB 8 J l u5 u2 h.q.hs h.cz u9 u7 um av cm hk lmu xmu g0x0 y n d
    ·rcases h.bucket hg with o|⟨o,j0⟩|⟨o,j0⟩|⟨o,j0⟩
     ·exact q1 Afw 5 g0x0 o
     ·exact w18 AGB 9 J l u5 u2 v0 h.q.hs h.cz h.limit u7 re av rb xmu g0x0 y d f0 j0
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.cash67 with m|⟨m,u0⟩;rcases step53 k (-1) with x|x;exact q6 AFN 0 l u5 h.q.hs re ie hk x;rcases step53 i (0) with g0|g0;rcases step53 k (0) with r0|r0;exact w17 AGp 13 J h.b0 h.so h.cz s re ut ie hk xmu y d f0 o j0 m g0 r0;exact w16 AF9 24 J l u4 h.cz s re ut xmu y d f0 o j0 j m r0;exact w16 AF9 25 J l u2 h.cz s re ut xmu y d f0 o j0 m x g0;rcases h.uCases with x|⟨x,b1,n1,j1,e1⟩;exact w17 AGp 14 J l h.b0 h.so h.cz s re hk xmu y d f0 o j0 j m x;rcases step53 T (7) with g0|g0;rcases splitGap53 h.modT (by decide) (1) with r0|r0;exact w18 AGB 10 J l u2 h.cz av uk hk xmu y d f0 o j0 j u0 x r0;exact q2 AFH 0 x g0 r0;rcases splitGap53 h.modT (by decide) (1) with r0|r0;exact q2 AFH 1 um g0 r0;exact w16 AF9 26 J l u2 h.cz s re uk ur xmu y d f0 o j0 j r0
      ·have vr:=hv j
       rcases splitGap53 h.q.hp (by decide) (0) with m|m;exact q2 Afy 1 l vr m;rcases step53 k (2) with x|x;exact w18 AGB 11 J h.b0 h.so h.cz u7 ut av ie hk xmu y d f0 o j0 h0 q0 m x;exact w16 AF9 27 J l u4 u2 h.cz s ut xmu y d f0 o j0 a1 m x
     ·exact w17 AGp 15 J l u4 u2 v0 h.cz h.limit s ut av cm rv xmu y d f0 j0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have n:=h.q.hv.2
  have s:=h.q.hX
  have d:=h.pay.pos
  have u1:=h.q.hL
  have u2:=h.q.ha
  have u3:=h.q.hv.1
  have u5:=high.w2
  have u6:=h.q.hc
  have u7:=h.pay.pole.1
  have u8:=h.pay.floor
  have v1:=high.w5
  have v4:=h.q.he.1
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
   ·exact w17 AGp 16 J u6 m n u2 h.q.hs h.cz d u7 av hg hw l wax0 wax1 wax2 wax3
   ·exact q8 AfK 5 u3 n u2 h.b0 h.so hg hw l wax0
   ·exact w17 AGp 17 J u6 s m u3 n u2 h.b0 h.so h.cz u7 u8 av hg l wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (114) with x|x;exact q9 AFT 0 m u3 n u2 h.b0 hg la l wax0 x;rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;exact w16 AF9 28 J u1 s m h.b0 h.so h.cz d ut cm g0x0 wax0 wax1 x t o;rcases step53 r (231) with j|j;exact q8 AFR 0 u3 n h.b0 h.so hg l wax0 t0 j;exact w17 AGp 18 J u6 u1 s m n h.b0 h.so h.cz d ut uv l wax0 wax1 t t0 j;rcases splitGap53 h.q.hp (by decide) (115) with o|o;exact q6 AfG 20 m hg l wax0 f0 l0 o;exact w17 AGp 19 J u1 s m h.q.hi h.cz d ut av cm ie l g0x0 wax0 wax1 f0 o
   ·exact w17 AGp 20 J u6 m u3 n h.b0 h.so h.cz u7 u8 av hg la l wax0 wax1 wax2 wax3
   ·rcases step53 r (178) with x|x;exact w17 AGp 21 J u6 u1 u3 n u2 h.b0 h.cz d u7 av hg la l wax0 wax1 wax2 x;rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;rcases step53 k (165) with j|j;exact q8 AfK 19 u3 n u2 h.b0 h.so hg l wax0 j;rcases step53 i (0) with d0|d0;exact w17 AGp 22 J u6 u1 m h.b0 h.cz d u7 ut av hg la l wax0 wax1 wax2 t d0;exact w15 AFX 15 J u1 m h.cz d ut cm g0x0 wax1 wax2 x t o j d0;exact w17 AGp 23 J u6 u1 m h.q.hi n h.b0 h.so h.cz d av hg l wax0 wax1 wax2 j0 t0;rcases step53 r (180) with o|o;exact q5 AfE 1 hg l wax0 f0 l0 o;exact w17 AGp 24 J u1 m h.q.hi n h.cz d ut uv cm l g0x0 wax0 wax1 wax2 f0 o
   ·rcases h.mains60 high with ⟨x,k0⟩|⟨x,k0,s0,m0⟩|⟨x,k0,s0,m0⟩|⟨x,k0,s0,m0,v0⟩|⟨x,k0,s0,m0,v0⟩;rcases h.cash67 with t|⟨t,f0⟩;exact w17 AGp 25 J s v4 u3 n u2 h.cz av cm lm v1 g0x0 wax0 wax1 wax2 k0 t;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;rcases splitGap53 h.q.hp (by decide) (84) with j|j;exact w17 AGp 26 J u6 s m u3 n u2 h.cz u8 av lm u5 wax0 wax1 wax2 f0 j;rcases h.uCases with d0|⟨d0,u0,h1,k1,m1⟩;exact w17 AGp 27 J s m h.cz u8 cm ie lm l g0x0 wax0 wax1 wax2 f0 o j d0;rcases splitGap53 h.q.hp (by decide) (85) with e0|e0;exact w17 AGp 28 J u6 s m u3 n h.cz u8 av lm v1 wax0 wax1 wax2 f0 h1 e0;exact w17 AGp 29 J s m h.cz u8 uv cm ie lm l g0x0 wax0 wax1 wax2 f0 o e0;exact w17 AGp 30 J s m h.cz av cm l u5 v1 g0x0 wax0 wax1 wax2 f0 j0 p0 z0;rcases splitGap53 h.q.hp (by decide) (84) with t|t;exact w17 AGp 31 J u6 s m n u2 h.cz u7 av l u5 wax0 wax1 wax2 k0 m0 t;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;rcases step53 p (798) with j|j;exact w17 AGr 0 J s m h.cz ut cm ie l g0x0 wax0 wax1 wax2 x k0 m0 t j;rcases step53 a (0) with d0|d0;exact w17 AGr 1 J s v4 n h.cz u7 av cm l u5 g0x0 wax0 wax1 wax2 m0 t d0;exact w17 AGr 2 J s h.cz ut cm l g0x0 wax0 wax1 wax2 x k0 s0 t o j d0;exact w17 AGr 3 J s m n h.cz ut av cm l u5 g0x0 wax0 wax1 wax2 m0 o j0;rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;exact w17 AGr 4 J s m h.cz ut cm lm l g0x0 wax0 wax1 wax2 x k0 m0 t;exact w17 AGr 5 J s m h.cz ut av cm l u5 g0x0 wax0 wax1 wax2 s0 m0 t f0;exact w17 AGp 0 J s v4 u3 n h.cz h.limit u7 av cm u5 v1 g0x0 wax0 wax1 wax2 m0;exact w17 AGp 0 J s v4 u3 n h.cz h.limit u7 av cm u5 v1 g0x0 wax0 wax1 wax2 m0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w17 AGr 6 J u1 s m n u2 h.cz d u8 ut av cm lm v1 g0x0 wax0 wax1
    ·exact w17 AGr 7 J u1 s m n h.cz d u8 av cm lm lb u5 v1 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGr 8 J u1 s m h.q.hi n h.q.hK h.b0 h.cz d ut av la l u5 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGr 9 J u1 s m h.q.hi n u2 h.q.hs h.cz d um ut l u5 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGr 10 J u1 s m n u2 h.q.hs h.cz d u8 ut av cm l u5 g0x1 y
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
theorem A512New73:Rules53 .a 512 ⟨1203194054513563335680,1203194054513563335680,-1654216438005960383104,490566397618663838720,857115552793981281280,-1347681950412645120000,0,0,435796180071011865165,2089857558546158740480,22987988932093532160,81113957492979421696,-800024953445284044350,214311452190166377060,50032562754714894860,21372023983669507420,35718575365027729510⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have d:=h.q.he.1
  have u2:=h.limit
  have u4:=h.q.hv.2
  have u5:=h.q.hv.1
  have u6:=h.pay.pos
  have u8:=h.q.he.2
  have v1:=h.pay.pole.1
  have v2:=h.q.hi
  have v3:=hz.hw
  have v4:=h.q.hr
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,l,i0,y0⟩|⟨s,l,i0,y0,f1⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l,i0⟩|⟨s,l⟩
  ·exact w15 AFX 16 J m v2 u5 h.cz u6 v1 re ezr erz s l i0 y0
  ·exact w15 AFX 17 J m v2 u5 u6 v1 re ezr erz s l i0 y0 f1
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0
   ·exact q8 AFR 1 d u5 u4 h.b0 h.so u2 az s c0
   ·rcases h.cash67 with x|⟨x,f0⟩;exact w16 AF5 10 J m n t u4 h.cz u2 u6 re ut erz az s l k0 x;exact w16 AF5 11 J m n t u8 h.cz u2 u6 re ezr erz az s l k0 f0
   ·rcases h.zeros60 with ⟨x,f0⟩|⟨x,f0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩;rcases h.cash67 with o|⟨o,j0⟩;exact w16 AF5 10 J m n t u4 h.cz u2 u6 re ut erz az s l f0 o;exact w16 AF5 11 J m n t u8 h.cz u2 u6 re ezr erz az s l f0 j0;exact w17 AGr 11 J m n t u8 h.cz u2 h.oddLimit yn rb ez ezr erz s l c0 f0;rcases h.zero67plus with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 x o;exact w16 AF9 29 J m n t u8 v2 u4 h.cz u2 ut rb ezr s l l0 o;exact w16 AF9 30 J m n t d u5 v4 h.cz v1 ezr erz s l l0 o;exact w16 AF5 0 J m n t d u5 u4 h.cz u2 v1 ut ezr erz s l o;exact w16 AF5 12 J m n t d u5 h.cz u2 v1 re ezr erz s l o j0;exact w16 AF9 31 J m n t u4 v4 h.cz re ut ezr erz v3 s l o0 o;exact w16 AGb 0 J m n t u4 v4 h.cz u2 re ut ezr erz v3 s l o;exact w16 AGb 1 J m n t u4 v4 h.cz u2 re ut ezr erz v3 s l o;rcases h.zero66 with o|o|o|o;exact q1 Afw 1 x o;exact w16 AGb 2 J m n t u8 v2 u4 v4 h.cz u2 rb ezr s l c0 o;rcases h.alignedZero73 x f0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with y|y;exact w16 AGb 3 J m n t d u5 v4 h.cz v1 ezr erz s l j y;exact w16 AF5 0 J m n t d u5 u4 h.cz u2 v1 ut ezr erz s l y;rcases alignedPay with y|⟨y,u0⟩;exact w16 AF5 13 J m n t d u5 v4 h.cz v1 ezr erz s l h0 y;exact w16 AGb 4 J m n t u5 v4 h.cz u2 v1 re ezr erz s l y u0;exact w16 AGb 5 J m n t v4 h.cz ut ezr erz s l x l0 o j;rcases alignedPay with y|y;exact w16 AGb 6 J m n t d h.cz re ut ezr erz s l x l0 j y;exact w16 AGb 7 J m n t d u4 h.cz u2 re ut ezr erz s l x y;rcases alignedPay with y|y;exact w16 AGb 8 J m n t d h.cz re ut ezr erz s l x l0 j y;exact w16 AGb 9 J m n t d u4 h.cz u2 re ut erz s l x l0 y;rcases h.zero67 with j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 x j;exact w16 AGb 10 J m n t u8 v2 u4 v4 h.cz rb ezr s l c0 o j;exact w17 AGr 12 J m n t h.cz h.oddLimit re ut av yn erz s l x l0 o j;exact w17 AGr 13 J m n t h.cz h.oddLimit re ut yn ay ezr erz s l o j h0;exact w17 AGr 14 J m n t h.cz h.oddLimit re ut yn ezr erz az s l l0 o j;exact w16 AGb 11 J m n t h.cz re ut av ezr erz s l x l0 o j;exact w16 AGb 12 J m n t h.cz re ut av ez erz s l x l0 o j;exact w16 AGb 13 J m n t d u5 h.cz re ut ez ezr erz s l o0 l0;rcases h.alignedZero73 x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w16 AGb 14 J m n t d u5 h.cz v1 un ezr erz s l o j;exact w16 AF5 0 J m n t d u5 u4 h.cz u2 v1 ut ezr erz s l j;rcases alignedPay with j|⟨j,h0⟩;exact w16 AGb 15 J m n t d u5 h.cz v1 re ezr erz s l j0 j;exact w16 AGb 16 J m n t u5 u4 v4 h.cz u2 v1 ezr erz s l j h0;exact w16 AGb 17 J m n t d u4 h.cz re ut ezr erz v3 s l l0 o;rcases alignedPay with j|j;exact w16 AGb 18 J m n t d h.cz re ut ezr erz v3 s l l0 o j;exact w16 AF5 14 J m n t d u4 h.cz u2 re ut ezr erz v3 s l j;rcases alignedPay with j|j;exact w16 AGb 19 J m n t d h.cz re ut ezr erz v3 s l l0 o j;exact w16 AF5 15 J m n t d u4 h.cz u2 re ut ezr erz v3 s l j;rcases h.alignedZero73 x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w16 AGb 20 J m n t d u5 h.cz v1 re ezr erz s l o j;exact w16 AF5 0 J m n t d u5 u4 h.cz u2 v1 ut ezr erz s l j;rcases alignedPay with j|⟨j,h0⟩;exact w16 AF5 13 J m n t d u5 v4 h.cz v1 ezr erz s l j0 j;exact w16 AF5 12 J m n t d u5 h.cz u2 v1 re ezr erz s l j h0;exact w16 AGb 21 J m n t d u4 h.cz re ut ezr erz v3 s l l0 o;rcases alignedPay with j|j;exact w16 AGb 22 J m n t d h.cz re ut ezr erz v3 s l l0 o j;exact w16 AF5 14 J m n t d u4 h.cz u2 re ut ezr erz v3 s l j;rcases alignedPay with j|j;exact w16 AGb 23 J m n t d h.cz re ut ezr erz v3 s l l0 o j;exact w16 AF5 15 J m n t d u4 h.cz u2 re ut ezr erz v3 s l j
  ·exact w16 AGb 24 J m n t u8 u2 u6 v6 re ut ezr erz az s l i0
  ·exact w16 AGb 25 J m n t h.q.ha h.cz u2 v6 ut ue rb ez ezr az s l
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with x|⟨x,f0,o0⟩;rcases splitGap53 h.q.hp (by decide) (63) with o|o;exact q6 AFN 1 u5 ez kwz s o;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 x j;rcases splitGap53 (remAeps73 a) (by decide) (0) with y|y;rcases step53 r (128) with e0|e0;exact w14 AFV 2 J m n v2 h.q.hK h.cz u6 ut l i0 c0 x o e0;exact w17 AGr 15 J m n v2 h.cz u6 ut ay s l i0 c0 x o h0 y e0;rcases step53 k (0) with e0|e0;rcases step53 r (128) with g0|g0;exact w15 AFX 18 J m n h.b0 h.so h.cz u6 ut s l i0 c0 x o e0 g0;exact w15 AFX 19 J m n u5 h.b0 h.so h.cz u6 ut ez s l i0 x e0 g0;exact w14 AFV 3 J m n u8 v2 h.cz u6 ut l i0 c0 x o e0;exact w16 AGb 26 J m n u8 h.b0 h.so h.cz u6 v6 ut av s l i0 h0 n0 q0;exact w16 AGb 27 J m n u8 v2 u4 h.q.hK h.cz v6 ut av s l i0 h0 n0;exact w16 AGb 28 J m n u8 h.q.hs h.b0 h.so h.cz v6 ut av ez s l i0 h0 n0;exact w16 AGb 29 J m n u8 h.b0 h.so h.cz ut rb ez s l i0 x h0 n0 q0;exact w16 AGb 30 J m n u8 h.b0 h.so h.cz u6 ut av ez s l i0 h0 n0 q0;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;rcases splitGap53 h.q.hp (by decide) (63) with j|j;exact q6 AFN 1 u5 ez kwz s j;rcases splitGap53 h.modT (by decide) (0) with y|y;exact q2 Afy 2 x o y;rcases step53 k (0) with e0|e0;exact w15 AFX 20 J m n u8 h.b0 h.so h.cz u6 ez s l i0 o j y e0;exact w14 AFV 4 J m n u8 v2 h.cz u6 l i0 c0 o j y e0;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 x j;rcases splitGap53 h.q.hp (by decide) (63) with y|y;exact w16 AGb 31 J m n u8 h.cz u6 uk ez kwz s l i0 o t0 h0 y;rcases step53 T (10) with e0|e0;exact w16 AGd 0 J m n v2 h.cz uk ez s l i0 c0 o t0 h0 y e0;exact w14 AFV 5 J m n u8 v2 h.cz u6 uv uk l i0 c0 y e0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with x|⟨x,f0⟩;exact w16 AGd 1 J m n h.b0 h.so h.cz u6 v6 ut av s l i0 k0 m0 ve x;exact w15 AFX 21 J m n v2 h.cz u6 ut kz s l i0 c0 v0 ve f0
  ·exact w15 AFX 22 J m n t u8 h.b0 h.so u6 ut uv uk ez kwz s l i0
  ·exact w15 AFX 23 J m n t u8 h.b0 h.so h.cz u6 ut uv uk ez kwz s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.pay.pos
  have x:=h.q.he.1
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨s,l⟩|⟨s,l,m⟩|⟨s,l,m⟩|⟨s,l⟩;rcases hf with j|j;exact w16 AGd 2 J h.q.hc h.q.hL n h.q.he.2 h.q.hi h.q.hs h.cz t uv uk hg ie lf l j;exact w17 AGr 16 J h.q.hc h.q.hL n x h.q.ha h.q.hs h.b0 h.so h.cz t y av hg lf s l j;rcases hf with j|j;exact w16 AGd 3 J h.q.hc h.q.hL n x h.q.hs h.b0 h.so h.cz t y uv hg ie s m j;exact w17 AGr 17 J h.q.hc h.q.hL n x h.q.ha h.q.hs h.b0 h.so h.cz t y av hg lf l m j;exact w17 AGr 18 J n x h.b0 h.so h.cz t y h.pay.floor ut uv av cm gr her s l m;exact w17 AGr 19 J h.q.hL n x h.q.hi h.q.hv.2 h.q.ha h.cz y h.pay.floor uv cm gr her hw s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.1
  have m:=h.pay.pos
  have n:=h.q.hi
  have s:=h.q.hc
  have u0:=h.pay.pole.1
  have u1:=h.q.hv.2
  have u2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact w18 AGB 12 J s l n h.q.hv.1 h.q.ha h.b0 h.so h.cz m u0 av hg hs hL hX wax0 wax1 j;exact w18 AGB 13 J s l n u1 h.q.hK h.q.hs h.cz u2 um ut av hg hX lmu wax0 wax1 j;rcases nu with j|j;exact w18 AGB 14 J s l h.q.ha h.q.hs h.b0 h.so h.cz m u0 av rb hg hs xmu wax0 wax1 wax3 j;exact w17 AGr 20 J s l n u1 h.q.hs h.cz m um ut hg hk xmu wax0 wax1 wax3 j;rcases nu with j|j;exact w18 AGB 15 J s l h.q.ha h.q.hs h.b0 h.so h.cz m u0 av rb hg hs lmu xmu wax0 wax3 j;exact w17 AGr 21 J s l n u1 h.b0 h.so h.cz m um ut hg hk lmu xmu wax0 wax3 j;exact w16 AGd 4 J l n h.b0 h.so h.cz m ut uk ur cm hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact w18 AGB 16 J s h.q.hL l n u1 h.q.ha h.q.hK h.cz m u0 av hs lmu xmu g0x0 y j;rcases nearDiv53 nuq with x|⟨x,f0⟩;exact w18 AGB 17 J l n u1 h.q.hs h.cz u0 u2 um av cm hk lmu xmu g0x0 y j x;rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩;exact q1 Afw 4 g0x0 o;exact w18 AGB 18 J l h.b0 h.so h.cz h.limit m u2 ut av rb hk rv xmu g0x0 y j x d;exact w17 AGr 22 J l n h.b0 h.so h.cz m ut ur ie hk rv xmu y j x o d;exact w18 AGB 19 J l h.b0 h.so h.cz h.limit m u2 ut av cm rb hk rv xmu y j x d
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hX
  have s:=h.q.he.1
  have t:=h.q.ha
  have x:=h.pay.pos
  have u0:=h.q.hL
  have u1:=high.w2
  have u2:=h.pay.pole.1
  have u3:=h.q.hc
  have u4:=h.q.hi
  have u6:=high.w5
  have u7:=h.q.hv.1
  have u8:=h.q.he.2
  have v1:=h.pay.floor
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
   ·exact w17 AGr 23 J u3 s t h.q.hs h.b0 h.so h.cz x ut av hg lb m wax0 wax1 wax2 wax3
   ·exact w17 AGr 24 J u3 u0 s t h.q.hs h.b0 h.so h.cz x ut av hg lb m wax0 wax1 wax2
   ·exact w17 AGr 25 J u3 n s t h.q.hs h.b0 h.so h.cz x u2 av hg lb m wax0 wax1 wax2
   ·exact w17 AGr 26 J u3 u0 n s t h.q.hs h.b0 h.so h.cz x u2 av hg lb m wax0 wax1
   ·exact w17 AGr 27 J u3 s t h.q.hs h.b0 h.so h.cz x u2 av hg lb m wax0 wax1 wax2 wax3
   ·rcases step53 r (358) with d|d;rcases splitGap53 h.q.hp (by decide) (178) with l|l;exact q9 AfO 13 u8 u7 h.q.hv.2 t h.b0 hg la m wax0 l;exact q9 AfO 2 u7 t h.b0 h.so hg ie m wax0 d l;rcases h.uCases with l|⟨l,f0,o0,l0,w0⟩;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;rcases splitGap53 h.q.hp (by decide) (179) with j|j;exact w16 AGd 5 J u0 u4 h.b0 h.so h.cz x ut cm g0x0 wax0 wax1 wax2 d l o j;exact w16 AGd 6 J u0 s u4 h.b0 h.so h.cz x ut cm ie g0x0 wax0 wax1 wax2 l j;rcases splitGap53 h.q.hp (by decide) (179) with j|j;exact q6 AfG 12 u8 hg m wax0 j0 p0 j;exact w17 AGr 28 J u3 u0 u8 u4 h.cz x u2 av ie m wax0 wax1 wax2 j0 p0 j;rcases step53 k (333) with o|o;exact w17 AGr 29 J u3 u0 u7 h.b0 h.so h.cz x av hg ie m wax0 wax1 wax2 f0 o0 o;exact w17 AGr 30 J u3 u0 u4 h.b0 h.so h.cz x av hg ie m wax0 wax1 wax2 f0 o0 o
   ·rcases h.mains60 high with ⟨d,k0⟩|⟨d,k0,s0,m0⟩|⟨d,k0,s0,m0⟩|⟨d,k0,s0,m0,v0⟩|⟨d,k0,s0,m0,v0⟩;rcases h.cash67 with l|⟨l,f0⟩;exact w17 AGr 31 J n s t h.cz av cm ie lm u1 u6 g0x0 wax0 wax1 wax2 k0 l;exact w17 AGt 0 J n s t h.cz v1 av cm lm u1 u6 g0x0 wax0 wax1 wax2 k0 f0;rcases splitGap53 h.q.hp (by decide) (170) with l|l;rcases step53 p (1653) with o|o;exact q8 AFR 2 u8 u7 h.q.hv.2 t u1 wax0 m0 l o;exact w17 AGt 1 J u3 n t h.cz u2 av hg lm u1 wax0 wax1 wax2 k0 s0 l o;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;rcases step53 p (1679) with j|j;exact w17 AGt 2 J n s h.cz ut cm m g0x0 wax0 wax1 wax2 d k0 m0 l o j;exact w17 AGt 3 J n u4 h.cz ut cm ie m g0x0 wax0 wax1 wax2 d k0 l o j;exact w17 AGt 4 J n u4 h.cz ut av cm ie m u1 g0x0 wax0 wax1 wax2 m0 o j0;rcases h.vCases with l|⟨l,f0,o0,l0,w0,c1⟩;exact w17 AGt 5 J n u4 h.cz ut av cm lm m g0x0 wax0 wax1 wax2 d k0 m0 l;exact w17 AGt 6 J n u4 h.cz ut av cm m u1 g0x0 wax0 wax1 wax2 s0 m0 l f0;exact w17 AGt 7 J n s u7 h.q.hv.2 h.cz u2 av cm lm u1 u6 g0x0 wax0 wax1 wax2 m0;exact w17 AGt 8 J n s t h.cz u2 av cm ie lm u6 g0x0 wax0 wax1 wax2 m0 v0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w17 AGt 9 J u0 n s t h.cz x u2 v1 av cm m u1 u6 g0x0 wax0 wax1
    ·exact w17 AGt 10 J u0 n s h.b0 h.so h.cz x u2 v1 av cm lm u1 u6 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGt 11 J u0 n s t h.q.hs h.b0 h.so h.cz x u2 av lb m u1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGt 12 J u0 n s h.q.hs h.b0 h.so h.cz x u2 av la lb m u1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGt 13 J u0 n s t h.q.hs h.b0 h.so h.cz x ut av lb m u1 g0x0 g0x1 y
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
theorem A64Other73x195c3b4m1:Rules53 .a 64 ⟨6795913303973451082526313984,8308214524840706917287233120,-35455410786661863284835998720,6634832593518797804456265740,11092872799812133837961733620,-17727705393330931642417999360,-161080710454653278070048244,0,4924117959572970235033372064,2404351405836921871089366016,410076131230431323514022528,1011163982689661791286364032,-10218754482088914372123180448,2474389439277498446747376300,661905162591064770278192083,461720077843636391380657122,412398239879583074457896050⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hv.2
  have d:=h.q.he.1
  have u2:=h.q.hr
  have u5:=h.pay.pole.1
  have u7:=h.limit
  have u9:=h.pay.pos
  have v2:=h.q.hv.1
  have v3:=h.q.he.2
  have v5:=h.q.hi
  have v6:=hz.hw
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,l,i0,y0⟩|⟨s,l,i0,y0,f1⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l,i0⟩|⟨s,l⟩
  ·exact w15 AFX 24 J m h.b0 h.cz u9 u5 un ezr erz s l i0 y0
  ·exact w15 AFX 25 J m h.b0 u9 u5 un ezr erz s l i0 y0 f1
  ·rcases h.fix with c0|⟨c0,k0,s0⟩
   ·rcases h.noGPay with a0|⟨a0,f0⟩|a0
    ·exact w16 AGd 7 J m n x v2 y h.b0 h.cz u9 ut ez az v6 s l c0 a0
    ·exact w16 AGd 8 J m n x v3 v2 y h.b0 h.cz u7 re ut az s l c0 f0
    ·rcases h.zeros60 with ⟨o,j0⟩|⟨o,j0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩
     ·exact w16 AGd 9 J m n x d v2 y u2 h.b0 h.cz um erz az s l c0 j0
     ·exact w16 AGd 10 J m n x v3 v5 y u2 h.b0 h.cz u7 u5 ezr s l a0 j0
     ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 c0 j;exact w16 AGd 11 J m n x v3 v5 y h.b0 h.so h.cz u7 ut ezr s l p0 j;exact w16 AGd 12 J m n x d v2 y u2 h.b0 h.cz u5 ezr erz s l p0 j;exact w16 AF5 1 J m n x d v2 y h.b0 h.cz u7 ut ezr erz s l c0 j;exact w16 AF5 16 J m n x d u2 h.b0 h.cz u7 ut ez ezr erz s l j h0;exact w16 AGd 13 J m n x d y h.b0 h.cz ut ezr erz v6 s l c0 t0 j;exact w16 AF5 17 J m n x y u2 h.b0 h.cz u7 re ut ezr erz v6 s l j;exact w16 AF5 18 J m n x y u2 h.b0 h.cz u7 re ut ezr erz v6 s l j
     ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 c0 j;exact w16 AF5 19 J m n x v3 v5 y h.b0 h.cz u7 re ut ezr s l a0 j;exact w16 AGd 14 J m n x d y u2 h.b0 h.cz u5 un ezr s l t0 p0 j;exact w16 AF5 1 J m n x d v2 y h.b0 h.cz u7 ut ezr erz s l c0 j;exact w16 AF5 16 J m n x d u2 h.b0 h.cz u7 ut ez ezr erz s l j h0;exact w16 AGd 15 J m n x d u2 h.b0 h.cz ut ez ezr erz v6 s l p0 j;exact w16 AGd 16 J m n x d v2 y h.b0 h.cz u7 u5 un ezr erz s l j;exact w16 AF5 20 J m n x d v2 y u2 h.b0 h.cz u7 u5 ezr erz s l j
     ·exact w16 AGd 17 J m n x v2 y h.b0 h.cz ut ezr erz s l c0 t0 p0
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.neg hz with d0|⟨d0,u0⟩;rcases h.alignedZero73 o j0 with ⟨t,alignedPay⟩|⟨⟨t,b1⟩,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩|⟨t,alignedPay⟩;rcases alignedPay with g0|g0;exact w16 AGd 18 J m n x d y u2 h.b0 h.cz u5 ezr erz s l p0 t g0;exact w16 AF5 1 J m n x d v2 y h.b0 h.cz u7 ut ezr erz s l c0 g0;rcases alignedPay with g0|⟨g0,d1⟩;exact w16 AGd 19 J m n x d y u2 h.b0 h.cz u5 un ezr s l p0 b1 g0;exact w16 AGd 20 J m n x d y u2 h.b0 h.cz u7 u5 un ezr erz s l g0;exact w16 AGd 21 J m n x d y u2 h.b0 h.cz ut ezr erz v6 s l p0 t;rcases alignedPay with g0|g0;exact w16 AGd 22 J m n x d y u2 h.b0 h.cz u5 un ezr s l p0 t g0;exact w16 AF5 17 J m n x y u2 h.b0 h.cz u7 re ut ezr erz v6 s l g0;rcases alignedPay with g0|g0;exact w16 AGd 23 J m n x d y u2 h.b0 h.cz u5 ezr erz s l p0 t g0;exact w16 AF5 18 J m n x y u2 h.b0 h.cz u7 re ut ezr erz v6 s l g0;rcases h.zero67 with t|t|t|⟨t,b1⟩|t|t|t;exact q1 Afw 1 c0 t;exact w16 AF5 19 J m n x v3 v5 y h.b0 h.cz u7 re ut ezr s l a0 t;exact w16 AGd 24 J m n x d y u2 h.b0 h.cz u7 u5 ezr erz s l d0 t;exact w16 AGd 25 J m n x d v2 y h.b0 h.cz u7 un rb ezr s l d0 b1;exact w16 AGd 26 J m n x d h.q.ha h.b0 h.cz u7 u5 av ez s l j d0 t;exact w16 AGd 27 J m n x d y u2 h.b0 h.cz u5 un ezr s l a0 d0 t;exact w16 AGd 28 J m n x v5 y u2 h.b0 h.cz u7 u5 re ezr s l d0 t
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       exact w16 AGd 29 J m n x v5 y h.b0 h.cz u5 ezr s l a0 p0 h0 ve vr
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.alignedZero73 o j0 with ⟨d0,alignedPay⟩|⟨⟨d0,u0⟩,alignedPay⟩|⟨d0,alignedPay⟩|⟨d0,alignedPay⟩|⟨d0,alignedPay⟩;rcases alignedPay with t|t;exact w16 AGd 30 J m n x d y u2 h.b0 h.cz u5 ezr erz s l p0 d0 t;exact w16 AF5 1 J m n x d v2 y h.b0 h.cz u7 ut ezr erz s l c0 t;rcases alignedPay with t|⟨t,b1⟩;exact w16 AGd 31 J m n x d v2 h.b0 h.cz u5 un ez ezr s l p0 u0 t;exact w16 AGf 0 J m n x v2 y u2 h.b0 h.cz u7 ut ezr erz s l t b1;exact w16 AGf 1 J m n x d y u2 h.b0 h.cz ut ezr erz v6 s l p0 d0;rcases alignedPay with t|t;exact w16 AGf 2 J m n x d y u2 h.b0 h.cz u5 un ezr s l p0 d0 t;exact w16 AGf 3 J m n x d v2 y u2 h.b0 h.cz u7 u5 ezr erz s l t;rcases alignedPay with t|t;exact w16 AGf 4 J m n x d v2 y u2 h.b0 h.cz u5 ezr erz s l d0 t;exact w16 AF5 20 J m n x d v2 y u2 h.b0 h.cz u7 u5 ezr erz s l t
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       exact w16 AGf 5 J m n x v5 y h.b0 h.cz u5 rb ezr s l p0 h0 ve vr
   ·rcases h.cash67 with a0|⟨a0,f0⟩;exact w16 AGf 6 J m n x v3 v2 y h.b0 h.cz u7 re ut az s l s0 a0;exact w16 AGf 7 J m n x y u2 h.b0 h.cz u7 u9 re ezr erz az s l f0
  ·exact w15 AFX 26 J m n x y h.b0 u9 re ut rb ezr erz s l i0
  ·exact w16 AGf 8 J m n x d v2 u2 h.b0 h.cz v8 rb ez ezr erz az s l
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with a0|⟨a0,f0,o0⟩;rcases splitGap53 h.q.hp (by decide) (7) with o|o;exact w15 AFX 27 J m n v3 h.b0 h.cz u9 ut uk ez kwz s l i0 a0 o;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 a0 j;rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0;rcases step53 r (16) with t|t;exact w15 AFX 28 J m n h.b0 h.so h.cz u9 ut s l i0 c0 a0 o t;exact w17 AGt 14 J m n v5 h.b0 h.cz u9 ut ay s l i0 c0 a0 o h0 d0 t;rcases step53 k (0) with t|t;rcases step53 r (16) with g0|g0;exact w15 AFX 29 J m n h.b0 h.cz u9 ut kz s l i0 c0 a0 o g0;exact w15 AFX 30 J m n v2 h.b0 h.so h.cz u9 ut ez s l i0 a0 t g0;exact w15 AFX 31 J m n v3 v5 h.b0 h.cz u9 ut s l i0 c0 a0 o t;exact w16 AGf 9 J m n v3 h.b0 h.so h.cz u9 ut av ez s l i0 h0 n0 q0;exact w16 AGf 10 J m n v3 v5 y h.q.hs h.b0 h.cz u9 u5 av s l i0 h0 n0;exact w16 AGf 11 J m n h.q.hs h.b0 h.so h.cz u9 v8 uv rb ez s l i0 h0 n0;exact w16 AGf 12 J m n v3 h.b0 h.so h.cz u9 ut av ez s l i0 h0 n0 q0;exact w16 AGf 13 J m n v3 h.b0 h.so h.cz u9 ut av ez s l i0 h0 n0 q0;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;rcases splitGap53 h.q.hp (by decide) (7) with j|j;exact w16 AGf 14 J m n v3 h.b0 h.cz u9 av uk ez kwz s l i0 a0 o0 j;rcases splitGap53 h.modT (by decide) (0) with d0|d0;exact q2 Afy 2 a0 o d0;rcases step53 k (0) with t|t;exact w15 AFZ 0 J m n h.b0 h.so h.cz u9 ez s l i0 c0 o j d0 t;exact w15 AFZ 1 J m n v3 v5 h.b0 h.cz u9 s l i0 c0 o j d0 t;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 a0 j;rcases splitGap53 h.q.hp (by decide) (7) with d0|d0;exact w16 AGf 15 J m n v3 h.b0 h.cz u9 uk ez kwz s l i0 a0 t0 h0 d0;rcases step53 T (10) with t|t;exact w16 AGf 16 J m n v3 h.b0 h.cz uk ez s l i0 c0 o t0 h0 d0 t;exact w15 AFZ 2 J m n v3 h.b0 h.cz u9 uv uk s l i0 c0 d0 t
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with a0|⟨a0,f0⟩;exact w16 AGf 17 J m n h.b0 h.so h.cz u9 ut av ez s l i0 k0 m0 ve a0;rcases splitGap53 h.q.hp (by decide) (8) with o|o;exact q5 AFL 1 s c0 ve f0 o;exact w16 AGf 18 J m n d v5 y h.b0 h.cz v8 ut av s l i0 k0 a0 o
  ·exact w16 AGf 19 J m n x v3 h.q.ha h.b0 h.so u9 u5 v8 uv ez kwz s l i0
  ·exact w16 AGf 20 J m n x v3 h.q.ha h.b0 h.so h.cz u9 u5 v8 uv ez kwz s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  have y:=h.pay.pos
  have o:=h.pay.floor
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨s,l⟩|⟨s,l,m⟩|⟨s,l,m⟩|⟨s,l⟩;rcases hf with j|j;exact w16 AGf 21 J h.q.hc h.q.hL n t h.q.hi x h.q.hK h.b0 h.so h.cz y d um hg l j;exact w17 AGt 15 J h.q.hc h.q.hL n t x h.q.ha h.b0 h.so h.cz y d o av hg s l j;rcases hf with j|j;exact w17 AGt 16 J h.q.hc h.q.hL n t x h.q.ha h.q.hs h.b0 h.cz y o uv hg lf s m j;exact w17 AGt 17 J h.q.hc h.q.hL n t x h.q.ha h.b0 h.so h.cz y o ut av hg l m j;exact w17 AGt 18 J n t x h.b0 h.so h.cz y d o uv av cm gr her s l m;exact w17 AGt 19 J h.q.hL n t x h.b0 h.cz d o uv av cm ef gr her hw s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have d:=h.pay.pos
  have u2:=h.q.hv.2
  have u4:=h.pay.floor
  have u5:=h.q.hi
  have u6:=h.q.hc
  have u7:=h.pay.pole.1
  have u8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with x|x;exact w18 AGB 20 J u6 l u2 h.q.ha h.b0 h.so h.cz d u4 ut av hg hs lmu xmu wax0 wax1 x;exact w18 AGB 21 J u6 l u5 u2 h.q.hs h.b0 h.cz u4 um ut av hg hk hX lmu wax0 wax1 x
   ·rcases nu with x|x;exact w18 AGB 22 J u6 l u2 h.q.ha h.b0 h.so h.cz d u4 ut av hg hs xmu wax0 wax1 wax3 x;exact w17 AGt 20 J u6 l u5 u2 h.q.hK h.q.hs h.b0 h.cz d um ut hg xmu wax0 wax1 wax3 x
   ·rcases nu with x|x;exact w18 AGB 23 J u6 l u2 h.q.ha h.b0 h.so h.cz d u7 u4 av hg hs lmu xmu wax0 wax3 x;exact w17 AGt 21 J u6 l u2 h.b0 h.so h.cz d u7 uv rb hg hk lmu xmu wax0 wax3 x
   ·rcases nu with x|x
    ·exact w18 AGB 24 J u6 l u5 u2 h.b0 h.so h.cz h.limit d u7 re av cm lmu xmu wax0 wax2 x
    ·rcases h.vCases with a0|⟨a0,f0,o0,l0,w0,c1⟩
     ·rcases nearDiv53 nuq with o|⟨o,j0⟩;exact w18 AGB 25 J l u8 u2 h.q.ha h.b0 h.so h.cz u4 uv cm rb hk g0x0 wax0 wax1 wax2 x o;rcases h.cash67 with j|⟨j,h0⟩;rcases step53 k (-1) with m|m;exact q6 AFN 0 l u8 h.q.hs re ie hk m;rcases step53 i (0) with n|n;rcases step53 k (0) with s|s;exact w16 AGf 22 J h.b0 h.so h.cz d re ut cm hk g0x0 wax0 wax1 wax2 a0 j n s;exact w16 AGf 23 J l u5 h.b0 h.cz d re ut cm hk g0x0 wax1 wax2 a0 o j s;exact w16 AGf 24 J l u2 h.b0 h.cz d re ut cm hk g0x0 wax1 wax2 o j m n;rcases h.uCases with m|⟨m,u0,h1,k1,m1⟩;rcases splitGap53 h.modT (by decide) (0) with n|n;exact q2 Afy 2 j m n;exact w16 AGf 25 J l h.b0 h.so h.cz d re cm hk g0x0 wax1 wax2 a0 o m n;rcases step53 T (7) with n|n;rcases splitGap53 h.modT (by decide) (1) with s|s;exact w17 AGt 22 J l h.b0 h.cz re av uk cm ie hk g0x0 wax0 wax1 wax2 a0 h0 m s;exact q2 AFH 0 m n s;rcases splitGap53 h.modT (by decide) (1) with s|s;exact w17 AGt 23 J l u2 h.b0 h.so h.cz d av ur cm hk g0x0 wax1 wax2 o h0 n s;exact w16 AGf 26 J l h.b0 h.so h.cz d re uv uk cm g0x0 wax1 wax2 o m s
     ·have vr:=hv a0
      rcases nearDiv53 nuq with o|⟨o,j0⟩;exact w18 AGB 26 J l u2 h.b0 h.so h.cz d u7 u4 av cm hk g0x0 wax0 wax1 wax2 x f0 o;rcases splitGap53 h.q.hp (by decide) (0) with j|j;exact q2 Afy 1 l vr j;rcases step53 k (2) with m|m;exact w17 AGt 24 J h.b0 h.so h.cz u7 u4 av cm ie hk g0x0 wax1 wax2 f0 l0 o j m;exact w17 AGt 25 J l u5 u2 h.b0 h.cz d u7 av cm hk g0x0 wax1 wax2 f0 o j m
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with x|x
   ·exact w18 AGB 27 J l u8 u2 h.q.ha h.b0 h.so h.cz u7 u4 av cm rb hs lmu xmu g0x0 y x
   ·rcases nearDiv53 nuq with a0|⟨a0,f0⟩
    ·exact w17 AGt 26 J l u5 u2 h.b0 h.so h.cz d um ut cm hk lmu xmu g0x0 y x a0
    ·rcases h.bucket hg with o|⟨o,j0⟩|⟨o,j0⟩|⟨o,j0⟩
     ·exact q1 Afw 3 g0x0 o
     ·exact w17 AGt 27 J l u8 h.b0 h.so h.cz d ut uv hk rv xmu g0x0 y a0 f0 j0
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.cash67 with m|⟨m,u0⟩;rcases step53 k (-1) with n|n;exact q6 AFN 0 l u8 h.q.hs re ie hk n;rcases step53 i (0) with s|s;rcases step53 k (0) with r0|r0;exact w17 AGt 28 J h.b0 h.so h.cz d re ut hk xmu y a0 f0 o j0 j m s r0;exact w17 AGt 29 J l u5 h.b0 h.cz d re ut hk xmu y a0 f0 o j0 j m r0;exact w17 AGt 30 J l u2 h.b0 h.cz d re ut hk xmu y a0 f0 o j0 m n s;rcases h.uCases with n|⟨n,b1,n1,j1,e1⟩;rcases splitGap53 h.modT (by decide) (0) with s|s;exact q2 Afy 2 m n s;exact w17 AGt 31 J l h.b0 h.so h.cz d re hk xmu y a0 f0 o j0 j n s;rcases step53 T (7) with s|s;rcases splitGap53 h.modT (by decide) (1) with r0|r0;exact w18 AGB 28 J l h.b0 h.cz re av uk ie hk xmu y a0 f0 o j0 j u0 n r0;exact q2 AFH 0 n s r0;rcases splitGap53 h.modT (by decide) (1) with r0|r0;exact q2 AFH 1 um s r0;exact w17 AGv 0 J l u2 h.q.hs h.b0 h.cz d uv uk xmu y a0 f0 o j0 j j1 r0
      ·have vr:=hv j
       rcases splitGap53 h.q.hp (by decide) (0) with m|m;exact q2 Afy 1 l vr m;rcases step53 k (2) with n|n;exact q6 AfG 9 u5 ie hk j q0 m n;exact w17 AGv 1 J l u5 u2 h.b0 h.cz d ut hk xmu y a0 f0 o j0 a1 m n
     ·exact w18 AGB 29 J l u8 u2 h.b0 h.so h.cz u4 ut uv av cm hk rv xmu y a0 f0 j0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=high.eq
  have s:=h.q.hv.2
  have t:=h.q.hX
  have x:=h.pay.pos
  have u0:=h.q.hL
  have u1:=high.w2
  have u3:=h.q.hc
  have u4:=h.q.ha
  have u5:=h.pay.pole.1
  have u6:=h.q.hv.1
  have u9:=h.pay.floor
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
   ·exact w17 AGv 2 J u3 l u4 h.q.hs h.b0 h.cz x u5 av hg ie hw m wax0 wax1 wax2 wax3
   ·exact q8 AfK 6 u6 s u4 h.b0 h.so hg hw m wax0
   ·exact w17 AGv 3 J u3 t l s u4 h.b0 h.so h.cz x u5 u9 av hg m wax0 wax1 wax2
   ·exact w17 AGv 4 J u3 u0 t l h.q.hi s u4 h.b0 h.cz x u5 um hg la m wax0 wax1
   ·exact w17 AGv 5 J u3 l s h.b0 h.so h.cz x u5 av la m u1 wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (21) with d|d;exact q9 AFT 1 l u6 s u4 h.b0 hg la m wax0 d;rcases h.vCases with n|⟨n,f0,o0,l0,w0,c1⟩;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;rcases h.highCash64 high with ⟨j,h0⟩|j|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;rcases splitGap53 h.modT (by decide) (0) with d0|d0;exact w17 AGv 6 J u3 u0 l s h.b0 h.so h.cz x av hg m wax0 wax1 wax2 j d0;exact w16 AGf 27 J u0 l h.b0 h.so h.cz x cm g0x0 wax0 wax1 wax2 d n o d0;rcases step53 i (0) with d0|d0;exact w17 AGv 7 J u3 u0 l u4 h.b0 h.cz x ut av hg la m wax0 wax1 wax2 n d0;exact w17 AGv 8 J u0 h.b0 h.cz x ut cm ie m g0x0 wax0 wax1 wax2 d n o j d0;exact w17 AGv 9 J u3 u0 l s h.b0 h.so h.cz x ut hg m wax0 wax1 wax2 n j h0;exact w17 AGv 10 J u3 u0 l h.q.hi s h.b0 h.so h.cz x ut uv m wax0 wax1 wax2 d n0;exact w17 AGv 11 J u3 u0 l s h.b0 h.so h.cz x ut av hg m wax0 wax1 wax2 n t0;rcases splitGap53 h.q.hp (by decide) (22) with o|o;exact q6 AFN 2 l hg m wax0 f0 l0 o;exact w17 AGv 12 J u0 l h.q.hi h.b0 h.cz x ut av cm ie m g0x0 wax0 wax1 wax2 f0 o
   ·rcases h.mains60 high with ⟨d,k0⟩|⟨d,k0,s0,m0⟩|⟨d,k0,s0,m0⟩|⟨d,k0,s0,m0,v0⟩|⟨d,k0,s0,m0,v0⟩;rcases h.cash67 with n|⟨n,f0⟩;exact w17 AGv 13 J t l u6 h.b0 h.cz av cm ie lm u1 high.w5 g0x0 wax0 wax1 wax2 k0 n;exact w17 AGv 14 J t l h.q.hi s u4 h.b0 h.cz u9 av cm lm m g0x0 wax0 wax1 wax2 f0;rcases splitGap53 h.q.hp (by decide) (20) with n|n;exact w17 AGv 15 J u3 t l s u4 h.b0 h.cz u5 av m u1 wax0 wax1 wax2 k0 m0 n;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;rcases step53 p (158) with j|j;exact w17 AGv 16 J t l h.b0 h.cz ut cm ie m g0x0 wax0 wax1 wax2 d k0 m0 n j;rcases step53 a (0) with d0|d0;exact w17 AGv 17 J t h.b0 h.cz u5 av cm m u1 g0x0 wax0 wax1 wax2 m0 n o j d0;exact w17 AGv 18 J t h.b0 h.cz ut cm m g0x0 wax0 wax1 wax2 d k0 s0 n o j d0;exact w17 AGv 19 J t l s h.b0 h.cz ut av cm m u1 g0x0 wax0 wax1 wax2 m0 o j0;rcases h.vCases with n|⟨n,f0,o0,l0,w0,c1⟩;rcases step53 i (0) with o|o;exact w17 AGv 20 J t l u4 h.b0 h.cz ut cm lm m g0x0 wax0 wax1 wax2 d m0 n o;exact q3 AfA 10 l s k0 o;exact w17 AGv 21 J t l h.b0 h.cz ut av cm m u1 g0x0 wax0 wax1 wax2 s0 m0 n f0;exact w17 AGv 22 J t h.q.he.1 u6 s h.b0 h.cz u5 um av cm u1 high.w5 g0x0 wax0 wax1 wax2 m0;exact w17 AGv 23 J t h.q.he.1 u6 s h.b0 h.cz ut cm m u1 high.w5 g0x0 wax0 wax1 wax2 d m0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w17 AGv 24 J u0 t l s h.b0 h.cz x u9 ut av cm lm u1 high.w5 g0x0 wax0 wax1
    ·exact w17 AGv 25 J u0 t l s h.b0 h.cz x ut uv av cm lm lb u1 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGv 26 J u0 t l s h.b0 h.so h.cz x ut av la m u1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGv 27 J u0 t l s h.b0 h.so h.cz x ut av la m u1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGv 28 J u0 t l s h.b0 h.so h.cz x ut av la m u1 g0x0 g0x1 y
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
theorem A64Trim73x0u14208b1n1c1p8:RulesB72 .a 64 ⟨40979578859255115057885590436105856099673444048,40979578859255115057885590436105856099673444048,-139176617972496722615916846064710466135790816368,14475311248316126989739443914574776823595390812,55112997737932234318218979117780456244300017372,-69588308986248361307958423032355233067895408184,10449016039606792839542697059673502049384938364,0,34069780344872097864226705194637363602111960800,0,2492884960094763968894242762886529631730939160,-9598037432841473892321288880344024592583487852,-52387415310342466489080842702209467156131060508,16353494565538606974828818493425934529013741184,2875919724123987263002199117161157708399176887,0,2725582427589767829138136415570989088168956864⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have y:=h.q.he.1
  have d:=h.q.hv.2
  have u3:=h.q.hr
  have u4:=h.pay.pos
  have u5:=h.limit
  have v1:=h.q.hv.1
  have v3:=h.q.hi
  have v4:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,l,i0,y0⟩|⟨s,l,i0,y0,f1⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l,i0⟩|⟨s,l⟩
  ·rcases splitGap53 h.modT (by decide) (0) with c0|c0;exact w15 AFZ 3 J m v3 h.cz u4 h.pay.pole.1 ezr erz boost0 s l y0 c0;exact w15 AFZ 4 J m h.cz u4 un rb ezr erz boost1 s l y0 c0
  ·rcases splitGap53 h.modT (by decide) (0) with c0|c0;exact w15 AFZ 5 J m v3 u4 h.pay.pole.1 ezr erz boost0 s l y0 f1 c0;exact w15 AFZ 6 J m u4 un rb ezr erz boost1 s l y0 f1 c0
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0
   ·exact w16 AGf 28 J m n v1 d h.cz u4 ut ez az hz.hw boost0 boost1 s l c0
   ·exact w16 AGf 29 J m n y v3 u3 h.cz u5 av ez hz.hw boost0 boost1 s l k0
   ·rcases h.fix with t|⟨t,f0,o0⟩
    ·rcases h.zeros60 with ⟨o,j0⟩|⟨o,j0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩|⟨o,j0,t0,p0⟩
     ·exact w16 AF5 21 J m n y h.q.ha h.cz u4 ez ezr az hz.hw boost0 boost1 s l j0
     ·exact w16 AF5 22 J m n y h.cz u5 u4 un ez ezr boost0 boost1 s l c0 j0
     ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 t j;exact w16 AGf 30 J m n y h.cz u5 rb ez ezr boost0 boost1 s l c0 p0 j;exact w16 AGf 31 J m n y v1 d u3 h.cz ezr erz boost0 s l t p0 j;exact w16 AF5 23 J m n y v1 d h.cz u5 ut ezr erz boost0 s l t j;exact w16 AF5 6 J m n y v1 d h.cz u5 un ezr boost0 s l t j h0;exact w16 AGh 0 J m n y d u3 h.cz ut ezr erz boost0 s l t t0 j;exact w16 AF5 24 J m n y d u3 h.cz u5 ut ezr erz boost0 s l t j;exact w16 AF5 2 J m n y d u3 h.cz u5 ut ezr erz boost0 s l t j
     ·rcases h.alignedZero73 o j0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with x|x;exact w16 AGh 1 J m n y d u3 h.cz ezr erz boost0 s l t p0 j x;exact w16 AGh 2 J m n y v1 h.cz u5 ut ez ezr erz boost0 s l t x;rcases alignedPay with x|⟨x,u0⟩;exact w16 AGh 3 J m n y d u3 h.cz un ezr boost0 s l t p0 h0 x;exact w16 AF5 6 J m n y v1 d h.cz u5 un ezr boost0 s l t x u0;exact w16 AGh 4 J m n y d u3 h.cz ut ezr erz boost0 s l t p0 j;rcases alignedPay with x|x;exact w16 AGh 5 J m n y v1 d h.cz un ezr boost0 s l t p0 j x;exact w16 AGh 6 J m n y v1 d h.cz u5 un ezr erz boost0 s l t x;rcases alignedPay with x|x;exact w16 AGh 7 J m n y d u3 h.cz ezr erz boost0 s l t p0 j x;exact w16 AF5 2 J m n y d u3 h.cz u5 ut ezr erz boost0 s l t x
     ·exact w16 AGh 8 J m n v1 d h.cz ut ezr erz boost0 s l t t0 p0
     ·rcases h.neg hz with j|⟨j,h0⟩
      ·rcases h.vCases with x|⟨x,u0,h1,k1,m1,u1⟩
       ·rcases h.alignedZero73 o j0 with ⟨e0,alignedPay⟩|⟨⟨e0,b1⟩,alignedPay⟩|⟨e0,alignedPay⟩|⟨e0,alignedPay⟩|⟨e0,alignedPay⟩;rcases alignedPay with g0|g0;exact w16 AGh 9 J m n y d u3 h.cz ezr erz boost0 s l t p0 e0 g0;exact w16 AGh 10 J m n y v1 u3 h.cz u5 ut ez erz boost0 s l t g0;rcases alignedPay with g0|⟨g0,d1⟩;exact w16 AGh 11 J m n y d u3 h.cz un ezr boost0 s l t p0 b1 g0;exact w16 AGh 12 J m n y d u3 h.cz u5 un ezr boost0 s l t g0 d1;exact w16 AGh 13 J m n y d u3 h.cz ut ezr erz boost0 s l t p0 e0;rcases alignedPay with g0|g0;exact w16 AGh 14 J m n y d u3 h.cz un ezr boost0 s l t p0 e0 g0;exact w16 AF5 24 J m n y d u3 h.cz u5 ut ezr erz boost0 s l t g0;rcases alignedPay with g0|g0;exact w16 AGh 15 J m n y d u3 h.cz ezr erz boost0 s l t p0 e0 g0;exact w16 AF5 2 J m n y d u3 h.cz u5 ut ezr erz boost0 s l t g0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 AGh 16 J m n d h.cz ez ezr erz boost0 s l t p0 j u0 vr
      ·rcases h.zero67 with x|x|x|⟨x,u0⟩|x|x|x;exact q1 Afw 1 t x;exact w16 AF5 22 J m n y h.cz u5 u4 un ez ezr boost0 boost1 s l c0 x;exact w16 AGh 17 J m n y d u3 h.cz u5 ezr erz boost0 s l t j x;exact w16 AGh 18 J m n y d u3 h.cz u5 un ezr boost0 s l t j u0;exact w16 AGh 19 J m n y d h.q.ha h.cz u5 av erz boost0 s l t j x;exact w16 AGh 20 J m n y d u3 h.cz u5 un ezr boost0 s l t j x;exact w16 AGh 21 J m n y d u3 h.cz un ezr boost0 s l c0 t j x
     ·rcases h.alignedZero73 o j0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with x|x;exact w16 AGh 22 J m n y d u3 h.cz ezr erz boost0 s l t p0 j x;exact w16 AF5 23 J m n y v1 d h.cz u5 ut ezr erz boost0 s l t x;rcases alignedPay with x|⟨x,u0⟩;exact w16 AGh 23 J m n y h.cz re un ez ezr boost0 s l t p0 h0 x;exact w16 AF5 6 J m n y v1 d h.cz u5 un ezr boost0 s l t x u0;exact w16 AGh 24 J m n y d u3 h.cz ut ezr erz boost0 s l t p0 j;rcases alignedPay with x|x;exact w16 AGh 25 J m n y v1 d h.cz un ezr boost0 s l t p0 j x;exact w16 AGh 26 J m n y v1 d u3 h.cz u5 ezr erz boost0 s l t x;rcases alignedPay with x|x;exact w16 AGh 27 J m n y d u3 h.cz ezr erz boost0 s l t p0 j x;exact w16 AF5 2 J m n y d u3 h.cz u5 ut ezr erz boost0 s l t x
    ·exact w16 AF5 21 J m n y h.q.ha h.cz u4 ez ezr az hz.hw boost0 boost1 s l o0
  ·exact w16 AGh 28 J m n y h.q.ha u5 u4 rb ez ezr erz boost0 boost1 s l i0
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0;exact w16 AGh 29 J m n v1 d h.cz u4 ut ez az hz.hw boost0 boost1 s l c0;exact w16 AGh 30 J m n d h.cz u5 u4 re ezr erz az boost0 boost1 s l k0;exact w16 AGh 31 J m n d h.cz re av ez ezr az hz.hw boost0 boost1 s l c0
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with t|⟨t,f0,o0⟩;rcases splitGap53 h.q.hp (by decide) (7) with o|o;exact w15 AFZ 7 J m n v4 h.cz u4 ut uk ez kwz boost0 s i0 t o;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 t j;rcases splitGap53 (remAeps73 a) (by decide) (0) with x|x;rcases step53 r (16) with e0|e0;exact w15 AFZ 8 J m n v3 h.b0 h.so h.cz u4 ut boost0 s i0 c0 t o e0;exact w17 AGv 29 J m n v3 h.cz u4 ut ay boost0 s i0 c0 t o h0 x e0;rcases step53 k (0) with e0|e0;exact w15 AFZ 9 J m n v3 h.b0 h.so h.cz u4 ut boost0 s i0 c0 t o e0;exact w15 AFZ 10 J m n v4 v3 h.cz u4 ut boost0 s i0 c0 t o e0;exact w16 AGj 0 J m n v4 h.b0 h.so h.cz u4 uv ez boost0 boost1 s i0 h0 n0 q0;exact w16 AGj 1 J m n v4 v3 d h.cz u4 ut uk boost0 s i0 t h0 n0;exact w16 AGj 2 J m n h.q.hs h.cz u4 h.pay.floor uv rb ez boost0 boost1 s i0 h0 n0;exact w16 AGj 3 J m n h.q.hs h.b0 h.so h.cz av rb ez boost0 boost1 s i0 h0 n0 q0;exact w16 AGj 4 J m n h.q.hs h.b0 h.so h.cz u4 av ez boost0 boost1 s i0 h0 n0 q0;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;rcases splitGap53 h.q.hp (by decide) (7) with j|j;exact q6 AFN 3 v1 ez kwz s j;rcases splitGap53 h.modT (by decide) (0) with x|x;exact q2 Afy 2 t o x;exact w15 AFZ 11 J m n v4 v3 h.q.hs h.cz u4 un boost1 s i0 c0 j x;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 t j;rcases splitGap53 h.q.hp (by decide) (7) with x|x;exact w16 AGj 5 J m n v4 h.cz uk ez kwz boost0 boost1 s i0 o t0 h0 x;exact w16 AGj 6 J m n v3 h.cz uv av ez boost0 boost1 s i0 c0 z0 h0 x
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with t|⟨t,f0⟩;exact w15 AFZ 12 J m n v3 h.cz u4 ut ez kz boost0 s i0 c0 v0 t;rcases splitGap53 h.q.hp (by decide) (8) with o|o;exact q5 AFL 1 s c0 ve f0 o;exact w16 AGj 7 J m n v3 d h.cz u4 av boost0 s i0 k0 v0 t o
  ·exact w15 AFZ 13 J m n v4 h.b0 h.so u4 uv rb ez kwz boost0 boost1 s l i0
  ·exact w15 AFZ 14 J m n v4 h.b0 h.so h.cz u4 uv rb ez kwz boost0 boost1 s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hv.2
  have x:=h.pay.floor
  have y:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨s,l⟩|⟨s,l,m⟩|⟨s,l,m⟩|⟨s,l⟩;rcases hf with j|j;exact w17 AGv 30 J h.q.hc h.q.hL n t h.q.hK h.b0 h.cz x ut av hg ef lf boost0 boost1 l j;exact w17 AGv 31 J h.q.hc h.q.hL n t h.q.ha h.b0 h.so h.cz y x av hg boost0 boost1 s l j;rcases hf with j|j;exact w16 AGj 8 J h.q.hc h.q.hL n t h.q.hs h.cz y uv hg lf boost0 boost1 s m j;exact w17 AGx 0 J h.q.hc h.q.hL n t h.q.ha h.b0 h.so h.cz y x av hg boost0 boost1 l m j;exact w17 AGx 1 J n t h.q.ha h.b0 h.so h.cz y x uv cm gr her boost0 boost1 s l m;exact w17 AGx 2 J h.q.hL n t h.b0 h.cz x uv av cm ef gr her hw boost0 boost1 s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.pay.pos
  have u1:=h.q.hv.2
  have u3:=h.pay.floor
  have u4:=h.q.ha
  have u5:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m|m;exact w18 AGB 30 J u5 n u1 u4 h.b0 h.so h.cz s u3 av hg hs boost0 boost1 lmu wax0 wax1 m;exact w17 AGx 3 J u5 n u1 h.q.hs h.cz s uv rb hg hk boost0 boost1 lmu wax0 wax1 m
   ·rcases nu with m|m;exact w18 AGB 31 J u5 n u1 u4 h.b0 h.so h.cz s u3 av hg hs boost0 boost1 wax0 wax1 wax3 m;exact w18 AGD 0 J u5 n u1 u4 h.q.hs h.cz s u3 uv hg hk boost0 boost1 wax0 wax1 wax3 m
   ·rcases nu with m|m;exact w18 AGD 1 J u5 n u1 u4 h.q.hs h.cz s u3 av hg hs boost0 boost1 lmu wax0 wax3 m;exact w18 AGD 2 J u5 n u1 u4 h.b0 h.so h.cz s u3 uv hg hk boost0 boost1 lmu wax0 wax3 m
   ·rcases nu with m|m
    ·exact w18 AGD 3 J u5 h.q.hL n h.q.hi u1 h.q.hK h.cz h.limit s re av cm boost0 boost1 lmu wax2 m
    ·rcases h.vCases with x|⟨x,f0,o0,l0,w0,c1⟩
     ·rcases nearDiv53 nuq with o|⟨o,j0⟩;exact w18 AGD 4 J n h.q.hv.1 u1 u4 h.q.hK h.cz u3 uv cm hk boost0 boost1 g0x0 wax0 wax2 m o;rcases h.cash67 with j|⟨j,h0⟩;rcases step53 k (0) with l|l;exact w16 AGj 9 J h.b0 h.so h.cz s re ut cm ie hk boost0 g0x0 wax0 wax2 x j l;exact w16 AGj 10 J n h.cz s re ut ue cm hk boost0 g0x0 wax0 wax2 x j l;rcases h.uCases with l|⟨l,u0,h1,k1,m1⟩;rcases splitGap53 h.modT (by decide) (0) with d|d;exact q2 Afy 2 j l d;exact w18 AGD 5 J n h.b0 h.so h.cz s h.oddLimit re un av yn cm hk boost1 g0x0 wax2 o h0 d;exact w17 AGx 4 J n u1 h.cz ut uv uk cm hk boost1 g0x0 wax2 o h0 l h1 k1
     ·have vr:=hv x
      rcases nearDiv53 nuq with o|⟨o,j0⟩;exact w18 AGD 6 J n h.q.hi u1 h.q.hs h.cz s av cm hk boost0 boost1 g0x0 wax0 wax2 m f0 o;rcases splitGap53 h.q.hp (by decide) (0) with j|j;exact q2 Afy 1 n vr j;rcases step53 k (2) with l|l;exact w17 AGx 5 J h.q.hi h.cz u3 av cm ie hk boost0 g0x0 wax2 f0 l0 w0 o j l;exact w17 AGx 6 J n h.q.hi u1 h.cz s av cm hk boost0 g0x0 wax0 wax2 f0 w0 j l
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m|m
   ·exact w18 AGD 7 J h.q.hL n h.q.hv.1 u1 u4 h.q.hK h.cz u3 av cm hs boost0 boost1 lmu g0x0 y m
   ·rcases nearDiv53 nuq with x|⟨x,f0⟩
    ·exact w18 AGD 8 J n u1 u4 h.b0 h.so h.cz s u3 uv cm hk boost0 boost1 lmu g0x0 y m x
    ·rcases h.bucket hg with o|⟨o,j0⟩|⟨o,j0⟩|⟨o,j0⟩
     ·exact q1 Afw 3 g0x0 o
     ·exact w18 AGD 9 J n h.q.hs h.cz h.limit s uv av rb hk rv boost0 boost1 g0x0 y x f0 j0
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.cash67 with l|⟨l,u0⟩;rcases step53 k (0) with d|d;exact w17 AGx 7 J h.b0 h.so h.cz s re ut ie hk boost0 y x f0 o j0 j l d;exact w17 AGx 8 J n h.cz s re ut ue hk boost0 y x f0 o j0 j l d;rcases h.uCases with d|⟨d,b1,n1,j1,e1⟩;rcases splitGap53 h.modT (by decide) (0) with g0|g0;exact q2 Afy 2 l d g0;exact w18 AGD 10 J h.b0 h.so h.cz s u3 re un av hk rv boost1 y x f0 o j0 u0 g0;exact w18 AGD 11 J n u1 h.cz uv av hk boost0 boost1 y x f0 o j0 j u0 j1 e1
      ·have vr:=hv j
       rcases splitGap53 h.q.hp (by decide) (0) with l|l;exact q2 Afy 1 n vr l;rcases step53 k (2) with d|d;exact w18 AGD 12 J h.b0 h.so h.cz u3 av ie hk boost0 y x f0 o j0 h0 q0 a1 l d;exact w17 AGx 9 J n h.q.hi u1 h.cz s uv hk boost0 y x f0 o j0 a1 l d
     ·exact w18 AGD 13 J n h.q.hs h.cz h.limit s uv av cm rb hk rv boost0 boost1 y x f0 j0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.q.hv.2
  have s:=high.eq
  have x:=h.q.hL
  have d:=h.pay.pos
  have u0:=high.w2
  have u1:=h.q.hc
  have u2:=high.w5
  have u3:=h.q.hv.1
  have u4:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q7 AFP 0 u3 m u4 h.q.hs hg hw s wax0
   ·exact w17 AGx 10 J u1 x l m h.b0 h.cz d av hg la lb hw s boost0 boost1 wax0 wax2
   ·exact w17 AGx 11 J u1 l m h.b0 h.cz d av hg la lb hw s boost0 boost1 wax0 wax1 wax2
   ·exact w17 AGx 12 J u1 x l m h.b0 h.cz d av hg la lb hw s boost0 boost1 wax0 wax1
   ·exact w17 AGx 13 J u1 l m h.b0 h.so h.cz d h.pay.floor av la s u0 boost0 boost1 wax0 wax1 wax3
   ·rcases h.vCases with n|⟨n,k0,s0,m0,v0,l1⟩;rcases splitGap53 h.modT (by decide) (0) with t|t;rcases splitGap53 h.q.hp (by decide) (21) with o|o;exact q9 AFT 2 l u3 m u4 h.b0 h.so hg s wax0 o;rcases h.uCases with j|⟨j,h0,n0,q0,a1⟩;exact w17 AGx 14 J u1 x l h.q.hi h.b0 h.cz d av cm la s boost0 wax2 n t o j;exact w17 AGx 15 J u1 x l m h.b0 h.so h.cz d av hg s boost0 boost1 wax0 wax2 n n0;exact w17 AGx 16 J u1 x l m h.b0 h.cz d un av hg la s boost1 wax0 wax2 n t;rcases splitGap53 h.q.hp (by decide) (22) with t|t;exact q6 AFN 2 l hg s wax0 k0 m0 t;exact w17 AGx 17 J x l h.q.hi h.cz d av cm ie s boost0 g0x0 wax0 wax2 k0 v0 t
   ·rcases h.mains60 high with ⟨n,k0⟩|⟨n,k0,s0,m0⟩|⟨n,k0,s0,m0⟩|⟨n,k0,s0,m0,v0⟩|⟨n,k0,s0,m0,v0⟩;exact w17 AGx 18 J m u4 h.cz d av cm lm u0 u2 boost0 boost1 g0x0 wax0 wax1 wax2 k0;rcases splitGap53 h.q.hp (by decide) (20) with t|t;exact w17 AGx 19 J u1 l m u4 h.cz av s u0 boost0 wax0 wax1 wax2 n k0 m0 t;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;exact w17 AGx 20 J l h.cz ut cm ie s boost0 g0x0 wax0 wax1 wax2 n k0 m0 t o;exact w17 AGx 21 J l m h.cz av cm s u0 boost0 g0x0 wax0 wax1 wax2 n m0 o j0;rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;rcases step53 b (0) with o|o;rcases step53 i (0) with j|j;exact w17 AGx 22 J l h.cz ut av cm lm s boost0 g0x0 wax0 wax1 wax2 n m0 t j;exact q3 AfA 10 l m k0 j;exact q4 AfC 1 l m h.bi k0 o;exact w17 AGx 23 J l h.cz av cm s u0 boost0 g0x0 wax0 wax1 wax2 n s0 m0 t f0;exact w17 AGx 24 J l u3 h.cz av cm ie lm u0 u2 boost0 boost1 g0x0 wax0 wax1 wax2 m0;exact w17 AGx 25 J l u3 u4 h.cz av cm ie lm u2 boost0 boost1 g0x0 wax0 wax1 wax2 m0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨n,k0⟩|⟨n,k0,s0,m0⟩|⟨n,k0,s0,m0⟩|⟨n,k0,s0,m0,v0⟩|⟨n,k0,s0,m0,v0⟩;exact w17 AGx 26 J x m u4 h.cz d av cm lm lb u2 boost0 boost1 g0x0 wax0 wax1 k0;exact w17 AGx 27 J x l u3 m h.cz ut cm s u0 boost0 boost1 g0x0 wax0 wax1 k0 m0;exact w17 AGx 28 J x l h.cz d ut cm lm u0 u2 boost0 boost1 g0x0 wax0 wax1 k0 m0;exact w17 AGx 29 J x h.q.he.1 u3 m h.cz h.limit av cm u0 u2 boost0 boost1 g0x0 wax0 wax1 m0;exact w17 AGx 30 J x h.q.he.1 u3 m h.cz av cm lm u0 u2 boost0 boost1 g0x0 wax0 wax1 m0
    ·exact w17 AGx 31 J x l m h.cz d h.pay.floor av cm lm lb u0 u2 boost0 boost1 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGz 0 J x l m h.b0 h.so h.cz d av la hw s u0 boost0 boost1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGz 1 J x l m u4 h.b0 h.so h.cz d av hw s u0 boost0 boost1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AGz 2 J x l m h.b0 h.so h.cz d av la lb hw s u0 boost0 boost1 g0x1 y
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
theorem G1024Pay73Mainx1028a0n0S:Rules53 .g 1024 ⟨1621743796222315910323200,1621743796222315910323200,-1983029732816835128374144,408318120319269723315060,1197026604348232255593100,-1605344724667501978908160,-309029249477267935616140,0,45178765484594939146915,2758725259156971384169344,29174078271799298432000,43676061785915276224000,-640316317502726682551090,0,62591895144679084053380,16233589777801752691510,37916440843400565362560⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.hv.1
  have d:=h.q.hr
  have u1:=h.q.he.1
  have u2:=h.pay.pole.1
  have u3:=h.q.hv.2
  have u5:=h.limit
  have u6:=hz.hw
  have v0:=h.q.hi
  have v2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,l,i0,y0⟩|⟨s,l⟩|⟨s,l⟩|⟨s,l⟩|⟨s,l⟩
  ·exact w14 AFV 6 J s re erz ezr m v0 h.pay.pos u2 y l i0 y0
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0
   ·exact q8 AfK 25 h.so u6 az c0 h.b0 y u3 u1 s
   ·rcases h.cash67 with x|⟨x,f0⟩;exact q1 Afw 0 c0 x;exact w15 AFZ 15 J v2 u6 d u3 av m erz f0 y ezr n t l s
   ·rcases h.zeros60 with ⟨x,f0⟩|⟨x,f0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩;rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 x o;exact w15 AFZ 16 J c0 u6 ezr u3 y m j0 erz d av n t l s;exact w15 AFZ 17 J c0 u5 ez ezr u2 m f0 un re n t l v0 s;rcases h.zero67plus with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 0 o x;exact q3 AfA 1 o f0;exact w15 AFZ 18 J l0 ezr y erz m u6 u2 un n t l o s;exact w15 AFZ 19 J o erz u3 m u6 d u1 x ut n t l u5 s;exact w15 AFZ 20 J o u2 erz m d u5 j0 ezr y n t l u3 s;exact w15 AFZ 21 J o x y ezr o0 m erz u1 ut n t l u3 s;exact w15 AFZ 22 J o u3 u5 d m u1 erz ezr y n t l u2 s;exact w15 AFZ 23 J o u3 u5 erz y m u1 u2 d n t l ezr s;rcases h.zero66 with o|o|o|o;exact q1 Afw 0 o x;exact q3 AfA 0 f0 o;rcases h.alignedZero73 x f0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with d0|d0;exact w15 AFZ 24 J d u1 erz m ezr j u2 y n t l d0 s;exact w15 AFZ 25 J d0 erz ez d m u1 x y ut n t l u5 s;rcases alignedPay with d0|⟨d0,u0⟩;exact w15 AFX 1 J h0 u1 d m ezr erz u2 y n t l d0 s;exact w15 AFZ 26 J u5 u0 x d m re erz y ut n t l ez s;exact w15 AFZ 27 J l0 j erz m x re y ut n t l d s;rcases alignedPay with d0|d0;exact w15 AFZ 28 J j d u1 erz m ezr l0 u2 y n t l d0 s;exact w15 AFZ 29 J d0 erz u3 m y u5 u1 ezr ut n t l d s;rcases alignedPay with d0|d0;exact w15 AFZ 30 J j d l0 u1 m ezr erz u2 y n t l d0 s;exact w15 AFZ 31 J d0 erz u5 re m x u3 y ut n t l d s;rcases h.zero67 with j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 0 j x;exact q3 AfA 0 f0 j;exact w15 AF1 0 J d erz u1 o0 v0 m o j x ut n t l s;exact w15 AF1 1 J h0 o y d m u1 ezr ut n t l erz s;exact w15 AF1 2 J l0 j y d m u1 ezr ut n t l erz s;exact w15 AF1 3 J j o ezr y m l0 u1 u2 re n t l erz s;exact w15 AF1 4 J j o re y o0 m x d ut n t l erz s;exact w15 AF1 5 J l0 x ez d erz m o0 y re ut n t l s;rcases h.alignedZero73 x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w15 AF1 6 J d u1 ezr m u6 o erz ut n t l j s;exact w15 AFX 2 J u5 j ez erz m y d x ut n t l u1 s;rcases alignedPay with j|⟨j,h0⟩;exact w15 AF1 7 J j0 erz u1 m d ezr u2 y n t l j s;exact w15 AF1 8 J h0 erz u5 u1 m d ezr u2 y n t l u3 s;exact w15 AF1 9 J l0 o y u3 m erz d u6 x ut n t l s;rcases alignedPay with j|j;exact w15 AF1 10 J o d u1 erz m ezr l0 u2 y n t l j s;exact w15 AF1 11 J j u3 y d m erz u5 re x ut n t l s;rcases alignedPay with j|j;exact w15 AF1 12 J o d l0 u1 m ezr erz u2 y n t l j s;exact w15 AF1 13 J j u3 u5 y m erz d re x ut n t l s;rcases h.alignedZero73 x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w15 AF1 14 J d u1 ezr m ut o u6 erz n t l j s;exact w15 AFX 2 J u5 j ez erz m y d x ut n t l u1 s;rcases alignedPay with j|⟨j,h0⟩;exact w15 AFX 1 J j0 u1 d m ezr erz u2 y n t l j s;exact w15 AF1 15 J h0 u1 u5 d m ezr erz u2 y n t l u3 s;exact w15 AF1 16 J l0 o u6 u3 m erz d x ut n t l y s;rcases alignedPay with j|j;exact w15 AF1 17 J o erz u1 d m ezr l0 u2 y n t l j s;exact w15 AF1 18 J j d re u3 m erz u5 x ut n t l y s;rcases alignedPay with j|j;exact w15 AF1 19 J o u1 l0 d m ezr erz u2 y n t l j s;exact w15 AF1 20 J j re u5 u3 m erz d x ut n t l y s
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0;exact q8 AfM 10 h.so u6 az c0 h.b0 y u3 u1 s;rcases h.cash67 with x|⟨x,f0⟩;exact q1 Afw 0 c0 x;exact w15 AF1 21 J v2 u6 d u3 av m erz f0 y ezr n t l s;rcases h.zeros60 with ⟨x,f0⟩|⟨x,f0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩;exact w15 AF1 22 J f0 u6 ez az d m y erz c0 n t l ezr s;exact w15 AF1 23 J c0 u5 ez ezr u2 m f0 un re n t l v0 s;exact w15 AF1 24 J l0 erz y u3 m u6 u5 x ut n t l d s;exact w15 AF1 25 J l0 ezr y erz m v0 h.q.he.2 u2 un n t l u5 s;exact w15 AF1 26 J l0 x ez d erz m o0 y re ut n t l s;exact w15 AF1 27 J l0 c0 ez v0 m ezr u2 un re n t l u5 s;exact w15 AF1 28 J l0 erz ez v0 m ezr u2 un re n t l u5 s
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0;exact q8 AfM 11 h.so u6 az c0 h.b0 y u3 u1 s;rcases h.cash67 with x|⟨x,f0⟩;exact q1 Afw 0 c0 x;exact w15 AF1 29 J v2 u6 d u3 av m erz f0 y ezr n t l s;exact w15 AF1 30 J c0 d ez az u6 m erz y ut n t l ezr s
  ·exact w14 AFV 7 J ez kwz m v0 uk h.pay.pos uv ut n t l kz s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hK
  have u0:=h.pay.floor
  have u3:=h.q.hc
  have u4:=h.q.hi
  have u5:=h.q.he.2
  have u6:=h.q.ha
  have u7:=h.q.hv.2
  have u9:=h.q.he.1
  have v1:=h.q.hv.1
  have v3:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨s,l⟩|⟨s,l⟩|⟨s,l,i0⟩|⟨s,l,i0⟩|⟨s,l⟩;rcases hf with n|n;rcases h.vCases with d|⟨d,f0,o0,l0,w0,c1⟩;rcases h.fix with o|⟨o,j0,t0⟩;rcases step53 p (40909) with j|j;rcases step53 w (-10246) with d0|d0;exact q7 AfI 13 v1 u6 u0 j ie u7 y d0;rcases splitGap53 h.q.hp (by decide) (1023) with e0|e0;rcases splitMultiple53 hb0 (by decide) (-49) with m|m;exact q6 AFN 4 u5 y v1 e0 u7 d0 m;exact w16 AGj 11 J o n ie u0 d u3 av e0 m y ut t x l hg;exact w16 AGj 12 J av u4 cm o ie n u0 d j y ut t x l e0;rcases step53 w (-10246) with d0|d0;rcases step53 p (40913) with e0|e0;rcases h.bucket hg with m|⟨m,d1⟩|⟨m,d1⟩|⟨m,d1⟩;rcases step53 r (2047) with r0|r0;exact q8 AfM 12 y r0 lf u7 v1 d0 uk e0 o;exact w16 AGj 13 J y cm u0 d ie m av r0 d0 uk ut t x l e0;exact w16 AGj 14 J ie d1 u6 d n u0 y m u5 uk ut t x l e0;exact w16 AGj 15 J ie u0 u6 d d1 n y m u5 uk ut t x l e0;exact w16 AGj 16 J ie u0 u6 d d1 n y m u5 uk ut t x l e0;rcases splitMultiple53 hb0 (by decide) (-49) with m|m;exact w15 AF1 31 J lf u5 y d ie n u3 cm uk o t x l m;exact w15 AF3 0 J d n ie lf ut u7 u3 m hg d0 o t x l;rcases step53 p (40910) with e0|e0;rcases splitGap53 h.q.hp (by decide) (1023) with m|m;rcases splitMultiple53 hb0 (by decide) (-49) with r0|r0;exact q6 AFN 5 u5 v1 d0 m u7 y r0;exact w15 AF3 1 J o n ie r0 d u3 m hg y ut t x l j;exact w16 AGj 17 J av u4 cm o ie n u0 d m y ut t x l e0;rcases splitGap53 h.q.hp (by decide) (1023) with m|m;exact w15 AF3 2 J o n ie d0 d u3 m hg y ut t x l e0;rcases step53 w (-10241) with r0|r0;exact w16 AGj 18 J o cm ie lf uk u0 n d m r0 y u6 t x l;exact w16 AGj 19 J av u4 cm o ie n u0 d m y ut t x l r0;exact w16 AGj 20 J ie n t0 y d u0 u3 u9 v3 u6 t x l uk hg;rcases splitGap53 h.q.hp (by decide) (1023) with o|o;exact q5 AFL 2 n u5 o d u7 hg;rcases h.bucket hg with j|⟨j,h0⟩|⟨j,h0⟩|⟨j,h0⟩;rcases splitMultiple53 hb0 (by decide) (-49) with d0|d0;exact w15 AF3 3 J cm ie y u4 u5 j o lf uk w0 t x l d0;exact w16 AGj 21 J d cm y ie u0 j f0 u4 d0 uv ut t x l o;exact w16 AGj 22 J uk j h0 y n ie av u7 lf uv w0 t x l u0;exact w16 AGj 23 J u5 h0 y ie n u0 uk av lf uv w0 t x l j;exact w16 AGj 24 J u5 u0 y ie h0 n uk av lf uv w0 t x l j;exact w16 AGj 25 J s n u4 h.so u6 u3 h.b0 u9 v1 v3 av ut t x l hg;rcases hf with n|n;exact w15 AF3 4 J h.so s u4 u3 h.b0 ie n v3 u9 ut t x l um hg;exact w16 AGj 26 J h.so s v1 u9 u4 u3 h.b0 av n v3 h.pay.pole.1 un t x l hg;exact w15 AF3 5 J v3 h.so ie her gr h.b0 u3 u9 u4 ut t x i0 um s;exact w16 AGj 27 J hw u0 ie av her gr ut u9 uv u4 t x i0 u3 s;exact w16 AGj 28 J hw u0 ie av her gr uv u9 u4 ut t x l u3 s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have s:=h.q.hc
  have x:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact w17 AGz 3 J hk n h.so h.q.ha j s h.b0 l x m av ut wax0 hX wax1 lmu hg;exact w16 AGj 29 J h.so hk l j s h.b0 ie m n ut wax0 hX wax1 lmu um hg;rcases nu with j|j;exact w17 AGz 4 J hk n h.so h.q.ha j s h.b0 l x m av ut wax3 wax0 hg xmu wax1;exact w16 AGj 30 J h.so hk l j s h.b0 ie m n ut wax3 wax0 hg xmu um wax1;rcases nu with j|j;exact w17 AGz 5 J hk n h.so h.q.ha wax0 s h.b0 l x m av ut hg j xmu lmu wax3;exact w16 AGj 31 J h.so hk l wax0 s h.b0 ie m n ut hg j xmu lmu um wax3;exact w15 AF3 6 J h.q.hr h.b0 ur ie g0x0 h.q.hs h.so l m hk ut wax1 cm wax0 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact w17 AGz 6 J hk n h.so h.q.ha j x h.b0 l cm m av ut y hX hL lmu g0x0;exact w16 AGl 0 J h.so hk l j ie h.b0 n cm m ur ut y rv xmu lmu g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hX
  have x:=h.q.hi
  have d:=h.q.hL
  have u1:=h.q.hv.1
  have u3:=h.q.he.1
  have u5:=h.pay.floor
  have u6:=h.pay.pos
  have u7:=high.w2
  have u8:=h.q.ha
  have v2:=h.q.hv.2
  have v3:=h.q.he.2
  have v4:=h.q.hc
  have v5:=h.q.hp
  have v9:=h.pay.pole.1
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
   ·exact q8 AfK 26 hw m h.b0 v2 u1 h.so u8 wax0 hg
   ·exact q8 AfK 27 u1 u8 v2 wax0 h.b0 hw h.so m hg
   ·exact w16 AGl 1 J hw u1 ut av ie h.so v4 h.b0 u8 hg m u6 wax1 n wax2 wax0
   ·rcases step53 r (921) with l|l;exact w16 AGl 2 J ie m l u8 h.so v4 h.b0 u6 hg u1 av ut d n wax1 wax0;rcases h.uCases with s|⟨s,f0,o0,l0,w0⟩;rcases step53 k (563) with o|o;exact w15 AF3 7 J u6 u1 h.so s o l g0x0 h.b0 ie cm ut d n wax1 wax0;rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩;exact w15 AF3 8 J u6 l x s wax0 g0x0 o j cm ut d n wax1 ie;exact w16 AGl 3 J j h.so u6 s x wax0 v4 h.b0 h0 hg m ut d n wax1 ie;exact w16 AGl 4 J u6 h.so f0 u3 x v4 h.b0 wax0 o0 hg m u1 d n wax1 uv
   ·exact w16 AGl 5 J h.b0 m h.so u3 x v4 u1 u6 hg av v9 un wax1 wax2 wax3 wax0
   ·rcases splitGap53 v5 (by decide) (358) with l|l;rcases step53 r (716) with s|s;exact q8 AFR 3 u1 s v2 u8 m h.b0 hg h.so wax0;exact w16 AGl 6 J la m s l av v4 h.b0 ut hg u6 h.so u1 d wax1 wax2 wax0;rcases h.uCases with s|⟨s,f0,o0,l0,w0⟩;exact w15 AF3 9 J cm g0x0 ie h.b0 l u6 s x u3 ut d wax1 wax2 h.so wax0;rcases step53 r (718) with o|o;exact q9 AFT 3 m h.so hg o0 h.b0 l o u1 ie wax0;exact w15 AF3 10 J x o h.so u3 g0x0 h.b0 u6 cm uv f0 s d wax1 wax2 wax0
   ·rcases h.mains60 high with ⟨l,k0⟩|⟨l,k0,s0,m0⟩|⟨l,k0,s0,m0⟩|⟨l,k0,s0,m0,v0⟩|⟨l,k0,s0,m0,v0⟩
    ·rcases h.cash67 with s|⟨s,f0⟩;exact q1 Afw 0 l s;rcases splitGap53 v5 (by decide) (341) with o|o;rcases splitGap53 h.modT (by decide) (343) with j|j;rcases step53 r (682) with t|t;exact q6 AFN 6 ie hg u8 u1 v2 lm t;rcases h.vCases with e0|⟨e0,b1,n1,j1,e1,r1⟩;rcases h.uCases with g0|⟨g0,d1,o1,s1,t1⟩;rcases splitGap53 h.modT (by decide) (342) with r0|r0;exact w16 AGl 7 J r0 cm e0 t o g0x0 x f0 lm g0 m wax1 n wax2 wax0;rcases step53 k (853) with x0|x0;exact w16 AGl 8 J cm j t o m lm g0x0 e0 f0 x0 g0 wax1 n wax2 wax0;exact w16 AGl 9 J x0 j hg m x v4 av f0 v3 un wax1 n wax2 o wax0;exact q6 AfG 24 v2 hg o1 o lm v3 u1;exact q1 Afw 0 l e1;rcases step53 r (682) with t|t;exact q6 AFN 7 hg v2 u1 t u8 lm ie;rcases h.vCases with e0|⟨e0,b1,n1,j1,e1,r1⟩;rcases h.uCases with g0|⟨g0,d1,o1,s1,t1⟩;rcases step53 p (1310) with r0|r0;rcases step53 i (0) with x0|x0;exact q8 AFR 4 o t r0 lm g0x0 x0 m u5 wax0;exact w16 AGl 10 J cm o e0 m lm g0x0 x0 f0 t g0 u5 wax1 n wax2 wax0;rcases step53 i (0) with x0|x0;exact w16 AGl 11 J o j t m x0 e0 g0x0 g0 lm u5 cm wax1 n wax2 wax0;exact w16 AGl 12 J t j ie x0 g0x0 v2 lm g0 m r0 wax1 n wax2 cm wax0;exact q6 AFN 8 hg v2 u1 lm v3 o1 o;exact q2 AFH 2 e1 j un;rcases h.uCases with j|⟨j,h0,n0,q0,a1⟩;rcases step53 k (853) with t|t;exact w16 AGl 13 J u1 cm t m g0x0 ie f0 u5 j o wax1 n wax2 lm wax0;rcases h.vCases with e0|⟨e0,b1,n1,j1,e1,r1⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with g0|g0;exact w17 AGz 7 J u5 u3 g0 e0 ay m g0x0 o f0 wax0 j wax1 n wax2 x cm;rcases step53 T (1371) with r0|r0;exact w17 AGz 8 J r0 t wax0 ya m g0x0 e0 f0 cm u3 j wax1 n wax2 x g0;exact w16 AGl 14 J t r0 cm x o m g0x0 e0 u3 u5 wax1 n wax2 j wax0;exact q1 Afw 0 l e1;rcases step53 k (853) with t|t;rcases splitGap53 (remAeps73 a) (by decide) (1) with e0|e0;exact q9 AFT 4 u1 t o ay m g0x0 lm e0 ie wax0;rcases step53 r (684) with g0|g0;exact q7 AFP 1 u1 ie o lm g0 hg e0 ya;exact w16 AGl 15 J u1 cm t high.w5 u5 m g0x0 f0 g0 um wax1 n wax2 ie wax0;rcases step53 r (684) with e0|e0;exact q5 AFL 3 t n0 m e0 wax0 hg;rcases splitGap53 v5 (by decide) (342) with g0|g0;exact w16 AGl 16 J u5 g0 wax0 cm uv x f0 g0x0 t j wax1 n wax2 e0 m;exact w16 AGl 17 J u5 t wax0 u3 m g0 uv f0 g0x0 j wax1 n wax2 x cm
    ·rcases splitGap53 v5 (by decide) (341) with s|s;rcases step53 r (682) with o|o;exact q7 AFP 2 u1 v2 k0 o lm hg m u8;rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩;exact w16 AGl 18 J m0 m o s0 ie cm g0x0 j l ut wax1 n wax2 s wax0;exact q7 AFP 3 m j h0 u7 hg v2 s v3;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;rcases h.highCash64 high with ⟨j,h0⟩|j|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 l j;exact w16 AGl 19 J m0 ie u3 x m g0x0 cm s l ut wax1 n wax2 j wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with t|t;exact q2 Afy 20 h0 ay t;rcases step53 p (3389) with e0|e0;exact w16 AGl 20 J q0 ie o e0 s m g0x0 k0 cm l ut wax1 n wax2 wax0;exact w16 AGl 21 J k0 m o u3 g0x0 h0 e0 x l ut wax1 n wax2 cm wax0;exact w16 AGl 22 J q0 o k0 m cm g0x0 x n0 l ut wax1 n wax2 s wax0;exact w16 AGl 23 J m0 ie o m g0x0 x cm s uv ut wax1 n wax2 j0 wax0
    ·rcases h.vCases with s|⟨s,f0,o0,l0,w0,c1⟩;rcases step53 k (853) with o|o;exact q8 AFR 5 lm s g0x0 v3 k0 o m wax0;exact w16 AGl 24 J m0 m s0 v3 hg v4 o s l ut wax1 n wax2 x wax0;exact q6 AfG 1 x s0 u7 v3 s f0
    ·exact w16 AGl 25 J m0 u1 u3 m lm g0x0 k0 cm l ut wax1 n wax2 ie wax0
    ·exact w16 AGl 26 J m0 u3 cm k0 m g0x0 u1 lm l ut wax1 n wax2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨l,k0⟩|⟨l,k0,s0,m0⟩|⟨l,k0,s0,m0⟩|⟨l,k0,s0,m0,v0⟩|⟨l,k0,s0,m0,v0⟩;rcases h.cash67 with s|⟨s,f0⟩;exact q1 Afw 0 l s;exact w16 AGl 27 J u5 cm u3 ie m g0x0 x f0 u7 av lm d n y7 wax0;exact w16 AGl 28 J m0 m x k0 u3 u1 g0x0 cm l ut d n y7 u7 wax0;exact w16 AGl 29 J m0 x cm high.w5 u7 g0x0 ie l lm ut d n y7 m wax0;exact w16 AGl 30 J m0 u1 u3 m lm g0x0 k0 cm l ut d n y7 ie wax0;exact w16 AGl 31 J m0 u1 cm k0 u3 g0x0 m lm l ut d n y7 ie wax0
    ·rcases h.mains60 high with ⟨l,k0⟩|⟨l,k0,s0,m0⟩|⟨l,k0,s0,m0⟩|⟨l,k0,s0,m0,v0⟩|⟨l,k0,s0,m0,v0⟩;rcases h.cash67 with s|⟨s,f0⟩;exact q1 Afw 0 l s;exact w16 AGn 0 J u5 cm u3 ie m g0x0 x f0 u7 av lm d n wax1 ge8;exact w16 AGn 1 J m0 m k0 u3 u1 g0x0 cm x u7 l ut d n wax1 ge8;exact w16 AGn 2 J m0 ie cm high.w5 x g0x0 u7 l lm ut d n wax1 m ge8;exact w16 AGn 3 J m0 lm u3 m k0 g0x0 u1 cm l ut d n wax1 ie ge8;exact w16 AGn 4 J m0 u1 cm k0 u3 g0x0 m lm l ut d n wax1 ie ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with l|⟨l,k0⟩|l;exact w16 AGn 5 J u1 m u3 g0x1 u8 l h.b0 x h.so u6 av ut d n y g0x0;exact w16 AGn 6 J h.so x av g0x1 m u3 h.b0 u6 g0x0 u1 v9 un k0 n y l;rcases h.mains60 high with ⟨s,f0⟩|⟨s,f0,o0,l0⟩|⟨s,f0,o0,l0⟩|⟨s,f0,o0,l0,w0⟩|⟨s,f0,o0,l0,w0⟩;rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 s o;rcases splitGap53 v5 (by decide) (682) with j|j;exact w16 AGn 7 J g0x1 u8 u1 u7 j v2 u5 j0 lm v3 av d n y l;rcases h.uCases with t|⟨t,u0,h1,k1,m1⟩;rcases splitGap53 h.modT (by decide) (170) with e0|e0;rcases step53 k (1450) with g0|g0;exact w16 AGn 8 J u1 g0x1 e0 g0 ie m g0x0 j j0 lm t d n y l;exact w16 AGn 9 J e0 g0x1 t j m x j0 u3 ie g0 d n y lm g0x0;rcases step53 k (1450) with g0|g0;exact w16 AGn 10 J g0x0 g0x1 u1 j lm ie j0 g0 t u5 d n y m l;rcases step53 T (685) with r0|r0;rcases step53 w (2731) with x0|x0;exact w16 AGn 11 J g0x0 g0x1 u3 m x g0 r0 ie j0 j t d n y x0;exact w16 AGn 12 J g0 g0x1 u7 x0 lm x ie j0 t u5 d n y m g0x0;rcases splitGap53 h.modT (by decide) (171) with x0|x0;exact q2 AFH 3 r0 t x0;rcases step53 w (2731) with p1|p1;exact w16 AGn 13 J u3 g0x1 m g0x0 t ie l x0 u5 j d n y x p1;exact w16 AGn 14 J g0 g0x1 u7 x0 p1 lm t ie x u5 m d n y g0x0;rcases splitGap53 v5 (by decide) (683) with e0|e0;exact w16 AGn 15 J m g0x1 h1 ie e0 g0x0 u5 j0 lm t d n y uv l;exact w16 AGn 16 J u5 g0x1 uv high.w5 m g0x0 x j0 ie u3 d n y e0 l;rcases splitGap53 v5 (by decide) (682) with o|o;exact w16 AGn 17 J l0 av lm g0x1 m f0 v2 v3 v9 un d n y o l;rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩;rcases step53 p (1679) with t|t;exact w16 AGn 18 J l0 ie j g0x1 m t f0 g0x0 s ut d n y o l;exact w16 AGn 19 J l u3 g0x1 t x g0x0 ie o s ut d n y f0 m;exact w16 AGn 20 J l0 x u7 g0x1 m j ie g0x0 uv ut d n y h0 l;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;exact w16 AGn 21 J l0 g0x1 g0x0 u8 lm x f0 o s ut d n y m l;exact q6 AfG 18 o0 x u7 v3 o j0;exact w16 AGn 22 J l0 u1 u3 m lm f0 g0x1 g0x0 s ut d n y ie l;exact w16 AGn 23 J l0 g0x1 g0x0 f0 m u3 u1 lm s ut d n y ie l
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with l|⟨l,k0,s0⟩|l;exact w16 AGn 24 J u1 g0x1 u3 l u8 m h.b0 x h.so u6 av ut d n y g0x0;exact w16 AGn 25 J u6 g0x1 x av u3 m u7 h.b0 u1 u8 v9 h.so k0 s0 y g0x0;exact w16 AGn 26 J l g0x0 ie lm m u1 u5 u3 cm u7 av ut d n y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 AGn 27 J x m u3 u8 g0x1 lm h.b0 ie h.so u6 av ut d n y g0x0
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
