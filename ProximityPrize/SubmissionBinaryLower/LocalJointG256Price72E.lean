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
private abbrev _R:=FQ.R
def AfT:_R:=.le (.sub (.sub (.mul (2) xv2) xv3) (.mul (6) xv4)) (.mul (4) xv5)
def AfU:_R:=.le (.add xv4 xv1) xv0
def AfV:_R:=.eq xv5 (.sub xv3 xv2)
def AfW:_R:=.le xv5 (.neg xk1)
def AfX:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1203194054513563335680) (.sub xv0 xv1)) (.mul (1203194054513563335680) xv1)) (.mul (-1654216438005960383104) xv2)) (.mul (490566397618663838720) xv3)) (.mul (857115552793981281280) (.sub xv4 xv5))) (.mul (-1347681950412645120000) xv6)) (.mul (435796180071011865165) xv7)) (.mul (22987988932093532160) xv8)) (.mul (81113957492979421696) xv9)) (.mul (214311452190166377060) xv10)) (.mul (50032562754714894860) xv11)) (.mul (21372023983669507420) xv12)) (.mul (35718575365027729510) xv13)) xk0
def AfY:_R:=.le (.add xv6 (.mul (2) xv2)) (.add (.sub xv4 xv15) xv0)
def AfZ:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.k 512)
def Af0:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def Af1:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (6795913303973451082526313984) (.sub xv0 xv1)) (.mul (8308214524840706917287233120) xv1)) (.mul (-35455410786661863284835998720) xv2)) (.mul (6634832593518797804456265740) xv3)) (.mul (11092872799812133837961733620) (.sub xv4 xv5))) (.mul (-17727705393330931642417999360) xv6)) (.mul (-161080710454653278070048244) (.sub xv7 xv5))) (.mul (4924117959572970235033372064) xv8)) (.mul (410076131230431323514022528) xv9)) (.mul (1011163982689661791286364032) xv10)) (.mul (2474389439277498446747376300) xv11)) (.mul (661905162591064770278192083) xv12)) (.mul (461720077843636391380657122) xv13)) (.mul (412398239879583074457896050) xv14)) xk0
def Af2:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40979578859255115057885590436105856099673444048) (.sub xv0 xv1)) (.mul (40979578859255115057885590436105856099673444048) xv1)) (.mul (-139176617972496722615916846064710466135790816368) xv2)) (.mul (14475311248316126989739443914574776823595390812) xv3)) (.mul (55112997737932234318218979117780456244300017372) (.sub xv4 xv5))) (.mul (-69588308986248361307958423032355233067895408184) xv6)) (.mul (10449016039606792839542697059673502049384938364) (.sub xv7 xv5))) (.mul (34069780344872097864226705194637363602111960800) xv8)) (.mul (2492884960094763968894242762886529631730939160) (.add xv9 (.mul (25) xv10)))) (.mul (-9598037432841473892321288880344024592583487852) xv11)) (.mul (16353494565538606974828818493425934529013741184) xv12)) (.mul (2875919724123987263002199117161157708399176887) xv13)) (.mul (2725582427589767829138136415570989088168956864) xv14)) xk0
def Af3:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (37509918576056273123144591870246400) (.sub xv0 xv1)) (.mul (37509918576056273123144591870246400) xv1)) (.mul (-242298112333844351493334001953336320) xv2)) (.mul (37509918576056273123144591870246400) xv3)) (.mul (83639137590865902623522409106421760) (.sub xv4 xv5))) (.mul (-121149056166922175746667000976668160) xv6)) (.mul (16667744711099026186152191033516045) xv7)) (.mul (4181956879543295131176120455321088) xv8)) (.mul (6272935319314942696764180682981632) xv9)) (.mul (11558367163883244346779086023474962) xv10)) (.mul (5876637043933603481387340546799308) xv11)) (.mul (8260162920471966528181840975681920) xv12)) (.mul (1670363561590005912515032606721910) xv13)) xk0
def Af4:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.k 256)
def Af5:_R:=.le xv15 (.add xv4 xv0)
def Af6:_R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv14) (.mul (12) xv15)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def Af7:_R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv14) (.mul (20) xv15)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def Af8:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add xv14 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv15))))
def Af9:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv15))))
def Aga:_R:=.le (.sub (.sub (.mul (2) xv14) xv4) (.mul (6) xv0)) (.mul (4) xv3)
def Agb:_R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv3) xv14)
def Agc:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv14)) (.k 34)) (.mul (31) xv0)) xv15) xv6) xv8
def Agd:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv14)) (.neg (.k 256))
def Age:_R:=.le (.add (.sub xv15 (.mul (2) xv14)) xk1) xv3
def Agf:_R:=.le (.add xv4 (.mul (2) xv14)) (.mul (2) xv15)
def Agg:_R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.neg (.k 256))
def Agh:_R:=.le (.sub xv1 xv4) (.mul (2) (.k 32))
def Agi:_R:=.le (.add xk7 xk1) xv1
def Agj:_R:=.le (.sub xv1 (.mul (2) xv0)) (.mul (4) xk1)
def Agk:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (37509918576056273123144591870246400) (.sub xv0 xv1)) (.mul (37509918576056273123144591870246400) xv1)) (.mul (-242298112333844351493334001953336320) xv2)) (.mul (37509918576056273123144591870246400) xv3)) (.mul (83639137590865902623522409106421760) (.sub xv4 xv5))) (.mul (-121149056166922175746667000976668160) xv6)) (.mul (16667744711099026186152191033516045) xv7)) (.mul (-10112828540025129987189766113280) xv6)) (.mul (4181956879543295131176120455321088) xv8)) (.mul (6272935319314942696764180682981632) xv9)) (.mul (-73260772012460337741625578152404772) xv10)) (.mul (11558367163883244346779086023474962) xv11)) (.mul (5876637043933603481387340546799308) xv12)) (.mul (8260162920471966528181840975681920) xv13)) (.mul (1670363561590005912515032606721910) xv14)) xk0
def Agl:_R:=.le xv16 (.sub (.add (.mul (2) xv4) xv0) (.mul (4) xv2))
def Agm:_R:=.le (.mul (5) xv16) (.add (.add (.sub (.add (.mul (4) xv10) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def Agn:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (6) (.k 256))
def Ago:_R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv8
def Agp:_R:=.le (.sub (.mul (2) xv15) (.mul (2) xv0)) xv14
def Agq:_R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (18) xv9)) (.mul (10) xv5)) xv8
def Agr:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (4) xv9)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv8
def Ags:_R:=.le (.add xv6 (.mul (2) xv2)) (.add (.sub xv4 xv14) xv0)
def Agt:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv14)) (.k 512)
def Agu:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv14))))
def Agv:_R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.neg (.k 512))
def Agw:_R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.neg (.k 64))
def Agx:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1621743796222315910323200) (.sub xv0 xv1)) (.mul (1621743796222315910323200) xv1)) (.mul (-1983029732816835128374144) xv2)) (.mul (408318120319269723315060) xv3)) (.mul (1197026604348232255593100) (.sub xv4 xv5))) (.mul (-1605344724667501978908160) xv6)) (.mul (-309029249477267935616140) (.sub xv7 xv5))) (.mul (45178765484594939146915) xv8)) (.mul (29174078271799298432000) xv9)) (.mul (43676061785915276224000) xv10)) (.mul (62591895144679084053380) xv11)) (.mul (16233589777801752691510) xv12)) (.mul (37916440843400565362560) xv13)) xk0
def Agy:_R:=.eq (.add (.sub xv3 xv4) xv14) xk0
def Agz:_R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def AgA:_R:=.le xv14 (.add xv4 xv0)
def AgB:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv14)) (.k 256)
def AgC:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (4) xv9)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv8
def AgD:_R:=.le (.sub (.mul (2) xv14) (.mul (2) xv0)) xv15
def AgE:_R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (18) xv9)) (.mul (10) xv5)) xv8
def AgF:_R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (40) xv4)) (.mul (10) xv14)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def AgG:_R:=.le xv3 (.sub xv14 (.mul (2) xv15))
def AgH:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def AgI:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def AgJ:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def AgK:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.sub (.add xv15 xk3) (.mul (4) xv14)))) (.mul (2) xv8)
def AgL:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def AgM:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def AgN:_R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv15) (.mul (12) xv14)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def AgO:_R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv15) (.mul (20) xv14)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def AgP:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) xk3))) (.mul (2) xv8)
def AgQ:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (10) (.add (.sub (.sub (.mul (7) xv15) (.mul (12) xv14)) (.mul (4) xv4)) xk3))) (.mul (2) xv8)
def AgR:_R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv14)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def AgS:_R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (40) xv4)) (.mul (10) xv15)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def AgT:_R:=.le xv3 (.sub xv15 (.mul (2) xv14))
def AgU:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (10) (.add (.sub (.sub (.mul (7) xv14) (.mul (12) xv15)) (.mul (4) xv4)) xk3))) (.mul (2) xv8)
def AgV:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def AgW:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv14)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.sub (.mul (3) xv15) (.mul (5) xv14)) (.mul (2) xv4)) xk1))) (.mul (2) xv8)
def AgX:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv15)) (.k 34)) (.mul (31) xv0)) xv14) xv6) xv8
def AgY:_R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv15)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def AgZ:_R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def Ag0:_R:=.le xk0 (.add (.add xv3 xv14) xv0)
def Ag1:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 31))
def Ag2:_R:=.le xk0 (.add (.add xv3 xv15) xv0)
def Ag3:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.neg (.k 256))
def Ag4:_R:=.le xk4 (.sub (.mul (2) xv3) xv14)
def Ag5:_R:=.le xv14 (.neg xk1)
def Ag6:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.neg (.k 256))
def Ag7:_R:=.le xv3 (.sub xv14 (.mul (2) xv16))
def Ag8:_R:=.le (.add (.sub xv14 (.mul (2) xv15)) xk1) xv3
def Ag9:_R:=.le (.add xv4 (.mul (2) xv15)) (.mul (2) xv14)
def Aha:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.sub (.add xv14 xk3) (.mul (4) xv15)))) (.mul (2) xv8)
def Ahb:_R:=.le xv9 (.k 10)
def Ahc:_R:=.le (.add (.k 10) xk1) xv9
def Ahd:_R:=.le (.sub xv9 (.mul (2) xv5)) (.mul (4) xk2)
def Ahe:_R:=.le (.mul (4) (.add xk2 xk1)) (.sub xv9 (.mul (2) xv5))
def Ahf:_R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv3) xv15)
def Ahg:_R:=.le (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (-2) (.k 256))
def Ahh:_R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv15)))) xv13
def Ahi:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv15)) (.k 34)) (.mul (31) xv0)) xv16) xv6) xv8
def Ahj:_R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv15)))) xv14
def Ahk:_R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv3) xv16)
def Ahl:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv16)) (.k 34)) (.mul (31) xv0)) xv15) xv6) xv8
def Ahm:_R:=.le (.mul (4) (.add (.sub xv3 xv4) xv16)) xk0
def Ahn:_R:=.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv16)))) xv14
def Aho:_R:=.le (.add (.mul (2) xv10) xv15) (.add xv16 xv4)
def Ahp:_R:=.le (.sub (.sub (.mul (2) xv16) xv4) (.mul (6) xv0)) (.mul (4) xv3)
def Ahq:_R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv16)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def Ahr:_R:=.le xk0 (.mul (4) (.add (.sub xv3 xv4) xv16))
def Ahs:_R:=.le (.mul (4) (.add (.sub xv3 xv4) xv16)) (.k 256)
def Aht:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (2) (.k 256))
def Ahu:_R:=.le xv6 (.sub (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv15) (.mul (4) xv0)) (.mul (4) xv2)) xv1) xv4) xv15)
def Ahv:_R:=.le xv15 xv4
def Ahw:_R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def Ahx:_R:=.le (.mul (3) xv16) (.sub (.add (.mul (2) xv4) (.mul (3) xv0)) (.mul (4) xv2))
def Ahy:_R:=.le (.sub xv17 (.k 256)) xv12
def Ahz:_R:=.le (.sub xv17 (.mul (2) (.k 256))) xv13
def AhA:_R:=.le (.mul (4) (.sub (.sub (.add xv15 (.mul (2) xv10)) xv16) xv4)) xv17
def AhB:_R:=.le (.sub (.sub (.mul (2) xv15) xv4) (.mul (6) xv0)) (.mul (4) xv3)
def AhC:_R:=.le (.mul (2) (.k 256)) xv12
def AhD:_R:=.eq xv3 (.sub xv4 xv15)
def AhE:_R:=.le (.sub xv16 (.mul (2) (.k 256))) xv13
def AhF:_R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv16)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def AhG:_R:=.le (.mul (7) (.k 256)) xv14
def AhH:_R:=.le (.sub xv16 (.k 256)) xv12
def AhI:_R:=.le (.mul (4) (.k 256)) xv12
def AhJ:_R:=.le (.mul (15) (.k 256)) xv14
def AhK:_R:=.eq xv3 (.sub xv4 xv16)
def AhL:_R:=.le (.mul (3) (.k 256)) xv13
def AhM:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (4) xv9)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv8
def AhN:_R:=.le (.sub xv9 (.mul (2) xv5)) (.mul (4) xk1)
def AhO:_R:=.le (.add xk7 xk1) xv2
def AhP:_R:=.le (.sub xv2 (.mul (2) xv1)) (.mul (4) xk1)
def AhQ:_R:=.le (.mul (4) (.add xk1 xk1)) (.sub xv9 (.mul (2) xv5))
def AhR:_R:=.le xk4 (.sub (.mul (2) xv3) xv16)
def AhS:_R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv17)) xv14
def AhT:_R:=.le (.mul (4) xv10) xv17
def AhU:_R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv16)) xv14
def AhV:_R:=.le (.sub xv15 (.mul (2) (.k 256))) xv13
def AhW:_R:=.le (.add (.mul (-4) (.k 256)) (.mul (2) xv15)) xv14
def AhX:_R:=.le xk4 (.sub (.mul (2) xv3) xv15)
def AhY:_R:=.le (.add xv4 xk1) xv16
def AhZ:_R:=.eq xv16 (.sub (.add (.mul (2) xv10) xv15) xv4)
def Ah0:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (0) (.k 256))
def Ah1:_R:=.eq (.mul (4) (.add (.sub xv6 xv8) xv7)) (.mul (3) (.k 256))
def Ah2:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (3) (.k 256))
def Ah3:_R:=.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 256))
def Ah4:_R:=.le xv7 (.k 231)
def Ah5:_R:=.eq xv15 (.sub (.add (.mul (2) xv10) xv16) xv4)
def Ah6:_R:=.le (.add (.k 231) xk1) xv4
def Ah7:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (3) (.k 256))
def Ah8:_R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv15) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv16) xv0)
def Ah9:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (4) (.k 256))
def Aia:_R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv16) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv15) xv0)
def Aib:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (5) (.k 256))
def Aic:_R:=.le xv4 (.k 178)
def Aid:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (5) (.k 256))
def Aie:_R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (18) xv9)) (.mul (10) xv5)) xv8
def Aif:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 84))
def Aig:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (6) (.k 256))
def Aih:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv16) xv6)) (.mul (4) xv9)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv8
def Aii:_R:=.le (.mul (5) xv15) (.add (.add (.sub (.add (.mul (4) xv10) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def Aij:_R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv16) xv6) xv15)
def Aik:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv16) xk1) xv6) xv15))) (.mul (2) xv8)
def Ail:_R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv15) xv6) xv16)
def Aim:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv16) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv15) xk1) xv6) xv16))) (.mul (2) xv8)
def Ain:_R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv15) xk1) xv6) xv16)
def Aio:_R:=.le (.add (.k 798) xk1) xv8
def Aip:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv15) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Aiq:_R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv16) xk1) xv6) xv15) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def Air:_R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv16))
def Ais:_R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv15)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv8 (.mul (8) xv9)) (.mul (4) xv5)))
def Ait:_R:=.le xv15 (.sub (.add (.mul (2) xv4) xv0) (.mul (4) xv2))
def Aiu:_R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def Aiv:_R:=.le (.k 512) xv10
def Aiw:_R:=.le xv6 (.add (.add (.mul (2) xv7) xv2) xk1)
def Aix:_R:=.le (.add xv6 (.mul (2) xv2)) (.add (.sub xv4 xv16) xv0)
def Aiy:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.k 512)
def Aiz:_R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6)) (.mul (40) xv4)) (.mul (10) xv14)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def AiA:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.sub (.add xv14 xk3) (.mul (4) xv16)))) (.mul (2) xv8)
def AiB:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def AiC:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add xv14 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv16))))
def AiD:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv16))))
def AiE:_R:=.le (.sub (.mul (2) xv16) (.mul (2) xv0)) xv14
def AiF:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv16)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv14)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def AiG:_R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv14) (.mul (12) xv15)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def AiH:_R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv15)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv14) (.mul (20) xv15)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def AiI:_R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def AiJ:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.neg (.k 512))
def AiK:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv14)) (.neg (.k 512))
def AiL:_R:=.le xv2 (.add xv3 xv14)
def AiM:_R:=.le (.mul (4) (.add (.sub xv3 xv4) xv14)) (.mul (-2) (.k 512))
def AiN:_R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv14)))) xv13
def AiO:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1203194054513563335680) (.sub xv0 xv1)) (.mul (1203194054513563335680) xv1)) (.mul (-1654216438005960383104) xv2)) (.mul (490566397618663838720) xv3)) (.mul (857115552793981281280) (.sub xv4 xv5))) (.mul (-1347681950412645120000) xv6)) (.mul (435796180071011865165) xv7)) (.mul (2089857558546158740480) xv6)) (.mul (22987988932093532160) xv8)) (.mul (81113957492979421696) xv9)) (.mul (-800024953445284044350) xv10)) (.mul (214311452190166377060) xv11)) (.mul (50032562754714894860) xv12)) (.mul (21372023983669507420) xv13)) (.mul (35718575365027729510) xv14)) xk0
def AiP:_R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv15)))) xv14
def AiQ:_R:=.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv16)))) xv14
def AiR:_R:=.le xk0 (.mul (4) (.add (.sub xv3 xv4) xv15))
def AiS:_R:=.le (.mul (4) (.add (.sub xv3 xv4) xv16)) (.k 512)
def AiT:_R:=.le (.sub xv10 (.k 512)) xv7
def AiU:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (2) (.k 512))
def AiV:_R:=.le xv16 xv4
def AiW:_R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv16))
def AiX:_R:=.le (.mul (7) (.k 512)) xv14
def AiY:_R:=.eq xv10 (.k 512)
def AiZ:_R:=.le (.mul (15) (.k 512)) xv14
def Ai0:_R:=.le (.mul (2) (.k 512)) xv10
def Ai1:_R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) xv17)) xv14
def Ai2:_R:=.le xv17 (.sub (.mul (4) xv10) (.k 512))
def Ai3:_R:=.le (.add (.mul (-4) (.k 512)) (.mul (2) xv16)) xv14
def Ai4:_R:=.eq xv10 (.mul (3) (.k 512))
def Ai5:_R:=.le (.mul (4) (.k 512)) xv7
def Ai6:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (0) (.k 512))
def Ai7:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (1) (.k 512))
def Ai8:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (2) (.k 512))
def Ai9:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (3) (.k 512))
def Aja:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (4) (.k 512))
def Ajb:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (5) (.k 512))
def Ajc:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (5) (.k 512))
def Ajd:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv16)) (.mul (6) (.k 512))
def Aje:_R:=.eq (.mul (4) (.add (.sub xv6 xv5) xv4)) (.mul (6) (.k 512))
def Ajf:_R:=.le (.sub xv5 xv0) (.mul (2) (.k 170))
def Ajg:_R:=.le xv7 (.k 1653)
def Ajh:_R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv16) xk1) xv6) xv15)
def Aji:_R:=.le (.add (.k 1653) xk1) xv8
def Ajj:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv15)) (.mul (6) (.k 512))
def Ajk:_R:=.le xv8 (.k 1679)
def Ajl:_R:=.le (.add (.k 1679) xk1) xv8
def Ajm:_R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv16))
def Ajn:_R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv15))
def Ajo:_R:=.eq xv10 (.mul (2) (.k 512))
def Ajp:_R:=.le (.mul (4) (.k 512)) xv10
def Ajq:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (6795913303973451082526313984) (.sub xv0 xv1)) (.mul (8308214524840706917287233120) xv1)) (.mul (-35455410786661863284835998720) xv2)) (.mul (6634832593518797804456265740) xv3)) (.mul (11092872799812133837961733620) (.sub xv4 xv5))) (.mul (-17727705393330931642417999360) xv6)) (.mul (-161080710454653278070048244) (.sub xv7 xv5))) (.mul (4924117959572970235033372064) xv8)) (.mul (2404351405836921871089366016) xv6)) (.mul (410076131230431323514022528) xv9)) (.mul (1011163982689661791286364032) xv10)) (.mul (-10218754482088914372123180448) xv11)) (.mul (2474389439277498446747376300) xv12)) (.mul (661905162591064770278192083) xv13)) (.mul (461720077843636391380657122) xv14)) (.mul (412398239879583074457896050) xv15)) xk0
def Ajr:_R:=.le (.sub xv17 (.mul (2) (.k 64))) xv14
def Ajs:_R:=.le (.mul (7) (.k 64)) xv15
def Ajt:_R:=.le xv17 (.sub (.mul (4) xv11) (.k 64))
def Aju:_R:=.le (.add xk7 xk1) xv10
def Ajv:_R:=.eq (.mul (4) (.add (.sub xv6 xv8) xv7)) (.mul (5) (.k 64))
def Ajw:_R:=.le (.sub xv8 xv0) (.mul (2) (.k 21))
def Ajx:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 20))
def Ajy:_R:=.le (.k 64) xv12
def Ajz:_R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.neg (.k 64))
def AjA:_R:=.le (.sub xv5 xv1) (.mul (2) xk7)
def AjB:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40979578859255115057885590436105856099673444048) (.sub xv0 xv1)) (.mul (40979578859255115057885590436105856099673444048) xv1)) (.mul (-139176617972496722615916846064710466135790816368) xv2)) (.mul (14475311248316126989739443914574776823595390812) xv3)) (.mul (55112997737932234318218979117780456244300017372) (.sub xv4 xv5))) (.mul (-69588308986248361307958423032355233067895408184) xv6)) (.mul (10449016039606792839542697059673502049384938364) (.sub xv7 xv5))) (.mul (34069780344872097864226705194637363602111960800) xv8)) (.mul (2492884960094763968894242762886529631730939160) (.add xv9 (.mul (25) xv10)))) (.mul (-9598037432841473892321288880344024592583487852) xv11)) (.mul (-52387415310342466489080842702209467156131060508) xv12)) (.mul (16353494565538606974828818493425934529013741184) xv13)) (.mul (2875919724123987263002199117161157708399176887) xv14)) (.mul (2725582427589767829138136415570989088168956864) xv15)) xk0
def AjC:_R:=.le (.add (.mul (2) xv12) xv16) (.add xv7 xv4)
def AjD:_R:=.le (.sub xv12 (.k 64)) xv8
def AjE:_R:=.le (.sub xv17 (.k 64)) xv14
def AjF:_R:=.le (.mul (4) (.sub (.sub (.add xv16 (.mul (2) xv12)) xv7) xv4)) xv17
def AjG:_R:=.le (.sub xv16 (.k 64)) xv14
def AjH:_R:=.eq xv12 (.k 64)
def AjI:_R:=.le (.mul (4) (.k 64)) xv14
def AjJ:_R:=.le xv17 (.sub (.mul (4) xv12) (.k 64))
def AjK:_R:=.le (.mul (4) xv12) xv16
def AjL:_R:=.eq xv12 (.mul (3) (.k 64))
def AjM:_R:=.le (.sub (.sub (.mul (2) xv3) xv4) (.mul (6) xv1)) (.mul (4) xv5)
def AjN:_R:=.le (.add xv4 xk1) xv3
def AjO:_R:=.eq xv3 (.sub (.add (.mul (2) xv6) xv2) xv4)
def AjP:_R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv3)) (.mul (0) (.k 64))
def AjQ:_R:=.eq xv7 (.sub (.add (.mul (2) xv12) xv16) xv4)
def AjR:_R:=.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (5) (.k 64))
def AjS:_R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv12))) (.add (.mul (3) (.sub xv16 xv0)) xv6)
def AjT:_R:=.eq xv12 (.mul (2) (.k 64))
def AjU:_R:=.le (.neg xv1) xv2
def AjV:_R:=.le (.sub xv4 xv0) (.mul (2) (.k 1023))
def AjW:_R:=.le (.add xv1 xv3) xk1
def AjX:_R:=.le (.add (.neg (.k 10246)) xk1) xv5
def AjY:_R:=.le (.mul (4) (.add (.sub xv2 xv4) xv5)) (.mul (1024) (.neg (.k 49)))
def AjZ:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1621743796222315910323200) (.sub xv0 xv1)) (.mul (1621743796222315910323200) xv1)) (.mul (-1983029732816835128374144) xv2)) (.mul (408318120319269723315060) xv3)) (.mul (1197026604348232255593100) (.sub xv4 xv5))) (.mul (-1605344724667501978908160) xv6)) (.mul (-309029249477267935616140) (.sub xv7 xv5))) (.mul (45178765484594939146915) xv8)) (.mul (2758725259156971384169344) xv6)) (.mul (29174078271799298432000) xv9)) (.mul (43676061785915276224000) xv10)) (.mul (-640316317502726682551090) xv11)) (.mul (62591895144679084053380) xv12)) (.mul (16233589777801752691510) xv13)) (.mul (37916440843400565362560) xv14)) xk0
def Aj0:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 1023))
def Aj1:_R:=.le xv9 (.k 40909)
def Aj2:_R:=.le (.mul (2) (.add (.k 1023) xk1)) (.sub xv4 xv6)
def Aj3:_R:=.le (.add (.neg (.k 10246)) xk1) xv2
def Aj4:_R:=.le (.sub xv3 xv0) (.mul (2) (.k 1023))
def Aj5:_R:=.le (.mul (4) (.add (.sub xv5 xv3) xv2)) (.mul (1024) (.neg (.k 49)))
def Aj6:_R:=.le xv9 (.k 40910)
def Aj7:_R:=.le (.add (.k 40910) xk1) xv9
def Aj8:_R:=.le xv7 (.neg (.k 10241))
def Aj9:_R:=.le (.add (.neg (.k 10241)) xk1) xv7
def Aka:_R:=.le (.sub (.mul (2) xv0) xv1) xv2
def Akb:_R:=.le (.sub xv2 xv3) (.mul (2) (.k 1023))
def Akc:_R:=.le (.add xv1 xv4) xk1
def Akd:_R:=.le xv1 (.k 716)
def Ake:_R:=.eq xv4 (.sub (.add (.mul (2) xv5) xv3) xv1)
def Akf:_R:=.le (.k 1024) xv5
def Akg:_R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv2)) xv6) (.sub (.mul (2) xv7) xv4)
def Akh:_R:=.eq (.mul (4) (.add (.sub xv7 xv1) xv4)) (.mul (5) (.k 1024))
def Aki:_R:=.le (.add (.k 716) xk1) xv4
def Akj:_R:=.le (.add (.sub (.mul (4) xv4) (.mul (3) xv5)) xv6) (.sub (.mul (2) xv7) xv0)
def Akk:_R:=.le (.mul (2) (.add (.k 358) xk1)) (.sub xv3 xv8)
def Akl:_R:=.le xv3 (.k 718)
def Akm:_R:=.le (.add xv5 xv4) xv8
def Akn:_R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv0)) (.mul (5) (.k 1024))
def Ako:_R:=.le (.add (.k 718) xk1) xv4
def Akp:_R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 342))
def Akq:_R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv0))) (.add (.mul (3) (.sub xv4 xv1)) xv5)
def Akr:_R:=.le (.add xv1 xv2) xv5
def Aks:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 341))
def Akt:_R:=.le (.add (.k 682) xk1) xv0
def Aku:_R:=.le xv2 (.k 1310)
def Akv:_R:=.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv5)) xv1)
def Akw:_R:=.eq xv3 (.k 1024)
def Akx:_R:=.eq xv6 (.sub (.add (.mul (2) xv3) xv4) xv0)
def Aky:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv7) (.mul (4) xv6)) (.k 34)) (.mul (31) xv5)) xv4) xv1) xv2
def Akz:_R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv6)) (.mul (6) (.k 1024))
def AkA:_R:=.le (.add (.k 1310) xk1) xv9
def AkB:_R:=.le (.sub xv3 xv5) (.mul (2) (.k 341))
def AkC:_R:=.le (.mul (4) (.add (.k 343) xk1)) (.sub xv0 (.mul (2) xv1))
def AkD:_R:=.le xv10 (.k 1371)
def AkE:_R:=.le (.add (.k 1371) xk1) xv10
def AkF:_R:=.le xv1 (.k 853)
def AkG:_R:=.le (.mul (2) (.add (.k 341) xk1)) (.sub xv2 xv3)
def AkH:_R:=.eq xv6 (.sub (.add (.mul (2) xv7) xv4) xv2)
def AkI:_R:=.eq xv7 (.k 1024)
def AkJ:_R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv7))) (.add (.mul (3) (.sub xv4 xv8)) xv3)
def AkK:_R:=.le (.add xv8 xv0) xv3
def AkL:_R:=.eq (.mul (4) (.add (.sub xv1 xv2) xv6)) (.mul (6) (.k 1024))
def AkM:_R:=.le (.add (.k 853) xk1) xv0
def AkN:_R:=.le xk3 xv1
def AkO:_R:=.le xv4 (.k 684)
def AkP:_R:=.eq (.mul (4) (.add (.sub xv0 xv4) xv2)) (.mul (6) (.k 1024))
def AkQ:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 342))
def AkR:_R:=.le xv2 (.k 682)
def AkS:_R:=.le (.sub xv3 xv6) (.mul (2) (.k 341))
def AkT:_R:=.le xv9 (.k 3389)
def AkU:_R:=.le (.add (.k 3389) xk1) xv9
def AkV:_R:=.le xv6 (.k 853)
def AkW:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 682))
def AkX:_R:=.le xv10 (.k 685)
def AkY:_R:=.le (.add (.k 2731) xk1) xv7
def AkZ:_R:=.le (.add (.k 685) xk1) xv0
def Ak0:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 683))
private abbrev _I:=Int
def Ak1:_I:=0x335c883d0011f08738523b3bea00d
def Ak2:_I:=0x239df1a8ebbd69962571bd626bf12
def Ak3:_I:=0x19741e9e05803c142b24aa3e2d980
def Ak4:_I:=0x525af3c20ff17478e858056e4776
def Ak5:_I:=0x121bd9665c0b848734ec8515576cc
def Ak6:_I:=0xd411d0a100325fed384
def Ak7:_I:=0x370065075aa75e54336
def Ak8:_I:=0x80774520928d3360f80
def Ak9:_I:=0x991255220e17809b2a3
def Ala:_I:=0xce2fb7754a7d13ee51db175cd600
def Alb:_I:=0xa5012f160ff61afc9a2
def Alc:_I:=0x18165cf61b7a79a22e80
def Ald:_I:=0x27c3571e300971fc7a8c
def Ale:_I:=0xfe92289779a1a7828c545a0
def Alf:_I:=0x6fc8ea7837e89655ec99b734735ecbb7163518
def Alg:_I:=0x1cb36ff662a4681d17e9
def Alh:_I:=0x13547932fefbb9de57ac8a30b4100
def Ali:_I:=0x7fec4584830ab9337b59aac
def Alj:_I:=0x22383dec355f2078d95f3d3
def Alk:_I:=0x17ded0792ebeb4a6bea23e2
def All:_I:=0x15520b9615d71edde9e4472
def Alm:_I:=0x15334ff9e43f151f8d92a80
def Aln:_I:=0x62d87aaf14f67351c00
def Alo:_I:=0x179fe30cd3d4d4524d
def Alp:_I:=0xb9e2b3a4bd4fa6264
def Alq:_I:=0x2dd50e931ea792ab58c67841671ec942e43f680
def Alr:_I:=0x73961bbb08e7183de7c7e3b13be00
def Als:_I:=0x2b6575ebdd538820c
def Alt:_I:=0x12898ae944dbff55c
def Alu:_I:=0x1efb1df0ca37f1066
def Alv:_I:=0x5f7bde5d2a87c6e4f8f2cfdd96d578a0b0d96e0
def Alw:_I:=0x5e05376eb1c2271c3f00
def Alx:_I:=0x316c3d578a7b39a8e00
def Aly:_I:=0x1ee3a656b68d04098c00
def Alz:_I:=0x93faf1e2498d5196600
def AlA:_I:=0x12889700d3ee359f5400
def AlB:_I:=0x4e2f23d74b1cc1fbc5f3860
def AlC:_I:=0x66a8b9c4a01d616a8c1db79
def AlD:_I:=0x479c716b8c3c1df43be6ba6
def AlE:_I:=0x17fc4d08d89202b9a720d004
def AlF:_I:=0x3ff622c241855c99bdacd56
def AlG:_I:=0x80f5f0790a6d3228bf79d020ea6820e306ecb7
def AlH:_I:=0x7a3826dda71431c8ecbbeb5912fcc35d0b53c0
def AlI:_I:=0x1bbf0d5a6dca7f4c3200
def AlJ:_I:=0x80ddd2a94e8e2c74f328ee9a05c00
def AlK:_I:=-0x348164658d9d743712dd
def AlL:_I:=0x465aeaa94672c5200
def AlM:_I:=0x1a97f9f380837dd400
def AlN:_I:=0x3446a4d56abf45271408780
def AlO:_I:=0x15f5729e68d8c94c9f2f4e00
def AlP:_I:=0x54c588508d295202d900
def AlQ:_I:=0x2fbb679c66ce4f687a4fd0e0
def AlR:_I:=0xea8d6b85e15645f351da920
def AlS:_I:=-0x5d5470436980dc49f386703951d80
def AlT:_I:=0x6d8959764f9272969b7c646951b00
def AlU:_I:=0x379ca0bbce93fe014
def AlV:_I:=0x22da81aee37eef272c
def AlW:_I:=0x5cf159d25ea7d3132
def AlX:_I:=-0xce11b3390f71aad00
def AlY:_I:=0x97e77a9520b24d007800
def AlZ:_I:=0x46dfa9267b7e7cf6e7
def Al0:_I:=0x823061c397fa98624
def Al1:_I:=0x63b1cb6b0d63b3800
def Al2:_I:=0x9cd3ee80403dcf753c19680
def Al3:_I:=0xb48b9a2e739dbfe2caa9468c4afcfda3ad9be0
def Al4:_I:=0xa98b10a11a52a405b200
def Al5:_I:=0x173b6f130961e97200
def Al6:_I:=0x22eec9459178aefad9f00940640d9fa936f0978
def Al7:_I:=0xfe5098f1a77bf6088b00
def Al8:_I:=0x13f05be235e0bd800
def Al9:_I:=0x3f99efedacbd3f5ea8b7f80
def Ama:_I:=0x1ae6410f405e6165cdd691d129f580eafaff16c
def Amb:_I:=-0x2d132af78e5fa5905cba76ed8a237c7e18aff4f
def Amc:_I:=0x11a0fa64c15467554bd00
def Amd:_I:=0x101bba5529d1c58e9e651dd340b800
def Ame:_I:=0x2eaa3821b4c06e24f9c3381ca8ec00
def Amf:_I:=0x26875e93ada25d69f7ed4be5bea00
def Amg:_I:=0x55e9371b89b41da34cc5f466ae800
def Amh:_I:=0x9f82df11af05ec00
def Ami:_I:=0xd310bffbd3584f600
def Amj:_I:=0x3bd113a6a1a238800
def Amk:_I:=0x14f5abf68a7b9c301c5cd259d5a1c6325429f48
def Aml:_I:=0x12d5c06874fabd2000
def Amm:_I:=0x235291049f3f6ddc5e37a000
def Amn:_I:=0x6a008fe1753b699dc3dd480
def Amo:_I:=0x2dcb6a6f53a9a05734880
def Amp:_I:=0x1271c08d162f224ef4200
def Amq:_I:=0x60a65dfefaeaa157b65eb2f384500
def Amr:_I:=0x11a948824f9fb6ee2f1bd000
def Ams:_I:=0xe64de34f8f3c29bbddb4880
def Amt:_I:=0x5bdf38107b08be557d8cc0d6909f37878c9952c
def Amu:_I:=-0x991255220e17809b2a3
def Amv:_I:=0x17559bb52a150c814f4b92cbf4be00
def Amw:_I:=0x34fbd986eedf24ca8d537000
def Amx:_I:=0x1cc9bc69f1e785377bb69100
def Amy:_I:=0xe52948df9945dd58bbe059470399ee4e753d080
def Amz:_I:=0x3dd9be3682931eec280
def AmA:_I:=0x5caaf30423a70c1ca400
def AmB:_I:=0x1a3ec41d93f18d6f4b380
def AmC:_I:=0x4d51e4cbfbeee7795eb228c2d040
def AmD:_I:=0x49063ba4350c4c6467a842f0e1200
def AmE:_I:=0x26a8f265fdf773bcaf59146168200
def AmF:_I:=-0xbfc161afda21f5aa79e6683
def AmG:_I:=0x1dd6b57d1d4a6e278dcbe0f53f22b5b23743f260
def AmH:_I:=0x284cdb25d3421facbbd6110a49408a46f229f93
def AmI:_I:=0x26318c2544364f8ec9fab98bd5eefd0d138a2c0
def AmJ:_I:=0x95318b71927426c5c4fb64ca3bad8c7b1453bbe0
def AmK:_I:=0x479ce6c5dfe5d52bbab61be631201a7884a31280
def AmL:_I:=0xaea9ee5bd75b6ae641b02e41f4441e4e12b2f58
def AmM:_I:=0x93f36147782919d9530ab2311d7142568650470
def AmN:_I:=0x50b2c32dc11b24316983b5737de082c0f0fd444
def AmO:_I:=0x24febc7892635465980
def AmP:_I:=0x1fca131e34ef7ec111600
def AmQ:_I:=0x406ee954a747163a7994774d02e00
def AmR:_I:=0x80ddd2a94e8e2c74f328ee9a05c0
def AmS:_I:=0x6717dbbaa53e89f728ed8bae6b00
def AmT:_I:=0xdfb5512bcabd274a4270
def AmU:_I:=0xa99a7fcf21f8a8fc6c9540
def AmV:_I:=0xbef7bcba550f8dc9f1e59fbb2daaf14161b2dc0
def AmW:_I:=0x37e4753c1bf44b2af64cdb9a39af65db8b1a8c
def AmX:_I:=0x11f198f33807b52cb2857da9e83f18d87975f2298
def AmY:_I:=0xd5aec7428dcc55139000
def AmZ:_I:=0x625ead9b20fb61a51600
def Am0:_I:=0x1cfeb5cc7e7996cd8382cf490e1800
def Am1:_I:=0x6ad9d4fac3383cc27055382743d36
def Am2:_I:=0x4c5c5bda1080b43c816dfeba88c80
def Am3:_I:=0xf710db462fd45d6ab908104ad662
def Am4:_I:=0x36538c3314228d959ec58f4006464
def Am5:_I:=0x2e76de2612c3d2e400
def Am6:_I:=0x2c2320112afc85ac5180
def Am7:_I:=0x78b3444e25c8c70400
def Am8:_I:=0x2b2e9a9eeadb47d33991d980
def Am9:_I:=-0x23f44250f8e65e0ff6db3389
def Ana:_I:=0x27f9d5b968f359e0168c055c
def Anb:_I:=0x4f3d764170f100759c963c00
def Anc:_I:=0x751d0df784843198a651a00
def Ane:_I:=0xb7be7020f6117caafb1981ad213e6f0f1932a58
def Anf:_I:=0x182e1d16b1f47967a3e6d7062bf3862a914c625
def Ang:_I:=0x897f2bb95bf6b8020a5368c4355c5bc8acbe380
def Anh:_I:=0x16ea87498f53c955ac633c20b38f64a1721fb40
def Ani:_I:=-0x9d842d30a8d85ca53897
def Anj:_I:=0x17ac9668fe33ed2703200
def Ank:_I:=0xdb12b2ec9f24e52d36f8c8d2a3600
def Anl:_I:=0x203774aa53a38b1d3cca3ba681700
def Anm:_I:=0x30532eff7d7550abdb2f5979c22800
def Ann:_I:=0x100cea9310059b2a4199b282b92041
def Ano:_I:=0x5a8b3effcc3996a4089e996ab51fc
def Anp:_I:=0x7f4499161b812c64d7b75336e3f80
def Anq:_I:=0xb215b84c9ab30feebb38b2ec1bb5a
def Anr:_I:=-0x1d2a631510f844d71c1a0311e99380
def Ans:_I:=0x19bc6c2ca4fb7465c89b81b27654e
def Ant:_I:=0x4f8dacaf56028458cbda5c20
def Anu:_I:=0xab19359d0adba25c3edc31f
def Anv:_I:=0x775a125de9b98741b92b36a
def Anw:_I:=0x6a9a39ee6d339a55917563a
def Anx:_I:=0x7290074610306e51facddc00
def Any:_I:=0x1cb5c1852672bb7ab73bfc430d31c15a5befe9dc
def Anz:_I:=0xc98047bd204a9e5fab2e55336e42b362bad1ddf
def AnA:_I:=-0xe15fd6d5c7de3bd1cfa452a3b2b16e767b6fc8b
def AnB:_I:=0x867f454c41d7e6fd0530d915d1cb8496e6fb71c
def AnC:_I:=0x1bb4b07e5c4f71c815b8cd5525eebd829471b9c4
def AnD:_I:=0xd6d6b4519fb17f83302253b293604f698de93780
def AnE:_I:=0x20bfdcb13861240b2c5108ac5dccc5aea3818e08
def AnF:_I:=0x25c80d73760dfdb1f018aff9a4ac81a28307599d
def AnG:_I:=0x23ce7362eff2ea95dd5b0df318900d3c42518940
def AnH:_I:=0x18b61eabc53d9cd4700
def AnI:_I:=0x14bd092b94a128d040d80
def AnJ:_I:=0x3ed783210194a2c9aba80
def AnK:_I:=0x79a833a80f12a4ac94a00
def AnL:_I:=0x2e835e4aee59605b44800
def AnM:_I:=0x50e424c43c3ca4a5945ad
def AnN:_I:=0x637955845075d11e22800
def AnO:_I:=-0x26875e93ada25d69f7ed4be5bea00
def AnP:_I:=0x1f62f93b6f4919d9cc142af7f4d200
def AnQ:_I:=0x39cb0ddd84738c1ef3e3f1d89df00
def AnR:_I:=0xae6406d8d5ec9e964f00290838717
def AnS:_I:=0x6b3e7742d67b3fe9d88f00c3e3944
def AnT:_I:=-0x47bf7110289f69b3b7ff89bb1414e
def AnU:_I:=0x4fc16f88d782f600
def AnV:_I:=0x11d6ec239fb5a69465c51
def AnW:_I:=0x20c50d9bab9123bb3afc
def AnX:_I:=0xdff7cb545cf603f708c
def AnY:_I:=0x1e619f816ba2b99811c00
def AnZ:_I:=0xc596950251cfcbce9270
def An0:_I:=0x9cfc4bd3a0b82477930
def An1:_I:=0x8c5e004756343526c234
def An2:_I:=0xdeec37a084e847eeaf0
def An3:_I:=0xbca049e0f6e8fc76a2c0
def An4:_I:=0xf8701085ba3c5bfe474a
def An5:_I:=0x5fe44d6855958899b0
def An6:_I:=0x1765000be3b35e31205e
def An7:_I:=0xc788b6f00f46d727b740652
def An8:_I:=-0x8505cf4ab4d9e4c524d598c
def An9:_I:=0x7fed25ac469712e1b9d62e00
def Aoa:_I:=0x76c5791fbb671fbb4b6352a7ba94b8728798698
def Aob:_I:=0xbc0a6edd63844e387e00
def Aoc:_I:=0x90ec9e64e318f67ece00
def Aod:_I:=0x104129a13ac6ce3c6ac00
def Aoe:_I:=0x5a366e5ae8d0b2e49f80
def Aof:_I:=0x28c26db373a8150dc3a80
def Aog:_I:=0xf43ce251be3357266d80
def Aoh:_I:=0x24ba7ca9a178323954980
def Aoi:_I:=0xa4eb391208063978ff00
def Aoj:_I:=0x16787b9ab007d93b28a3f9ea36605b
def Aok:_I:=0xce2fb7754a7d13ee51db175cd60
def Aol:_I:=0x1e8e7dcc8aeea8965b5e1a49683400
def Aom:_I:=0xa786c50f4c85a031a28202fb6de0
def Aon:_I:=0x2e3c0b179d293ce58fe98e46e4c00
def Aoo:_I:=0x1829977fbebaa855ed97acbce1140
def Aop:_I:=0x39fd6b98fcf32d9b07059e921c300
def Aoq:_I:=0x3153362321fe1ae291c53228ae9800
def Aor:_I:=0x65f4a13f65be8c797b4e14b2dabe7
def Aos:_I:=-0x1a97f9f380837dd400
def Aot:_I:=0x16e31feb2c78c61140
def Aou:_I:=0x71028272bde06ec000
def Aov:_I:=0x2597f6924c2512c60088
def Aow:_I:=0x8f1a5bd6c4a9ce94fb9dee00
def Aox:_I:=0x10561382b15bc59c3642a580
def Aoy:_I:=0x69f7b30dddbe49951aa6e000
def Aoz:_I:=0x4ff240fbb36a8a2feba5e700
def AoA:_I:=0x31832e6c26782b271bc97a00
def AoB:_I:=0x2aa461e41787b0f5e89cba00
def AoC:_I:=0x51264c2e0a2b39f3e08aa6e98ccb0f2ca8baed0
def AoD:_I:=0x93c3ad4c96fd098073d99c70ca4e9d6317b3dec
def AoE:_I:=0xc30729c3dd4b58a927c41615e5ee3ee9540c638
def AoF:_I:=0x3d3f7ab5a75b298e53b32b39b5bf7a5a5dbb8c8
def AoG:_I:=0x1f717d2fb73b2d024abed9cdaaa1b9a5e6493e530
def AoH:_I:=0xf6d36c915e83c4e8200
def AoI:_I:=0x407bd58289503e124e00
def AoJ:_I:=0x18cb4b4b90eef5a7b5d
def AoK:_I:=0x1a823a1420064bfda708
def AoL:_I:=0x6e00ca0eb54ebca866c
def AoM:_I:=0x100ee8a41251a66c1f00
def AoN:_I:=0x7b4f137b772005ac5e9
def AoO:_I:=0x17a1369fd77cdcb97d1ad
def AoP:_I:=0xf766f8da0a4c7bb0a00
def AoQ:_I:=0x9d30014b37b3d59b7a00
def AoR:_I:=0x10aad4cf2c8fe03402c8f
def AoS:_I:=0x348164658d9d743712dd
def AoT:_I:=0xfa2f2034cc7f68c1dc97
def AoU:_I:=-0x9dc3599810c7f2846d1ae78654b80
def AoV:_I:=0x7ec2f1cc84509fb27277a39563f94
def AoW:_I:=0xb22cd6522681a48d2e00a7b33f280
def AoX:_I:=0xf9519b9e722de31b061c2db0f397e
def AoY:_I:=0x2407caa4e6f9a2f4e5a682603f43a
def AoZ:_I:=0x17551c10da6037127ce19c0e547600
def Ao0:_I:=0xbaa8e086d301b893e70ce072a3b00
def Ao1:_I:=0xbd653660f04226f29faf3a6ceee2ff
def Ao2:_I:=0x42c6b1a9736a78b293282abeb26104
def Ao3:_I:=0x5ddc30e6b448dd8a5f1733c5482080
def Ao4:_I:=0x83566b1ee54a7559aa136a5aee0926
def Ao5:_I:=0x47477eec0c403d63e34c3d9397fb00
def Ao6:_I:=0x12faf62db9aca5d7dd8c49406a7832
def Ao7:_I:=0x15ac253311ab548b9b757ab13b3a00
def Ao8:_I:=0x26a1b20648636f2800
def Ao9:_I:=0x3ffaa63ba588e12400
def Apa:_I:=0x270e3360e22ff44400
def Apb:_I:=0x59acdd5df3bd419a80
def Apc:_I:=0x4139abf9c8e6ecfc00
def Apd:_I:=0x16127f08709800a8a5bbf700
def Ape:_I:=0x54cd3fe790fc547e364aa0
def Apf:_I:=0x13e01afa45fb23cd94b97d80
def Apg:_I:=0xeea9060e02078d0a638f1460
def Aph:_I:=0x2014ba0d72092e714bc9495d
def Api:_I:=0x1660e3719bd2c95c52b81a3e
def Apj:_I:=0x494c3199d66af5dc09944da0
def Apk:_I:=0x77ed812c3ada0da043a41014
def Apl:_I:=0x13fceadcb479acf00b4602ae
def Apm:_I:=0xc34c31cecfa0f3946c45260
def Apn:_I:=-0x6cc92b4a8a91cd018b8140c
def Apo:_I:=0x2a91d83695aa37e038b58e00
def App:_I:=0x41e057db3a8a5be5dd8dea00
def Apq:_I:=0x5ac284302844131fd8df27e0
def Apr:_I:=-0x7fed25ac469712e1b9d62e00
def Aps:_I:=0xcd2799038f07476d56843f1
def Apt:_I:=0x2c034b0ab02ec0bf93595cab9107f06a3d70478
def Apu:_I:=0x72d967e9ecdc14662df9be6daad3d7dfa680ed0
def Apv:_I:=0x1860e5387ba96b1524f882c2bcbdc7dd2a818c70
def Apw:_I:=0x11e739b177f9754aeead86f98c48069e2128c4a0
def Apx:_I:=0xf1e823b4f24180d3d8a0f610883e966d9fc3b470
def Apy:_I:=0x1bf94a254b75c74514ef22e5eb308a5713cfb33a0
def Apz:_I:=0x6efc3569b729fd30c80
def ApA:_I:=0x7e43222ff66a46256600
def ApB:_I:=0xf4926d994459591d1c00
def ApC:_I:=0x2810c55c7a964ff3ab000
def ApD:_I:=0xc5b0f55e29ece6a380
def ApE:_I:=0x172abcc108e9c30729000
def ApF:_I:=0xe209d698706b237dc800
def ApG:_I:=0x13224aa441c2f0136546
def ApH:_I:=0x7e0678a9d299ee87f08f
def ApI:_I:=0x7ba3c5faa5e568f975d
def ApJ:_I:=0x4ebc4c58bbd4a84de1a80
def ApK:_I:=0x1b9198beb96d40a50423
def ApL:_I:=0x8f348e3c423fd7eeca00
def ApM:_I:=0x2c6a0c782c9f57de9da4
def ApN:_I:=-0x8f348e3c423fd7eeca00
def ApO:_I:=0x14198d53911ace4600e00
def ApP:_I:=0x14eca6279f86113bdd62c74ff88c00
def ApQ:_I:=0x1284303e64abeb653de3f2919ca200
def ApR:_I:=0x134e2d7b8febc5aed5485499844800
def ApS:_I:=0x1c308615092f19b99530f431b14200
def ApT:_I:=0x5a34e0435096b8b843cfda389da00
def ApU:_I:=0x284551d4e88c6de48bfcca9021cc00
def ApV:_I:=0x338beddd529f44fb9476c5d735800
def ApW:_I:=0x73fad731f9e65b360e0b3d2438600
def ApX:_I:=-0x1ce586eec239c60f79f1f8ec4ef80
def ApY:_I:=0xc597ded67376896b18e99c97091a00
def ApZ:_I:=0x2b584a662356a91736eaf56276740
def Ap0:_I:=0x821576a14823e3a4a9894b55c2ec0
def Ap1:_I:=0x1958935b7f9a6fc450ae3fc8bc8d00
def Ap2:_I:=0x2b0a616824f13b4b4952de33872900
def Ap3:_I:=0x20f90cf2eace1fd22653ab8f7eb600
def Ap4:_I:=0x1ff2ba17d735616bed599d49627e00
def Ap5:_I:=0x2a19d467716fa95eb348b3ed9ada00
def Ap6:_I:=0x2508607cc957d6ca7bc7e523394400
def Ap7:_I:=0x294ba4affc252c4ac4f6d8d63e0400
def Ap8:_I:=0x378c90bb2e03c22fb9abd7b4d5e600
def Ap9:_I:=0x16876bfdb4ca8f6d60f9b7b497e800
def Aqa:_I:=0x5bd898083cbe4fc23893244264600
def Aqb:_I:=0x1829977fbebaa855ed97acbce11400
def Aqc:_I:=0x1489c0c62eeb757c3d2752d3bf5100
def Aqd:_I:=0x81c30f31b6e64bad835fcd0e034dc
def Aqe:_I:=-0xb1c1cf23c6726d65855918a912e00
def Aqf:_I:=0x13fe758bb5aa7ae1183e3122be280
def Aqg:_I:=0x9f9f4af200d8cf180
def Aqh:_I:=0x8cb5d5528ce58a40
def Aqi:_I:=0xc76396d61ac767000
def Aqj:_I:=0x499f6eb426841dd40
def Aqk:_I:=0xf2ae4503c1c9f5400
def Aql:_I:=0x388141395ef0376000
def Aqm:_I:=0x73e51612d92a4d7800
def Aqn:_I:=0x25ab80d0e9f57a4000
def Aqo:_I:=0xd49efb73727b76e4b5
def Aqp:_I:=0x18691254ac7efc926c
def Aqq:_I:=0x688f850caa7ccd7584
def Aqr:_I:=0xa6d5e2336bbbfa03c
def Aqs:_I:=0x116d40d771bf779396
def Aqt:_I:=0x8d8854c17fd5c2e50
def Aqu:_I:=0x94856407327301be4160
def Aqv:_I:=0xd9ed24d3a5c43bded860
def Aqw:_I:=0xe5c5f5dab97f325d56f0
def Aqx:_I:=0x2fb373f2418def86fe89fa00
def Aqy:_I:=0x2a669ff3c87e2a3f1b2550
def Aqz:_I:=0x31023a88141350d4a2c7f080
def AqA:_I:=0x2bff721da4b585700134cb0
def AqB:_I:=0x5548c3c82f0f61ebd1397400
def AqC:_I:=0x214f8ab3e7c9925c6b417d
def AqD:_I:=0xafab94f346c64a64f97a700
def AqE:_I:=0x998942350a281bd293cdb00
def AqF:_I:=0x853e2acf9f264971ad05f4
def AqG:_I:=0xcf2a9bedb7881357566c6a00
def AqH:_I:=0x111b9ee502fb1c755c96f800
def AqI:_I:=0x88d8f69f5a35457263f28b4
def AqJ:_I:=0x18fba806edd72dc550711dc
def AqK:_I:=0x71049801e6b06ade791aa8f0b963a2ad4f5faf8
def AqL:_I:=0xdce17144500df5df484acbeb1d018dd1847d4b0
def AqM:_I:=0x1749db83b65074a73bf55b8042b3bfc624a0650
def AqN:_I:=0x950be34af5361dc7e622499b447e64f41d9c2
def AqO:_I:=0xa7ad5fb453dce180e2e692cead0e3192a14fa4
def AqP:_I:=0x148ced8d2133b87c3fbd500f2161d03784a5d3a8
def AqQ:_I:=0x39b17080ce3a927523d8cbfb91516a98d2a3453960
def AqR:_I:=0x22626b232cc0c4ef9465f03a9bc0ff605daf4c4ca0
def AqS:_I:=0x2e709088967132800c73ada2da695f57c10e5e265
def AqT:_I:=0x45493c36834e507c96294bbdf2347cb13854726038
def AqU:_I:=0x2bd9f6b5fc0b87fb7122d348272ba08830e06b1358
def AqV:_I:=0x1366fe9c356fff81b2cd07ba3c4e919e3dbd9a0d70
def AqW:_I:=0x12a3817f8a905dfe1c873c3fc18abc89ec19c1db68
def AqX:_I:=0x1081292f9a99f8211407f86e0d526619c691954380
def AqY:_I:=0x1922a7b3db7df995d3998b482ac7c9952453034d8
def AqZ:_I:=0x160e4c004a342406f0c41520d822e3df6aa0f9a858
def Aq0:_I:=0x1c27b9d86d468b1cea401f4e2fea16b814ce13505c
def Aq1:_I:=0x220e18f0a6cc51309ab3270dfea01e45d67674564
def Aq2:_I:=0x63310fe83d5c0727670739b34ab94b627d8ca3e4
def Aq3:_I:=0x2c03187ef19a95ad8abfebd02386659a118438b40
def Aq4:_I:=0x2466f2c3cdd81a2f7d5fd005b510fc7d4d25ee520
def Aq5:_I:=0xb15946b644ddddb3d750e95d66ef945889541bd4a
def Aq6:_I:=0xbec9fa54772f1292a6563c4e4fc7e12dfa398b060
def Aq7:_I:=0x5fb32fbbd57e70ee62c7f38a2bfb2f2d32750b88
def Aq8:_I:=0x303e80f26d8ff035801594ff885bd2f5123dba027c
def Aq9:_I:=-0x1e8e09b769c50c723b2efad644bf30d742d4f00
def Ara:_I:=0x21da2ce8b5ad93fa85ffbd3a4e0f6f8eb08d3a0
def Arb:_I:=0x2e55798211d3860e5200
def Arc:_I:=0x3dc74cad6d1a08131800
def Ard:_I:=0x2bed3a275167f074dc800
def Are:_I:=0x203deac144a81f092700
def Arf:_I:=0x1513d609d68006539c000
def Arg:_I:=0x3c6d0842defeed137d00
def Arh:_I:=0xc37bbb894004216aea80
def Ari:_I:=0xf7478bf54bcad1f2eba
def Arj:_I:=0x1c4747b75b30cdbe3d26a
def Ark:_I:=0x1feaa5d23991a977d7480
def Arl:_I:=0x508fcbbe0018b4970e00
def Arm:_I:=0x40146b466bc0c3b9efa6a
def Arn:_I:=0x304edf76f65da77f9a00
def Aro:_I:=0x96d17e7c9104494bf0ce
def Arp:_I:=0x14ad328f0b11f07bc31a4
def Arq:_I:=0x6b676aad31afe1f31780
def Arr:_I:=0xb98d3aa387b95cc4780
def Ars:_I:=-0x1cb36ff662a4681d17e9
def Art:_I:=0x81b274590a62a111292e
def Aru:_I:=0x4d0ebd275b44bad3efda97cb7d400
def Arv:_I:=0x2f7eb390991adf686a7948cb358a00
def Arw:_I:=0x250c92f713627994d2b55e32ae7400
def Arx:_I:=0x338beddd529f44fb9476c5d73580
def Ary:_I:=0xa1154753a231b7922ff32a4087300
def Arz:_I:=0x18f7c73734052569dbe987d43dea00
def ArA:_I:=0x4712c4cbca1aa055ff44fcc167d00
def ArB:_I:=0x61c7f8f4efc881e12460541e1a40
def ArC:_I:=0x54fe2c5b5760816048d379050c0
def ArD:_I:=0x8d5c12a9b236babbb203469cd6a00
def ArE:_I:=0x6faf2e0a3303c0211701575249400
def ArF:_I:=0x2af49b8dc4da0ed1a662fa3357400
def ArG:_I:=0x157a4dc6e26d0768d3317d19aba00
def ArH:_I:=0x112ea49f1b8a6c53dc279747bc800
def ArI:_I:=0xb469c086a12d7170879fb4713b400
def ArJ:_I:=0xd4a13530f4d0fc8dc469f017bcb00
def ArK:_I:=0x504094df501c07d348007c8d9da145
def ArL:_I:=0x1c4b83afefd1ff1342b18ff15899ec
def ArM:_I:=0x27c56fd6e8985ddf83694a01273d80
def ArN:_I:=0x37a6c997f057f4fa9a81b7e9c8a8c2
def ArO:_I:=0x80ae1cdf38e945fceb09887c4fa86
def ArP:_I:=0x589880d46601be90672c2409e3f400
def ArQ:_I:=0x2777221d7341f0d09daaef78c4f600
def ArR:_I:=0xd0a7e977d048e12554ce10a366a34d
def ArS:_I:=0x4991232fd5eeca654700dca6b329cc
def ArT:_I:=0x6767bc61f658f411ef44f39c993980
def ArU:_I:=0x90b1a5be3db17cf1f81e115fd68392
def ArV:_I:=0x14e917e4460c4e92b2fe59610024f6
def ArW:_I:=0x8a08ae23f030366b675cff3104e22f
def ArX:_I:=0x30aad843175ef42b5e3ba5a95af444
def ArY:_I:=0x5fb87975f98d0bc384a1acf8821806
def ArZ:_I:=0x33f305b90d4483858b9fb362e3eb00
def Ar0:_I:=0x11f6889f21c4f53848153cc7e98e00
def Ar1:_I:=0x44681248aec8a17633f289871a8880
def Ar2:_I:=0xdd546f198ad8e904f06c8e98600d2
def Ar3:_I:=-0x9a1d7a4eb68975a7dfb52f96fa80
def Ar4:_I:=0x35e399dd654edfa8d83fb657bcaa00
def Ar5:_I:=0x6f1921765c07845f7357af69abcc00
def Ar6:_I:=0xa6a5b2318a0b468f2d03871e81b200
def Ar7:_I:=0x29c775c7845eee9bc9544c1e3f0c00
def Ar8:_I:=0x1de7f48075271370fd4714423ac2eb4
def Ar9:_I:=0x68bb937f916621011db0d5b831c00
def Asa:_I:=0x8405c79dfb8d959b50ba76b9a4580
def Asb:_I:=0x739e160004346f2b0e674f8b40600
def Asc:_I:=0x29095319b83b1e13a57096fcff5c9
def Asd:_I:=0x15ada42000c9d4d812b35eea1c1200
def Ase:_I:=0x8bfea8651e414a6eed49a855fac400
def Asf:_I:=0xc14cbbfdf5d542af6cbd65e708a00
def Asg:_I:=0x61c7f8f4efc881e12460541e1a400
def Ash:_I:=0x1a7453237449994b0d866a9a112b17
def Asi:_I:=0x48fe90390b731d9380
def Asj:_I:=0xb24fe8d0d1264dc0
def Ask:_I:=0x761f6f402328259b81
def Asl:_I:=0xd8fb4d9b52a1a8a3c
def Asm:_I:=0x5cafb68e584bfcacc
def Asn:_I:=0x3a16d8237b28e3ebf4
def Aso:_I:=0x9ae795b3f317b51fe
def Asp:_I:=0x484913d2086bdd2180
def Asq:_I:=0xac535a5a7b5730200
def Asr:_I:=0x158a6b4b4f6ae60400
def Ass:_I:=0x1666302c668d696ac0
def Ast:_I:=0x4276879cb397cd000
def Asu:_I:=0x102b1375b5b72e32c0
def Asv:_I:=0x1a95cfd847d65200
def Asw:_I:=0x1331e87a6c1cec82de9
def Asx:_I:=0x23426fcfa3d3de9a9c
def Asy:_I:=0xf0fc0dd87f2bf75ac
def Asz:_I:=0x970831f5d9d0b6ff14
def AsA:_I:=-0xa76e619e5c8c5ac900
def AsB:_I:=0x192c0853a44d73d52e
def AsC:_I:=0x15fc6954e603dd9a00
def AsD:_I:=0x1de889d350d11c400
def AsE:_I:=0x490ed819934750b800
def AsF:_I:=0x279323ff37a08ee200
def AsG:_I:=0xb9db78984b0f4b900
def AsH:_I:=0xd4bfcf9c041beea00
def AsI:_I:=0xa2a6b04bd929cd7f80
def AsJ:_I:=0x3b3c11a2d9f93ea3d3
def AsK:_I:=-0x18236dee348b8c8453530
def AsL:_I:=-0x6a5fe7ce020df7500
def AsM:_I:=0x1c957b9c802c7fe67b6d2280
def AsN:_I:=-0x129c1f1914f5d5f483dc3b03
def AsO:_I:=0xd3ba39262e8dd2f63e07500
def AsP:_I:=0x29136af42a3a38ed224c2580
def AsQ:_I:=0x3db5a892f4cf10e7c8a24900
def AsR:_I:=0x8d26d0c41f09374ed404e00
def AsS:_I:=0x9f00d7d22fd91e6ca5cbec0
def AsT:_I:=0xd4011fc2ea76d33b87ba900
def AsU:_I:=0x54cd3fe790fc547e364aa00
def AsV:_I:=0x76e09fcbf52810b4bf7c8e00
def AsW:_I:=0x186ebb334778fc9eaddc19e0
def AsX:_I:=-0x3bec6e86f42a9cc54618008f
def AsY:_I:=0x1fccf7f6d65e9faf545bfc0
def AsZ:_I:=0x688d49aad57e8a4e2810f0
def As0:_I:=0xabd80ae91848a57af834ca00
def As1:_I:=-0xb3c54b94dc7fd64fd24801ad
def As2:_I:=0x394803a308183728fd66ee00
def As3:_I:=0xbecdcfc90637be1bfa27e80
def As4:_I:=0x432c0cf734718c2c20a9fd00
def As5:_I:=0x824076c10b39e51c9b6d1e000
def As6:_I:=0x1465b81df9fb56704a283c24
def As7:_I:=0x3700f4653a77bd8164f1f9b220
def As8:_I:=0x764c6e119481db41c7763e86f
def As9:_I:=0x528546b2ee9946847106e0c4a
def Ata:_I:=0xaa5b54dff345e51adbb9165800
def Atb:_I:=0x7b3f1f3d0aa24f4dbd014b9c00
def Atc:_I:=0x308dfc8bb703e488784168d800
def Atd:_I:=0x1ba3bcc531904123ef96cfb49c
def Ate:_I:=0x3c57b9bc069592d09f0538280
def Atf:_I:=0xb4b837d5ca073a10184146d80
def Atg:_I:=0x28b4251c53821798f092196000
def Ath:_I:=0x3ec07d654bd7113904f24a91e0
def Ati:_I:=0x49b4a20dd980adb5299229e1a
def Atj:_I:=0x1255a6cc68d2948076fb533b60
def Atk:_I:=0x276ecf5b31809e6b427cbf825
def Atl:_I:=0x1b81c23ba4ddc22c25acf596e
def Atm:_I:=0x38be383da4a10f2fe11985af00
def Atn:_I:=0x2ae95898fb67b69012693a6700
def Ato:_I:=0x12bcc73afe0cf8633b3ae22400
def Atp:_I:=0x9369441bb3015b6a532453c34
def Atq:_I:=0x136efd193ace08b45d69a1280
def Atr:_I:=0x3c3d67f1ee0268b00815c2480
def Ats:_I:=0xb0ed2b4b1eb4380fa85205d00
def Att:_I:=0x14ead4771947b06856fb6e30a0
def Atu:_I:=0x18918b59f32ae491b8860df5e
def Atv:_I:=0xe309d678738bd4abd91da00
def Atw:_I:=0x149c65982cd16e9399864000
def Atx:_I:=0x8132a7f60f7e8417e5b8a64
def Aty:_I:=0x157b015d230914af5f0699400
def Atz:_I:=0xf78fe81cc058d7c38aef6200
def AtA:_I:=0x67ac3174b869fd144a7255e0
def AtB:_I:=-0x55c0d1ce64e68c0cb609203
def AtC:_I:=0xec99bfa5869adf7c1f6ed400
def AtD:_I:=-0x37d45d4b3ee181dd8b94b109
def AtE:_I:=0x2b8865415b1fd1f4c9308400
def AtF:_I:=0x7915c060fc761c16b5061ce8
def AtG:_I:=0x53b15230dfcc4ff4b8633330
def AtH:_I:=0x4a44f0493ade3e4297b7664a
def AtI:_I:=0x4b483c9eee40f2625ed1afa
def AtJ:_I:=0x1b73cae376f2655e9e565118
def AtK:_I:=-0x383d874d68d9ea961a0ce218
def AtL:_I:=0x19a4f32071e0e8edaad087e2
def AtM:_I:=0x2a09edfe6f0e1389c9c1f355b07522669c2135180
def AtN:_I:=0x1601a5855817605fc9acae55c883f8351eb823c
def AtO:_I:=0x17989accef0c77bc7f30acf89d43fc43db886460
def AtP:_I:=0xa24c985c145673e7c1154dd319961e595175da
def AtQ:_I:=0x7529b1d0776f03ef0e6afc3006d6def0660ee2
def AtR:_I:=0x741515739ba3e8eeba7ab029f0d8aed5dfab848
def AtS:_I:=0x34662de85a35067846e80de096146f7dd268e34
def AtT:_I:=0x5984207757df4a76a963a2dfbd682116a5cbd720
def AtU:_I:=0x78e6917179c65f063382331edbc19ed4d67deb9
def AtV:_I:=0x2af7bda9ecbd1980a33a10bd50acdcaeb5fb7180
def AtW:_I:=0x7294a46fcca2eeac5df02ca381ccf7273a9e840
def AtX:_I:=0x22b7b7e0965cc205266857b17c1dbc655ff425c
def AtY:_I:=-0xa2461b1fce6f69582ca6dad2615dcd4e1bf5d7
def AtZ:_I:=0x77d172ae8902e3eaf8b32ea3ad76ea75522698c
def At0:_I:=0x1bba840bc00179c2a29cebf5fc0f0db57f0de278
def At1:_I:=0x31837b8ecfcde8633c17e94a27f7324d53b4bfca80
def At2:_I:=0xc680ac029bd5443e76e4be27993a02dabfa8c6eb18
def At3:_I:=0x6727416986424ecebd31d0afd342fe21190de4e5e0
def At4:_I:=0x662a4ad1f464f391d0197529fbe05ad183635d02c
def At5:_I:=0x129932fb8b81415763515ad19e02be22778a5ebac
def At6:_I:=0x8b51b199c3539780255b08e88f3c1e07432b1a72f
def At7:_I:=0x8409497cd4cfc108a03fc3706a9330ce348caa1c0
def At8:_I:=0xa20d89e32ac7881f3ee1ef940fa4db9ceafb40056
def At9:_I:=0x33564230e4b6745194dbd0ce259186bf4b8043c
def Aua:_I:=0xe05f82b5cd40ae4f6d3e129423c000451991ed8be0
def Aub:_I:=0x12f09ebe36d90382de070ae2258d24fc77af59ec5f
def Auc:_I:=0x14d973adbf342191a8d01d77b289ab2f8fc2edad410
def Aud:_I:=0x110bbdc1acbe146f7f1a18a18fd0135fbe40b76dfa8
def Aue:_I:=0xf9649470bae088d8e0ffbd555905e9785ac30376d0
def Auf:_I:=0x6bb2f70f95b8a596c3cbdff52fe147cf3f793ed280
def Aug:_I:=0xf91b12d572a9bd1f0edd9a52fbe83b126200a77c0
def Auh:_I:=0x910e052c5fc2626447626787fb2e467db98f3b51a8
def Aui:_I:=0xc27eba29a8b3a19d0e2ab0f7c17aaefbd074f55a64
def Auj:_I:=0x7cb24a385d70446c707fdeaaac82f4bc2d6181bb68
def Auk:_I:=0x486298b8ebcea37134ec914bc26122b02b4d3e88
def Aul:_I:=0x3cdb5ec12760d2229b604d622b997cfd182363f468
def Aum:_I:=-0x10dc04f64bd32a6d0b7e24632a7b13b39e6f0bd0d10
def Aun:_I:=0xd9e171a9919062c3635f45cb5207337e7eedac52c
def Auo:_I:=0x2ccc1dce8d501900e56aafc5de533e14eb3176e2c
def Aup:_I:=0x23b02d5326a995041807e44f30daef4737467e6be5
def Auq:_I:=0x11f3292d439ec643cb4ca55387fae14d353edfcdc0
def Aur:_I:=0x17003edefa7ff0b48c0b62be7f871506794d8744
def Aus:_I:=-0x873980e6ab1ef0b1162f64c89e6a757a4a0fded
def Aut:_I:=0x7a7e6d5f0cf7a0fb8174db1642e15beb2647b3660
def Auu:_I:=0x8f298e2e352e99db4ca4358d365f357c6b935a0a8
def Auv:_I:=0x12ea5e2d98daddf9a7e60333fe3f299cbe1f6a5fc
def Auw:_I:=0x1570af29240fdf53f1132af5d0a00c516ada70fb4
def Aux:_I:=0x5a857cb91ab479820f58d8be43985a52836110124
def Auy:_I:=0x47d323b41c6d840ad880
def Auz:_I:=0x4303c95da8bc9ab7b980
def AuA:_I:=0x274ced9b41862f87980
def AuB:_I:=0x10932e84e0b279ca3b780
def AuC:_I:=0xf6ff291c678486273000
def AuD:_I:=0x3b51ca5b6326c246bc80
def AuE:_I:=-0x34782ba102e0e8ca8add
def AuF:_I:=0x33a623bcff0b31773f800
def AuG:_I:=0x8b006c86357a922af600
def AuH:_I:=0x7c5ee52bab73187e1247
def AuI:_I:=0x4c643d09f06dbfc6f3300
def AuJ:_I:=0x783be487dbc2d24a2e00
def AuK:_I:=0xac4e7982d028edf0bdb4
def AuL:_I:=0x2cb05215f9a7fca469be
def AuM:_I:=0x6860e82a7712b9bec980
def AuN:_I:=-0x2aa92192830fee6cbf539
def AuO:_I:=0x81d9a7f54a2a1fda200
def AuP:_I:=0xee8d7262935a95da1980
def AuQ:_I:=0x375a1d8262a3e87aabc0
def AuR:_I:=0x297d99df6940f4228d00
def AuS:_I:=0x45e4e72cc1bcaa10ba00
def AuT:_I:=0x34782ba102e0e8ca8add
def AuU:_I:=0xbc3c8213a17bf96c5089
def AuV:_I:=0xc5b0f55e29ece6a3800
def AuW:_I:=0x970279a046646e665e00
def AuX:_I:=0xb1a831e0b27d5f7a769
def AuY:_I:=0x2cc06c72d4b3f37a9f200
def AuZ:_I:=0x74c302cf8714878e6e80
def Au0:_I:=0xf1933bd7633b3993e000
def Au1:_I:=0x21f8cd64b9af3e97bedd
def Au2:_I:=0x166036396a59f9bd4f900
def Au3:_I:=0xdbdc4eed7f1bbc48ac00
def Au4:_I:=0x14e913d28737cbdb61680
def Au5:_I:=0xff0108c737129d7bb480
def Au6:_I:=0x46536a247b320a5c1e00
def Au7:_I:=0x276fc3cdc4a506529200
def Au8:_I:=-0x73961bbb08e7183de7c7e3b13be00
def Au9:_I:=0x1578bf0b80f314ffbcef5d2cef23300
def Ava:_I:=0x176eee9f37e7a69d59b09fdc6e70500
def Avb:_I:=0x2be202b2c0d3a6a67b3b09adabab00
def Avc:_I:=0xf473ee64577544b2daf0d24b41a00
def Avd:_I:=0x33efdfdd55bc896dca6d98974c0700
def Ave:_I:=-0x11ea12c415f561ef96043d6205a780
def Avf:_I:=0x115101e859c1812c83dfe6764bf900
def Avg:_I:=0x243e633f9e17fc80e463831b519e00
def Avh:_I:=0x60a65dfefaeaa157b65eb2f3845000
def Avi:_I:=-0xa52e92bff094b12b13db6358f8100
def Avj:_I:=0x1551a4c63525fe60a914f853ec5f00
def Avk:_I:=0x155b16595bbdeca7ecab48b6b40b00
def Avl:_I:=0x309ebb98b234c2e5f7e1dc8fff880
def Avm:_I:=0x93367732f30bbee6eb2d192b42900
def Avn:_I:=0xca790e42c8140be868bf7b2fa7080
def Avo:_I:=0x112ea49f1b8a6c53dc279747bc80
def Avp:_I:=0x897524f8dc53629ee13cba3de40
def Avq:_I:=0x9b08850ee8dd11eae3a7aaf89d000
def Avr:_I:=0x168d3810d425ae2e10f3f68e27680
def Avs:_I:=0x225d493e3714d8a7b84f2e8f7900
def Avt:_I:=0x1fd2b93362a448251686e23384f00
def Avu:_I:=0x8416918723b820c4ac705af779180
def Avv:_I:=0x4d51e4cbfbeee7795eb228c2d0400
def Avw:_I:=0x1e33fd5fae69526b68fd97ec195900
def Avx:_I:=0xc95a99288abe2576bbeff4d0a8fc00
def Avy:_I:=-0x91d3ef6954d958338c820f598fe180
def Avz:_I:=0x7f8b6ce5bcf4a77b529eae1bbd820
def AvA:_I:=0x30e3fc7a77e440f092302a0f0d20
def AvB:_I:=0x14ddf57b9c60d777ad239f99de6400
def AvC:_I:=0x3633df402d5a490696bd619f5de0
def AvD:_I:=0x1165459ec73cdb256f9272f4edc4c0
def AvE:_I:=0x493aee3ef91993f0cb4d3e746ca3289
def AvF:_I:=0x19d1b4f6f13c6bf4c67539bf6da60dc
def AvG:_I:=0x244a8fa74dd7d5a8c18346baa701b80
def AvH:_I:=0x2703274641480a75679ce43ba0bda00
def AvI:_I:=0x18aa755268093682628ad5ab7b19c000
def AvJ:_I:=0x1e44191a03932430f79bfd09ec99b800
def AvK:_I:=0x32c8318dd81d0f8b13632b0553e6caa
def AvL:_I:=0x1b8f70cdb58ce8020301010770bad00
def AvM:_I:=0xb7bc455b6500b562beb15c319a32c00
def AvN:_I:=0x9735a051d0687edfedd2ae7973c3200
def AvO:_I:=-0x851164101d6cba157036ae01b9b0f80
def AvP:_I:=0x756bad8bb0bb431063457fbe3be33e
def AvQ:_I:=0x11eba5b1f1b95efb769d4ac7d19980
def AvR:_I:=0xf220c8d01c992187bcdfe84f64cdc00
def AvS:_I:=0x4e872c5f2bdea317442cf165db8100
def AvT:_I:=-0x17b270811dc9b7eec6d5227e8dc7d80
def AvU:_I:=0x5339ed62ad667cb6325fc4c3790c00
def AvV:_I:=0x22c743ce04a1671ccb3b5f55c7fc00
def AvW:_I:=0x33be4b98cb1ee677a7987290b3c00
def AvX:_I:=0x171e058bce949e72c7f4c72372600
def AvY:_I:=0x1863bd7df5d8acfe81e6ff43089d00
def AvZ:_I:=0x10ab7b3191be0d20bfaa9024ae6400
def Av0:_I:=0xe6e2c41a02140fa6de5400d3f4f800
def Av1:_I:=0x3d9552e358c644ae2b1cff9a0464400
def Av2:_I:=0x10f4d77800e0f37658083c995c27780
def Av3:_I:=0x416ced9db3001d1ae68330a48729000
def Av4:_I:=0x1a0f14f3027d95b9fe8fa231e339300
def Av5:_I:=0x726ab5a7bc9b1131aef17d6294800
def Av6:_I:=0x5313e3ee6e66196c7e97aba763090
def Av7:_I:=0x210782dc3de6c4af45d1d6a6c07560
def Av8:_I:=0x23d425882beac3df2c087ac40b4f00
def Av9:_I:=0xb711b1e97be8757b89e6503963a0
def Awa:_I:=0x11ea12c415f561ef96043d6205a780
def Awb:_I:=0xb8f02c5e74a4f3963fa6391b930
def Awc:_I:=0x1703df0be3445a301c5b35e0233df00
def Awd:_I:=0x789a71e7899dae19cfa2982b4f400
def Awe:_I:=0xb36debdd46af4a0427f754d1c400
def Awf:_I:=0x85c8f9f81304f192d172ccb75a00
def Awg:_I:=0xd7ecd735172acd6c04ddfd3abf600
def Awh:_I:=0x2e246f27bcad693366f1c54ff19200
def Awi:_I:=0x2ce3599c9c7fc3bc6cfb18316cba00
def Awj:_I:=0xbbe9f611f32f5e0ae1038d9128880
def Awk:_I:=0xca4064cfe084763cd33998def900
def Awl:_I:=0x1ac1cb9803cdc9ea29e3c28b1200
def Awm:_I:=0x1edec32f52fa11f419dbc591096a00
def Awn:_I:=0x3bf6085b66b5e5559e082b3e8b3ce0
def Awo:_I:=0xc4531d20527f958312e3258afdb80
def Awp:_I:=0xc420bf64d9fff406ffc178d17f780
def Awq:_I:=0x374c6d5e72913a8bb94ef5c09f2080
def Awr:_I:=0x6167f6479215360c9fe822dc819600
def Aws:_I:=0x874f5064f8e2151465b7c754ec700
def Awt:_I:=0x2056ac17da52a5de23507009790500
def Awu:_I:=0xa353c475f8a181816a2b44644f3a00
def Awv:_I:=0xc26bfa8f210d27a709d972f8eca500
def Aww:_I:=0x185b6eebedf8f578b5dbaa5470ae00
def Awx:_I:=-0x36ab7ddd6b89688d442d5bd7e9b80
def Awy:_I:=0x3c23402ce0647b25828a917b13c00
def Awz:_I:=0x10e39e55300c4e730a52c3536dc600
def AwA:_I:=0x1dc699cc84b41fb1ef7074c93b2600
def AwB:_I:=0x38610c2a125e33732a61e863628400
def AwC:_I:=0x2fec1723c2d01221e4066bee13bd00
def AwD:_I:=0xce73ebb87da9e946566e0698064c00
def AwE:_I:=0x227edd108769eefa6fbaf70b22800
def AwF:_I:=0x97b504657baf4fd140365ad89e9600
def AwG:_I:=0x3b663f1a0a35887de814ddfafea6800
def AwH:_I:=0x55afd59402f0dfcd122e1a2bd418400
def AwI:_I:=0x38650c46a0f0569c053c3fc61e35c00
def AwJ:_I:=0x1586c3a1ee3c9ab185427c7f8f86800
def AwK:_I:=0x17f878c094362f2dec447ff3f99e400
def AwL:_I:=0x13ccbfb358bc82d4a2b19f53aa37800
def AwM:_I:=0x49ba51732de4a51e096555301d3380
def AwN:_I:=0x28f7aabd3ebc5f3665bb88aef759a00
def AwO:_I:=0x45598a54227c86ff0d00a648687a0
def AwP:_I:=0x182c04ae7188ce72e7d8f6b9d0d3c00
def AwQ:_I:=0xe1c5c55f0e5efd6637c6251f111e00
def AwR:_I:=0x1cd8ef7fe419ddb075298dbdef680
def AwS:_I:=0xec12e922e799a8a2b17d54df5f7d00
def AwT:_I:=0x36a318e8d77422f8965269b8ff580
def AwU:_I:=0x10b65e1ec1c9a35d91228224c65880
def AwV:_I:=0x5921f5f95ede11f3060d60c421d80
def AwW:_I:=0x6084ca2caa958b04fef2ea77dad00
def AwX:_I:=0xac7384d2433f104bbbb890445ca00
def AwY:_I:=0x4d16b76c569211c1167a03a581c00
def AwZ:_I:=0x8a7faa4e39f6c3cf7124419375680
def Aw0:_I:=0x23bf7d16477e6aa3482faaebf686c
def Aw1:_I:=-0x335c883d0011f08738523b3bea00d
def Aw2:_I:=0x2055a8e76c9bd30e33329b0cd15e00
def Aw3:_I:=0xa1aacd982fec9efa88bf230735fe00
def Aw4:_I:=0x9b3ae2ca615cb366f6c957b21b400
def Aw5:_I:=0x49124cc3c9eae06a2192fefd520a00
def Aw6:_I:=0x9553e6d24267c6dcb8d719f54fc00
def Aw7:_I:=0x4600d31f7e3f2583ede2b863de3a00
def Aw8:_I:=0x152a0d6a0c0fdd6ac4afb966633ab6
def Aw9:_I:=0xe4766345f3e65fccab7115d34d192
def Axa:_I:=0x2913818c5dd6eaf87a4ea5a77ea200
def Axb:_I:=0x195903e4ee7bacf121e8ff06ab0317
def Axc:_I:=0x11389c818b63aef46a9b96cc72d200
def Axd:_I:=0x45cd7cc65fe25814ae60d6936dc80
def Axe:_I:=0x2c7f297ae670147d41915574b7b0b6
def Axf:_I:=0x16b479d66794bae15e16d73685d740
def Axg:_I:=0x1741a1d15ac6db9f817b964298a340
def Axh:_I:=0x9ca80a598afa062a817d7bf2ee900
def Axi:_I:=0x2282304e09327c125cb8f983b18717
def Axj:_I:=0xd16876531fa7083e0b2283ba49580
def Axk:_I:=0x500dc5f3b65c70c57de0c394654400
def Axl:_I:=0x1ad8e1389b08494307fddc60168800
def Axm:_I:=0x1f9b1c5f0d975b2c16bc5e26b43400
def Axn:_I:=0x7c7095af37567b0d44b3404c6d200
def Axo:_I:=0x14a6428ecfb0c2a70840
def Axp:_I:=0x6430778ada808ca80
def Axq:_I:=0x958ab12094158d400
def Axr:_I:=0xa90ed64f9b45d76c0
def Axs:_I:=0x14527bef80f0ab02c0
def Axt:_I:=0x8eb268879a4d150fc0
def Axu:_I:=0x7b0977a7c45189a880
def Axv:_I:=0xc860ef15b50119500
def Axw:_I:=0x901a97c68f54018dc0
def Axx:_I:=-0x470b867eb4f464d600
def Axy:_I:=0x9a8d466acb95401c00
def Axz:_I:=0x22e66789e36679d180
def AxA:_I:=0xd0d851a5d4c1096c0
def AxB:_I:=0x1e2cc2910b9167a9400
def AxC:_I:=0xa55f3559cad1ce401b
def AxD:_I:=0x12fc639730d48b8e54
def AxE:_I:=0x81c2cc60e203fb584
def AxF:_I:=0x51532e9812d2d8b0bc
def AxG:_I:=0xd8ddd1958787972ca
def AxH:_I:=0x1f278f91742f281800
def AxI:_I:=0xd3af90c0c9b6715c00
def AxJ:_I:=0x5e2cc20a48e5b1a000
def AxK:_I:=0x820367609873726240
def AxL:_I:=-0x40658801d4d3856100
def AxM:_I:=0x19c8606ed09a41b4200
def AxN:_I:=0x2d49501793062f7c00
def AxO:_I:=0x3814026c378814f800
def AxP:_I:=0x45b24d391c25bc5600
def AxQ:_I:=0x81fe832b79c10df80
def AxR:_I:=0xdb2c884cb9d5f22800
def AxS:_I:=0x8a4884135c2e3db400
def AxT:_I:=0xba1381ff1cc05f8ae1c0
def AxU:_I:=0x726be2b81a21f719a0
def AxV:_I:=0xb3733af3e4e6a9800
def AxW:_I:=0xe8f8336972d840c4180
def AxX:_I:=0x9e6d755c8a5fe01770
def AxY:_I:=0x9ae68957bca42e9680
def AxZ:_I:=0x1168bc65eb2541af780
def Ax0:_I:=0x57f1a553980f76680
def Ax1:_I:=0x45cdf92b617cec8a80
def Ax2:_I:=0x70101f4754dc1c1d820
def Ax3:_I:=0x386126adb0e990cdb0
def Ax4:_I:=0x259d16c1b16a10f6f0
def Ax5:_I:=0x10adb16be25dbfea50
def Ax6:_I:=0x374f63722ac12f1250
def Ax7:_I:=0x4fc7edda818a797c00
def Ax8:_I:=0x18236dee348b8c8453530
def Ax9:_I:=0x27ddcf25a577264ae1f
def Aya:_I:=0x493b36fe057cf5b744
def Ayb:_I:=0x1f481a69a4333ee0b4
def Ayc:_I:=0xb9acf89d0712c40b00
def Ayd:_I:=0x139ae8f25ff7668608c
def Aye:_I:=0x76b96bfda6e1aca600
def Ayf:_I:=0x3447c286553e66bac2
def Ayg:_I:=0x6471b5431fabf587c00
def Ayh:_I:=0x27e3f6ed40c53cbe00
def Ayi:_I:=0x18e5e30f421f0b6000
def Ayj:_I:=0x4b2fed24984a258c0110
def Ayk:_I:=0x608db7b8d22e32114d4c
def Ayl:_I:=0x7d2a7ef37a7983e80
def Aym:_I:=0x356c72e0b7f43ab6e88b8
def Ayn:_I:=0xf5bea45e1a05fc37313c
def Ayo:_I:=0x11549c7884bf5c38facc8
def Ayp:_I:=0x144c3ff99aa9eb2f1ca8
def Ayq:_I:=0x3bf35707edb083754b8
def Ayr:_I:=0x4a7de9240467917ec900
def Ays:_I:=0x11908fcf8cad0cbc70180
def Ayt:_I:=0xc589af96dc730a7ce0
def Ayu:_I:=-0xbb818d59e11f1e2fc400
def Ayv:_I:=0x1740cf71376633db45340
def Ayw:_I:=0x1881b594c2f8975eed04
def Ayx:_I:=0xed84f175f9571d8cb8f9
def Ayy:_I:=0x28f51b65045654b3dd8a
def Ayz:_I:=0x6a6bec5ecba540c6a818
def AyA:_I:=0x395ef21501691e46cbd4
def AyB:_I:=0x11bc584431475725892e7
def AyC:_I:=0x1e345c47ce548e4d70400
def AyD:_I:=0xe434fd0f28de459197f0
def AyE:_I:=0x658f779fe4b16f1afb0
def AyF:_I:=0x8b8ce13d3cdf3b8bd72c
def AyG:_I:=0xde239dba99fcfcd7370
def AyH:_I:=0x9e0f8f94a0bd818d73c0
def AyI:_I:=0xfb9812677403281794a6
def AyJ:_I:=0x5c980a686648275c30
def AyK:_I:=-0x182448ca3c99bc71f0bb0
def AyL:_I:=0x25c222294ee1027c6248
def AyM:_I:=0x20943b77023825c21624
def AyN:_I:=0xdeaa1f8ff61e8c03014
def AyO:_I:=0x1742258a34cfdf41f932
def AyP:_I:=0x69756d692ad484a800
def AyQ:_I:=0x19771d6968aacab9e0
def AyR:_I:=0x3b166ac78b7d3de154
def AyS:_I:=0x250829c9d1b6de199ec
def AyT:_I:=0x4b4da3b8e33664c6557
def AyU:_I:=0x8a5367dfd17a41e864
def AyV:_I:=0x62c06f6f8492504452
def AyW:_I:=0x3f8e24e10bbc5c0800
def AyX:_I:=0x1dfa0182f47184b000
def AyY:_I:=0x773014a8c2dc4803d3
def AyZ:_I:=-0x26a3519ab2e5500700
def Ay0:_I:=0x14bccbe99334dfe2e8
def Ay1:_I:=0x26627bc4286e13971950
def Ay2:_I:=0x13e3d3cb80a277b74068
def Ay3:_I:=-0x157034739939a3032d82480c
def Ay4:_I:=0x90b4ae8b0cb168bf4e4e780
def Ay5:_I:=0x7b9b522ec0fb84ddefb2c380
def Ay6:_I:=0x2c1ae645a90ef5a79ccccd80
def Ay7:_I:=0xb093f84384c005452ddfb80
def Ay8:_I:=0x32baef43c062ac41790aa200
def Ay9:_I:=0x1f9e8f30026703c560e27100
def Aza:_I:=0x4f806be917ec8f3652e5f600
def Azb:_I:=0xedb862c452d30160d5c2b400
def Azc:_I:=0x7d80a8ca0c7bc74e9bba6280
def Azd:_I:=-0x41ac6a43f630623d26ba5709
def Aze:_I:=0x9160c3c45276eb1c3073e000
def Azf:_I:=0x5927128b7032f26d09afa80
def Azg:_I:=0x469368620f849ba76a02700
def Azh:_I:=0x18dc45f6cae0c95bbfb43cca0
def Azi:_I:=0x3577e0c11364a2bcd3a4cf9b
def Azj:_I:=0x254c25bd5909fa4489dd8112
def Azk:_I:=0x7a29a800655cef19654c8160
def Azl:_I:=0xc7e12c9f0cc0c16070bc1acc
def Azm:_I:=0x51ae618d76cadc0d0f4d3b80
def Azn:_I:=0x2150321a8220203abd74af22
def Azo:_I:=0x94672fd53db993dcdf02980
def Azp:_I:=0x586d6f70205482c53bc97c0
def Azq:_I:=0xc22718b4d9a6ec1db5f3840
def Azr:_I:=0x2426ca9ab5953d9e27c1040
def Azs:_I:=0x11bc0e7beddcf4ded43d6180
def Azt:_I:=0x391c425ecb18765d40d3f980
def Azu:_I:=0x1a774724c5d1ba5ec7c0ea00
def Azv:_I:=0x69a08dcfc680a3810700e500
def Azw:_I:=0x4244c856b503b206ef058100
def Azx:_I:=0x2335849a9780368057aaf70
def Azy:_I:=0x2a669ff3c87e2a3f1b25500
def Azz:_I:=0x1f58f205c47399e673ac2080
def AzA:_I:=0xc1e954eb61a6229870e4408e0
def AzB:_I:=0x1a10d72aeca775bc0d938b9b9
def AzC:_I:=0x122eb8cc4e9b439b033595526
def AzD:_I:=0x3b8de84cfe36e7c2c7c87f120
def AzE:_I:=0x6170f8f3efd12b1236f54d104
def AzF:_I:=0x27d1cf8e904fb1acc44273680
def AzG:_I:=0x103d7ed352a2dc830928e22d6
def AzH:_I:=0x341caa7862863941752a2100
def AzI:_I:=0x44ec4d2f60603aad76aa2130
def AzJ:_I:=0x75e11c71cb8577b62fb2e120
def AzK:_I:=0xfe67bfb6b2f4fd7aa2dfe0
def AzL:_I:=0x47f85708dcc2cd0ab5486a80
def AzM:_I:=0x91562b3e8ec2235a390080
def AzN:_I:=0x1864f44d9cadcb8159b19e0
def AzO:_I:=0x2734fba0100f73dd4f065a0
def AzP:_I:=0x6ae8f331b335247df842900
def AzQ:_I:=-0x1b324ad2a2a4734062e0503
def AzR:_I:=0x46a522093e7edbb8bc6f4000
def AzS:_I:=0x8f3236d5346aee396eef72a0
def AzT:_I:=0x133fa2d4de058243fa45926b
def AzU:_I:=0x39d188e68b3f5974cb695dc00
def AzV:_I:=0x2bfa84291a402d1d9f58fb60
def AzW:_I:=0x47f4e71a89b6082cf562700c
def AzX:_I:=0x1d67bcb80c0b96e5fb44c380
def AzY:_I:=0xd6d55442a4b459dcb3b42f2
def AzZ:_I:=0xbfe26846c49015cd3906802
def Az0:_I:=0x6f5ff1c24536b9491d64e760
def Az1:_I:=0xef89b1757599e34df19aac5
def Az2:_I:=0x37f75e69f954b10685f73ab4
def Az3:_I:=0x16dee81d5eb3ae4118c3b480
def Az4:_I:=0xa717b3504736f08f366fb2e
def Az5:_I:=0x953e511a98e1d811653df1e
def Az6:_I:=0xd5d1e663666a48fbf085200
def Az7:_I:=0x6575de8780c55882f2154400
def Az8:_I:=0xfe67bfb6b2f4fd7aa2dfe00
def Az9:_I:=0x20869b12263d0f572242280
def AAa:_I:=0x7eece5c12866b5e170c04f00
def AAb:_I:=0x68f77322bf8dec94d1910100
def AAc:_I:=0x3aabaf5ae908419b165770be0
def AAd:_I:=0x7e2f645704cec7bda18f31a1
def AAe:_I:=0x5805a0bedc5f3a26def64516
def AAf:_I:=0x21da66098c4e3656201398400
def AAg:_I:=0x2ed703b287ec28e9978d36420
def AAh:_I:=0x1cd2266fe99c883490ee16600
def AAi:_I:=0x46db660a01605acacfa7b180
def AAj:_I:=0xc0c47fd2f9a14f0019df3a80
def AAk:_I:=0xb0ea0a51aa0690df6db1a3c00
def AAl:_I:=0x9d3e28f916c45c8ac9c1ede00
def AAm:_I:=0x210af2ffba353092dba6c8fcf
def AAn:_I:=0x1d7b74058a3378aedd6daa5a4
def AAo:_I:=0x4e9e8ab9708941d24e79c646
def AAp:_I:=0x707b0e9ad1b3d52c3419c430
def AAq:_I:=0x56830684450f2692e0c3e54
def AAr:_I:=0x23d7cf2f6ede9425cfe4a5f4
def AAs:_I:=0x4aeab8a16a5f684864d2bf07e0
def AAt:_I:=0x3a062932f5f4c19eae9d912400
def AAu:_I:=0x8dd860cb75e4086298d16f9a1
def AAv:_I:=0x307c4678230bd58561d07710
def AAw:_I:=0x31f632c38fcff40f7301d400
def AAx:_I:=0x133b74615b0f41cda678e2158a
def AAy:_I:=0xd99ef3c89965f951467281eea
def AAz:_I:=0x5e904087a3ed5aec65e0f5116
def AAA:_I:=0x75ee9ebad1134568175172680
def AAB:_I:=0x302ff96c883439d522f04f80
def AAC:_I:=0x18d01d6b171bb141912b1180
def AAD:_I:=-0x1465b81df9fb56704a283c24
def AAE:_I:=0x37cb8914ca9da6a2c1c9c440
def AAF:_I:=0x6decc880ef07a31332cc000
def AAG:_I:=0xebdd3d75a2268ad02ea2e4d00
def AAH:_I:=0xa7e61b3debfe131391e5b01c
def AAI:_I:=0x14e1fd546cfa42bdb582eb620
def AAJ:_I:=0x1f54719f0d5a4d1ada34f18a
def AAK:_I:=0x1bfbaf34fcaa588342fb9d5a
def AAL:_I:=0x2ce9d146060cda9e9d4d004f
def AAM:_I:=0x4282e7a55a6cf262926acc6
def AAN:_I:=0x94898b4473688175535c6e00
def AAO:_I:=0x3dd530c886744bbacc92c000
def AAP:_I:=0x199906dad6b1ba6dbcdf77e00
def AAQ:_I:=0xffda4b588d2e25c373ac5c00
def AAR:_I:=0x565d353dd5b68fa67323b300
def AAS:_I:=0x6abf904e152d0303452a68ee
def AAT:_I:=0xa85271db4f67d74dee592600
def AAU:_I:=0x30afaf6ad5a6126c1d3ff200
def AAV:_I:=0xb6e9a7b6295afd89e70891e0
def AAW:_I:=0xb09cd5171c3d254dd7162000
def AAX:_I:=-0x31872225b7dfd264480a5c70
def AAY:_I:=0x67954df6dbc409abab363500
def AAZ:_I:=0x2ffae4b0932c88b1ce304700
def AA0:_I:=0x3d068421d4acaf0e9af59400
def AA1:_I:=0x56f1328685028ccb33220ef0
def AA2:_I:=0xd36632e2c125abfb64cc600
def AA3:_I:=0x6790ae4705a23868014f2a04e62408056ba72f0
def AA4:_I:=0x40f8f7013aaa5cefafb62f0566a9b69c919a3c0
def AA5:_I:=-0x289186c7f39bda560b29b6b49857735386fd75c
def AA6:_I:=0x1009ce59a624ce6875d0c8ea3855db42fdb4857a0
def AA7:_I:=0x7b2c972b62625a2c7e95632fc522bce3c56a6780
def AA8:_I:=0xee485a5edfac8bc884ad9cc06bf9251264b0c78
def AA9:_I:=0x41f0608b474321333ee9416d482ed466100e6c050
def ABa:_I:=0x14b689416786d814cd0fd5342e0734cde254a30
def ABb:_I:=0x1a0234aa3511554bd81d92cfd9cbcc47482fab988
def ABc:_I:=0x6bfff59b11a529891905ce5d3d33849e8ee691e0
def ABd:_I:=0x12c6bf62316411406ebdd1c5cf60ec37c0baeb08
def ABe:_I:=-0xa0cf715ce183f6fb3ea7b007cc7d09f3309cc3f4
def ABf:_I:=0x15a94f6454c0576cd82975f5875f7d862229c2bd
def ABg:_I:=0x14876e873b10645cbfc39087f63074d0a0e71140
def ABh:_I:=0x16e0c13dbba7dc56a03c114a0daa877c57c347224
def ABi:_I:=0x43845d0ccd933b4928dd01453ffbb5059eb204b14
def ABj:_I:=0x491edcf5f34cdfbc22179577de4c7855d31541408
def ABk:_I:=0x203c7b880eb4d03a25314aa3caa8b24e8e53f53c
def ABl:_I:=0x122a0493668bd678a964d28ff41687e7bc9c32df8
def ABm:_I:=0xb2db10c0597423bcadc2beba523145f1bd21c0
def ABn:_I:=0x17c118398be16cbf0f13dd54beea8b4a1b1e7b8
def ABo:_I:=0x3b4fc8be08a0baa915189491c3c25387993a6db8
def ABp:_I:=0x12a6316e324e84d8b89f6c994775b18f628a777c0
def ABq:_I:=0xf48780e6fa4cc8dbf59040c2bc5f5da08094248
def ABr:_I:=0xd9d0f3d29b1a77cf06eac4b1e58c81a8f431760
def ABs:_I:=0x2fdbed05cad9fd95ea33642aff97471d4f290b4
def ABt:_I:=0x4ac22e150b385efbb809f5fc298cc8084a28220
def ABu:_I:=0x218e127f23f61705ceddad9adb33aa5c0f9be128
def ABv:_I:=0x56e6d463f575db87b9c8b4032a42489f5b60974
def ABw:_I:=0x4f863ac8592e2cdc3c40cd3665ceee83138bb8
def ABx:_I:=0x71cd157335d43ced879f45d45437c98a565fae0
def ABy:_I:=0x2a7798eed37dba5782457068beca1db373f9d58
def ABz:_I:=0x9f577b234e99f494fad00a23defae1834137cc8
def ABA:_I:=0x36837f5de880012afab594a55761b684e8946db0
def ABB:_I:=0x37f781341ab2bc103496c695b8e29c9cd03a20b4
def ABC:_I:=0x1bf23a9e0dfa25957b266dcd1cd7b2edc58d46
def ABD:_I:=0x68cc5bd0b46a0cf08dd01bc12c28defba4d1c68
def ABE:_I:=-0x2a41f8481579ab3756eecf7eb18144b63724f5a1
def ABF:_I:=0x1937dcfe4c587b4f70f928b4175628dc4b4f2554
def ABG:_I:=0x1e6e5c9143d035bb7433fe9794cc25b0bf4618e
def ABH:_I:=0xc64ffdfe819a3de2eef5a31993a1ee1d0ec9cf
def ABI:_I:=0x1bf23a9e0dfa25957b266dcd1cd7b2edc58d460
def ABJ:_I:=0x42cd15196dfddfe572800b4790a63329dd955a0
def ABK:_I:=0x21668a8cb6feeff2b94005a3c8531994eecaad0
def ABL:_I:=0x8b82ce4d568754c1e1ee9f3719f7db99b150c78
def ABM:_I:=0xa1a09f37264c68b66e8410721d9b25546541b68
def ABN:_I:=0x1323d658c44c7cfc7a27fd8208cbd63c3d4a9be8
def ABO:_I:=0x117764a2c8bc577d6cf804a03206cfd49b784bc
def ABP:_I:=0x17def7974aa1f1b93e3cb3f765b55e282c365b80
def ABQ:_I:=0x6b99043d01798597375a4744a7d603abebfc5b0
def ABR:_I:=0xba9848a456a8e12c245fc8c0a0332d3643a915
def ABS:_I:=0x13b5c4db7113b412da7a782015ccaaccd044ae8dfd
def ABT:_I:=0x200da4f56676f4547d5202a772d2492e715dfd5d20
def ABU:_I:=0x2b4a8f69a1f008068dc6f44e0cb0548a362316ae9
def ABV:_I:=0xf62b594831a60cc651d1ffe748de5afe47f08f980
def ABW:_I:=0x18fed823aab8f76b0ff2ced31d45fc87db397459e4
def ABX:_I:=0x2907398c0846577662f8555136cfb9d50bfd6d440
def ABY:_I:=0x563adb3f076bd056673776a22e474f9a6f2c73c
def ABZ:_I:=0x1ed9f01cec038e9ba50d75630b20085d813bff60
def AB0:_I:=0x71211c4e47ca31bc350e0873583cd0856a2b8a8
def AB1:_I:=0x136b20ad510e6a93803ed7e0eb26c181042f58d0
def AB2:_I:=0x1139da831711a3b0078a64283b1dda696a5cbf84
def AB3:_I:=-0x18c8c8448317f5c17209fed30fe9ae9187d1395
def AB4:_I:=0x46508140b92dca3fe3bee32e050d63a0f0ce35d0
def AB5:_I:=0x164506b5f32355f31e229f7f72fbe295796c93c8
def AB6:_I:=0x249157d4b97e209fb774c4241b1cabcbbfc252a8
def AB7:_I:=0x16917345ce73b7fc595528d1895f9fb475b37c0
def AB8:_I:=0x21fe69ca25086d52b63bc7917d996e4d084e6ef48c
def AB9:_I:=0xd196644d1107dec0b33d254e959cf28182e706244
def ACa:_I:=0x11876ab3a1e6b63afe7b4c80ee78d867add80fee84
def ACb:_I:=0x4922afa972fc413f6ee98848363957977f84a550
def ACc:_I:=0xd4338f0eba7903ead4274237b8b7c6fc17ab0058
def ACd:_I:=0x36d87bad4e5886fb48fcff9e46cd33d8c08c5cc
def ACe:_I:=0x36951a7cb34c9167f4870e749c55497865d7ecb8
def ACf:_I:=0x1d2d0054e5b3d6d50cd56965cc4ba048d1a99fed7e0
def ACg:_I:=0x2767a6076c2097989569bf895ebfeb347ea8aa76bf
def ACh:_I:=0xc73023d786c4dcff7433a01911292e035eecddaee0
def ACi:_I:=0x1c42d3b3e37238273934bb3535d63f5e095a6372c8
def ACj:_I:=0x399e416f3ee6e3fcf614a06643ad01711ad5799fbd8
def ACk:_I:=0x2f249914819cecfa50845f6205dc3656e3a0af38398
def ACl:_I:=0x34616d41e041e87ba34c7fe424c49be3ff3b146bfb8
def ACm:_I:=0x1b027bed1652aae3dd5eda0c1b5d55cb5115e5ceec
def ACn:_I:=0x7259f3fbf7aa5b3c9d9a9ffaa773c61d37239536c
def ACo:_I:=0xa922012a5aa506205e2a559afe93ce6433670c19df
def ACp:_I:=0xe011ee11218e1ffdd333cd4b3fb572d317023ce280
def ACq:_I:=0x2558525830425aaa4dddf78c8a9e3dcdd92b0a25c0
def ACr:_I:=0x9981084c897cad9dfa7f1a39e74e05f43ad3e9c6
def ACs:_I:=0x1ba276f0fea8e1dd89055a29bbac675c4c4dbeece
def ACt:_I:=0x3c6f68a132140116f8916d4f58de1a231c2400f0f
def ACu:_I:=0x28836278cab1e207cfb87be503e936e73abed00158
def ACv:_I:=0x13575c43c92c6ec6c3795720f79c8fa634b29aeb1a0
def ACw:_I:=0x1a1f514cd49fac68070111ab9adb45a15c9814f58d
def ACx:_I:=0x27814472bfa4521e8ba11525418a29584d595e6b9e8
def ACy:_I:=0x28159543d46a86372716c8e2d1dca651b725505f508
def ACz:_I:=0x1cd8b840671d493a91ec65fdc8a8b54c6951a29cb0
def ACA:_I:=0x948a72ac6f69b929b447bbde77e596e7fb1e3f5f80
def ACB:_I:=0xfd15a11d162a502d2220ffe1ae765564095768428
def ACC:_I:=0x26ecf3a1aade1e05f02b6167b137ac5ee38d6c77ec8
def ACD:_I:=0x1f3d9f7f1845e66ff622f0c63c383064427cf810ffc
def ACE:_I:=0x10f8cafb9e45f656920e627268d7c47067d8acbd84
def ACF:_I:=0x5abdc9ae9b533952795a48cc402d03d5733e67604
def ACG:_I:=0x18c1bdc767e6f4319e0bf4a513fb9926a9da5fe540
def ACH:_I:=0x5660622a47e6f30434abfb499e942f7ba26a585d8
def ACI:_I:=0x19a858e3eb9de2a9a4e0ac23e1f91b884eabdf3300
def ACJ:_I:=0x172790b4f3da4a0c78967a033758d02e30319536
def ACK:_I:=0x5036c76c655d15bf789776421ab3628ae5f869dc
def ACL:_I:=0x78ded1426428022df122da9eb1bc3446384801e1e
def ACM:_I:=0x4366ed77b77f5968291e79f5974f8775212183315c
def ACN:_I:=0xd0ba553bad4e03281959d87f2d8c163c93780e58c8
def ACO:_I:=0xaf2faf8597e2630d5b913efce3406887a5821acf58
def ACP:_I:=0x5952009dc8ab07e6e8abf62def415f4e14a47d6a8
def ACQ:_I:=-0x23b33678afd4c33e6503e5ce852bda3420629f4dfc
def ACR:_I:=0x6548762dfabcb513874d35bc89c7094212dd08035c
def ACS:_I:=0xb70702278d6475a52e9a9659ead7bdb61bdf3c7
def ACT:_I:=0x125d0925c4c5003d9ea075f9e18000067b2282c20
def ACU:_I:=0x79b789ce45523c08cbf5e787037042fa0959329c
def ACV:_I:=0x33c8572382d11c3400a7950273120402b5d3978
def ACW:_I:=-0x1d48cd250c61fe57de7f224bd3a7a3794c23b7c
def ACX:_I:=0x5ba3c733fe3f72db41833f404f9f1c8ca28c0f5a0
def ACY:_I:=0x19365e5419dd1f3fd73f583c2eb9eca258d06fba8
def ACZ:_I:=0x1318c612a21b27c764fd5cc5eaf77e8689c5160
def AC0:_I:=0x3923193c61d512f98ea672786a5ccc6e5b9fa1268
def AC1:_I:=0x1b30ebf50e30b962005f669e6b2bf017ca20bc21c
def AC2:_I:=0x1ad3e13fc055d84f2cc75a25bd23f8c96a9ec043e08
def AC3:_I:=0xc7f45faa54d05db71fb3215ef239c177fbfd518a8
def AC4:_I:=0x64df9c43ecc7f0deff33514c7265d216293b4d7580
def AC5:_I:=0xcde98d4f0c55fc5d2fc3932849eb2f1246435f704
def AC6:_I:=0x10db43ea1bdb20b32f410b3d9f07791ca343780fe04
def AC7:_I:=0xd5f6769f91254012f0dff55679596ce2a8f0930c
def AC8:_I:=-0x48bb35b30db40fefede7d50ce072818891d0bb7004
def AC9:_I:=0x10e44b431efbc873e92627def15d5da3706b166bdc8
def ADa:_I:=0xc34d5c8cfd69a1a8e1887cf601d8f885762bc4fb4
def ADb:_I:=0x32ba66fffa2356b7db6514327ed2faf74fc4b6074
def ADc:_I:=0x5c77a493990c9ccc69ef0a861388009450765c5660
def ADd:_I:=0x10cfef60a776a8252a888d8cbdbba303b189e23e40
def ADe:_I:=0x11bd54b7366e2b5158eecaa0371e98de1ab8d9e051
def ADf:_I:=0x219fdec14eed504a55111b197b7746076313c47c80
def ADg:_I:=0x9b59056a8873549c01f6bf0759360c08217ac68
def ADh:_I:=-0x57da676f2525fb079b7d66e37af6ea6be46b274
def ADi:_I:=0x22a85011a2152618bf640417908762369112c56760
def ADj:_I:=0x615146c39ac221862698f79b32e3f046cdee8d0
def ADk:_I:=0x2273b5062e2347600f14c850763bb4d2d4b97f08
def ADl:_I:=0x4078f7101d69a0744a6295479551649d1ca7ea78
def ADm:_I:=0xce4fe366c48534a7546eaa7eaa9e0ec38ee6218
def ADn:_I:=0x10f6d0450819f3c1d280cff0ac980ffdb3a7e216524
def ADo:_I:=0x6b0093ae7cedd72a01115cbec3de5e14d92bd48
def ADp:_I:=0x48f9c0094fcdf618a375ae19bc019cb80bf064398
def ADq:_I:=0x291e153f2231df866e40e5158fa5e5b4cc9d1ed0
def ADr:_I:=-0x1770928de85460c4c903f38d74c8633f84540924d
def ADs:_I:=0x1770928de85460c4c903f38d74c8633f84540924d
def ADt:_I:=0x5f1513e4a2f547b9aa29c437450cf64bc4620bfa
def ADu:_I:=0x2ddb748cbcd0c0b575400
def ADv:_I:=0x26228af70f2d7fb312400
def ADw:_I:=0x144ce0b0d653944d67b40
def ADx:_I:=0x557cc9829fe59f037c80
def ADy:_I:=0x35fb5b827e058d99b6c0
def ADz:_I:=0x14c27d66487e2d6db3800
def ADA:_I:=-0x14d3915cdee781e78aa97
def ADB:_I:=0x60b9c043cdf85d1b7500
def ADC:_I:=0xb6a15d332b17e23a1200
def ADD:_I:=0xdfaad90ada5aef754080
def ADE:_I:=0x4887c83f199c1f45c1b00
def ADF:_I:=0xa5e518506592c41d82000
def ADG:_I:=0x8f62b53428bcd92218880
def ADH:_I:=0x153c825b9d80f2c690400
def ADI:_I:=0x7c78cd9e3bc2dc67a700
def ADJ:_I:=0xb0fc5d4cf6d277381e80
def ADK:_I:=0x641c3fb00026df4f1080
def ADL:_I:=0x310a02572e09bc0d8800
def ADM:_I:=0xb52921aa9f1047b8b340
def ADN:_I:=0x9c143ef2c8f01d810cc0
def ADO:_I:=0xe25f61dff69125747680
def ADP:_I:=0x9444b8069f71acfaa00
def ADQ:_I:=0x72fed907b92685b3e980
def ADR:_I:=0x134e47f632182285f7800
def ADS:_I:=0x6fa631d373168e718ad00
def ADT:_I:=0xb5c5c51870bbe8b84219
def ADU:_I:=0xafb9ff3cb757d0e29200
def ADV:_I:=0xfbd527bf303bd1e9b2cc
def ADW:_I:=0x415077f8bba6c003fd02
def ADX:_I:=0x988da216ae07ad032680
def ADY:_I:=0xa9ce2f157f084ca123c0
def ADZ:_I:=0x11c9ada0fd58f50f05876
def AD0:_I:=0x925c5b821b37a056ebe9
def AD1:_I:=0x2b42abf76729f54d85a43
def AD2:_I:=0x84394b7cb6d5abf1de03
def AD3:_I:=0x3196969721ddeb4f6ba
def AD4:_I:=0x1e9449e223a3cb77720b8
def AD5:_I:=0xa4dbb9be64694a89b7e9
def AD6:_I:=0xca6baf4326abbe2b3a06
def AD7:_I:=0x129e633bd1f45feaa292b
def AD8:_I:=0x7a060e1c1fd2d84a8a55
def AD9:_I:=0x9d217d5eba0af3fa208c
def AEa:_I:=0x4b173e7002cbb7b5de5c
def AEb:_I:=0x2def150bb6b450f4244e
def AEc:_I:=0x172eb51eff1b03aec617
def AEd:_I:=0x4a61e1e2b2cce0f7217
def AEe:_I:=0xd66f8109612de412f980
def AEf:_I:=0xbc209334766d564d2e00
def AEg:_I:=0x1389e9d8d21829b57d880
def AEh:_I:=0xc17380879bf0ba36ea00
def AEi:_I:=0x27e41a89b7a45c126ca00
def AEj:_I:=0x7885aaac31a72dae6e00
def AEk:_I:=0x7861f1bdf48d12f843c0
def AEl:_I:=0x12b8a501b4a8bc3fc6fc0
def AEm:_I:=0x7bdaf093c9a6442e29c0
def AEn:_I:=0x1a2c6e9629bc0a413b9e
def AEo:_I:=0x561a4fe327ed385747bb
def AEp:_I:=0x774a055a901c55f56fa4
def AEq:_I:=0x1ef038d422fe250f5ce6
def AEr:_I:=0x484316e2526f6ce68b80
def AEs:_I:=0x493b1b4edadcbd40dd58
def AEt:_I:=-0x13224aa441c2f0136546
def AEu:_I:=0x1a00982d35f5ffa364360
def AEv:_I:=0xfc46be8089c081d0fa90
def AEw:_I:=0x25a17562205de8896ae5
def AEx:_I:=0x12a53673d7289165d9549
def AEy:_I:=0x12b192b51034c648c4b8
def AEz:_I:=0x171ed3a72656011051bb
def AEA:_I:=0x4cab12450e459cf276680
def AEB:_I:=0x106bc408e076501593980
def AEC:_I:=0x1bbcb235aacb4ad26ace
def AED:_I:=0x87979dfbf37b6691a332
def AEE:_I:=0xf6adba452e907d4bace
def AEF:_I:=0x19ea3bb2328174e59b180
def AEG:_I:=0x83c387a5a0ac1fdab480
def AEH:_I:=0x7c91c1c72f5aeb2f00600
def AEI:_I:=0xe4faab20869041421029
def AEJ:_I:=0xafaf5f8780e57fce4600
def AEK:_I:=0x9444b8069f71acfaa000
def AEL:_I:=0x27ff45855983326641c00
def AEM:_I:=0x1eec1ab361812ac6afd00
def AEN:_I:=-0x40d93a2c853150889497
def AEO:_I:=0x174a384540c5ca57ef600
def AEP:_I:=0x325882e1cad4555c9b200
def AEQ:_I:=0x4768e3a1ed4da76784200
def AER:_I:=0x38c4c3dca7db68deb748f
def AES:_I:=0x3188fc62d4b757c73a980
def AET:_I:=0x177b5abc73fa613634000
def AEU:_I:=0x151060c02279520ae9000
def AEV:_I:=0x3f219117fb352312b300
def AEW:_I:=0x8a6187ffb538bcf2288f
def AEX:_I:=0x1bee09ad418a504d78a3
def AEY:_I:=0x9ce0e63bfe6a6724f48f
def AEZ:_I:=0x1a0da1a660bcf69106980
def AE0:_I:=0x992cdd2358b9b0981a00
def AE1:_I:=0x1b06032f0840d4fb8248f
def AE2:_I:=0x1137613effae65d26a800
def AE3:_I:=0x2a4f2a089c866a8d5408f
def AE4:_I:=0x26767fd627f1cf85f9e00
def AE5:_I:=0x183d91cbbbd83b8e6e3c0
def AE6:_I:=0x160bac960a46f29474b980
def AE7:_I:=0x1ccdef63445d0f732d0300
def AE8:_I:=0x2482ecbc44269f25f6380
def AE9:_I:=0x186489c92bd43e85dc1340
def AFa:_I:=0x2f12b7ba5cfca8b81381c0
def AFb:_I:=0x6d6838114a79f5529d24d1
def AFc:_I:=0x1fec3c9b0795837f0e9c40
def AFd:_I:=0xa43eb81c11800ee584700
def AFe:_I:=0xb62a1b6678682bc6ba100
def AFf:_I:=0x19ae28437f06199db9cfc
def AFg:_I:=0x6a90c3be3fa446c3238a
def AFh:_I:=0xf8e715ef1bf1938be080
def AFi:_I:=-0xfa2f2034cc7f68c1dc97
def AFj:_I:=0x2445f12cd0549eeb90600
def AFk:_I:=0x20ff34583590813e35b80
def AFl:_I:=0x365589248dfb0542b4000
def AFm:_I:=0x31f745a8faf3152f805ad
def AFn:_I:=0x191f1443f7671666c7600
def AFo:_I:=0x8db991bd970f0de07000
def AFp:_I:=0x149540cffe1ff483d9300
def AFq:_I:=0x9d6882e308a2ba5fa097
def AFr:_I:=0x2ffbe144d2bd089b9800
def AFs:_I:=0xcccd1e83f98e50d3db80
def AFt:_I:=0xf2df561dad245aeb2c80
def AFu:_I:=0xa5b2e5fdbb0f4c77f800
def AFv:_I:=0xbf01b31b5f31515c5b80
def AFw:_I:=0x77b7c29c4ce4562b00
def AFx:_I:=0x40f38d45259d22687900
def AFy:_I:=0xdde5597215be5565e780
def AFz:_I:=0x6447a0f5f92545b95400
def AFA:_I:=0x10df33c8b34e2cd227000
def AFB:_I:=-0x1ad9daab4c6bf87cc5e00
def AFC:_I:=0x52b4ca3c2c47c1ef0c69
def AFD:_I:=0x2e634ea8e1ee57311e00
def AFE:_I:=0x9e1b755de8179867008c
def AFF:_I:=0x4bf3bd4a905926803c00
private abbrev _L:=List FQ.C
@[reducible] def AFG:_L:=[⟨[F1,Acz,YX],[2,1,1]⟩,⟨[AJ,Agi,Agj],[2,1,1]⟩,⟨[AI,AkC,Ao],[1,1,2]⟩,⟨[AkZ,A4,AaX],[1,2,1]⟩]
theorem AFH:FQ.allOk 2 AFG=true:=by decide +kernel
@[reducible] def AFI:_L:=[⟨[An,EE,AhO,AhP],[2,2,1,1]⟩]
theorem AFJ:FQ.allOk 3 AFI=true:=by decide +kernel
@[reducible] def AFK:_L:=[⟨[Agg,Bs,Hz,Kw,Agh],[1,-4,4,4,4]⟩,⟨[Agw,Bs,Hz,Kw,Aa2],[1,-4,4,4,4]⟩,⟨[Aka,De,Akb,A7,Akc,MI],[1,1,1,-1,1,2]⟩,⟨[AkM,AkN,Lr,AkO,AkP,ML],[4,4,-4,8,1,8]⟩]
theorem AFL:FQ.allOk 5 AFK=true:=by decide +kernel
@[reducible] def AFM:_L:=[⟨[AJ,Ao,AfT,Act,AfU,AfV,AfW],[5,6,1,1,6,-2,6]⟩,⟨[An,CR,C1,Agv,PY],[4,4,4,1,4]⟩,⟨[AJ,Gb,BM,RU,Bs,C5,PR],[10,12,-6,1,-6,2,10]⟩,⟨[An,CR,C1,Ajz,AjA],[4,4,4,1,4]⟩,⟨[AJ,AjU,Aw,AjV,AjW,AjX,AjY],[4,4,4,4,4,4,1]⟩,⟨[AJ,Ao,Aj3,Aj4,Mk,Pg,Aj5],[4,4,4,4,4,4,1]⟩,⟨[BA,ML,Ax,Ao,EE,LJ,Ad4],[1,4,3,3,2,1,6]⟩,⟨[MI,BY,Av,Adw,Ax,Akq,Akr],[4,2,3,6,3,1,1]⟩,⟨[MI,BY,Av,Akq,AO,M0,AkB],[4,3,3,1,5,3,6]⟩]
theorem AFN:FQ.allOk 6 AFM=true:=by decide +kernel
@[reducible] def AFO:_L:=[⟨[An,AV,Av,AjM,EM,AjN,AjO,AjP],[12,12,1,2,2,11,-1,2]⟩,⟨[An,BX,XY,CQ,Adx,MM,XK,Acc],[3,3,2,1,8,4,3,3]⟩,⟨[An,AV,Ir,AkR,HF,VW,Hy,Ay],[3,3,1,9,1,6,-1,5]⟩,⟨[Dm,A7,Ab,Acr,VV,VJ,AkS,AP],[-1,-5,-1,1,2,1,3,3]⟩]
theorem AFP:FQ.allOk 7 AFO=true:=by decide +kernel
@[reducible] def AFQ:_L:=[⟨[An,AV,Av,Bc,F6,Bt,Ah3,IA,Ah4],[14,6,2,2,12,-6,1,6,10]⟩,⟨[An,Ao,Bg,Aw,By,Aiw,E8,Hj,Et],[1,53,45,2,2,2,3,-1,1]⟩,⟨[AJ,Ao,Bg,Aw,AdX,Aje,AaV,Ajf,Ajg],[80,242,82,10,40,-10,1,80,2]⟩,⟨[An,Akd,FT,Aw,Ake,Az,Akf,Akg,Akh],[14,10,6,6,-6,2,12,2,1]⟩,⟨[Aks,Akt,Aku,Akv,Akw,AN,Akx,Aky,Akz],[14,8,3,11,28,126,36,3,-6]⟩,⟨[Dt,AN,Si,Eb,Wb,AkV,Lw,RY],[4,6,8,14,6,12,12,-3]⟩]
theorem AFR:FQ.allOk 8 AFQ=true:=by decide +kernel
@[reducible] def AFS:_L:=[⟨[AJ,Ao,Bg,Aw,Ax,F6,Mj,Lz,Ah1,Acj],[8,16,8,4,4,12,2,-6,1,10]⟩,⟨[AJ,Ao,Bg,Aw,Ax,M8,Mj,Lz,Ajv,Ajw],[8,16,8,4,4,12,2,-6,1,10]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Bz,M9,Bv,AjR,Ajw],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[Dm,Akj,VV,Cf,Az,Akk,Akl,Ax,Akm,Akn],[-6,2,12,6,2,6,16,14,6,1]⟩,⟨[An,AkF,AkG,Qw,AkH,AkI,AkJ,AbW,AkK,AkL],[3,4,2,1,4,4,1,1,3,-1]⟩]
theorem AFT:FQ.allOk 9 AFS=true:=by decide +kernel
@[reducible] def AFU:_L:=[⟨[Af3,Bi,Aah,AP,An,Ap,AA,Gs,GC,Nr,AK,QG,Gp,BT],[1,Ak1,Ak5,Alr,Alr,Ak2,Ala,AlJ,Ak3,Ak4,Ame,AlT,Amd,Alr]⟩,⟨[Af3,Bi,Aah,WG,AP,An,AA,Gs,Wk,Nz,AK,QG,Gp,BT],[1,Ak1,Ak5,Ak3,Alr,Alr,Ala,AlJ,Ak2,Ak4,Ame,AlT,Amd,Alr]⟩,⟨[AfX,Bi,JA,An,A3,Ap,AA,Gs,DV,Nu,AK,QG,I0,AdK],[1,Alo,Als,Ao8,AlM,Alp,Al8,Al5,Alt,Alu,Apb,Aml,AsE,AlM]⟩,⟨[AfX,Bi,JA,AP,An,Ap,AA,Gs,DV,Nu,AK,QG,I0,BT],[1,Alo,Als,AlM,Apc,Alp,Al8,Al5,Alt,Alu,Apb,Aml,Am5,AlM]⟩,⟨[AfX,Bi,JA,AP,An,Ap,AA,DV,Nu,AK,AN,I0,Jg,BT],[1,Alo,Als,AlM,Apc,Alp,Al8,Alt,Alu,Apb,Aqn,Am5,AlL,AlM]⟩,⟨[AfX,Bi,JA,AP,An,Ap,AA,Ai,AM,DV,Nu,AK,I0,Ahc],[1,Alo,Als,AlM,Ao8,Alp,Al8,0x13dee4329240551000,AlM,Alt,Alu,Ax1,Am5,AlL]⟩,⟨[Agx,Aa,AQ,Ak,Ad,AA,An,AB,Ap,Av,Aq,Ar,As],[1,-0x5676f83b5c41c0b61b74,Alw,AlY,Alw,Ak9,0xbf836db3389d7f6e6400,Aln,Alz,0x47ed222e65d01144ba80,Ak6,Ak7,Ak8]⟩,⟨[Agx,Ae,Am,AA,An,AM,AB,Ai,A2,Aac,WA,Ch,A0,OD],[1,0x153f1e97284369b38f600,Aob,Ak9,0x1576ae848594fcc6edc00,0x831fe476e04700c3a180,Aln,0x266b2c2a3a0ba3421080,Alz,Ak6,Ak7,Ak8,0x14c7961e406b4c3cd680,0x27485f57ae82bcfe8823]⟩]
theorem AFV:WidePrice73.allOkay73 14 AFU=true:=by decide +kernel
@[reducible] def AFW:_L:=[⟨[Af3,Bi,Aah,WG,Ao,Agb,AA,Gs,Agd,Wk,Nz,AK,QG,Gp,AdT],[1,Ak1,Ak5,Ak3,Amf,Amf,Ala,AlJ,Ar3,Ak2,Ak4,Ap6,AlT,AoZ,Aru]⟩,⟨[Agx,B6,Az,Ax,AA,Ad,Ak,Ap,Av,Aac,WA,WS,BK,KM],[1,Alx,Arg,Alw,Ak9,Alw,AmY,Alz,Arh,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,CG,B4,Ae,Ak,AA,Av,Ax,A5,A2,Aac,WA,WS,Az,KM],[1,Aly,Alx,Aly,Arf,Ak9,ADD,AoI,AlP,Alw,Ak6,Ak7,Ak8,ADC,AlK]⟩,⟨[Af3,Bi,Ap,AA,AB,Ay,Ad,Ags,Agy,Aq,Ar,As],[1,Ak1,Ak2,Ala,Alh,Amd,Amd,Alr,Au8,Ak5,Ak3,Ak4]⟩,⟨[Af3,Bi,AP,Ao,Agb,AA,AB,Ay,Ad,Agy,Aq,Ar,Wk,Nz],[1,Ak1,Aru,Amf,Amf,Ala,Alh,ApP,ApQ,AnO,Ak5,Ak3,Ak2,Ak4]⟩,⟨[Af3,Bi,Aah,AP,Ap,AA,Gs,AM,Ae,Ag0,Agd,GC,Nr,QG,Ag1],[1,Ak1,Ak5,Alr,Ak2,Ala,ArA,Alr,Ame,Ame,Ao0,Ak3,Ak4,AvW,Aol]⟩,⟨[Af3,Bi,Aah,Ao,Agb,Ap,AA,Gs,Ae,Agd,GC,Nr,AK,QG,Gp,AL],[1,Ak1,Ak5,AnQ,AnQ,Ak2,Ala,AlJ,AnQ,-0xe72c377611ce307bcf8fc76277c0,Ak3,Ak4,0x1c9ac3cc7b5c525b4d8bfc88f79100,AlT,0x13b86b330218fe508da35cf0ca9700,AnQ]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Gs,AM,Ae,Ag0,Agd,Wk,Nz,QG,Ag1],[1,Ak1,Ak5,Ak3,Alr,Ala,ArA,Alr,Ame,Ame,Ao0,Ak2,Ak4,AvW,Aol]⟩,⟨[Af3,Bi,Aah,WG,AP,Ao,Agb,AA,Gs,Ae,Agd,Wk,Nz,QG,AL,Ul],[7,Aoj,AoV,AoW,0x343aa2ff9c99fd21f6d394faa36e00,Ar4,Ar4,ApT,AwB,Ar5,-0xd78e6775953b7ea360fed95ef2a80,AoX,AoY,AwC,Ar5,Ar6]⟩,⟨[Af3,Bi,Aah,WG,AP,Ao,Agb,AA,Agd,Wk,Nz,AK,F4,AN,Gp],[1,Ak1,Ak5,Ak3,Aru,Amf,Amf,Ala,Ar3,Ak2,Ak4,Ap6,Alh,Amd,ApQ]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Bd,AM,Wk,Nz,Gp,Ahc,AcM,Ahd],[1,Ak1,Ak5,Ak3,Alr,Ala,Ame,Alr,Ak2,Ak4,Amd,0x42c36f79026eb6cffc2b4d01f22600,Ame,0x418e27e5d27efb3216b0845ee6e500]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Bd,AM,Wk,Nz,AK,Gp,AcM,Ahe],[1,Ak1,Ak5,Ak3,Alr,Ala,AwE,Alr,Ak2,Ak4,0x2c824a50ac49cf3552c788abf6c400,Amd,AwE,Alh]⟩,⟨[Agk,AP,An,Aq,AA,AQ,Gs,Aa4,Sn,AhL,AhJ,AK,OQ,QG,BT],[1,Asb,Alr,Ak2,Ala,Amd,AlJ,Ak1,Aor,Ak3,Ak4,Ame,Ak5,AlT,Alr]⟩,⟨[Agk,AP,Ag,Aq,AA,AQ,Gs,Aa4,Sn,AhL,AhJ,OQ,QG,Ez,AU],[1,Asb,Ame,Ak2,Ala,Amd,AlJ,Ak1,Aor,Ak3,Ak4,Ak5,AlT,Alr,Ar4]⟩,⟨[Agk,AP,Aq,AA,AQ,AO,AM,Aa4,Sn,AhI,AhL,AhJ,AK,AhQ],[1,Asb,Ak2,Ala,Amd,0x677c9731963dccef4f30e52167800,Alr,Ak1,AnR,Ak5,Ak3,Ak4,Ame,Alh]⟩,⟨[Agk,GC,AP,Aq,AA,Gs,Aa4,Sn,As,IL,LV,AK,AN,TL,AU],[1,Ak5,Amv,Ak2,Ala,Alh,Ak1,AnR,Ak3,Ak4,Amd,Ame,Ank,Alr,Alr]⟩,⟨[AfX,Bi,An,Av,Ap,AA,AB,AQ,Ad,Ags,Agy,Aq,Ar,As],[1,Alo,Ao8,Aqg,Alp,Al8,AlL,Al5,Al5,AlM,Aos,Als,Alt,Alu]⟩,⟨[AfX,Bi,An,Av,AA,AB,AQ,Ad,Ags,Agy,Aq,Ar,Aiv,W9],[1,Alo,Ao8,Aqg,Al8,AlL,Al5,Al5,AlM,Aos,Als,Alt,Alp,Alu]⟩,⟨[AfX,Bi,JA,Ao,Agb,Ap,AA,Gs,AiK,DV,Nu,AK,QG,I0,AL,AdK],[3,AlZ,Al0,Apc,Apc,AlV,Amj,AxP,-0x104e6afe7239bb3f00,AlU,AlW,AxQ,Aql,AxR,Aqm,0xe8e41e0b8a38c8000]⟩,⟨[AfX,Bi,JA,Av,Ao,Agb,Ap,AA,Gs,Ae,AiK,DV,Nu,QG,AL,TC],[3,AlZ,Al0,0x1f74800804f57242880,AxS,AxS,AlV,Amj,AxP,AxR,-0x22922104d70b8f6d00,AlU,AlW,Aql,0x14f119e5f93003fa000,0x115ad1e859479b66000]⟩,⟨[AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Ae,AiK,DV,Nu,AN,I0,Jg,AL],[7,AxC,AxD,0x1721641e0f58315600,AxY,AxY,AxF,0x8b92832f79252e800,AxQ,-0x26b9a255ef290ba5a0,AxE,AxG,0x107b085b665b657c000,0x1e0269c623ffef2d280,0x1ec7c6aa0ed2363e00,AxZ]⟩,⟨[AfX,Bi,JA,An,Ap,AA,Gs,A0,AiK,DV,Nu,Ab,QG,A9,AiL],[1,Alo,Als,Ao8,Alp,Al8,Al5,AlM,AsG,Alt,Alu,-0x9f9f4af200d8cf180,Aml,AsE,Am5]⟩,⟨[AfX,Bi,JA,IN,AP,Ao,Agb,AA,Gs,Ai,AM,Ae,Ag0,AiK,Aiv,W9],[1,Alo,Als,Alt,Ax3,Aqt,Aqt,Al8,AlL,Ax4,0xe6a0f388b694910,Ax5,Ax6,AsG,Alp,Alu]⟩,⟨[AfX,Bi,JA,IN,AP,Ao,Agb,Ap,AA,Gs,Ai,AM,Ae,Ag0,AiM,AiN],[1,Alo,Als,Alt,Ax3,Aqt,Aqt,Alp,Al8,AlL,Ax4,0xe6a0f388b694910,Ax5,Ax6,AsG,Alu]⟩,⟨[Af1,AA,Ao,Aq,AB,Ap,Ay,Ad,Ak,Aa,Ar,As,At],[1,Ale,AlB,Ali,Alm,AlN,Amm,Amm,AlO,Ay3,Alj,Alk,All]⟩,⟨[Af1,AA,Ao,AB,Ap,Ay,Ad,Ak,Aa,Ar,As,DM,DP],[1,Ale,AlB,Alm,AlN,Amm,Amm,AlO,Ay3,Alj,Alk,Ali,All]⟩,⟨[Af1,AA,DX,EN,Ag,Ao,AB,AQ,A2,BH,Ad,Ak,Ee,DM,DP],[79,0x4e8f1a86be88e2b1494e07c60,0xa8f5b1be4785b054b1463e1d,0x75dc255656cd9bf74d4112be,0x707da11c1dd6b87b5df056500,0x18208c0f702ddfdcb216265a0,0x4f901de8a903113170fbb480,0x383ed08e0eeb5c3daef82b280,0x3932e6144f6d2c9e22a68880,0x85f14530f5177b373582300,0x56c44f4149ec515171aff7980,0x8bd072259f1fe2cb428414600,-0x1fb1ed729ab610081443e6ced,0x2779e973e4704f26e310abb14,0x694519350bd62867b2d71f2e]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AB,A2,AM,Ae,Am,La,E5,Gh,A5,PV],[1,Ale,Alj,AlO,AlB,Ali,Alm,AzP,AlO,Anx,Anx,0x1cc5515c37f3e526db1eb87d,Alk,All,0x36a24e5c4875df56e43a180,Anb]⟩,⟨[Af1,AA,DX,Ao,Af,Aq,AB,A2,La,E5,Gh,AK,A5,I1,AdN],[1,Ale,Alj,Apm,Anc,Ali,Alm,Amr,AzQ,Alk,All,AqB,Ams,As2,0xea3a1bef090863314ca3400]⟩,⟨[Af1,AA,DX,Ao,Aq,AB,A2,A0,La,E5,Gh,AK,A5,I1,AdN],[1,Ale,Alj,AlB,Ali,Alm,Amr,AlO,AqC,Alk,All,AzR,Ams,As2,AlO]⟩,⟨[Af1,AA,DX,Av,Ao,Af,Aq,AB,A2,Ae,La,E5,Gh,A5,AL,TJ],[3,AlQ,AlC,0x911dce1cab7b5c5b7a242600,0x5de64cf9cf0664d4d1b3e520,Anb,AlE,Al9,Amw,As0,-0x136b6ef04084e36651e3ca89,AlD,AlF,Am8,As0,0xb935294f4eaf4a0ab73d1c00]⟩,⟨[Af1,AA,DX,AP,An,Ao,Aq,AB,A2,La,E5,Gh,AK,A5,I1,BT],[1,Ale,Alj,AlO,AlO,AlB,Ali,Alm,Amr,AqC,Alk,All,Anx,Ams,Amm,AlO]⟩]
theorem AFX:WidePrice73.allOkay73 15 AFW=true:=by decide +kernel
@[reducible] def AFY:_L:=[⟨[Af1,AA,DX,Ao,Af,Aq,AB,Ae,La,E5,Gh,AK,AN,I1,Ci,AL],[1,Ale,Alj,0xfddab8ca91e30c60bf6df60,AqD,Ali,Alm,AqD,-0x29d5ec919334f97377aa843,Alk,All,0x3baa68ba0a1277126cd79900,Amx,0x2e4d4a53d3abd282adcf4700,AlN,AqD]⟩,⟨[Af1,AA,DX,AP,An,Ao,Aq,AB,La,E5,Gh,AK,AN,I1,Ci,BT],[1,Ale,Alj,AlO,AlO,AlB,Ali,Alm,AqC,Alk,All,Anx,Amx,Amm,AlN,AlO]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AB,Ai,AM,La,E5,Gh,AK,I1,LR],[1,Ale,Alj,AlO,AlB,Ali,Alm,Az6,AlO,AqC,Alk,All,0x6532e8dfd9c9c9c23bc58a00,Amm,AlN]⟩,⟨[Af2,AA,An,Ar,AB,Aq,Ad,Ak,MD,Aa,As,At,PE],[1,Alv,AA3,Alq,Alf,AA4,Ane,Al3,Alf,AA5,AlG,AlH,Amt]⟩,⟨[Af2,AA,Ar,AB,Ay,AaQ,Ad,Ak,YC,Aa,As,At,Ot],[43,AA6,AA7,AA8,AA9,ABa,ABb,ABc,ABd,ABe,ABf,ABg,ABh]⟩,⟨[Af2,AA,An,AB,Aq,Ad,Ak,MD,Aa,As,Ajy,DP,PE],[1,Alv,AA3,Alf,AA4,Ane,Al3,Alf,AA5,AlG,Alq,AlH,Amt]⟩,⟨[Af2,AA,AB,Ay,AaQ,Ad,Ak,YC,Aa,As,Ajy,DP,Ot],[43,AA6,AA8,AA9,ABa,ABb,ABc,ABd,ABe,ABf,AA7,ABg,ABh]⟩,⟨[Af2,AA,E5,AP,Ar,AB,Ok,AM,Ae,Am,MD,La,Gh,P6,PV],[1,Alv,AlG,Apu,Alq,Alf,ABY,Al3,Apv,ABZ,Alf,0x74158d2a6cf5bad89c960cf937963897b1e70f9,AlH,AB0,0x135e091adca276d0f55bdd48390c216c8fa8d508]⟩,⟨[Af2,AA,E5,An,Ao,Af,Ar,AB,Ok,MD,La,Gh,AK,P6,I1,AdN],[3,Apw,Anf,AB1,Al3,Al3,Ang,Amk,AB2,Amk,AB3,Anh,AB4,AB5,AB6,AB7]⟩,⟨[Af2,AA,E5,An,Ao,Af,Ar,AB,Ok,MD,La,Gh,AK,P6,I1,AL],[1,Alv,AlG,0x50ff3b01372e806ba7fa01335cc46850f5f3b30,Al3,Al3,Alq,Alf,Amt,Alf,AtY,AlH,0x158eb6cfc1daf41599cddda88b91d3e69bcb1cf0,Aoa,AoE,AB7]⟩,⟨[Af2,AA,E5,AP,An,Ar,AB,Ok,MD,La,Gh,AK,P6,I1,BT],[1,Alv,AlG,Al3,Apu,Alq,Alf,Amt,Alf,-0x752334943187f95f79fc892f4e9e8de5308edf,AlH,Apv,Aoa,Ane,Al3]⟩,⟨[Af2,AA,E5,AP,An,AH,Ar,AB,Ay,YC,La,Gh,AK,I1,Ot],[3,Apw,Anf,0x1c35d0174210a5fb6faa7305ebb787a193205b0,AB1,0x5a45cd1739cedff16554a346257e7ed1d6cdf0,Ang,Amk,0x14f5abf68a7b9c301c5cd259d5a1c6325429f480,Amk,AB3,Anh,ACb,0x22cdfad3455d1640007a1cf3bc613351a6904cf8,AnC]⟩,⟨[Af2,AA,E5,An,Ar,AB,Ok,Ae,A0,MD,La,Gh,Ab,P6,Bi],[1,Alv,AlG,Apu,Alq,Alf,Amt,AoE,AoE,Alf,0x269d68befa6bdf94c72697d85365b2e57343bb7,AlH,-0xc30729c3dd4b58a927c41615e5ee3ee9540c638,Aoa,Ane]⟩,⟨[Af2,AA,E5,AP,Ao,Af,AB,Ai,AaQ,Ae,Am,MD,YC,La,Ajy,DP],[20025,ACf,ACg,ACh,AqQ,AqQ,ACi,ACj,AoG,ACk,ACl,ACm,ACn,ACo,ACp,ACq]⟩,⟨[Af2,AA,E5,AP,Ao,Af,Ar,AB,Ai,AaQ,Ae,Am,MD,YC,E0,U0],[20025,ACf,ACg,ACh,AqQ,AqQ,ACp,ACi,ACj,AoG,ACk,ACl,ACm,ACn,ACo,ACq]⟩,⟨[Agx,BR,AR,Ax,Ag,Bd,AA,Ak,D0,Av,Ad,Aac,WA,WS,KM],[1,Amz,Auy,Auz,AuA,AoH,Ak9,AuB,AmO,AuC,AuD,Ak6,Ak7,Ak8,AuE]⟩,⟨[Agx,Cm,AR,Ad,Ag,Av,AA,D0,Ak,Ax,Bd,Aac,WA,WS,KM],[3,Amz,0xf6664a3796921b969d80,0x6c606914d68ec40a8880,0x642509dee025d74ba880,0x360b0f7c23bb3d04de000,Alg,Apz,0x359727720a409f4d74e80,0x55131772c561f62c6180,AmA,Ald,Alb,Alc,-0xacdef270a947821aaa97]⟩,⟨[Agx,Cm,CG,Ae,Ad,Ap,AA,CL,Ay,AQ,Aac,WA,WS,An,KM],[3,Aln,ADu,ADv,ADw,AlI,Alg,AuF,ADx,ADy,Ald,Alb,Alc,ADz,ADA]⟩,⟨[Agx,Cx,Ad,Av,Ak,AA,AR,Ap,Ay,Aac,WA,WS,BK,KM],[1,Alx,ApA,0xa74c9e07a5ad53609480,0xc63cf4173285d30eca00,Ak9,AuG,Alz,AoI,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B4,Ak,Ag,AA,AR,Ax,Az,A5,A2,Aac,WA,WS,CG,KM],[1,Alx,0xe167f417fad2ed7f1fc0,Aly,Ak9,0x6fd56c856d2d77baa040,AoI,0x27e84a57075d6675e5c0,AlP,Alw,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,CY,Ap,Ak,AA,Ax,CG,B3,Ad,Av,Aac,WA,WS,Ag,KM],[1,0x182b9ce78c65f86e320,Alz,0x9941beffaecd68001300,Ak9,0x3e746ee2b4279592e580,0x3d1a2a78260c7a934a80,0x1940a06ffe15413aae0,Alw,0x4b4ecd38c913d4c3be00,Ak6,Ak7,Ak8,0xad2235470d8d7fcd80,AlK]⟩,⟨[Agx,B2,A5,Av,Ad,BZ,AA,Ak,Az,A2,Aac,WA,WS,Ag,KM],[1,Alx,0x4d7dfa2a89291ebc500,0x103f7910bc9545f7d3880,0x4feda8ade496c0171400,Arb,Ak9,ApB,AuG,0xe178ec0cd2b67052b00,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Cc,Ag,CG,Ax,AA,Az,Ak,Ad,Av,Aac,WA,WS,Ap,KM],[3,AnH,AmA,Arc,ADB,Alg,0xd42abf1f5389cb440300,ApC,Amc,0x2a71e259fe3b3705d6380,Ald,Alb,Alc,AlI,Ani]⟩,⟨[Agx,Ca,Ag,CG,Ak,Av,AA,Az,Ap,Ax,Aac,WA,WS,Ad,KM],[3,ApD,AmA,Aly,Ard,0x322acbefabde780839380,Alg,0x111f20bccc0a3d3571b00,AlI,ADB,Ald,Alb,Alc,Amc,Ani]⟩,⟨[Agx,Ax,Az,Ak,AA,Ad,B7,Ap,Av,Aac,WA,WS,BK,KM],[1,Are,0xf5c2ee4b264d054cc500,Arf,Ak9,Alw,Alx,Alz,0x17cd1a191875239a43280,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B4,Ak,Ae,Ax,AA,Az,A5,Av,A2,Aac,WA,WS,CG,KM],[1,Alx,Arf,Aly,AoI,Ak9,ADC,AlP,ADD,Alw,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,CG,B3,A5,Ax,AA,AQ,Ak,Av,A2,Aac,WA,WS,Ae,KM],[1,Aly,Alx,AlP,0x7b8e995ada3410263000,Ak9,0x2b488d51c3635ff3600,AmY,0x2654f302930cd73bf880,Alw,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Cy,B5,Ak,AA,A5,AQ,Av,A2,Aac,WA,WS,Ax,KM],[1,AnH,AnH,AmY,Ak9,AlP,0x295118c180667b0b2500,0x7714cabdc7fd3326c80,Alw,Ak6,Ak7,Ak8,0x73d5afc52c90cf23cd00,AlK]⟩,⟨[Agx,Cd,Ax,Az,Ak,AA,Ad,Cy,Ap,Av,Aac,WA,WS,BK,KM],[13,Aln,ADE,0x2c4504b8c8a917fe57b00,ADF,AuH,AuI,Alx,AuJ,ADG,AuK,AuL,AuM,ADH,AuN]⟩,⟨[Agx,Cc,Ak,Ag,AA,Av,CG,Az,Ad,A2,Aac,WA,WS,Ax,KM],[3,AnH,ApC,AmA,Alg,0x26fa00aeb081e71c4ff80,Arc,0xb86bb1c4e5bf4bf7d100,Al7,AlI,Ald,Alb,Alc,ADI,Ani]⟩,⟨[Agx,Cb,Ax,Cy,Az,AA,Ad,Ak,Ap,Av,Aac,WA,WS,BK,KM],[1,0x387bb3d1c2d5f8c100,0x5531e355eb50b83e1700,0x70f767a385abf18200,0x3a38333cad62915bf300,Ak9,Alw,AmY,Alz,Arh,Ak6,Ak7,Ak8,0x1610523df01b952b6400,AlK]⟩,⟨[Agx,Ca,Ak,CG,AQ,AA,A5,Ag,Av,A2,Aac,WA,WS,Ax,KM],[3,ApD,Ard,Aly,AuO,Alg,Al7,AmA,AuP,Amc,Ald,Alb,Alc,ApE,Ani]⟩]
theorem AFZ:WidePrice73.allOkay73 15 AFY=true:=by decide +kernel
@[reducible] def AF0:_L:=[⟨[Agx,Ax,Ak,Az,BZ,An,AA,GX,B7,A5,A2,Aac,WA,WS,KM],[1,0x104a08d5805cc33760e0,0xf0d9c74356196f83e5c0,AuQ,0x3031ccad08f37adaed20,0x6063995a11e6f5b5da40,Ak9,0x7f473fb0c873f9bf6640,Alx,AlP,Alw,Ak6,Ak7,Ak8,AlK]⟩,⟨[Agx,B6,GX,Av,Ax,AA,Az,Ad,A2,Aac,WA,WS,Ak,KM],[1,Alx,Aly,ADJ,AuR,Ak9,0x332d5924ba6617fa1700,AlP,Alz,Ak6,Ak7,Ak8,AmY,AlK]⟩,⟨[Agx,Cy,B5,Av,Ax,AA,Az,Ad,A2,Aac,WA,WS,Ak,KM],[1,AnH,AnH,ADJ,0x486140361fcdf82c1900,Ak9,0x2b746f8f0cc2d6f7b400,AlP,Alz,Ak6,Ak7,Ak8,AmY,AlK]⟩,⟨[Agx,Cd,GX,Ad,Av,AA,Cy,Az,Ap,AQ,Aac,WA,WS,Ak,KM],[13,Aln,ADH,AuI,ADG,AuH,Alx,0x4a53c840a74351b6f8e00,AuJ,0x1e0ec387de9a39b8a1300,AuK,AuL,AuM,ADF,AuN]⟩,⟨[Agx,Cb,GX,AQ,Av,BZ,AA,A5,Ax,A2,Aac,WA,WS,Ak,KM],[3,ApD,AmA,AuS,0x1653e603957f79974580,Aly,Alg,Al7,0x11600d90c6af52455ec00,Amc,Ald,Alb,Alc,ApC,Ani]⟩,⟨[Agx,Cv,A5,Ae,Ax,Ak,AA,BZ,Av,AQ,A2,Aac,WA,WS,KM],[1,Alx,AlP,Aly,Aly,ApB,Ak9,Arb,ADK,ADL,Alw,Ak6,Ak7,Ak8,AlK]⟩,⟨[Agx,Ax,Az,Ad,AA,AR,B7,Ak,A2,Aac,WA,WS,BK,KM],[1,AuR,AuQ,AlP,Ak9,ADM,Alx,ADN,Alz,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B6,Ak,Az,AA,Ax,Ad,Ap,Av,Aac,WA,WS,BK,KM],[1,Alx,AmY,Arg,Ak9,Alw,Alw,Alz,Arh,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B3,Ak,CG,Az,AA,Ax,Ad,Ap,Av,Aac,WA,WS,Ag,KM],[1,Alx,AmY,Aly,Arg,Ak9,Are,Alw,Alz,ADO,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Cu,B5,Av,Ag,AA,Ak,Ax,AR,A5,A2,Aac,WA,WS,KM],[11,ADP,0x18b61eabc53d9cd47000,0x21ef1801a2b4feb956980,0xf71d32b5b468204c6000,0x693c9a8769b0286aad01,0x9997d90dd167c83e66000,0x56ce2780f9691039b6200,0x8c2231b4b5b3443d3000,0x3a47cdb7610c6861f5300,0x40a3961c1a357ae36b500,0x91cc3f6eb022a1f316ac,0x25d045750e5310d9e352,0x5851ff8664c11352aa80,-0x2418f505d15c3fe5dcf7f]⟩,⟨[Agx,Cd,Ax,Az,Ak,AA,Ad,Cu,Ap,Av,Aac,WA,WS,BK,KM],[1,0x7e85bbc1628322f800,0x5b8c9ac3ead5976d6700,0x3956446d66573978ef00,0xcbcc5497721a16583000,Ak9,Alw,0x1fa16ef058a0c8be00,Alz,0xafb6d633089fa3f42a80,Ak6,Ak7,Ak8,0x1da758015316bc322000,AlK]⟩,⟨[Agx,Cc,Ag,Av,Ax,AA,Ak,CG,AQ,A5,A2,Aac,WA,WS,KM],[3,AnH,AmA,ADQ,ADR,Alg,ApC,Arc,AuS,Al7,Amc,Ald,Alb,Alc,Ani]⟩,⟨[Agx,Cb,Ax,Cu,Az,AA,Ad,Ak,Ap,Av,Aac,WA,WS,BK,KM],[13,Alx,ADE,Alx,0x33fdee4e764c5900bab00,AuH,AuI,0xad9e01e61336051fe5000,AuJ,0x9ed4885f84035b26de880,AuK,AuL,AuM,ApE,AuN]⟩,⟨[Agx,Ca,Ag,CG,Av,AA,Ak,Ax,AQ,A5,A2,Aac,WA,WS,KM],[3,ApD,AmA,Aly,AuP,Alg,Ard,ApE,AuO,Al7,Amc,Ald,Alb,Alc,Ani]⟩,⟨[Agx,Ax,Az,Ad,AA,A2,B7,AR,Ak,Aac,WA,WS,BK,KM],[1,AuR,AuQ,AlP,Ak9,Alz,Alx,ADM,ADN,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,B3,Az,CG,Ax,AA,Ad,Ak,Ap,Av,Aac,WA,WS,Ag,KM],[1,Alx,Arg,Aly,Are,Ak9,Alw,AmY,Alz,ADO,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Cw,B5,AR,Ag,AA,Ak,Ax,A5,A2,Aac,WA,WS,Av,KM],[1,0xed3ac00a98b5e19100,0x22989156e0efdb8fd00,0x115f7016740bd96d6500,Aly,Ak9,0xe332fd82d04d7fafb700,ApA,AlP,Alw,Ak6,Ak7,Ak8,0x415d5f83180f2c744680,AlK]⟩,⟨[Agx,Cd,Ak,Az,Ax,AA,Ad,Cw,Ap,Av,Aac,WA,WS,BK,KM],[19,ADP,0xf22a2e3e83edc383a6800,0x42ede7d1dc48b0e5a6900,ADS,ADT,ADS,Alx,ADU,0xd0f831f1f31b24a7cd780,ADV,ADW,ADX,0x24ae5586f8c774cb56400,-0x3e59a738982afa0166667]⟩,⟨[Agx,Cc,Ax,AQ,Ag,AA,Ak,CG,A5,A2,Aac,WA,WS,Av,KM],[3,AnH,ADR,AuS,AmA,Alg,ApC,Arc,Al7,Amc,Ald,Alb,Alc,ADQ,Ani]⟩,⟨[Agx,Cb,Az,Cw,Ax,AA,Ad,Ak,Ap,Av,Aac,WA,WS,BK,KM],[1,0x3b4eb002a62d786440,0x3df86a2d9b52c6e0c400,0x4f139558dd91f5db00,Alw,Ak9,Alw,AmY,Alz,Arh,Ak6,Ak7,Ak8,Aly,AlK]⟩,⟨[Agx,Ca,AQ,CG,Ag,AA,Ak,Ax,A5,A2,Aac,WA,WS,Av,KM],[3,ApD,AuO,Aly,AmA,Alg,Ard,ApE,Al7,Amc,Ald,Alb,Alc,AuP,Ani]⟩,⟨[Agx,BR,AR,Ax,Ag,Bd,AA,Ak,D0,Av,Ad,Aac,WA,Xb,KS],[1,Amz,Auy,Auz,AuA,AoH,Ak9,AuB,AmO,AuC,AuD,Ak6,Ak7,Ak8,AuE]⟩,⟨[Agx,Mg,AR,Ae,Cn,Ax,AA,Av,Ak,Cm,Aac,WA,Xb,Ad,KS],[27,0xddf86ad36e53fa61900,0xd482cd49b571aac712900,0xd84e5e8abf18cf0ddf100,0x342028b2540df6d01c400,0x3abe563c4503584359a00,0x1024eefa977c7a905d731,0xb5db7da4c067685ad3080,0xb6c2f3a7a31443e92ef00,0x32f9ed73697e36514900,0x165de100fb05501e04eec,0x5cd0aa7c68fa6f2e16b2,0xd8c944a6f74e46b3a280,0x9a52f374aacffe1bc2800,-0x4d02194d6f29e70770d4f]⟩,⟨[Agx,Cm,CG,Ae,Ad,Ap,AA,CL,Ay,AQ,Aac,WA,Xb,An,KS],[3,Aln,ADu,ADv,ADw,AlI,Alg,AuF,ADx,ADy,Ald,Alb,Alc,ADz,ADA]⟩,⟨[Agx,Cx,Ak,Av,Ag,AA,AR,CG,A5,A2,Aac,WA,Xb,Ax,KS],[1,Alx,0x14480164728f019343000,0xc630445e5c3a576a2080,Aly,Ak9,0xcbd4a563f104c059000,Aly,AlP,Alw,Ak6,Ak7,Ak8,AoI,AlK]⟩,⟨[Agx,Cy,Ad,Av,Ak,AA,An,AP,Ap,Ay,Aac,WA,Xb,CG,KS],[1,Alx,Aob,0x8868f7b0ef204f570880,0x5a202de7b39844ed6000,Ak9,Aly,Arb,Alz,Aob,Ak6,Ak7,Ak8,AmA,AlK]⟩,⟨[Agx,Cv,A5,Ae,Ax,Ak,AA,BZ,Av,AQ,A2,Aac,WA,Xb,KS],[1,Alx,AlP,Aly,Aly,ApB,Ak9,Arb,ADK,ADL,Alw,Ak6,Ak7,Ak8,AlK]⟩,⟨[Agx,Cu,Cm,Ae,An,AA,Ad,Ap,Ay,AQ,Aac,WA,Xb,CG,KS],[3,0x8438ad68f34fdacae00,0xab2b1be72c136ca800,0x25462c80b597fa9bc0200,0x2364c3423b6c03fa27a00,Alg,0x14bb0fec031e56d910c40,AlI,0x6342b0e8393df0789e80,0x2f1867cfb15964df25c0,Ald,Alb,Alc,0x28b13dc6a34fa22988800,-0x9a2c55a524fbfb85f097]⟩,⟨[Agx,Cw,Ak,Ae,An,AA,Ad,Ap,Ay,AQ,Aac,WA,Xb,CG,KS],[1,Alx,0x1c58e13a467e3cda4800,0xa9e412dcec0796348200,AuG,Ak9,0x60ab3643e30a6385d0c0,Alz,0x54bfdaa629078d32380,0x1d97ebec135fe29f9540,Ak6,Ak7,Ak8,0xd8398c5efddb1c42d400,AlK]⟩,⟨[Agx,BR,AR,Ax,Ag,Bd,AA,Ak,D0,Av,Ad,Aac,WA,Wr,On],[1,Amz,Auy,Auz,AuA,AoH,Ak9,AuB,AmO,AuC,AuD,Ak6,Ak7,Ak8,AuT]⟩,⟨[Agx,Cm,Ax,Ae,Cn,AR,AA,Ak,Av,A2,Aac,WA,Wr,Ad,On],[3,Aln,ADI,ApE,AmA,0x11516a4c9096658147500,Alg,0x16bf5b0fe9ffea7263b00,0x15b739a656046e5f20180,AlI,Ald,Alb,Alc,Al7,0x7ea086d9f24b589bac97]⟩,⟨[AjZ,EB,AP,A3,AK,Ah,Bm,AA,PC,AM,A5,O6,Nc,UA,Zi],[3,Aln,AEe,AEf,AEg,0x3b32627fe9bc7e9864200,AEh,0x8d39711c013a8d60253,0x13dfd8e4a290bf471596,AEi,AEj,Ald,Alb,Alc,AoN]⟩]
theorem AF1:WidePrice73.allOkay73 15 AF0=true:=by decide +kernel
@[reducible] def AF2:_L:=[⟨[AjZ,AK,Bm,Ah,EB,A2,Ag,AA,Xw,MJ,Aet,A5,O6,Nc,UA],[3,AEg,0x3fbd5bc578ca3d1aae200,Amo,Aln,0x13f20d44dbd22e0936500,AEe,Alg,0xc6e39dbc44bac5823817,0x660e49ebb3ed56fa0da6a,AuF,0x1b7a67ef9eeca0e41d300,Ald,Alb,Alc]⟩,⟨[AjZ,A5,Bm,Ah,Xw,AK,AA,Aj0,MJ,A3,A2,O6,Nc,UA,T9],[1,AlP,0x137e55f712d2a9266a7c0,AEk,ApI,AEl,Ak9,AEm,0x1e83320e666d9be3bac4e,AlY,Alw,Ak6,Ak7,Ak8,Aln]⟩,⟨[AjZ,A5,Bm,Ah,U7,AK,AA,Aj0,MJ,A3,A2,O6,Nc,UA,Aj7],[1,AlP,0x118fc6df283b138284a4c,AEk,0x1ee8f17ea9795a3e5d74,AEl,Ak9,AEm,0x1aa613de913e709bef166,0xb6d06c13ca2ba73ed574,Alw,Ak6,Ak7,Ak8,Aln]⟩,⟨[AjZ,PC,Ah,A3,An,AP,Ll,Aj2,EB,AM,A5,O6,Nc,UA,Zi],[3,Alg,ApJ,AEf,0x1fa121e14bd73558ec280,0x14d9a9e0ee6bfc533e800,AoO,AEh,Aln,AEi,AEj,Ald,Alb,Alc,AoN]⟩,⟨[AjZ,Af,KM,An,AA,Ao,Ah,Bm,AB,Az,A2,O6,Nc,Ws,AO,MJ],[3,AlY,AuX,Ark,Alg,AlY,Aof,AuY,AlA,Arl,AlI,Ald,Alb,Alc,AmP,Arm]⟩,⟨[AjZ,AB,Af,Ah,LS,BJ,Ao,AA,Az,An,A2,O6,Nc,AaG,AO,Oa],[3,AlA,AlY,Aof,0x1353fed3970cd03f5086a,0x196c6d9f3da7233b4e996,AlY,Alg,0x185cfb8f770e5b88c166a,AEA,AlI,Ald,Alb,Alc,AmP,0x3d2893c4474796eee417]⟩,⟨[AjZ,Ax,Ao,A1,Ah,Ll,AH,Af,An,AB,Ac,A2,YH,PC,Zx,Z9],[3,0x1c3a434c3e3c02b0e8540,AEG,Al7,Amo,AoO,0xa11f977c0031692e1c0,AEG,0x41cf0571d3cf68db5e980,AlA,ApM,AlI,Alb,Alg,Ald,Alc]⟩,⟨[AjZ,AB,Av,Af,AN,Adv,Uz,Ll,Ao,Ah,PC,A2,O6,Nc,Nx,KV],[3,AlA,0x71f910bd1db5c0eea5400,Aoh,AmP,0x51b40f00ee47283be7480,0x47fc7173242100e3ec380,AoO,Aoh,Amo,Alg,AlI,Ald,Alb,Alc,-0x61d590e3328c5fad8cf7]⟩,⟨[AjZ,AB,Uz,An,AN,KV,Ll,Uk,AK,PC,A2,O6,Nc,Nx,Ah],[1,Aln,Aob,Aoh,Al4,0x105c2096711c23129723,ApH,AlY,AEJ,Ak9,Alz,Ak6,Ak7,Ak8,Aog]⟩,⟨[AjZ,PC,Ll,Ah,Ao,N5,AB,AN,An,Az,A2,O6,As,NI,Af,K1],[3,Alg,AoO,Aof,AlY,AuY,AlA,AmP,AEA,0x31c9692eb4b57ec410000,AlI,Ald,Alb,Alc,AlY,AuX]⟩,⟨[AjZ,An,Ako,Af,Az,Ll,Ao,AB,PC,Ai,AZ,AW,O6,As,NI,K1],[3,0x23e8a4919a9d87e4b2c00,AuY,AlY,Amo,AoO,AlY,AlA,Alg,Aof,AlI,0x58078e9f0ff46632c080,Ald,Alb,Alc,AuX]⟩]
theorem AF3:WidePrice73.allOkay73 15 AF2=true:=by decide +kernel
@[reducible] def AF4:_L:=[⟨[AfX,Bi,JA,IN,Az,Av,Ag,Ap,CG,AB,Gs,Ad,AfY,AfZ,Nu,Af0],[1,Alo,Als,Alt,0x2b9dc8fed5db9e8800,0x4b2228f94554117d80,Al1,Alp,Al1,0x2b4aae2da7028e400,0x1b103c7b9f7036e00,Asr,Ao9,AlX,Alu,Amh]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ao,Aq,CH,A2,Ad,Ak,Ee,Gh,A5,DD],[1,Ale,Alj,Alk,0x2e603ef2a349fe3505b0cf80,0x3cf385ee70355cbab705a300,Aqx,AlB,Ali,Amn,0x8d6db760daf237941db8200,AsR,AsQ,AmF,All,Azf,AmU]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ok,Ad,Ak,MD,Ee,Gh,P6,DE],[1,Alv,AlG,ABy,AmM,0x61438c2772650193e57ab498d16c60f167c8888,Alq,0xba4edc1db283a539dfaadc02159dfe31250328,0x4b41e6a21a4da1341bce064308e868bc491064c,0x109d516e60bb1d2161beba9387b6cecb4388ee0,0x687027b1c07bae9b1c800269cf7ecef2cd5b520,Alf,Amb,AlH,0x662827b15aac0299e9a4981432dde9a7440f7b8,0x4a85f1a57a9b0ee3f31124cda23f327a0ece1]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ag,Ap,CG,Gs,AfY,Af4,Nr,QG,Af0],[1,Ak1,Ak5,Ak3,ApS,Arw,Am0,Ak2,AmQ,AlJ,AnP,AlS,Ak4,AlT,AmS]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,Af4,Nr,Af6],[1,Ak1,Ak5,Ak3,Am0,Avs,Ak2,ArF,ArH,Alh,AlT,Avt,ArJ,AlS,Ak4,Avo]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,Af4,Nr,Af7],[1,Ak1,Ak5,Ak3,Am0,Avs,Ak2,ArG,ArH,Alh,AlT,Avt,0xff95d0beb9ab0b5f6accea4b13f00,AlS,Ak4,Avp]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,CH,Ay,Ad,MD,Ee,Gh,P6,DC,DB],[5,AmG,AmH,0x1411e0ca06ca62fd113b5e97dfcd0b4fa9245900,0x8321ab0c0c894e998b25971df34359e1ae17718,ABu,Amy,AtO,0x271cff41ba3c1e581437411e9951efdf27ed8068,0x304441260390caa6c1579cd259dab949efe6aa10,Al6,AnA,AmI,AnB,AtP,AtQ]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,CG,AB,AQ,Ay,Ad,Af4,Nr,Af8,Af9],[1,Ak1,Ak5,Ak3,ArA,Avk,Ak2,Ao0,Alh,Avl,Avm,Avn,AlS,Ak4,ArB,ArC]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,CG,AB,Ay,Ad,Af4,Nr,Af8,Af9],[1,Ak1,Ak5,Ak3,0x1674093317e5dd700763203168480,Avk,Avl,Ak2,Ao0,Alh,Avm,Avn,AlS,Ak4,ArB,ArC]⟩,⟨[Af3,Bi,Aah,Aga,Ao,Agb,Ap,AA,AB,Agc,Be,Ae,Agd,GC,Nr,Age,Agf],[43,ArW,ArX,AvY,ApY,ApY,ArY,AvZ,ArZ,Ar0,Av0,Av1,Av2,Ar1,Ar2,Av3,Av4]⟩,⟨[AfX,Bi,JA,IN,Ag,Ap,CG,AA,AQ,Gs,AfY,Agp,AfZ,Nu,Agq,QG],[185,0x11128b144514cd6f79a5,0x1f5c523772f15d5faac,0xd65656292c2fb84f7c,0x147fe0912cc7b6662c80,0x8654d3d20cce8f11a44,0xd346155036384d5a880,0x504def6d18c324e300,0x1bb58263baf18140b200,0xddac131dd78c0a05900,0x162705b3dc2e07013d00,0x10239367e7b285e8b180,-0xaac590e0695c3a19f00,0x166378a302226d2d9b6,0x963d36fa76336a3500,0x153d93d63489cf10d100]⟩,⟨[AfX,Bi,JA,IN,AP,Ap,CG,AA,AQ,Ad,AfY,Agp,AfZ,Nu,Agq,Agr],[291,0x1adabf1794caed598d87,0x3154550b1c95f3bd3a4,0x151258e72946133e794,0x5ab909188b7b39b4240,0xd34cb234433189dd7ac,0x1cc02171fe3ec57e9f00,0x43c7632b01ff1f0540,Axo,Axo,0x1e517d4216574e224780,0x22826e25d2384f342cc0,-0x131349af9ab8716d1a80,0x23377308b5dd96fa3f2,0x7273692fe67495e80,0x11fb4ed6433810e2440]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,CG,AB,AQ,Ad,AfY,AfZ,Nu,Af8,Af9],[1,Alo,Als,Alt,Aqi,Aqg,Alp,Aqi,AlL,0x1100525c588bae3a00,Al5,AlM,AlX,Alu,AnU,AnU]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,Agu,CI],[1,Alo,Als,Alt,0x7ec207e6acd3ea600,Axz,Al5,Alp,AlL,Al5,Apa,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af6],[1,Alo,Als,Alt,Aqj,Al1,Alp,Ast,Aqk,AlL,Aml,Aot,Asu,AlX,Alu,Asv]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af7],[1,Alo,Als,Alt,Aqj,Al1,Alp,0x213b43ce59cbe6800,Aqk,AlL,Aml,Aot,Axs,AlX,Alu,0xd4ae7ec23eb2900]⟩,⟨[Af1,AA,DX,EN,Az,Ax,Ao,Aq,CH,A2,Ae,Ad,Ak,Ee,Gh,DC,DB],[25,Azh,Azi,Azj,0x3f4494e08bb471099fee46e00,0x161adb01f4a6550648edc1b80,Azk,Azl,0x14759dc48e28816286bf4d180,Azm,0x406cd572fcb81230cf18e5900,0x167d9b32c4fce01358a6a1480,0x22cc7fc2794ced044bbdbfd00,-0x12b9e28a2c4d50fda5e7802cb,Azn,0x8160c92d4915cdb4bb22740,0x87a09e865bfeba55ae86c00]⟩,⟨[Af1,AA,DX,EN,Ag,Ax,Ao,Aq,CH,AQ,A2,Ad,Ak,AR,Ee,Gh,DF],[3,AlQ,AlC,AlD,Aow,Azs,AlR,AlE,AsT,AsU,Al2,Am8,Azt,0x30844b70fb682d23c62ceb80,Am9,AlF,Ape]⟩,⟨[Af1,AA,DX,EN,Ag,Ax,Ao,Aq,CH,AQ,A2,Ad,Ak,AR,Ee,Gh,DE],[3,AlQ,AlC,AlD,Aow,Azs,AlR,AlE,Amn,AsU,Al2,Am8,Azt,0x3dc45d6d2a0f9a577ea89480,Am9,AlF,Aqy]⟩,⟨[Af1,AA,DX,EN,AP,An,Ag,Ao,Aq,CH,AQ,A2,Ad,Ee,Gh,D1,Df],[3,AlQ,AlC,AlD,0x630084d1af2cece72ac31080,0x4a784ec90a3aa51f5834f800,0x10152e0945adabb4f7d45e100,AlR,AlE,Azc,0x1708e27a66ecba26b7a20b80,Al2,Am8,Azd,AlF,Alm,Aze]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,CH,Ap,Ad,Ak,Ee,Gh,DE],[3,AlQ,AlC,AlD,Azw,0x8f2338aa5c26ee9da4d45600,Aow,AsO,AlR,AlE,Amn,Al2,Amw,AsV,Am9,AlF,Aqy]⟩,⟨[Af2,AA,E5,Az,Au,Ar,AB,Ae,Ad,Da,AR,MD,YC,Ee,Gh,Vi],[625,0xe91d69e174d57c9503c8cd7bfd3f2b804fc2d58e0,0x13ad87017827497757b7865205c48384a43e7eac7,0x193272c38ce99db06bf6ec7e3dcf4b625da46ec334,0x4a525227a742dc473c8ae534dc1eaa00ee8b696fc,0x6fe528952dd71d1453bc8b97acc2295c4f3ecce80,0x1ed2129fba9009d3cba6fa404492cd8cf97938b4,0x28effb14fc17e75cd01ffdf037c3aa72b9236d8180,0x94a4a44f4e85b88e7915ca69b83d5401dd16d2df8,0x15501694697c3d901e3f32d42b8b88f22a016b78,0x3a4ba752f4f943be87476b292b4d8681652776d460,0x38936cd5ea35318014c93ce63aada919c8198ec4,0xd85617999649a587b1da0b60d2fcc640351e10d4,-0xb01179a566252043812de687f7aa2543dd7b336cf,ABp,0xf21771cfc5eecd33fafc4e06c917a1cd03be66e4]⟩,⟨[Af2,AA,E5,Az,Ar,CH,AB,Ay,Ae,Ad,MD,YC,Ee,Gh,D1,Df],[975,0x16ba8c3e4d4fb1e821024c5acf177066c018c19f20,0x1eb28aedcfeb5e2093140efad5cc29540a75f8cf9,0x102894f599b18db308d057ecc7cad17c450c3bdde8,0xae8e728251c0379a971be40117be4085c34d7d180,0x1401ff9bb5ea791918d47bb3f312060aa13cd035d8,0x821e365dcbdb69260bac4e9a2e0978c2a567b5a0,0x14a464ec2f3d4538930c8ba3226e91397eec043588,0x1c77bf45172a3000019c8c12644e6e6a2de7e363e0,0x2030a4de83e8076ac318f6f8a4442ee4937dc13d58,0x1682cf66ab008c7291a626d52ed1f9fa189c66ef4,0x41913e952ce60d6825bb036dd6466a3cc3cdc774,-0xcb57b8ca26c1c44d30cdf9a3f873e07538e7d5439,0x1d17bdc062f55e99c3d9fb5583f50ac0f5e23f840,0x628aaa3605b123ce66d060b7871edb09380ed598,0x19c81f94e03fda3230dab15eb3fcd4e02b85aeb9c0]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,CH,Ok,Ad,Ak,MD,Ee,Gh,P6,DD],[1,Alv,AlG,ABq,ABr,AmM,Alq,Al6,ABs,Apt,AqL,Alf,Amb,AlH,ABt,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ok,Ad,Ak,MD,Ee,Gh,P6,DF],[1,Alv,AlG,ABy,AmM,0x49f9b0a3bc148ceca98559188eb8a12b4328238,Alq,AqM,0x33f80b1e63fd2c8cdfd8aac2c634a8f6246fffc,0x27e72cf2170b91c89db41613ca6a8e916829530,AoC,Alf,Amb,AlH,0x4ede4c2da45b8df2adaf3c93f02a29e11f6f168,AqN]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,Ap,CG,AA,AO,Gs,Ae,Agp,Af4,Nr,Agz],[1,Ak1,Ak5,Ak3,Au9,Ava,Ak2,Avb,Ala,Ank,Alh,Avc,Avd,Ave,Ak4,AlJ]⟩,⟨[Af3,Bi,Aah,WG,AP,Av,Ag,Ap,CG,AQ,Gs,Agp,Af4,Nr,Agq,QG],[1,Ak1,Ak5,Ak3,0xb405050fb02e2e78615c5afe3ec00,0x196850a61542523b16a8c5c2b40100,0x481288c7ca02c060106bfddf5ced00,Ak2,0x17bf59c84c8d6fb4353ca4659ac500,AlJ,AmQ,0x1bc6485d9701e117dcd5ebda6af300,AoU,Ak4,Ala,Avf]⟩,⟨[Af3,Bi,Aah,WG,Az,Ax,Ap,Agc,Be,Ae,Ad,Ags,AgA,AgB,Nr,AgC],[1,Ak1,Ak5,Ak3,0xda44833529da681948a6edbb468a0,0x487cc67f3c2ff901c8c70636a33c0,Ak2,AmR,Anl,0x1945191c00011451554839fd00ba40,0x38610c2a125e33732a61e86362840,0x62ac31ae69cad59b5b10eac69e520,0x1938362088ac6c8016631c4b8aece0,AlS,Ak4,AmC]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ag,Ap,AQ,Gs,Ags,AgD,AgB,Nr,AgE,QG],[1,Ak1,Ak5,Ak3,Avg,Avh,Anm,Ak2,AlJ,AmQ,Arv,AmQ,AoU,Ak4,Ala,Avf]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ap,CG,AA,AQ,Ae,Ad,Agp,Af4,Nr,AgF,Agr],[7,Aoj,AoV,AoW,0x9a536088205d0b2d4703c3b8fbe5e8,AoX,0x59e22b98989823ec25e56e3784efa8,0x12ccb88fb433b89dec1bc6a4bdc78,0x165225a1b411fd084b83b7b9991570,0x50b6749f730ce43a6873ab6e227798,0x2dced9e22eec89cd926f8cd0c00b40,0x7032b800b97713f4614db455bae350,-0x299d0badba2573890ce285bf09cff0,AoY,0xc86c688ca0e28f1bf6cb5ea36e98,0x21d3d4193e388545196df1d53b1c0]⟩,⟨[Af3,Bi,Aah,WG,AP,Av,Ag,Ap,CG,AB,Ad,Af4,Nr,AgF,AgG],[1,Ak1,Ak5,Ak3,0xdef9a09d75083d4a07bf553196000,0x67e152a8873d0fe775743e9464000,Arw,Ak2,ApR,Alh,AlJ,Avi,Ak4,0x44ba927c6e29b14f709e5d1ef200,AoZ]⟩,⟨[Af3,Bi,Aah,WG,AP,An,Ag,Ap,CG,AA,AB,Ad,Af4,Nr,AgH,AgG],[1,Ak1,Ak5,Ak3,0xe458340f2da37f243c8bb47800e80,0x1416117b96264e934135fa19b15600,0x22956c61d56319fa02f761be386200,Ak2,Avj,AmS,Alh,AlJ,-0x8a55b187558c67e80bdd86f8e1880,Ak4,Arx,ApR]⟩]
theorem AF5:WidePrice73.allOkay73 16 AF4=true:=by decide +kernel
@[reducible] def AF6:_L:=[⟨[Af3,Bi,Aah,WG,Az,Av,Ag,Ax,Ap,Gs,Ags,AgB,Nr,QG,AgI,CI],[1,Ak1,Ak5,Ak3,Ary,0x2105a461c8ee08312b1c16bdde4600,Arz,AlJ,Ak2,AlJ,AnP,AlS,Ak4,AlT,AmS,AmQ]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ags,AgA,AgB,Nr,QG,Agf,AgJ],[1,Ak1,Ak5,Ak3,ApT,Am0,Anl,Ak2,AlJ,ArD,0xa786c50f4c85a031a28202fb6de00,AlS,Ak4,AlT,Amq,AmS]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,CG,AQ,Gs,AfY,Af5,Af4,Nr,QG,Af6],[1,Ak1,Ak5,Ak3,ArE,Am0,Ak2,ArF,AlJ,AlJ,ArD,0x6717dbbaa53e89f728ed8bae6b000,AlS,Ak4,AlT,Avo]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,AfY,Af5,Af4,Nr,QG,Af7],[1,Ak1,Ak5,Ak3,Am0,ArE,Ak2,ArG,ArH,AlJ,ArD,0x920c77486a1898c8cf5085e1c2400,AlS,Ak4,AlT,Avp]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgK,AgL,CI],[5,Ann,Ano,Anp,0xaa083d112b347aa887f273b5e4080,0x4640090fd9ef483c32c733d94c0600,0x6d2db6085454e5aa3190e697d31800,Anq,Amq,ApU,0x2fc12820d8189b96cad3f03ff50200,Anr,Ans,0x15d5f134ddaa94553d1cfaeb2a380,0xa61837575f8f6c7ffad40bb57380,0x2f6e166c895b705cd2629eee05ac00]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,Ax,Ap,AB,Ay,Ad,AgB,Nr,AgK,Agu,CI],[1,Ak1,Ak5,Ak3,0x49fff7106a85226b9bd9e6089dc80,Avq,0x1239c10dab974c68e04883a37a62c0,Ak2,Alh,0x197df4eca309299e66e13dfa684080,0x14ccd7a0e66d779682a32de6d47c40,AlS,Ak4,ArB,ArC,Ao0]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,AQ,Gs,Ad,Ags,AgA,AgB,Nr,AgK,AgM],[1,Ak1,Ak5,Ak3,Arz,0x3d362a76d21d21eac04d0aef8f880,Ak2,Avr,Alh,AlT,0x400a2dddb647d34253511dda06600,ArI,AlS,Ak4,Arx,Arx]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,Agf,AgK,AgN,CI],[245,0x31278e6261112b3168e6b2b056f2c71,0x1154a70ef61705d565a65b5d6cab13c,0x185c214d3b43b97f4d4a16ed81a2780,0x106c44f8d3a2de6a677d176860fb9800,0x128becc98de64635f4deec16fac3da00,0x22162846a99c460cb1d5da3f314dc3a,0x127fd7fdce06e8e1c9e820409c53500,0x7b544a9c082e108becb62c596780c00,0x6690cb5f6a9c476bef9fbdfefdf1600,-0x5951cf7083f852d2c60fa966db53b80,0x4ed10b48b9421477b65c3d328a63ee,0xd56f64e86a1b79a1b2bbcb2f198600,0x29e1b143d321680c68a080bedb7800,0x976b0aba22b3daa3041ce5282d280,0x80ddd2a94e8e2c74f328ee9a05c0000]⟩,⟨[Af3,Bi,Aah,WG,AP,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgK,AgO,CI],[35,0x705a6a0570273e27cb33e1930fe1c7,0x279ceb8fe95931e7c3c5631eaf3de4,0x37ae02f9ac08836c1e60346803bc80,0x375f5084bfc1171a407b96862e7880,0x246957db2bdcd68fb609e61584f5400,0x2bb5e849c2cfe41455cfb7993e48a00,0x4de980a183ae56f871e8ce474c1f76,0x2a48c91f8dc6a6965fc96e4a89e300,0x119e53cd25bd7013fd3e989f0ec9400,0xf372daa22069d1c98e9f9b5877e400,-0xcc28b59376c9e1e1c4b6157d630880,0xb426f53882e02ec87c408be13c522,Avu,0x7c92298187ab915ffc1f08c816a0,0x10b212759a02c0c27c2b783ef469600]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,Ap,Gs,Ad,Ags,AgB,Nr,QG,Agf,AgP],[1,Ak1,Ak5,Ak3,Arz,Am0,Ak2,Amq,Anl,ApR,AlS,Ak4,Avv,Amq,AmS]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgL,CI],[25,ArK,ArL,ArM,0xe68cdae2e68a5b893b073adf8e4980,0x128a9524b1781f657e51b8ff2929200,0x28f124431f9fd61fd2965678ef29000,ArN,Avw,Avx,0x1255ca3a862a57cc70eec248bb29600,Avy,ArO,0x4181d39e98ffbcffb756f0c17ea80,0x5f9373b50931fa92789c397f08880,0x183454a6a22bded9a201457b6de9d00]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ap,CG,Gs,Ae,AfY,Af4,Nr,QG,Af0],[1,Ak1,Ak5,Ak3,0x392f3be187a8b08718b3c37abf5a00,Arw,Ak2,AmQ,AlJ,Am0,AnP,AlS,Ak4,AlT,AmS]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,Ap,AB,AQ,Ad,AgB,Nr,AgQ,AK,Agu,CI],[1,Ak1,Ak5,Ak3,Avq,0x1ad1d46f32aa6bd329fafb081fb160,Ak2,Alh,Avz,AlJ,AlS,Ak4,AvA,AvB,AvC,AvD]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ags,AgA,AgB,Nr,QG,AgQ,AgM],[11,0x234f9da9f00c555cf6b888b930e08f,0xc7325765f47eb1cf4629b7eac1ac4,0x117fd50ca3c8294ddda9350abf5880,Ank,0x132dd04098fdc26a9afd311c52a7e00,ArP,0x187c96242212389739be3233aa35c6,ArP,0x6739b2b49a344a7685c82bbb0bd300,0x610d75dab58fdfe1ad87a07f32bb00,-0x402a0d2e58889772d76c6d27684480,0x389e87956af600131fbc83bbd1212,0x4b4e6d8156b4aec78ae58508682900,Alh,ApV]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgN,CI],[365,AvE,AvF,AvG,AvH,AvI,AvJ,AvK,AvL,AvM,AvN,AvO,AvP,ArQ,AvQ,AvR]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgO,CI],[65,ArR,ArS,ArT,0x61a819a44d87bdb0a04504d0b85b80,0x439f10e02ce3455408edcfded259c00,0x5a059ffe9b0afc0e5d326d589859a00,ArU,AvS,0x20b8527cfcf21949b1bd64951b75c00,0x1c41e71763c323c765203d75b27cc00,AvT,ArV,Avu,0x17e4dced424c7ea49e270e5fc2220,0x2d02cfff4d857e072e9936ac4c2cd00]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ag,Ap,Ay,AgR,Ad,AgB,Nr,AgS,A6,AgT],[1,Ak1,Ak5,Ak3,0x186c5203f3dfc072cf9b1f68a22d20,0x438796841eb7c6b832ad72b05ad540,0x14dd5e6269f7589338ea3a93b1e940,Ak2,0x4c9e1224a7b738ec6263ee148b7f80,Aok,Ame,Avi,Ak4,0x37d797051981e0108b80aba924a0,0x140f7a378de19af184b511ff6b50a0,AoZ]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,Gs,Bd,AfY,Af4,Nr,AgU,Bq,AE,AgV],[5,Ann,Ano,Anp,0x2596081c0c3eccf771969aecec5800,0x4ab983ee9e70a9c75ec6d893fa7200,Anq,Amq,0x16d1f2a35093d7df606494eb465a00,0x51c2cdf113efe7521937a0fdef6a00,Anr,Ans,0xa05e0077abb69db95c1c2e9d8a00,0x56ce4fae7dcdfdf25592aef26afc00,0x8c80121fb3de9078658e67b2980c00,0x163194a2d8e82141a70878bca8d00]⟩,⟨[Af3,Bi,Aah,WG,An,Ag,Ap,AB,Ad,AgB,Nr,AgQ,A6,A9,AE,Agu],[1,Ak1,Ak5,Ak3,AvB,Aol,Ak2,Alh,AlJ,AlS,Ak4,AvA,AvD,Avz,0x22ca8b3d8e79b64adf24e5e9db8980,AvC]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,AB,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgM],[5,Ann,Ano,Anp,0xd417c00bfbf4a92b2588b35d7ecc0,AvU,Anq,Amq,ApU,AvV,Anr,Ans,0x10498c0c27708c04d35adcbc00040,0x3391a81432531dca5b157db44d6980,0x6723502864a63b94b62afb689ad300,0xfede89e2c32ff18696f5eea816c0]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,AB,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgN],[365,AvE,AvF,AvG,AvH,AvI,AvK,AvL,AvM,AvN,AvO,AvP,ArQ,AvR,AvJ,AvQ]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,Gs,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgO],[65,ArR,ArS,ArT,ArP,0x46e4b2b97961e175011a59edbb7f200,ArU,AvS,0x1bcfdfb70a342f183d7a957ebdbdb00,0x1f8788f0b041bfe85d4cc7849ba2200,AvT,ArV,0x7a6c54eda43a43d5809a15df1f100,0x2a1dd4840001cc878e230b50568bc00,0x59241bcdf2c183409088e5b70acf900,0x18b30ca4b796fbb88c78e9771ef80]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgW,AgL,CI],[5,Ann,Ano,Anp,0x20cdcccac3d486511a909612352160,0x3f6d2daf54a9f9e18fae256fced480,0x8f4bfeeaeeaf6d6f610e2ea7450f80,Anq,Amq,ApU,0x369403815d5de9f16decfea9723380,Anr,Ans,0x106074e7a63fef3fedd5bc305faa0,0xfd6ffc2ad639bdd4ef47f7621c60,0x518c5f4f23b5f82201dfe6fd77a380]⟩,⟨[Af3,Bi,Aah,WG,Az,Ax,Ap,AB,Ae,Ad,Ags,AgB,Nr,AgW,Agu,CI],[5,Ann,Ano,Anp,0x54ae35517a108936a0ac73e68b5580,0x7b7f3f3795f2ea9abe5c8f539ad800,Anq,Amq,AvU,ApU,AvV,Anr,Ans,0xb18ca516c7410a0d3843c5e54680,0x151eaa58e72f7a7c6945ff482d080,0x3dbf9f9bcaf9754d5f2e47a9cd6c00]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ad,Ags,AgA,AgB,Nr,AgW,AgM],[5,Ann,Ano,Anp,0x101bba5529d1c58e9e651dd340b80,0x90f98cfe785ff203918e0c6d467800,Amq,Anq,Amq,0x223aebf4f8ddc3cf1096df60e98700,0x9f1d9e00ed3568b970a26b0198b00,0x56950989c0c785de935f804f7bdd00,Anr,Ans,0x9aa3c997f7ddcef2bd645185a080,Avr]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ap,AB,AQ,Ad,Ags,AgB,Nr,AgW,AgN,CI],[275,0x372c665987134561418055a15c5edf7,0x1373ea88f4e05f5d3dda12f5ece9d24,0x1b57bce3bfe8c089aa5862e0cafa480,0x1a18ec2179809ad0cf1e5212011a1a00,0x127fd7fdce06e8e1c9e820409c535000,0x2642aa98753c786c4a392e70b9f4056,0x14c3be31c7e868a9d82e5872516d300,0x194b8a99bbab6839f4bac8d5bba0f000,0x8a6e494bdf62b9c1a134f84f742d400,0x7299c92759bbb1bdd1efafe1f4e4600,-0x6441b4986a556ca370996a8d92eb080,0x5877b3d97720601de1968dd576c3c2,ArQ,0xbe13fd2020ab4e5fb375f98995480,0xca5c54cddd5b41cfa5d646addd07800]⟩,⟨[Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgW,AgO,CI],[25,ArK,ArL,ArM,0xa923247e371a9a597f25b92a278c0,0x1a021a2ed63006f8efbded7d15d3c00,0x2697c3c15edbe9505b7cecca2063800,ArN,Avw,Avx,0xade453061727038ff828dcace7ec00,Avy,ArO,0x420b48c391dc106256382d7bbc8c0,0x7eb7fe156b1cdeea77a3fbb10e30,0x134be1e0af6df4a82dbe76651031c00]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,CG,AgX,AO,Gs,Ae,Agp,Af4,Wk,Nz,Agz],[1,Ak1,Ak5,Ak3,Au9,Ava,Avb,Ala,Ank,Alh,Avc,Avd,Ave,Ak2,Ak4,ApW]⟩,⟨[Af3,Bi,Aah,WG,Az,Av,Ag,AQ,AO,Ags,AgD,AgB,Wk,Nz,AgE,QG],[1,Ak1,Ak5,Ak3,Avg,Avh,Anm,AlJ,AlJ,Arv,AmQ,AoU,Ak2,Ak4,Ala,ArJ]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ax,CG,AA,AQ,Ad,AfY,Agp,Af4,Wk,Nz,Agr],[1,Ak1,Ak5,Ak3,0x88623aaeea9abbd9a37a40c968380,0x3cacb551d940ce88216bce3551a40,0x4e64cf15eda78e3e9c74a2374c080,AmR,0x2c0785d7b692b596e42573a7d3080,0x68b43b298fd3841f059141dd24ac0,0xc86c688ca0e28f1bf6cb5ea36e980,0x668e6695ac6236948a0c4ef42d1c0,-0x4d38b5ee3faf16bb5521526611200,Ak2,Ak4,AmC]⟩,⟨[Af3,Bi,Aah,WG,Ag,AA,Gs,Bd,Ae,Ad,Agp,Af5,Af4,Wk,Nz,AgF],[13,0x29bb2eb1900e936dddc2d020ae20a9,0xeb6a0a32ac95baddb002c2157085c,0x14ae58e0647830d0630dca52850b80,0xfb5faa49ae3ef297714410e85d6600,0x779e9d3e2f1f86ad6ffa388bd800,0xfb4a2796f2c8704a73c3047924d00,0x28c1a93bba07848edb37ecfa117a00,0x102c95083b247b432376b7f5534cc00,0x1bdd1ad6899bb64415812e1e782800,0x9425b46d6f69fdf4460d0d9c5a400,0x1137552048d4715ac41f3be9bd1d600,-0x38d280a3b3cdb3e0a82518cd3a3d80,0x1cf054593f89e5c9fe6c69dff7b3ea,0x42e9e60dacf42ea23cc784699a0fe,0x35599e69233137ecee80ca7b90200]⟩,⟨[Af3,Bi,Aah,WG,Av,Ag,Ap,CG,AgX,AQ,AgY,Ae,Ad,Agp,AgZ,Nz],[1,Ak1,Ak5,Ak3,0x11675676f7ae1745065b548a897260,0x2475150932f295dda12a14acc0b780,Ak2,0x864ec2f20b17f68464443f84115a0,Aom,0x36c4acbb27c9394b4dbe3234a8d80,Aok,0xae61b70b7b24c2ecdd1f5d5ab4e60,0x85b2f0f60e4d1aec8914112632c40,0x90c72f42ffe050877e6c5fb3c8380,0x39e43cbb40b35cdcfd74c8355d100,Ak4]⟩]
theorem AF7:WidePrice73.allOkay73 16 AF6=true:=by decide +kernel
@[reducible] def AF8:_L:=[⟨[Af3,Bi,Aah,AP,Av,Ag,Ao,Agb,Ap,AB,Agc,Be,Agd,GC,Nr,Age,Agf],[1,Ak1,Ak5,0x1686ec596515b9fe8e8fc0f6f7a000,0x1a817044e9d55f20f4ffd79e0d2000,0x2732678af6d3c71f4e3a511ba60400,Av5,Av5,Ak2,Alh,Ala,Amg,0x6c1266c9ce86f95045f37b046cf00,Ak3,Ak4,0x1a622274d6f0b6512caa060ac31a00,0xae8df5d49cff8c57317c0edda8400]⟩,⟨[Af3,Bi,Aah,AP,An,Ag,Ao,Agb,Ap,AA,Gs,GC,Nr,QG,Gp,Age,AgQ],[1,Ak1,Ak5,Av6,Av7,Av8,ApZ,ApZ,Ak2,Av9,AlJ,Ak3,Ak4,AlT,Awa,AnQ,Awb]⟩,⟨[Af3,Bi,Aah,Aga,Ao,Agb,Ap,AA,AB,Be,Ae,Agd,GC,Nr,Age,Agf,AgW],[77,0xf72d4fa59056558abf0bbd105623e9,0x5726063c9af76dcaaeb24076b4bb5c,0x434fd283544d212527b79b8ef9d380,Awc,Awc,0xab681afcee7f8c2294335f69a7786a,0x1a1748f003ddb48e1e746c77194200,0x5d0687456b1b6e7e05ee590a628d00,0x19d72593486b2cea1e178a82e27c800,0x6aac8c5f60617c6762771c067d7b800,0x25352807fbc9d017bbb4faf964485c0,0x7a7ed3587a7921210fa0734b3b6b80,0x18c55b515ecba0085de279a22b7e7e,0xa5a5694c69a52b0cbf1bd0b1a316100,0x1e9bd70076be26a632d3ae221166280,Ar0]⟩,⟨[Af3,Bi,Aah,AP,Ap,AA,Bd,AM,Ae,Ag2,Ag3,GC,Nr,F4,Agr,Ag1],[1,Ak1,Ak5,Awd,Ak2,Awe,Awf,Awg,Awh,Awi,Awj,Ak3,Ak4,Awk,Awl,Awm]⟩,⟨[Af3,Bi,Aah,Ao,Agb,Ap,AA,Agc,Ae,AgD,Agd,GC,Nr,AK,AgE,AN,Gp],[17,0x369250c0d0130f8fabd75eefa8a0dd,0x133d96fcc1cc3ccfa83b4d66ace38c,Awn,Awn,0x25d7d0c37a79402f87c8d93892b032,0xc8c7f5980fea8df97ee73f449abf0,0x92e6b81f7441a9e2778d1d0590,0x448e84aadf040ea5aa37d375b2fd30,0x5b50f8f8c446a3981fb9cc7ee9c10,-0xc22fa4f138b4438a6843c6bab8130,0x1b0b6087e5d83fd56dd6f4e2107180,0x5780a2fe30f08bc076dd85c52bed6,0x1e4e7142486ebac78739e397757bb50,0x12418ee90d43131919ea10bc38480,0x1066e66561ea43288d484b091a90b00,0x1426348e4151b2f5b1ec7ecb5fa3cc0]⟩,⟨[Af3,Bi,Aah,AP,Ap,AA,AM,Ae,Ag0,Agd,GC,Nr,AgC,AW,BD,Ag1],[1,Ak1,Ak5,Ap0,Ak2,AmR,Ap1,Ame,Ap2,Awo,Ak3,Ak4,AmC,Awp,Aoo,Ap3]⟩,⟨[Af3,Bi,Aah,AP,Ap,AA,Ai,AM,Ae,Agd,GC,Nr,AgC,AW,BD,Gp],[1,Ak1,Ak5,Ap0,Ak2,AmR,Ap2,Ap1,Aop,Aoo,Ak3,Ak4,AmC,Awq,Aoo,Ary]⟩,⟨[Af3,Bi,Aah,Ag,Ao,Agb,Ap,AA,Gs,Be,Agd,GC,Nr,A6,Ag4,A9,At],[7,Aoj,AoV,Awr,Aoq,Aoq,AoX,ApT,Aws,Ap4,ApS,AoW,AoY,Ap4,Awt,Awu,Awv]⟩,⟨[Af3,Bi,Aah,Az,An,Ag,Ap,Agc,Gs,Be,Agd,GC,Nr,A6,Ag5,XX],[1,Ak1,Ak5,ApW,Aww,Ap5,Ak2,Ala,Alh,AmD,Awx,Ak3,Ak4,Awy,Awz,AwA]⟩,⟨[Af3,Bi,Aah,WG,Aga,Ao,Agb,AA,AB,Agc,Be,Ae,Agd,Wk,Nz,Age,Agf],[43,ArW,ArX,Ar1,AvY,ApY,ApY,AvZ,ArZ,Ar0,Av0,Av1,Av2,ArY,Ar2,Av3,Av4]⟩,⟨[Af3,Bi,Aah,WG,AP,An,Ag,A3,AB,Bd,Ag3,Wk,Nz,Ag8,Ag9,Aha],[1,Ak1,Ak5,Ak3,Avj,0xefc389c59f9366a5bda3930656000,Ap7,0x109ee3c2b39e24c1bae224f64ed400,Alh,Amg,Amg,Ak2,Ak4,ApS,Amg,AmS]⟩,⟨[Af3,Bi,Aah,WG,Aga,Ao,Agb,AA,Agc,Gs,Be,Ae,Agd,Wk,Nz,Age,Agf],[43,ArW,ArX,Ar1,0xfaa0de529dc61fbec1ae4709ae400,AwD,AwD,0xfdd4b7a1c73900cd158b50d518e00,0x12c4b856970f724c366717df466400,ArZ,0xc440c0494e910d4dd69433e75d0600,0x3d886fe7e1719cdcec37e1e88e96e00,0x1226e64c52fb851fedc9bdd009f5200,ArY,Ar2,0x47af2b14a7c8491072749c7f6892a00,0x1e4bb54abe2817b02c38e55f7394400]⟩,⟨[Af3,Bi,Aah,WG,AP,An,Ag,Ao,Agb,AA,Gs,Wk,Nz,QG,Gp,Age,AgQ],[1,Ak1,Ak5,Ak3,Av6,Av7,Av8,ApZ,ApZ,Av9,AlJ,Ak2,Ak4,AlT,Awa,AnQ,Awb]⟩,⟨[Af3,Bi,Aah,WG,AP,An,Ag,Ao,Agb,AA,Gs,Wk,Nz,QG,Gp,Age,AgW],[1,Ak1,Ak5,Ak3,0x50e9136953082a91bbd8b8fc10500,0x1fa38153a1aca0c0c49750459e9400,0x231b355bcd761eeb95c8d48aefbc00,Aon,Aon,0xb58729024c00af2f9eb3dc8c5c00,AlJ,Ak2,Ak4,AlT,0x1208e57625b37d6d84642e6b8a4000,0x35f0b79b8cb01c6127e5d0a80ae00,0xc5447397f3e325f59939d683d00]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Bd,AM,Ae,Ag2,Ag3,Wk,Nz,F4,Agr,Ag1],[1,Ak1,Ak5,Ak3,Awd,Awe,Awf,Awg,Awh,Awi,Awj,Ak2,Ak4,Awk,Awl,Awm]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,AM,Ae,Ag0,Agd,Wk,Nz,AgC,AW,BD,Ag1],[1,Ak1,Ak5,Ak3,Ap0,AmR,Ap1,Ame,Ap2,Awo,Ak2,Ak4,AmC,Awp,Aoo,Ap3]⟩,⟨[Af3,Bi,Aah,WG,An,AM,Ae,Agd,Wk,Nz,AK,AgC,AW,BD,Ahb],[1,Ak1,Ak5,Ak3,0x9a3f0e2106de8bfa9720f812a4000,Ap8,ApR,AmQ,Ak2,Ak4,0x1b5c0aa624d4a876247ae38324a400,Ala,Arv,AmQ,Anl]⟩,⟨[Af3,Bi,Aah,WG,AP,AA,Ai,AM,Ae,Agd,Wk,Nz,AgC,AW,Gp,T2],[1,Ak1,Ak5,Ak3,Ap0,AmR,Ap2,Ap1,Aop,Aoo,Ak2,Ak4,AmC,Awq,Ary,Aoo]⟩,⟨[Af3,Bi,Aah,WG,Ag,Ao,Agb,AA,Gs,Be,Agd,Wk,Nz,A6,Ag4,A9,At],[7,Aoj,AoV,AoW,Awr,Aoq,Aoq,ApT,Aws,Ap4,ApS,AoX,AoY,Ap4,Awt,Awu,Awv]⟩,⟨[Af3,Bi,Aah,WG,Az,An,Ag,Agc,Gs,Be,Agd,Wk,Nz,A6,Ag5,XX],[1,Ak1,Ak5,Ak3,ApW,Aww,Ap5,Ala,Alh,AmD,Awx,Ak2,Ak4,Awy,Awz,AwA]⟩,⟨[Af3,Bi,Aah,WG,AP,At,Ao,Ahf,Ap,AA,AB,AgX,Ai,Ae,Ag2,Ahg,Ahh],[59,Ao1,Ao2,Ao3,0xb232156b030ef00a1aa97f0691a400,Amf,AwF,AwF,Ao4,0x2d1c895ecd50adc14d5ea9a4096800,Ao5,Amf,AwG,0x4ac02ec8e16439b620dd6a38889a400,0x444771e61339f40554388e78f195600,0xed98fc6828d621f7a05377ebfa9a00,Ao6]⟩,⟨[Agk,Ao,Ahf,Aq,AA,AQ,Gs,Aa4,Ah,AhD,Sn,AhL,AhJ,OQ,QG,AI,AL],[1,AwX,AwX,Ak2,Ala,0x1ae2f2a24e05b6935a20a6d7868200,AlJ,Ak1,0x38d56ed23f0aa120ad5140b91c400,-0xac7384d2433f104bbbb890445ca00,Aor,Ak3,Ak4,Ak5,AlT,0x158ef03e981cb77849e108c62bdc00,0x191c472bbc0d618a54b61cd1bda000]⟩,⟨[Agk,AP,Ao,Ahf,Aq,AA,AQ,Aa4,AhD,Sn,AhL,AhJ,AK,OQ,F4,AN],[1,AwY,Amf,Amf,Ak2,Ala,ApQ,Ak1,AnO,Aor,Ak3,Ak4,Ap6,Ak5,Alh,Amd]⟩,⟨[Agk,AP,An,Aq,AA,AB,Be,Aa4,Ah,Sn,AhL,AhJ,A6,OQ,BE,Ev],[1,0x3085860ffc68733d75dd4dcef20a00,0x3085066bacb39dcea373571151c200,Ak2,Ala,Alh,Amg,Ak1,Ap7,Aor,Ak3,Ak4,Amg,Ak5,Amd,Alr]⟩,⟨[Agk,AP,An,Aq,AA,AQ,Gs,AhV,AhW,OQ,ZN,Sr,Yw,AK,QG,BT],[3,Asd,Ao7,Am1,AmE,Anm,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Ase,Aqc,Ao7]⟩,⟨[Agk,AP,Ag,Aq,AA,AQ,Gs,AhV,AhW,OQ,ZN,Sr,Yw,QG,Ez,AU],[3,Asd,Ase,Am1,AmE,Anm,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,Ao7,Aw3]⟩,⟨[Agk,AP,Ag,Aq,AA,AQ,AM,A1,AhV,AhW,OQ,ZN,Sr,Yw,AK,AhQ],[3,0x1f61524ca6dfa00e821ff4653dc600,Aw4,Am1,AmE,0x269f80d2d75f85756bc2c3fea07400,Ao7,Aw4,Am2,Am3,Am4,AnS,AnT,Ak1,0x824afa38782b7f387ddd12dad91000,Aop]⟩,⟨[Agk,AP,An,Ag,Aq,AA,Gs,AhV,AhW,OQ,ZN,Sr,Yw,QG,BE,Ev],[3,Asd,Aw3,Ase,Am1,AmE,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,Anm,Ao7]⟩,⟨[Agk,GC,Gc,AP,Ao,Ahf,Aq,AA,Gs,Aa4,Sn,Ah2,NK,XO,AK,AN],[1,Ak5,Ak3,AwY,Amf,Amf,Ak2,Ala,Alh,Ak1,AnR,Ar3,Ak4,ApQ,Ap6,Ank]⟩,⟨[AfX,Bi,JA,IN,AP,An,Ag,Ap,CG,Gs,AgY,Ad,AfZ,Nu,AgH,AgG],[5,Ask,Asl,Asm,0xf5642dda2a42b49500,0xca57c8e4f65e239e80,0x119bfea994cb2cf9880,Asn,0x14ac1cd1649925b1e00,0xb29bdc97c433a0a00,0x7371d079bd5c2600,0x6bb418788d167e1400,-0x8abbc91e71ff9ef300,Aso,0x27063a2a1cf136300,0x1325de8bbf77b994000]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,AgI,CI],[1,Alo,Als,Alt,0x1144cb90740e977a00,Asp,Asq,Alp,AlL,Al5,Ao9,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Ag,Ax,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,Agf,AgJ],[1,Alo,Als,Alt,Al1,0x5a3d109b536a11140,Alp,0x2e68347da4a56ec0,AlL,Aml,Aot,Ass,AlX,Alu,Axq,Amh]⟩]
theorem AF9:WidePrice73.allOkay73 16 AF8=true:=by decide +kernel
@[reducible] def AGa:_L:=[⟨[AfX,Bi,JA,IN,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af6],[1,Alo,Als,Alt,Al1,Aqj,Alp,Ast,Axr,AlL,Aml,Aot,Asu,AlX,Alu,Asv]⟩,⟨[AfX,Bi,JA,IN,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af7],[1,Alo,Als,Alt,Al1,Aqj,Alp,0x213b43ce59cbe6800,Axr,AlL,Aml,Aot,Axs,AlX,Alu,0xd4ae7ec23eb2900]⟩,⟨[AfX,Bi,JA,IN,AP,An,Ag,Ax,Ap,CG,AgY,Ad,AfZ,Nu,AgF,AgG],[3,AlZ,Al0,AlU,Axt,0x18a2c411b8686a1b40,Axu,Axv,AlV,Axw,Aqh,Asi,Axx,AlW,Asj,Axy]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,AgL,CI],[1,Alo,Als,Alt,0x2d4eccc68fd2a1f600,Asp,Asq,Alp,AlL,Al5,Ao9,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Av,Ax,Ap,CG,AB,AQ,Ad,AfY,AfZ,Nu,Af8,Af9],[1,Alo,Als,Alt,Aqg,Aqi,Alp,Aqi,AlL,0x48a18eef6df37ca00,Al5,AlM,AlX,Alu,AnU,AnU]⟩,⟨[AfX,Bi,JA,IN,Ax,Ap,Gs,Ad,Ags,Agt,Nu,QG,AgK,Bo,AgM],[1,Alo,Als,Alt,0x227386214a3eeb22c0,Alp,0x117333c4f1b33ce8c0,0x5c83b4e17aeac8940,Apa,AlX,Alu,AxA,AnU,0xb15da74331b8d10c0,AnU]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,Agt,Nu,QG,AgK,AgN,CI],[13,Asw,Asx,Asy,0x178f8492ccaa0febc00,Asz,0x1eb7b98af9b0d8f4bc0,0xc9ed2e2582c12af1c0,0x641775d1f737afd840,AxB,AsA,AsB,0x90c34f7bf983eac7c0,Amh,Al8,0x448a3bd999348b6800]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,AfZ,Nu,QG,Af6],[1,Alo,Als,Alt,0x14c50a60f81f701000,Al1,Alp,Ast,0x1f55f7c5f1d3cd86c0,0x1490c2204a1e5a84c0,0x2aaacf2bf438eed40,Apa,AlX,Alu,Asu,Asv]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,Agt,Nu,QG,AgK,AgO,CI],[7,AxC,AxD,AxE,0xca8125317332849c00,AxF,0x110503a7a7be7960b40,0x7a266a629be6aa5d40,0x28799f22a5c6b7c0c0,0x1116367a62f4faddc00,-0x5a27be68f6c1babb00,AxG,0x5b5ea3b88d14741f40,Amh,AnU,AxH]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,AfY,AfZ,Nu,QG,Aha,Af7],[85,0x7d816634255aa7f5391,0xe68b027507cbc32dfc,0x627ab1f73dd0bc778c,0x7cbcfb39d81c57ccd20,0x1e5028ed5504fc90580,0x3db845a5b2db722ab34,0xec0825521b7863f600,0xb76d4ab263393931680,0x7b6bbe1521d8282da00,0xdf0b178ae4ec37fa380,-0x446be081f220bdb7100,0xa4960f0f32493071de,0x640f8e2aed740cba000,0x23b194a91f0e4d420,0x43a4790866e56e0a8]⟩,⟨[AfX,Bi,JA,IN,AP,An,Ag,Ax,Ap,AgR,Ad,Agt,Nu,AgS,D7,AgT],[3,AlZ,Al0,AlU,Axt,0xa8bd5bd847bc6ba900,Axu,Axv,AlV,Aqh,Asi,Axx,AlW,Asj,Axw,Axy]⟩,⟨[AfX,Bi,JA,IN,Ap,AQ,Gs,Bd,Ad,AfY,AfZ,Nu,QG,Aha,GX,AiG],[13,Asw,Asx,Asy,Asz,0xae7c43e1367a8a8ac0,0x51fb4568b6a536fbc0,0x77f1e8bccc1bf3f600,0x281e81739129b5dd40,AxB,AsA,AsB,0x18d166bf2d67f6d1c0,Amh,0xbc7c249665507f5e00,Al8]⟩,⟨[AfX,Bi,JA,IN,Ap,AQ,Gs,Bd,Ae,AfY,AfZ,Nu,QG,Aha,GX,AiH],[1145,0x69aa1e845f72e9a41a65,0xc218cc6bf0ea9bda7ac,0x52e92e4d54fbf90687c,0x33f66f57bd2b93e21144,0x420b8e00f720fc3b3300,0x21f491b2e98300025a40,0x2ea2d6bb7cf7f3685a80,0x1b21941b0f58553cc00,0xb0609d0e049e00d7f000,-0x399ad2a9a361364fc500,0x8a9128e9f8743505836,0xe49c779f7c18ac79840,0x5c9e22e4d991ed4100,0x4192c62d07f13668f280,0x33bc2f116fdaa14640]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,AQ,Gs,Ae,Ad,Ags,Agt,Nu,Agf,AgP],[1,Alo,Als,Alt,Al1,0x2ccc6058cd1ad2d580,Alp,0x5d2393e32db468000,AlL,Al1,Aml,AxN,AlX,Alu,Axq,Amh]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,AB,Ay,Ad,Ags,Agt,Nu,AgL,CI],[1,Alo,Als,Alt,AxO,0x5dd37f1d57d6c32580,Alp,AlL,Asr,0x2200a4b8b1175c7400,Ao9,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,AB,AQ,Ad,Ags,Agt,Nu,Agu,CI],[1,Alo,Als,Alt,AxH,Axz,Alp,AlL,Al5,Al5,Apa,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Av,Ag,Ax,Ap,CG,AB,Ad,AfY,AfZ,Nu,Af8,Af9],[1,Alo,Als,Alt,0x15533304893b986a80,0x2450c777b6f9be500,0xebb45e4dd1c125500,Alp,0xa312cf5e63cda8b00,AlL,Al5,0x1f2212e27762b59e00,AlX,Alu,0x32b4032911ee5dc0,0x6ccedbe89d178e40]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgM],[1,Alo,Als,Alt,0x8305cc8cf02a20540,0x48814e1f4f8e54000,Alp,Aqk,AlL,Aml,0x17bca3d58a67710d40,0x13d9a46d4cc16876c0,AlX,Alu,0x2b80c8792fbbcc00,0x740216987f4a2000]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgN,CI],[5,Ask,Asl,Asm,0x5edec86cee389efa40,Asn,0x87a78937ce31552400,AsC,AxJ,AxK,0x374b6b92b78bf431c0,AxL,Aso,0x1fe6f969efcdfc00,0x7f9be5a7bf37f000,0x1de889d350d11c4000]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgO,CI],[13,Asw,Asx,Asy,0xe834f9b0d11d13f440,Asz,0x15ab84933a189a48400,0x3929dea9893d402a00,0xf4dac54df0bb9aa000,0x15208d994bf928fcc40,0xa9afc256bcdcd7a7c0,AsA,AsB,Amh,Amh,0x4ac558904a0ac6a000]⟩,⟨[AfX,Bi,JA,IN,Az,Av,Ap,AB,AQ,Ad,Ags,Agt,Nu,AgL,CI],[1,Alo,Als,Alt,AxO,Asp,Alp,AlL,Asq,Al5,Ao9,AlX,Alu,Amh,Al1]⟩,⟨[AfX,Bi,JA,IN,Az,Ag,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgM],[1,Alo,Als,Alt,0x69315584fbd29f340,Al1,Alp,Aqk,AlL,Aml,Aot,Ass,AlX,Alu,0x2fda761ee7b4fa00,0x6fa868f2c750f200]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgN,CI],[19,0x1c0ddd9f3b8cbc21bb7,0x33887c0816d331a6e4,0x160354f501c53f35d4,0x16dbdab561dc88ddbc0,0xdcbd3553a0ce954d6c,0x20cf53512b5ec9d8c00,0x538bf6a903a84a1600,0x165dd47c0ae9c096000,0x1ee0cef3bdce9e5dbc0,0xd29e34acc79fd7e040,-0xf4b504d3c256fad700,0x24ca338df0226e3792,Amh,AsD,0x7663218f1fe6652800]⟩,⟨[AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgO,CI],[1,Alo,Als,Alt,0x1269cbe69fba9a7740,Alp,0x1ba11dbd9dc915c400,AlL,Aml,0x1a00ae4684e3e3ad40,AxA,AlX,Alu,0xff37cb4f7e6fe00,0xbf69d87b9ed3e80,Al1]⟩,⟨[AfX,Bi,JA,IN,AP,CG,AA,AgX,AQ,Gs,Ad,AfY,Agp,AfZ,Aiv,W9],[3,AlZ,Al0,AlU,0x42b43c9ef8808958a,0xcddd55268bd89e092,0x157b0776d70e966b6,0x26560c2fca93a214a,0x4e1897b2e008cd096c,Ami,Aql,0x4e020ad38eabab07c0,0xf4336156566c401dc,-0x18bcbcfc99b512a194,AlV,AlW]⟩,⟨[AfX,Bi,JA,IN,At,Ap,CG,AgX,Gs,Al,AgY,Ae,Ad,Agp,AiI,W9],[227,0x14f2c6545fd5b844fa47,0x267af790254111b50a4,0x106ff62cd80f1369094,0x91a31e191b19bb5e000,0xa4d4054b13dda053eac,0x1b047ee4a7be36c5b480,0xfc2ea545ceb93fcb80,0x2f08e4ea52a2246d200,0x17429d7529d2596bc00,0xa3bd0c6848e6ae980,0x2d2b59f9db37ea4d4180,0x112c772839f4736f5f00,0x12e67ba85bdb544fa000,0x843e41b078828d17500,0x1b78ab8c834f9ab8a72]⟩,⟨[AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Agc,Gs,Be,AiK,DV,Nu,Age,Agf,AgI],[2277,0xd2211e811824048006e1,0x181fd71dae797f9cb4bc,0x27ab47afab02da713c1e0,AxT,AxT,0x6755d67d847d570d2374,0x4ba72a4acefed21fe40,0x84cfa3fede2d19d180,0x271c6a9339f9ad355a00,0x6faf7aeb65a6cd73c000,0xa7dee332cf868270e070,0xa4e1608cd178c615b4c,0x1138f914eb6a392cdb3e,0x290c2b406310827e31340,0x1023446e2993246fd8dc0,0x2eb25e5c262b28e3420]⟩,⟨[AfX,Bi,JA,AP,An,Ag,A3,Ap,Agc,Gs,Be,AiK,DV,Nu,Age,Agf],[3,AlZ,Al0,0xd76f77124fbbcea000,0x988fd8f5782d497780,0xe75b1748f1424a8f80,0x9e932c2dfa9f7a9400,AlV,Amj,Ami,Aqn,0x30fe0433721ded7200,AlU,AlW,0x93155c4da033d0f000,0x3893765b902c3d1c00]⟩,⟨[AfX,Bi,JA,AP,Aga,Ao,Agb,Ap,Agc,Gs,Be,Ae,AiK,DV,Nu,Age,Agf],[9,Aqo,Aqp,0x199ecaa3c83f4689800,0x1613a4baf03ec1bd30,AxU,AxU,Aqq,AxV,AsF,Aou,0xec61bafa6b3f034800,0xaf9505485ce2461c68,Aqr,Aqs,0x2ca3f23cef55ce47da0,0x13239ea85bae5702ad0]⟩,⟨[AfX,Bi,JA,AP,Ao,Agb,Ap,Gs,AgR,Ae,AiK,DV,Nu,QG,Age,Agf,AgQ],[243,0x166cc4852d13058a1f17,0x29314eeee3164a37164,0x292a037173edb14100a0,AxW,AxW,0xb07230855fb29ab64ec,0x175fd3ced4df58727480,0x3866e54b293bf9dfc0,0x1ae10945d1a69514a180,0x157d494161e4e17c7280,0x11988edb6c5cd35e654,0x1d685d6b8ff319c90d2,0x187cf481f5df08cd9880,0x6554c7f6446a079ca800,0x283a10b31871a9862500,0x42cee1cd0b48a83460]⟩,⟨[AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Gs,Be,Ae,AiK,DV,Nu,Age,Agf,AgW],[9,Aqo,Aqp,0x240ad2524f3ca80f988,AxX,AxX,Aqq,0x30532589e88081f50,AsF,Aou,0x3c5b7068aa475f50c0,0xd4ae0721a788ebd594,Aqr,Aqs,0x3a91d162189830d0930,0x10ca2326b79c193e490,0x41900ab4fe3313c58]⟩,⟨[AfX,Bi,JA,AP,Ap,AA,AM,Ae,Ag0,AiK,DV,Nu,AW,BD,AgC,PU],[1,Alo,Als,0x4485eef9b8344e3980,Alp,0x259a137e4440c380,0x5c8d35f2328f16a200,Apb,0x731d83647eeb2bcc80,0x22467b2e593bc259a0,Alt,Alu,0x39148c7692cd328b00,Ax0,0x1196baaa519cb1480,0x5aa30e93522b368280]⟩]
theorem AGb:WidePrice73.allOkay73 16 AGa=true:=by decide +kernel
@[reducible] def AGc:_L:=[⟨[AfX,Bi,JA,An,Ap,AM,Ae,AiK,DV,Nu,AK,AW,BD,AgC,I0,Ahb],[1,Alo,Als,0x44f6bd343301108400,Alp,0x655d5283ca8e447400,AxN,Al1,Alt,Alu,0x2c638d4660b7121e80,0x435cadcb1976e80000,Al1,Al8,Asr,0x96684df911030e00]⟩,⟨[AfX,Bi,JA,Ao,Agb,Ap,AA,Agc,Gs,Be,AiK,DV,Nu,A6,Ag4,A9,At],[93,0x895157ba8f45121e5f9,0xfc3dbd6af675873e5c,Ax2,Ax2,0x43875b42d8c5ef5be54,0x5dbc639c33673e6fa0,0x1628b276a5c30f0860,0x198f073f7e97b19ca00,0x48fc4994c54b9cdc000,0x4384bacf53448e73500,0x6bbf776be03ebc226c,0xb4139e07976528f50e,0x4799be6d5aef6beb7a0,0x69cd3160a89bea3b560,0x1a743bced3db2543cfa0,0x1e2660f47a1197c64000]⟩,⟨[AiO,Bi,DV,DN,AP,An,AhB,Aq,AA,Ai,AM,Aiv,Ah,Ais,AiP,GH],[3,AlZ,Al0,AlU,0x521e213420133c2080,0x58a0aea4b1eae5d540,Ax0,AlV,0x216efba727372e940,0x42353297955bc1ab00,Ax7,0x5db672c6dc158bbc46,0xcad1658245dc032480,Aqh,AlW,0x6fe916c818c6a3ab80]⟩,⟨[AiO,Bi,DV,DN,Az,AhB,Ao,Ahf,Aq,AA,AB,Ai,Aiv,Ah,AiR,EP,GH],[27,Ax9,Aya,Ayb,0x2964f5e4eb60b621080,0x1ad568793ec6543480,Ayc,Ayc,Ayd,0x21a59b0dbaeb3fc800,Aye,0x4e6896e03faa73e0c00,0x6e31e0d207fcb142676,0x1a7fe08709e039d1380,0x3bd5f263e127db1d00,Ayf,0x5bb0bcf1a4080564b80]⟩,⟨[AiO,Az,An,Ao,Ahf,Aq,AA,Gs,AM,A1,AiT,AhD,AF,AiY,Jn,Je,AiZ],[3,Am7,0x578bcfdfe783ee7840,Ayl,Ayl,AlV,Amj,Ami,0x384ff60cda93b0c080,0x1c594632f1a65effc0,AlZ,-0x7d2a7ef37a7983e80,0x76ddfc2e7e4cb1eac0,AsJ,Al0,AlU,AlW]⟩,⟨[AiO,DV,An,Ao,Ahf,Aq,AA,Gs,AiT,AiY,Ajb,As,Gd,Ew,AN,AK,Ki],[3,Al0,Aqm,AlM,AlM,AlV,Amj,Ami,AlZ,AsJ,AsL,AlU,AlW,0x11eafd8b3de97bd8400,Aou,AsI,Am7]⟩,⟨[AiO,DV,Az,An,Ao,Ahf,Aq,AA,Gs,AiT,Ah,AiY,Ajb,As,Gd,AN,DQ],[3,Al0,0x7c092868056df00480,AxZ,AlM,AlM,AlV,Amj,Ami,AlZ,AsI,AsJ,AsL,AlU,AlW,Aou,0xa5fc9465b8cef68000]⟩,⟨[Af1,AA,DX,EN,Av,Ag,Ao,Aq,AB,A2,Ae,Da,AR,Ee,Gh,A5,Es],[1,Ale,Alj,Alk,0x284df269d4fa34bafeede1400,0x2cfd072c2a75b39c71b60d200,AlB,Ali,Alm,Amr,0x279ebb20b878803ace4b1e00,Amr,0xc69247b58515ee9a76456e00,-0x28ae9e21858dd69d29983203,All,Ams,Amr]⟩,⟨[Af1,AA,DX,EN,AP,Av,Ag,Ao,Aq,CH,AQ,A2,Da,Ee,Gh,A5,CV],[1,Ale,Alj,Alk,AsM,Ay4,Ay5,AlB,Ali,Ay6,Apd,Ay7,Ay8,AsN,All,Ay9,Alm]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,AO,Ak,Da,Ee,Gh,A5,CV],[1,Ale,Alj,Alk,0x258dd1e661596ac018708180,0x8d5bfdb9abf7f782cb4b5000,Aza,Apd,AlB,Ali,Apd,0x5835cc8b521deb4f39999b00,Amn,AsN,All,0x14954fabca1b03710e047580,Alm]⟩,⟨[Af1,AA,DX,EN,AP,An,Ag,Ax,Ao,Aq,CH,Ap,Ad,Ee,Gh,D1,Df],[3,AlQ,AlC,AlD,0x703c28641215ca168ea38580,0x36ddd0f90232eb30b0b1cb00,Azb,AsO,AlR,AlE,Azc,Al2,Amw,Azd,AlF,Alm,Aze]⟩,⟨[Af1,AA,DX,EN,AP,An,Ag,Ao,Af,Aq,CH,A2,Ad,Ee,Gh,CC,Df],[1,Ale,Alj,Alk,0x279320ef037a9940516cbb40,0x1d0924432f55aa2bf69d1000,0x4cbc983570e399b2f5270a00,0xa7563662bb4fb468cfa32e0,Azf,Ali,0x339e5e16e7193a0d330f2e00,AlN,Ams,-0x147272ccd611e8a415053fa3,All,AmU,0x2cfe5518cfc5837356d15980]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,CC,CI],[1,Ale,Alj,Alk,0x1966f1f148006bf9e8761540,0x480133dc743fed135e7ed280,AsP,Azg,AlB,Ali,AlN,Amr,AsQ,AmF,All,AmU,Amn]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ao,Aq,A2,Ad,Ak,AR,Ee,Gh,A5,B0,CZ],[1,Ale,Alj,Alk,Azo,Aqx,AlB,Ali,Azp,Azq,0x154bd81e99b6d0a3a2c2b8c0,0x1489b57a151d1c76912612c0,AmF,All,Azr,AsS,AmU]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,B0,Dd,CI],[1,Ale,Alj,Alk,0x611152424cda1688ce5300,0x5dde65992ba026ccaa12e80,0x21c9c77643c489aa49a1bbc0,AlB,Ali,AlN,0x495f8fe7de36fe08d1f50d80,0x365910763ebb35f2981656c0,AmF,All,0x45ab0511d18ae0c7359d280,AmU,AsM]⟩,⟨[Af1,AA,DX,EN,Az,Ax,Ao,Aq,A2,Ae,Ad,Ak,AR,Ee,Gh,Dd,CZ],[1,Ale,Alj,Alk,0x26c1ce34d543529daed01b20,0xe4da9d18ef7f4a6c41e8300,AlB,Ali,AlN,AsP,Ams,0x16596ff3fa075816ae6592c0,0xcdc14a69d78de69a9456440,AmF,All,Ape,Ape]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ao,Aq,CH,Ap,Ay,Ad,Ak,Ee,Gh,DF],[3,AlQ,AlC,AlD,0x424059ece94522029a6a4d00,Aow,Aow,AlR,AlE,AsT,Al2,Azu,0x42377d1951c801f9f133e500,Azv,Am9,AlF,Ape]⟩,⟨[Af1,AA,DX,EN,Av,Ag,Ao,Aq,A2,Ad,Ak,Ee,Gh,A5,B0,CA],[1,Ale,Alj,Alk,AsP,Aqx,AlB,Ali,Azp,Azq,0x29d58d98aed3ed1a33e8cb80,AmF,All,Azr,AsS,AmU]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,Cz,C0,CI],[75,0x4a94d1e460a25c133f1cb65e0,0xa067a2433a2de8367aee6ed1,0x6fe471380b1deecd9d988336,0x492f321661dafeaaffc2c7560,0x66898484f4a1027f5aa668a80,0xc8b0313bdd2baa4a784bc5100,0x16e7cf8013016cd4c2fe58420,0x257a385dd2642442152345064,0xf50b24a8646094272de7b280,0x52c983e2d53ca97c7cd25f000,0x9a4144f38192c2ba2b4aeb800,-0x382da79e84e7f2f8f1b680861,0x63f0964f866060b0385e0d66,0x12004cf71d0ffb44d79fb4a0,0x1faff67a91e3de3d1c300520,0x6dcf7ae02c7e533e67bc8a540]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,Cz,B9,CI],[5,Ant,Anu,Anv,0x1db227d1e25e57cb64115d50,0x1d557fbfdda20c1ff525e880,0xd4f3cb109036f473ddbe5f80,AsW,Ana,Aox,0x16eddcf875712f62c19c94380,0x10fbd524f39a80dbcf86fb1c0,AsX,Anw,Azx,0x11cac356231d7e4e8a43ad0,0xbb2a511acb737f72ccc11f20]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,CH,Ap,Ay,Ad,Ak,Ee,Gh,DC],[1,Ale,Alj,Alk,Azy,0x227361f612e68253460e5100,Al9,AlB,Ali,Apf,AlN,0x1b5f5306e9a7c5f08920a100,Azz,0x8b560a23a315c18e6b3a500,AmF,All,AmU]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,A2,Ad,Ak,AR,Ee,Gh,Cz,B8],[11,0xaf047be8239f2329c079fde0,0x1786aa9264b1665315717a11,0x10692f5350231c32a30f8ab6,0x168684f982830671866bd280,0x1f8d5e06e8b1e26ff5b344080,0x5475e916240eaa8df6a77f80,0x35c068a403a3c55d18176c20,0x57f26fcb1a175f5364cda564,0x23f09152b9637f8addc5d280,0x9e558c46b2795cb1286c1d80,0xdb57ab836101ee920d65fc40,0xdcf54f11dc1e1dc098e144c0,-0x83d4f328e5f758e533ce67a1,0xea867f72f03e53890ccf0e6,AsY,AsU]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,Cz,C3,CI],[5,Ant,Anu,Anv,0x1f8c9c2adb5c14f392786a00,0x210a6871cf9d867051f401e0,0xcf646e05a53dbcfb52893970,AsW,Ana,Aox,0x16b28e6d565177bdbbcfb2a20,0x10de2ddf640aa5094ca08a510,AsX,Anw,Azx,0x2f7208e5b2f950d170b478,0xb7756868d97805226ff305c0]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,Cz,C2,CI],[195,AzA,AzB,AzC,0x17ebb436b3b37a955e97eb5e0,0x17194a001a2fa6591ba7fed900,0x1b2a633ca943ee4665e7425780,AzD,AzE,AzF,0xd73f23b42a6a8576de22f7000,0x12a14389df6bf6803d4f386d80,-0x92104d68f327de20dada815c9,AzG,0x2220cbeb1134ce00f225a060,0x7ebfd9ea478f78f470c0148,0xbe71f5a3f13670eaec5a25140]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,CH,Ap,Ad,Ak,Ee,Gh,Dg,C0],[3,AlQ,AlC,AlD,0x5704125f8757c15d9be84d80,0x40791efc39162ae7c0e14700,AzH,AlR,AlE,Apf,Al2,Amw,0x6a7fbcde52d98f0a1f2a3400,Am9,AlF,0x4ea13cda8b93a3ad3abca700,AsY]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ao,Aq,CH,Ay,BH,Ad,Ee,Gh,Dg,B9],[3,AlQ,AlC,AlD,0x293f7afbca6a2d1901217e50,AzI,AzI,AlR,AlE,0xdbfd3a94378b9b300607f70,0xe8d1c35050d112e52be1e8c0,AsZ,As0,-0x21e97fe0a2bae55c7012ded9,AlF,AzJ,0x15ffb90ed25ac2b8009a658]⟩,⟨[Af1,AA,DX,EN,Az,Au,Ao,Aq,CH,Ap,Be,Ae,Ee,Gh,AK,Dg,B8],[3,AlQ,AlC,AlD,0xb2e198143f643bf36af1c80,0x5a59aa6478db2c7c4755c000,AlR,AlE,0x420bea7a46292eefe760e780,Al2,Amm,0x53a59d86fe57363647447300,Am9,AlF,0xe0b7e74692faa6e34aed8100,0xb920f9b8de6d32b759e6db00,AsY]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,D1,Dg,C3],[15,Apg,Aph,Api,0x76509cb16f0fe789a431f980,0xbb610622f6cdd763c7112d00,0xad30eefa93537ae8366e8c80,Apj,Apk,Aqz,0x3e938e7b2a7512f8065bc5700,0x2fd87b37bfe044fb4f57f5b80,-0xa6853998add8691c19cc58ad,Apl,Azy,0x25fa330f7f86fc0bb75ea6f00,AzK]⟩,⟨[Af1,AA,DX,EN,An,Ag,Ax,Ao,Aq,CH,Ap,AQ,Ad,Ee,Gh,Dg,C2],[3,AlQ,AlC,AlD,0xd57ea6b98351438099a15400,Azb,Aza,AlR,AlE,Amn,Al2,0x349bd77540245eadd0770d00,Amw,Am9,AlF,AsV,Aqy]⟩,⟨[Af1,AA,DX,EN,An,Ag,Ao,Aq,Ap,Ad,Ee,Gh,D1,Cz,A6,A9,AE],[25,Azh,Azi,Azj,0x6d15f3cf603cb5753cd9bf080,0x7bd008c6407890b7c4aabdc00,Azk,Azl,Azm,0x1b98814b9c698dd4299b75000,-0x11cca85dafce72698eb3f9d4b,Azn,0x2f7208e5b2f950d170b4780,0xc1d65a5b189e8ed0409a800,0x39cb4db70234f0e4ce95b4f80,0x39319a72dc4250fdb9ded4080,0x7a7b009f97edd4fcf685a6e00]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,CB,C0,CI],[15,Apg,Aph,Api,0xafafa6248115a4b6a8db72d8,0x15a1ec1d3c5799cdc601a9d20,0x2b834b7a4e7bbac566e37fae0,Apj,Apk,Aqz,0x108eb3fa2aa5bb7f4c2a13000,0x1db9d5c7a819273dbb2e9a360,As1,Apl,0x480133dc743fed135e7ed28,0x56ffa3f5bb993159474d198,0x17165095e11d76c0c89fb08e0]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ao,Aq,Ap,Ay,Ae,Ad,Ee,Gh,CB,B9,CI],[15,Apg,Aph,Api,0x37cf769f91c0e805664a6ec40,0x605c824ead18b5379c3f87980,Apj,Apk,Aqz,0xa52619380d6c435fe11544400,0x58007f3f98e6245fdf71b980,0x6321c096315bdd2f3cb4b5200,As1,Apl,0x8cd6126a5e00da015eabdc0,0x122ac567d1d8446b4720100,0x273834bf23e6ae4890aa3ec80]⟩]
theorem AGd:WidePrice73.allOkay73 16 AGc=true:=by decide +kernel
@[reducible] def AGe:_L:=[⟨[Af1,AA,DX,EN,Av,Ag,Ax,Ao,Aq,CH,A2,Ad,Ak,Ee,Gh,DC,DB],[1,Ale,Alj,Alk,0x1da00ea4e6c350b7eaa9780,0x299a36deda627ca6a81d9280,0xdc6dde6decfb0ed3e4d1600,AlB,Ali,0xcb946117e7f297a32aa3c00,AlN,Ams,0x17030a73c92950bfaad22800,AmF,All,0x4e0fda91f55f5804523860,0x5b8aa53d2c9950f81a5ce0]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,A2,Ad,Ak,AR,Ee,Gh,CB,B8],[5,Ant,Anu,Anv,0x1a8023f85d4eda6770f7520,0xee8143bb47c5ada2f8b1e200,0x266424215635364087636880,AsW,Ana,Aox,AzL,0x5f2f1948a7d36ff0c1614a80,0x71fcaab2c2503192422aaf00,AsX,Anw,AzK,0x2519cbf54f6e64f737c0a60]⟩,⟨[Af1,AA,DX,EN,Az,Ag,Ax,Ao,Aq,Ap,Ay,Ad,Ee,Gh,CB,C3,CI],[45,0x2cbfb122a0616a71f2aad3d20,0x603e2e28561b8b53e35bdc17,0x4322aa54d3785c14f8284eba,0x6be5e67cc0bbac0e6fe4e700,0x1135c391fadd997e2aac93680,0x8f7a41e4ee5963d121346a740,0xdbe494cd8340e1941cbce8e0,0x167c88384b08e28e0caec303c,0x9306af983c39f27de857d180,0xcda7190612c837cc9db9f5580,0x987fa87189554e64335b33ac0,-0x21b4fe2be957f82ef76d80507,0x3bf6c0961d6d06d021d2080a,0x1a682373f1a028e041c03940,AzM,0x74f2f2875d81982d81377bb80]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,CH,Ap,Ad,Ak,Ee,Gh,DF],[3,AlQ,AlC,AlD,0x3504b65a865c44d33689d800,0x74a314b1fed8143633dd0400,Aow,AsO,AlR,AlE,AsT,Al2,Amw,Azv,Am9,AlF,Ape]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ag,Ax,Ao,Aq,Ap,Ad,Ak,Ee,Gh,C2,CI],[3,AlQ,AlC,AlD,Azw,0x88832fac44d33803c8968180,0x887a52d8ad5617fb1f601980,0x1a7bb58e91904a631c5c1e00,AlR,AlE,Al2,Amw,AsV,Am9,AlF,Aqy,Amn]⟩,⟨[Af1,AA,DX,EN,An,Ag,Ao,Aq,Ap,BH,Ad,Ee,Gh,CB,A6,A9,AE],[15,Apg,Aph,Api,0x4118e6d049b3a0427a6339680,0x49dc9e3ceaf6ded3bf2217e00,Apj,Apk,0x2362267a36b11d842d6fe480,AzM,0x10c5344a621b444c8dff73300,-0xb0ee9cbca3b60b9f0f2aff2d,Apl,0x9160c3c45276eb1c3073e00,0x27c07587ae8c8449b53faf400,0x22176b4b9fdf1cd2529ec8900,0x525c8c4bcf4098e2aeb541f00]⟩,⟨[Af1,AA,DX,EN,AP,Av,Ag,Ao,Aq,CH,AQ,A2,Da,Ee,Gh,CV,A5],[1,Ale,Alj,Alk,AsM,Ay4,Ay5,AlB,Ali,Ay6,Apd,Ay7,Ay8,AsN,All,Alm,Ay9]⟩,⟨[Af1,AA,DX,EN,Ag,Ax,Ao,Aq,CH,AB,AQ,Ad,Ak,Da,Ee,Gh,BF],[3,AlQ,AlC,AlD,0x4d65c2678eecff3fe4faa2c0,0xe48f8532768a52a9ad61ea0,AlR,AlE,0x2ffe05af82e16859e9b5df40,AzN,0x1a725291c271ab6ac9cb5540,0x28bb4ae4e9da509564a173e0,0x5c69ded066f7d545a11604c0,0x3c3e945187e63c8f1267db60,-0x2895449abcf4e2acb385ae49,AlF,AzO]⟩,⟨[Af1,AA,DX,EN,Az,Av,Ax,Ao,Aq,Bb,BH,Ae,Ad,Ak,Da,EW,DP],[3,AlQ,AlC,AlD,0xd2455d79a15d635f40b95490,0xd0fda1216a2ef94bda67f4a0,0x14877e452f3dd47466d878c0,AlR,AlE,AqA,AsZ,0xce0d2b8e23f51cc4a6e41b20,0x376f2940efe01c086243d5a0,AzJ,AqA,0x19a99a7b13d8dc576fd8f8c9,AlF]⟩,⟨[Af1,AA,DX,AP,Ao,Af,Aq,AB,A2,Be,Ae,La,E5,Gh,H7,B0,CC],[109,0x6c643b487ec9d45295bfea520,0xe91f25d92b980d3748d8d0d7,0x847c3b386a19876b46576d980,0xa33d3ba77300e86c063c9aee0,0x81f32964c805a9d3d2f3eae00,0x367799996bcb90daeb852db3c,0x407b4fdaaf8335b708d13180,0x1642142ede737071a3879b180,0x415f7130955313d8a8ee93f00,0xf5408366e902cac47b23dbb00,0x6005894ae751b0c55d29ffb39,0xa29dec398e732eaff2b1473a,0x913eeeee74c98247c963248a,0x1722b08f0315942af5b5714a00,0x8be7f1b879fa71d3dc6254400,0x27f9207dd9b54517f5d2f380]⟩,⟨[Af1,AA,DX,AP,An,Ag,AH,Ao,Aq,AB,Ap,Be,La,E5,Gh,H7,B0],[9,AzS,AzT,0x2038820bb48d9f070e89e5e00,0x33320db5ad6374db79beefc00,AzU,0x3299746fece4e4e11de2c500,AzV,AzW,As3,AzX,Aoy,0x6b237eee30e45fba5a6c2d65,AzY,AzZ,0x1a31a02097304a6818bba2a00,0x9c91277dcaa32e763889a500]⟩,⟨[Af1,AA,DX,AH,Ao,Af,Aq,AB,Bb,Ai,BH,Ae,La,E5,Gh,H7,B0],[387,0x180d6f35cfcdf603a5a23840e0,0x33bb059c14aece16b09af97f9,0x56ea4af16419ec0f6816394c6,0xf5090b7703f33e41945ec4524,0x7ed7c8488d66c501f81fa0c04,0xc1622d17521935f8d3788d204,0x669f61ef230565dd0c0df360,0xfc1c261fdcf21df9fdabb150,0x37de079371bfdc4073085d4b40,0x34af321f1594c3b1623088f0,0x559bc159555fa944fd14ee18b0,0x173d7904b581722b0b381abae0,0x2415d52731aa4b18122f43ea6,0x203b0783e30433a9789417856,0x67e5389e063b65f968e7ce5a84,0x3470aa62130c2c0bb172bd05ea]⟩,⟨[Af1,AA,DX,AP,Ao,Af,Aq,AB,A2,Be,Ae,La,E5,Gh,H7,B0,Cz],[133,0x8441ef16b230fc06d2e7d2c20,0x11c7382bb7ba6bdec8ee7ac9f,0x3d9bdeb7a5b45167a8d706a00,0xa15cf615d6b7f4f18b5dabce0,0x78be7876fcb20429bd8627300,0x4275c01dd8149237bf1595b5c,0x105606d5d2774b3671874680,0x1b28b3a2e0755eed4d6866580,0x4fc44f658e46d67466c9dc700,0x1858f0b34e583adee17ecbb900,0xa32d3aa5cd70bd2bbd7335231,0xc66c24ef54913daa10a4a46a,0xb13a004f958c3094a8398f3a,0x3154a501f669860ddb22a3e900,0x9ae55de7ab9e6bbcd8916f900,Aoz]⟩,⟨[Af1,AA,DX,AP,Ao,Af,Aq,AB,A2,Be,Ae,La,E5,Gh,H7,B0,CB],[7,Az0,Az1,0x4d4d7c0124977a990e723fe0,0x8d24f5306c68a8339c715fe0,0x6af055823b8c135575d6d540,Az2,0x29ced9304e80db9cfa25640,Az3,As4,0x13302cfea4eb12abbe39bb200,0x865804c9d2bf9f0d1994c15b,Az4,Az5,0x25ecf439a2f80b0ef9749d440,0x993afc8d17e188dbd8fdfac0,0x354c2b52779c5c1ff26e9a0]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AB,Be,AM,Ae,Am,La,E5,Gh,AZ,CV,PV],[85,0x5486877a4b62ac9e589801e20,0xb5cac8f6db895c8202c9f50f,0x4f120b6a13fefe92c463e7c00,0x19f5a6e67bf08c6898b9db7e0,0x2a797314ff828f7e17f4c5b1c,0x63437a7956287ba7e112ca80,0x42d197ff100136cebb299a00,0xa6c522e8d90096821a0a81e00,0x25c700d24450136a698b307200,0x22a52db24f9004d8b8c53d3a00,0x8f72c6da0aff85a959c15a701,0x7ecfb383c8551fb5d4bdea0a,0x7143dd8d5406d3faea8cb9da,0x252b287df3e08d442bd73980,Az6,0x17f609ebc2effa39c8696b8200]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AB,AM,Ae,Am,La,E5,Gh,AZ,BD,BF,PV],[35,0x22cdfb8cb5a119e6d92f884e0,0x4adb0774b4c017085b8055d9,0x3149a5941a73d7c5162042500,0xab071e66f44ee856c104b520,0x117d4d811dea775209dd42584,0x27b1afbf8816abed262ca680,0x491783ba2b5aace5226714600,0xfa9b0fe94369f15354a251400,0xf5982482ef03739d6cff32800,0x3fc573e01dcbef8dfb43b8b17,0x3437680916412b2cc102e7e6,0x2ea379584fc693856fa35b96,0x57a04bc66cb51e25fdc1e280,0x2168cbff88009b675d94cd00,AzP,0xb0adba48b4a8da25364ab7c00]⟩,⟨[Af1,AA,DX,AP,Ao,Aq,AM,Ae,La,E5,Gh,AK,AW,BD,BF,I1,GU],[1,Ale,Alj,0x19ef119d43a49d4289bacd80,AlB,Ali,Az7,Az8,0x6c15888cb3b802c38a915fd,Alk,All,0x62a98b4aa5011e7a509fde00,0x4f635f7f102d57da4c594d00,Amn,Alm,AsR,Az9]⟩,⟨[Af1,AA,DX,Ao,Af,Aq,AB,A2,Be,Ae,La,E5,Gh,A6,EJ,A9,Bi],[7,Az0,Az1,0xa121856f59434abf975ad9a0,AAa,Az2,Azo,Az3,As4,0xe3108eee9b46a08bf7f5cb00,0x3eb9aa93020583422bd0226b,Az4,Az5,As4,0x498f26f973ee0b2e0627f200,0xade78a869d62e192f5dab700,0x1bfbe03daf710c2160a6da100]⟩,⟨[Af1,AA,DX,Az,An,Ag,Ao,Aq,Bb,A2,Be,La,E5,Gh,A6,Dg,N7],[1,Ale,Alj,As3,0x55d97accfe2c7cf44e742980,AAb,AlB,Ali,Alm,AlN,AqE,-0x802771c22d64b64bd12e703,Alk,All,0x8455f23b25e906b3063b080,0x25dbee99d4081924495d4c00,0x43e1ab9ffa37c1b8c4304200]⟩,⟨[Af1,AA,DX,EN,AP,Au,Ao,Af,AB,Ap,Bb,Ai,Ae,Am,La,DM,DP],[59,AAc,AAd,AAe,AAf,Anc,AAg,AAh,AAi,AAj,Anc,As5,AAk,AAl,AAm,AAn,AAo]⟩,⟨[Af1,AA,DX,EN,AP,Au,Ao,Af,Aq,AB,Ap,Bb,Ai,Ae,Am,E0,U0],[59,AAc,AAd,AAe,AAf,Anc,AAg,AAh,AAn,AAi,AAj,Anc,As5,AAk,AAl,AAm,AAo]⟩,⟨[Ajq,AA,E5,DO,AP,An,Ag,A3,Ao,Af,Ar,AB,Ap,AO,DM,U1,Bm],[1,Ale,Alj,Alk,AoA,0x4ca33f6b62d5410664351e3c,AAp,As6,AAq,AqF,Ali,Alm,AlN,Amm,0x26aadcf06327f15e1a6d0e48,All,AAr]⟩,⟨[Ajq,Ao,Af,Ar,AB,AQ,A2,D2,Ac,Do,Gy,Os,XA,AK,A5,AI,AL],[1,0x13138fa4fbea896a79f11260,Atv,Ali,Alm,AoA,Amr,Ale,-0xdab5f3cb79997014be4d40c,AqH,Alj,Alk,All,0x39cd91a7f34d792704867400,Ams,Atw,Atw]⟩,⟨[Ajq,AP,An,Ao,Ar,AB,AQ,A2,D2,Ac,Do,Os,XA,AK,C6,A5,BT],[1,Atv,AlO,AlB,Ali,Alm,Amm,Amr,Ale,AqF,AqI,Alk,All,Anx,Alj,Ams,AlO]⟩,⟨[Ajq,AP,Ag,Ao,Ar,AB,AQ,A2,D2,Ac,Do,Os,XA,C6,A5,Ez,AU],[1,Atv,Anx,AlB,Ali,Alm,Amm,Amr,Ale,AqF,AqI,Alk,All,Alj,Ams,AlO,0x888579e47909379e99fd2a00]⟩,⟨[Ajq,AP,Ao,Af,Ar,AB,AQ,D2,Ac,Do,Os,XA,AK,C6,AN,Ci],[1,AAF,Apm,Anc,Ali,Alm,AoB,Ale,Apn,AqI,Alk,All,AqB,Alj,Amx,AlN]⟩,⟨[Ajq,AP,Ao,Af,Ar,AB,AQ,Ai,AM,D2,Do,Os,XA,C6,AW,Jh],[1,0xdab5f3cb79997014be4d40c,AAq,AqF,Ali,Alm,AAr,AAp,As6,Ale,AqI,Alk,All,Alj,0x68170a4ed9c7a665028b6f54,AlN]⟩,⟨[Ajq,E5,AP,Ao,Af,Ar,AB,D2,Do,Dk,At,Ge,ET,AK,AN,Ci],[1,Alj,AAF,Apm,Anc,Ali,Alm,Ale,AqH,AzQ,Alk,All,AoB,AqB,Amx,AlN]⟩,⟨[Af2,AA,E5,Av,Ag,Ar,AB,Ok,Ae,Da,AR,MD,YC,Ee,Gh,Es],[5,AmG,AmH,ABi,ABj,Amy,Al6,Any,ABk,Any,ABl,ABm,ABn,-0x3c96e191ebeda40427573acc364a57b73e6ba0eb,AmI,Any]⟩,⟨[Af2,AA,E5,Az,An,Ax,Ar,CH,Be,Ae,AR,MD,YC,Ee,Gh,Vi],[25,AmJ,Anz,0x12c008300b47191472d90dc650fd7383d5ff0da78,0x3440bdfb46cd38697251ae85d6f201e60c1fe908,ABo,AmK,0x4baae41555429412091861d276d0a0f33628100,ABo,0x2262699c60aeaba67872c3072aac631118d6c4938,AtM,AtN,0x98a848d67f440a8678037fec2bc02618f3fad1c,-0x7d030d9f81c20419856a6847c42cbbfd6c6adb6f,AmV,AmL]⟩,⟨[Af2,AA,E5,Az,Ar,CH,AaQ,Ae,Ad,MD,YC,Ee,Gh,D1,CC,Df],[4025,0x5dd428b26d1b0c6260e21a632f88255967c8a927e0,0x7eb9ad1df14eed9a2aa823955857f2d1177dfc93f,0x7e51079800158080210d049009f02f78c50678f6ad,0x2d09ad2271cf8b10806c878bc4e530a5cb6a8ea280,0x9202a5cd37ce3c9bb1afb5ec90fc0c42692845dc90,0x32cb7b9833ffd43d4f59b7dc0687d41f91b9bbb0,0xd6d637effb1da6664fa4ed010329a833d2c903bbb4,0x5b784e6d431ec682520bba8e00a4a3f9e083c4c6ec,0x59e1da7e468ebf338bc71d27a7290d36dda4a84ec,0x13f704697be1bf074388afefd375c9d83c1de416c,-0x4bfc11178f36c9bcdfc6d70115c4f56622d3766b60,0x7819cdb12f7ec82c01216974b7b881ba1e717c5c0,0x19b7a332f8ba93dab3a2414b8d4cf28e1f3566246,0xb95e7112740656f9ac41b5dc8bf43cf6867c363b,0xa2e11e624874e7d2f95d4208c7fca54605297b805c]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,CC,CI],[1,Alv,AlG,0x8730e433b687b3090b0b7b4bf9b956445882860,0x1169a04989f55c400016183c780ad703a5b92f50,AqK,AtN,Alq,Amt,AqL,Alf,Amb,AlH,Ama,AmW,Al6]⟩]
theorem AGf:WidePrice73.allOkay73 16 AGe=true:=by decide +kernel
@[reducible] def AGg:_L:=[⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,B0,CZ],[1,Alv,AlG,0x64b03db81b46ddf9982ad529658b7d22cf8ad20,AmM,0x38824c00f358356f3c8d54785cb1d156a7afd7c,Alq,ABv,ABw,AtR,Alf,Amb,AlH,ABx,AtS,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,Dd,C0,CI],[5,AmG,AmH,0x1ee93405505d8141ce83fa0da9ecc559517d7388,0xff8848437b12caca2318f32b48dc22770aaceb8,0x2d9259b26c53378fb65381abd96bfeee09dfbb6c,Amy,Any,0x1e549d6c98387363ff49d4886e4dbaf40920f730,Al6,AnA,AmI,AnB,0x7bd2acb59c261e38e42b570355a26ac49a7a34,0x9ba39d76ef9f599deb54f2ffcaca92851d0a88,0x14971463eda8b10ad5ee65b061f4f23c3d3cbb68]⟩,⟨[Af2,AA,E5,Az,Av,Ar,CH,Ok,Ae,Ad,Ak,MD,Ee,Gh,P6,DD],[1,Alv,AlG,0x1887ae22e7275e2b5489af2f3d9d09ff706e46b8,ABr,Alq,Al6,ABs,AmM,Apt,AqL,Alf,Amb,AlH,ABt,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ay,Ad,MD,Ee,Gh,P6,Dd,B9,CI],[5,AmG,AmH,0xbeba5f71fefe314e29f73c1a15545abd0834d5a,ABz,0x277df58bc6f6fe0f8b22302ddb801534d6bd521c,Amy,ABA,ABB,Al6,AnA,AmI,AnB,AtP,AtQ,AtO]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,Dd,B8],[1,Alv,AlG,0x278e5d7e5cb3abc29ac6c4f8b673a5baaf65c8e,AqK,0x5b71154684d0e46a167d5db8c0bf70ffdea06f4,Alq,0x2280a67b9b40d50f72e0a622942dd92188f7b40,0x395e9194dfc7e9460aac1ab3fc715e6603a19ec,AoC,Alf,Amb,AlH,0x3d66e78adb9f367540b737f3be235a0c83f6cac,ABC,ABC]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,Ay,Ad,MD,Ee,Gh,P6,Dd,C3,CI],[15,AtT,AtU,0x95a93196900a4d45f2b4bdf4963babec91c5498e,0xdf38de703bcaf1e73f1c97858433511cdc7a2e2c,0x22740808c367340345972fc09a136efe00370b2c,AtV,0x17e2fbb97d0a09f40d8ad279baa140ff6323ae268,0x11539225b5ba88210920a8896fc9f4c0a2ced2ec8,ABD,ABE,AtW,ABF,ABG,0x3a94d8e83bb781f787357e18036b6f78330771,0x42362f74a87b110e2701d90ff78790162e9c984c]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,CH,Ay,Ad,Ak,MD,Ee,Gh,P6,DF],[1,Alv,AlG,0x747149928f9247442bcac9814d82bedeb721f90,AmM,AmM,Alq,AqM,Apt,0x71e0dd95d3201eb547396f2c59232fbcab51768,AoC,Alf,Amb,AlH,Ama,AqN]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,Dd,C2,CI],[35,0xd0def66bcd090314e09326b4b9f2f7df82dba0a0,0x11a19fe08c6ceddb922da774800c3c7f09f25d05,0x5ec89920475a0ac945c17887cf0b22f93bbdee78,0xc4e919ba90e35dbacc0d5f46d2c71734e08d6968,0x102348a5e80ac45ec4c5b5cc706bcd74645c602d4,0x64420fe1d30e90d6d232270f11935842534ab380,0xc8f84aa40d23205b02a3e5d55c5c4978838f6504,0x7f32d3db1e8002b99e525ad72139548b7404fff0,ABq,-0x6299edfd87713a2bcad7e4279e2da053d600e7cd,0x10b5ad504dd7c2ce785db12d2d988eb5b88c7340,0x3ad7ae515cce750eb2455ef98bc90a02050e01c4,AtX,0x74bab61933b78336707fb63fd817ede3d5c7e6,0x5355a5390a02984a299798e6c27b7e69ad5102b8]⟩,⟨[Af2,AA,E5,Av,Ag,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,B0,CA],[1,Alv,AlG,AqK,AmM,Alq,0x1e648863021da6187d3b5f8acd907748b3b0bf8,0x3d7aafad78eb183d0051614bc30ec03ed8e8934,AtR,Alf,Amb,AlH,0x394ac972427c077e4b11f15bf785f833aeafd64,AtS,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,Cz,C0,CI],[25,AmJ,Anz,0xd96effcecb1ee1a1ec71e474031c54f66de55010,0x3c81ab98b60feaa64751066501636a167b32f178,0x10a8d9674de6bff4056ef138c49debc03a1a4d95c,AmK,0x8f8cc799c03da965942bed4f41f8c6c3cbaf914c,0xaafffe1b598035ace017ec42ace60772e5c7ec10,AmL,-0x466df322ce7572b190e359d327d772850692eeb7,AmV,0x2a07c5a7d493782f119f43d6d18f996f282e938c,0x173780620d4725aaaac82050a00e7404dcf6e9c,0x401d76cbde668fc8760ff6d05a139b222c62910,0x9c27ec29ad63d6329fb29bd55894850dac902b60]⟩,⟨[Af2,AA,E5,Az,Av,Ax,Ar,CH,Ok,Ae,Ak,MD,Ee,Gh,P6,DD],[1,Alv,AlG,0x15c779723c24721f5b541964848c8af8cc974240,0x81ca5dbd3abcf64fe0380b5ac37ca0d47950e70,Apt,Alq,Al6,Amt,AmM,AqL,Alf,Amb,AlH,Aoa,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ay,Ad,MD,Ee,Gh,P6,Cz,B9,CI],[5,AmG,AmH,0x13d863679eee1bbdb38cfe0e70151a272cfd8e7f,ABz,0x2dd4f37f5fc25e9698ad05381a7ff26453ebeca0,Amy,ABA,ABB,Al6,AnA,AmI,AnB,0x51264c2e0a2b39f3e08aa6e98ccb0f2ca8baed,ABH,0x211b17ba543d88871380ec87fbc3c80b174e4c26]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ay,Ad,MD,Ee,Gh,P6,DC,DB],[5,AmG,AmH,0xff8d371a666188844e231def032f0809bb39d74,ABu,0x4190d5860644a74cc592cb8ef9a1acf0d70bb8c,Amy,AtO,0x1eeae490f973896e7b84e7acba1dba410d0c0950,0x2c2b33cda32c8031f4fe70196a409e7ae275ee84,Al6,AnA,AmI,AnB,AtP,AtQ]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,Cz,B8],[11,0x41a528e00d3d58bd6b26eee857b2c2ee79957ba0,0x58a91553372b127c03a3bf16a127969c14c2bdd,0x2b06137a65a6355f75296b9c2ac5ae49057afec0,0x5f2a8d241755a0f6603a58c5b17b4fabc20a1468,0x410cab34d46727f89d1531030ac477aa7c7d55f4,0x1f827a05251334d5cd0872acf6e52a5dfceb9780,0x31eb896927d715b6c26e792810e9bd05f75ebd60,0xd3ded222cbeed2403e24b6b7283b927394aab84,0x4941b9026fba0f5517575760c2d26a434f78ceb0,0x4cda2132a66fe75b12a9adf40f512c0ddf44808,-0x1efd2d8a31e1c1d33fc031c34ef86596b0f8f865,0x54069ab862dde23a22c131cd3d0dc64ff7c9940,0x4469d623a417f8acbff1fd67ddc285a783ee1d04,AqO,ABI]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ay,Ad,MD,Ee,Gh,P6,Cz,C3,CI],[30,0xb30840eeafbe94ed52c745bf7ad0422d4b97ae40,0xf1cd22e2f38cbe0c6704663db7833da9acfbd72,0x7ed17459aaa4acdd12a38cb5a042f03830853910,0x4b3f0e051f99c88d98b9348b7326bb2b7d9cb0dc,0xfbc055386b5e2446fc0d56339fb2b4728fcbe57e,0x55ef7b53d97a33014674217aa159b95d6bf6e300,0x13796bc5b90dffa2c25964b220cc1a0832e52cdf4,0x1480de74caf2061f65e330f23558b585fbec8e222,0xd198b7a168d419e11ba037825851bdf749a38d0,-0x5483f0902af3566eaddd9efd6302896c6e49eb42,Amy,0x326fb9fc98b0f69ee1f251682eac51b8969e4aa8,ABG,ABH,0xb7244e8617512654ba5a5a71e70e09a846ae04b8]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,Cz,C2,CI],[65,0x183e7375a7cc79802335a6c7434c33a0cce734ee0,0x20be720ebba5b9bc589dedd85b847059a4c21a77,0xe4b91c9e8d4f71622e211bce2f2f880d4e4ebd50,0x16db0e6a39f5d1bc89f868c5ef52898cfea2b3178,0x204b8b3b26b7ebf7336f4e5afc859fe3843d0bffc,0xba318b35ac88c3d818a64889b2ed119fbf419680,0x1753ad3c2f3d3853b4e0bcf67ab86d196ab2ee02c,0xec39d296ef80050f93bd8421cffcc195452ddb50,0x1c62038886320e2bd1130784514b11b97ca37b18,-0xb71dde8db264909a78b58325013029c0444ad30f,0x1f0841de476c20a4041bb6c19dd22d9a9fe043c0,0x6d47684df57f6bad9437b061ba755bba9bac4c6c,AtX,0x10075db2f799a3f21d83fdb41684e6c88b18a44,0xd5a901a25acfe3f709d3b0b9a4e0eef03b825760]⟩,⟨[Af2,AA,E5,Ag,Ar,Ae,Ad,Ak,MD,Ee,Gh,P6,Cz,Bi,A6,AE],[1,Alv,AlG,0x3e79792532fef0922de521b7b2a958cac02ae78,Alq,0x1b8aafdfa186419753f518774e9bb921893a500,Amt,0x3a25dd30f800013ee94a3827d4ac7e6ba2c0750,Alf,Amb,AlH,Ama,AmW,0x10075db2f799a3f21d83fdb41684e6c88b18a440,0x117764a2c8bc577d6cf804a03206cfd49b784bc0,0x144785eaef60810eb906d671aa10f863fdc3757c]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ad,Ak,MD,Ee,Gh,P6,Dg,C0],[1,Alv,AlG,0xbbe07ea2b4e1f57396a875eb1a62f4c74991564,0x2b7071fd67e448db09ef832e7bdd926000246d8,0x38a70244456ad3685ee7cad7a1fc68d93702ce4,Alq,Al6,Amt,0x745e81fa3fc924e0ff2f9ce87b6ddddafe51718,Alf,Amb,AlH,Ama,0x6882ef4a1044d0fe491b2f02a193aff6862bd98,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ay,Ad,MD,Ee,Gh,P6,Dg,B9],[1,Alv,AlG,0x4765d143fd6b1cfdd490161d63d5c566b607198,ABJ,ABK,Alq,Al6,ABL,ABM,Alf,Amb,AlH,Ama,AoC,AmW]⟩,⟨[Af2,AA,E5,Az,Ag,Au,Ar,CH,Be,Ak,MD,Ee,Gh,P6,Dg,B8],[5,AmG,AmH,0x16ee559bb95630e30d442731cfce33d501a86958,0x2c29b3692fa0440d545dd1039042550a8b146ad8,0x1284c9e3339a20a2c1af7be79c00385f37238478,Amy,0x4e8c38abf8579940f8670bd46ff48ecd0ec9258,ABN,0x1d4b782c3b312b2ff52a5fa40b535e0586145bb8,Al6,AnA,AmI,AnB,0x27bafb391dd331a5d16d00156dbd1e4bf352cbb8,ABO]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,CH,Ay,Ad,MD,Ee,Gh,P6,Dg,C3],[1,Alv,AlG,0x530abf05d8935751728ac3dd852fa549c8574c0,ABJ,ABK,Alq,AqM,ABL,ABM,Alf,Amb,AlH,Ama,AoC,AqN]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ay,Ad,MD,Ee,Gh,D1,P6,Dg,C2],[4,ABP,0x203d7c1e429b4c8a2fde74083a9a0838c1bb2dc,0x1064d698c3f5bff50164afcf54ca355d4b37c010,0xc556c1da950621a016201a9d7a7d8d550874390,0xee6686039065ccbb72d032504d75454f5ffc7a8,0xb7543a4c7a9e4aad6319e1059c7b250b90fda00,0x273e8cbc07d0eb0fd3b9a8f5d2ffaadb933244d0,0x2a97146222aaa51d494004b08da7a34facbf7718,ABI,-0xa8a7be1c5e565bedd4ef2df607341215506fa14,0x1e8e09b769c50c723b2efad644bf30d742d4f00,0x2542f8d2bd4d8771f9889266d11f993d076708,ABQ,0x1d05455ce6e8fa3bae9eac0a7c362bb577eae120,0xdf91d4f06fd12cabd9336e68e6bd976e2c6a3]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,CB,C0,CI],[5,AmG,AmH,0x26c5537bd786ecaceaffba53a01c54a04c4bb555,0xd8d6724aba46e1585bcb67fa3e1961199a66bb4,0x39a9ec902892f083449bbd2b2cc8db5b3cf5aa80,Amy,Any,0x20bfbacc244531fb1bbead3b7ef9e709e0255a34,Al6,AnA,AmI,AnB,0x5cde0188351c96aaab2081428039d01373dba7,ABR,0x20aea741a9e869fe6436a12fb551cea97052aa7c]⟩,⟨[Af2,AA,E5,Az,Ar,AQ,Ay,Ae,Ad,MD,Ee,Gh,P6,CB,B9,CI],[15,AtT,AtU,0xee00a835e63235c52b68008c47cdf2fe3a08761c,AtV,0x9c83d458e9a93d58f2a78ec70c7f6ebb734f956c,0xa38a7e19b9800380f020bdf00625238eb9bd4910,0x1de067169ebcdddbef0701e6b9cf0a489c3a7658,0xa7e6839c501834309dc453c12aa7d5d670ae621c,ABD,ABE,AtW,ABF,0x1449930b828ace7cf822a9ba6332c3cb2a2ebb4,0x201c9adcd7aa37fb4ec5642632e1abb2a83a280,0x6cd3c41c61e9aa5fced3052751cb23e881b0cc38]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Ee,Gh,P6,CB,B8],[1,Alv,AlG,0x35877acd63b0be8d5859fbdf44df7f31922c6be,AmM,0x6ce879e94d8d3be783756258f2c640d47a18bb0,Alq,ABv,ABw,AtR,Alf,Amb,AlH,ABx,0x10c489920862e359b04a41e177b49e8ea9bb2a,0x271febaa139167d1460299b8c1fac74ce15f62]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ar,Ay,Ad,MD,Ee,Gh,P6,CB,C3,CI],[45,0x10c8c6166079ddf63fc2ae89f38386343f1638560,0x16ab3b4546d531d129a86995c9344dc7e8379c2b,0x25c4ee293cf95a4bea3e79d58ca2faed13045a64c,0x36ee157b76598471e7c3b3ce2ab957675b8707588,0x6db3160de300fc90de50644c0d3a2a297dd3bc08,0x80e738fdc6374c81e9ae3237f206960c21f25480,0x5456ef13a8b4deea43b62181ade37d5d23c83f7b8,0x3a51b464b9faf8ea28eccea68e5dbb71659b13498,0x13a6513721d3e26d1a9705343847a9cf2ee75538,-0x7ec5e8d8406d01a604cc6e7c1483ce22a56ee0e3,0x157bded4f65e8cc0519d085ea8566e575afdb8c0,0x4ba796fae50971ee52eb7a1c46027a94e1ed6ffc,0x3cdcb92287a06b76e867fd2f29984b617e8c31c,0x100e4d6e6bd51bfda762b2131970d5d9541d140,0x132696b8b1ef29c225b3db0de15946069dbee0ba8]⟩,⟨[Af2,AA,E5,Az,Av,Ag,Ax,Ar,CH,Ad,Ak,MD,Ee,Gh,P6,DF],[1,Alv,AlG,0x5e6fa40d377ae6e4621e1b2b84fec6a99869d54,0x67f0163cc7fa5919bfb155858c6951ec48dfff8,AmM,AtN,Alq,AqM,Amt,AoC,Alf,Amb,AlH,Ama,AqN]⟩,⟨[Af2,AA,E5,Az,Ag,Ax,Ar,Ad,Ak,MD,Ee,Gh,P6,CB,C2,CI],[50,ABp,0x193008f7a40953cbf565caa66dc8566c575a3bbe,0xa1c0dadf6a54be15b9f14a2aff1d5583450655e4,0x1194d002f18203cc1b5c9f5d2e3f7d802655c4d70,0x1aedc44e13209753631aa8ed942b0963dfcbc9098,0x8f39cd8bbfcbaa57756c37cc624034f109462500,AmX,0xb5b65339070003e49907ef7c789b0b105c996da0,0x15d53dcb7aeb6d5cc83605c83e8883c9c2565eb0,-0x8cdbe6459ceae56321c6b3a64faee50a0d25dd6e,ABP,0x540f8b4fa926f05e233e87ada31f32de505d2718,AtX,ABR,0xb50b8fd03f6034056db77706980a174bfe5e9070]⟩,⟨[Af2,AA,E5,Az,Au,CH,AB,AaQ,Ae,Ad,Ak,MD,YC,Ee,Ajy,DP],[3925,0x5b7f6284a6d13bc749ce2cd006996f277b775a3860,0x7b93abfefccdc320abfb6a408a9ee8038c92b51c3,0x276b89b6e2276825b4f4f0402b995599a0895d1bfa,ABS,ABS,0x47c2b9954cb72179b141c65795d083758d8e12be5,0xbc929ddacc94fb1d7026cacf4546bb5714de49b1,0x4ed7136dc44ed04b69e9e0805732ab334112ba37f4,0x5c74c61c6bb14ec5fc7fd94a77153a4a1e67e1d5c2,0x37027d6232258c79e6764cdf39364cc53768e026dc,0x4f4e872b7baef6cce428d969db1d543dfc9ab1964,0x1bcfb002d76419c2522032f497b07257e4dd0ef94,-0x1115b7086aa5e3f94b461e251443967e25635f1a4d,0x2beb39875a4ff3bbd181af1c2c20b03be958025880,0x751deebe462a89f4d959d2f5cb01d5f518eab0ec0]⟩,⟨[Af2,AA,E5,Av,Ag,Ar,AB,Ok,Ae,Da,AR,MD,YC,EW,DP,Es],[5,AmG,AmH,ABi,ABj,Amy,Al6,Any,ABk,Any,ABl,ABm,ABn,0x3c96e191ebeda40427573acc364a57b73e6ba0eb,AmI,Any]⟩,⟨[Af2,AA,E5,Ag,Ar,CH,AB,AQ,Ad,Ak,Da,MD,YC,EW,DP,Vi],[1375,ABT,ABU,0x3dae7dc4109a7ec9a5aadff80e58e5682185706ea8,ABV,0x1a4dce58a51b43e3ecfbd5381c8d13c6f0e9b16478,0x12d2063af636f0d83bae096d3eff8ec21ab399938,ABW,ABW,0x9a2208f7d1344436601245ad56d3b0287aabc1590,0x2026351702af8bddafde7661067389f32672f541e8,0x124754ce94a3f08db50ed88fe31e463b53dd6ee54,0x133f2d6726a0b369c30e0160485c5c47722703d94,0xf1864086afe585a565d168323c5e32a219ab528a9,ABX,0x12b47bfac50db31f3c6ed082ec7b13c0ab50d92b0]⟩,⟨[Af2,AA,E5,Ag,Ar,AQ,Be,Ae,Ad,Da,AR,MD,YC,EW,DP,D1],[25,AmJ,Anz,0xd5c2afc7899b72db0bebf51532b61d2e9440d0f0,AmK,0x103ee1970cff14002c43928cdf33bc934af84fac,0x24476212994ae52afdb47bb25434ee7f6a0ed060,0xb528e7ae3c0a79c06369ecb5604ab6e1cf246428,0x5921b47dda4d51a5179d33c3c3a96104ac9958bc,0x124db86a1a01ac3cf6d292c248205af8fbc91c58,0xc75a9b2d227954e30a419c31946724b49bc1b310,AoD,Ama,0x343c3fa3e806978eea0baa56f3bb04b239f59fcf,AmV,0x3a38a4c947c923a215e564c0a6c15f6f5b90fc8]⟩]
theorem AGh:WidePrice73.allOkay73 16 AGg=true:=by decide +kernel
@[reducible] def AGi:_L:=[⟨[Af2,AA,E5,AP,Ao,Af,Ar,AB,Ai,Ae,MD,YC,La,Gh,H7,B0,CC],[2725,0x3f86185f5b5b748234df09ea1b68e4d067a7a6fe60,0x55cb9e8b86bfc56ebbe2ba46e5f26661098b5b7f3,0x5eba2ecfdf96d031ab44b44141199faff68135164a,AB8,AB8,0x1e7dce424054dbc39e7f89e102eaab4550796ee080,0x1f2e2967f6be7301efa2060d45b6e9296cc10658c,0x7a3de1f8edb48240802d68157e2dd942bb7381bab8,0x1c45fd7df0f4553e09e2800e700adcd4fb88f9f480,0x3eea50c99c49bd0bb153a79c06237903311795d7c,0xb7409b37e682f7858a45c160edd87e40cde9cafc,0x33409c59b76d0a1ad01d498b5926430ce5cede0028,0x514f7b5b56379f5efbfec502b271c8b8d69927ac0,0xd9ff2c27e6d54559d3364475721c7b304ddf90b844,0x66400e68a5cc97b0957db298f8aaa9e27e3f7974d4,0x1598188a91f9bcc10d2afed267a50bdee89a96176]⟩,⟨[Af2,AA,E5,AP,An,Ag,Ar,AB,Ok,AM,MD,La,Gh,P6,H7,B0],[1,Alv,AlG,AoE,ABZ,Apv,Alq,Alf,ABY,Al3,Alf,0x548d04c737f03ebf85ecf8439bb54ea9399064d,AlH,AB0,0x16f7ce041ec22f955f633035a427cde1e32654b0,Ane]⟩,⟨[Af2,AA,E5,AH,Ar,AB,Bb,Ai,AaQ,Ae,MD,YC,La,Gh,H7,B0],[54825,0x4fe0d6b87e79500242c6d8a686939b06a59214c69e0,0x6be23e68b219f36b18967e7dd938962b0c25fce34f,0xcf889d033ca1acac88e47ca369e6858fd9d974ece0,0x2657714e512ffd71b9a7204feead402c26838f17a80,0x1d45ebfa34e67e908109672c4e644d8cbfc80fb5d0,0x152f9fe9c4743bc0750f32753087a2a1a6d0e1a440,0xa47a330e07a2b0eaa1a63c052abf75e93a0ddf43338,0xe5a1a6e063637de507b98b63af942c3c218aa6798,0xa1d43f10cf142972930455b684ae81950533c30eab8,0x4155d05bfed37110ea0aec847a0f8149380680426c,0x1c2e0ad20d29f0dafd80773fb5c8373074dc704e6c,0x2fa5264914d270c4c536f24be153ca6422bbdb1705d,0x663e837b832aa3d9ef1300d5272355cb115ed2e9c0,0xdb1ba9e5318d4deddb7be97210ce00d01857a8fc570,0x6e3751f1e6ea48d4f1666e4cb1eb3d7d19625b8b4d8]⟩,⟨[Af2,AA,E5,AH,Ao,Af,Ar,Be,AaQ,Ae,MD,YC,La,Gh,H7,B0,Cz],[1422,0x212620d29823e32cbded4bea0dbd5c40c9657c1040,0x2cc561dc057ea8c9e5796a216d60e66ad1076e082,0x1be9225e4a9063a1e7f6312b580feddcb69445c86,AB9,AB9,0xfe9576f53446d0b3c71e6ffb4acd01f18fd833b00,0x154d4cd10d0d50538618ce598ac72690466ce6fa30,0x278c5cf24e2918f327eadf873933d89c89aa4d0,0x3db7535b6d97c8cbc0744ea88437c8fddaf4f192e0,0x20aedee059413004823b11d74603fe283ae9019a8,0x62001862327af2c9248cba30f898ad0f4ecad1a8,0x1bba26248e8a9e7efaaab79e00535e47d432eafb0f,0x2a6e3e7e336122c8a12fbd548c778052ed4eb3480,0x8c2232279cb984462318b812cce2a5ea4a65fd78a4,0xb7c2887b8f81d1984b0d0c9f13356e1d135af7dba,0x132c1da7d2bf31f31d860e6ddff0f6b7ad1c57e70]⟩,⟨[Af2,AA,E5,AH,Ao,Af,Ar,AB,Be,Ae,MD,YC,La,Gh,H7,B0,CB],[1925,0x2cdfe6f1290cefa97c3f9d50d3f33341051d2f8260,0x3c9b9593e2b671a2c67cefa0782a0ff4b2311fc13,0x428f82e53591e3272e8b03d53f3b797befa4b502a,ACa,ACa,0x158a31698458211e2728c6643cc6a7f63fe50c9080,0x62dda76fa23e6efb41539d5e01c5128807d62ab8,0x1cc8e55b7f3707f7b3b624408f3a8d30982d3477e8,0x546a0b77b30f1152515d58fe0c212112c112b0d438,0x2c71db20096a1bdba2d8740decd9a556ce2119ffc,0x8174191965c634b9ee989dbe99ed7c6ad7eb9d7c,0x24f830a73339a9d8f687ae10589cfbe7ce7a77cf8e,0x397083c40b95ada5bdc2110b4cbc6a90aa62cc2c0,0xad3103ed636d2f7612bc5e10e97f30c64d9c9dfe54,0x15803ed8ccf13d426c8e267257ad81b6e80a08fb16,0x172da11d52d14c1bc6d66209fb2e15fa7d9138960]⟩,⟨[Af2,AA,E5,AP,Ar,AM,Ae,Am,MD,YC,La,Gh,AW,BD,Aau,PV],[25,AmJ,Anz,ACc,AmK,AtM,0x261766284138b75109c44c5046e88849926a6b6f0,0x28049000e2ad45d066d0c53fa9eedba6710d5b840,AtZ,ACd,0xcb36ea5dc52b614f3ce07a0da5633c36c84f6701,AmV,0x1eeaf85acd6ff08a15cd577a5bc0b2bd2f6640858,ACe,AmL,0x23b83dacd778b4fdb16d0b32e8c5152c110d64888]⟩,⟨[Af2,AA,E5,An,Ar,Ai,Be,Ae,MD,YC,La,Gh,AK,MH,Aau,I1],[25,AmJ,Anz,ACc,AmK,0xe300ac3fffc7bc361b4925776471e2d9a278300,ACe,0xb560f184a3301bf5035fb3418852912e2d7bff08,AtZ,ACd,0x2b24aa5a3a764a0da19d650efda7cd9d0419f8f1,AmV,0x167504bbebd124bf042a970f6d3998bc4f92b4830,AtM,AmL,0x44c52540b3490d2b563ba0cc129c67a5ffff6fb8]⟩,⟨[Af2,AA,E5,An,Ag,Ar,AB,Be,MD,La,Gh,A6,P6,Dg,N7],[1,Alv,AlG,At0,AqP,Alq,Alf,AoF,Alf,AtY,AlH,AoF,Ama,Al3,AoE]⟩,⟨[AjB,AA,Pd,AP,Ag,AH,As,AB,Ai,Ajy,Vn,MD,YC,ME,Gj,GI],[13275,ACv,ACw,ACx,ACy,ACz,ACA,ACB,ACC,ACD,Aq4,ACE,ACF,0x1ac668da83df926ecbc2ec5ae3e0e3a71849f77a7d,ACG,0x1e7d8ade9f6b2b3c3e073545f2d570b06c6fdb9aa78]⟩,⟨[AjB,Ao,Af,As,AB,AQ,Ok,AjD,Ah,Ac,MD,AjH,AjI,XA,AK,P6,AL],[1,ACV,ACV,Alq,Alf,0xeb86c74478e298defbc116af94507311cf063d0,Amt,Alv,0x287f9d809b974035d3fd0099ae6234287af9d98,-0x511124488f331a8bdf26b74e46b9a77c01f74f4,Alf,At9,AlG,AlH,0x8e6d597913bb004c78ecd7885132399f55d08f8,Aoa,0x90104bc7a139789dd54c2a9e94863c2de6a1088]⟩,⟨[AjB,AP,As,AB,AQ,Ok,Al,AjD,Ac,MD,AjH,AjI,XA,AK,P6,BT],[1,Al3,Alq,Alf,0x44e5083709356844cd1fc33f766a972f72b1b88,0x2272841b849ab422668fe19fbb354b97b958dc4,Apu,Alv,ACW,Alf,At9,AlG,AlH,Apv,0x3d58c52ac4f9158834667370e52acc82b457f30,Al3]⟩,⟨[AjZ,A5,Bm,Ah,Bb,AK,AA,Be,Aj0,Xw,A3,A2,O6,Nc,UA,MJ],[1,0x4b813cd0233237332f00,ADY,0xf3f08b18cec1231e73c0,Aln,ADY,Ak9,Aln,0x679dee3e0c19b3d15c0,AoJ,ApF,0x54c0ebee47cb0c4c9500,Ak6,Ak7,Ak8,0xcc04c02f0a9532b0a44e]⟩,⟨[AjZ,Be,An,PC,A5,Ah,Bm,Bb,AK,Aj1,A3,A2,O6,Nc,UA,Aj2],[2,Ari,ADZ,ApG,AD0,AD1,ApH,Ari,AD2,AD3,AD4,AD5,AoK,AoL,AoM,AuU]⟩,⟨[AjZ,A3,PC,Bb,AK,Ah,Ll,Be,TP,Aet,AM,A2,O6,Nc,UA,AeI],[19,0x9aec65165b67c69191fde,ADT,AD6,0xb752cb88843b0fff8bdf4,0x12eaf07b54447b36055a86,0x95a7af49aa16cb416da9d,AD6,0xba97c4e07ced01b906a64,0xde64d0a606ad460bf87c,0xa360f2e2b801ef1ea87ee,ADU,ADV,ADW,ADX,0x550a9d933dc7153a2606]⟩,⟨[AjZ,Ah,Ba,Au,AK,Bm,Bb,A3,Ln,AP,AM,A2,O6,Nc,UA,AeI],[1,AD7,Amu,ApI,AD8,AD9,ApI,AEa,-0xbc3c8213a17bf96c5089,AEb,Al4,Alz,Ak6,Ak7,Ak8,AoJ]⟩,⟨[AjZ,Ah,Bb,Au,AK,Bj,Bm,A3,Lp,AP,AM,A2,O6,Nc,UA,AeI],[3,0x37db29b375dd1fbfe7b81,AEc,AEc,0x16e122a545f7888df9eff,Ak9,0x1d764781c2e20dbee61a4,0xe145bb50086327219b14,-0x22b2460e8c392743b3ef8,0x89cd3f23241cf2dc6cea,AmP,AlI,Ald,Alb,Alc,AEd]⟩,⟨[AjZ,Ah,Bb,Au,AK,OH,Bm,A3,OG,AP,AM,A2,O6,Nc,UA,AeI],[1,AD7,ApI,ApI,AD8,Ak9,AD9,AEa,0xb2ab5cc1809a81629de6,AEb,Al4,Alz,Ak6,Ak7,Ak8,AoJ]⟩,⟨[AjZ,Be,An,PC,A5,Ah,Bm,Bb,AK,Aj2,A3,A2,O6,Nc,UA,Aj6],[2,Ari,ADZ,ApG,AD0,AD1,ApH,Ari,AD2,AuU,AD4,AD5,AoK,AoL,AoM,AD3]⟩,⟨[AjZ,A5,PC,Ah,EB,AM,Bb,Bm,AK,Aj2,Aj8,A3,Au,O6,Nc,UA],[22,0x2a270c43d7394524a9f10,0xd279350ed36050d55a02,0x1776d11c6773f385c12011,0x249468b3865cf16fb976,0x11dfda6f70d9ba0a178588,AEn,0x56a472f4c0c9d3fd75625,0xc9f7c8c43f82ef3464cef,0x25f693acaf1cdfe327b73,0x9c45277c95c5446363b8,0x45ea2ab00d26c60cda9d0,AEn,0x123987edd604543e62d58,0x4ba08aea1ca621b3c6a4,0xb0a3ff0cc98226a55500]⟩,⟨[AjZ,Be,An,PC,A5,Ah,Bm,Bb,AK,Aj2,A3,A2,O6,Nc,UA,Aj9],[2,AuV,0x192607fb6c5fe5fccf812,ApG,AuW,0x2b111560d008176236389,ApH,AuV,0x8a6c1e4f9b11695bcb77,AuU,0x1d07952d6a94dc1cf6ae8,0xa981d7dc8f9618992a00,AoK,AoL,AoM,0xc65a5a5c8777ad3dae8]⟩,⟨[AjZ,Ah,Bm,CV,A3,AK,Bb,AA,Az,AB,Au,O6,Nc,UA,AM,MJ],[9,0x7ac504e06053170cb1183,0x5862d68548a6293cb24ec,0x49fd78f124c6a8cb300,0x22b954d683d66a31aa33c,0x716fe029d32ae1dcf3dfd,0x2e6ce991a1d2f64cd345,AEo,0x12f5fc636a7edaa9b1a42,0x48d03e1c7ab400475bb,0x458c1f5cfd510b0c5245,AEp,AEq,AEr,0x66e1f7a31c8aa967d7000,0x6480642cd856e8c778d16]⟩,⟨[AjZ,Ab,PC,A3,Ah,Bb,Ll,A6,An,Xw,Ai,A2,O6,Nc,UA,Aj2],[1,-0xa35d88f629033cd09600,Ak9,ApF,0x19dbeba2e4dc96fbf9780,Aln,ApH,-0x62d87aaf14f67351c00,0x1539c5e2afe1099424780,AoJ,Al4,Alz,Ak6,Ak7,Ak8,0xa35450319e46b1640e00]⟩,⟨[AjZ,AM,Ln,Ba,A3,Bm,Ah,Be,Ag,EB,Ai,A5,O6,Nc,UA,Bb],[2,AEs,-0xfc808bad6e4d26921402,AEt,AEu,AEv,0x1f02eb5db33d8aea7a0e9,AoN,AEw,AoJ,AEx,AEy,AoK,AoL,AoM,AoN]⟩,⟨[AjZ,AP,Bj,A3,Ah,Bm,Bb,AM,Be,EB,Ai,A5,O6,Nc,UA,Lp],[6,0x70e460266119b99c40af,ApG,0x4e01c887a1e1feea2ca20,0x6417081b7fca3c593236a,0x2f4d43b819d418572efb0,AEz,0xdbb151ec909637c29808,AEz,AEd,0x37efa35b8579b4318bfdb,0x3814b81f309e52da4e28,0x4f86ae3c6012e3f8f518,0x14a025e2c1fec35f9344,0x302cb9ec36f4f3445d00,-0x2e25f5864092483a2d6c0]⟩,⟨[AjZ,AP,Bb,A3,Ah,OH,Bm,AM,Be,EB,Ai,A5,O6,Nc,UA,OG],[2,AEw,AoN,AEu,0x215d02b3d543697310bce,ApG,AEv,AEs,AoN,AoJ,AEx,AEy,AoK,AoL,AoM,0xe95e41092c8a367eaebc]⟩,⟨[AjZ,AG,BV,An,Af,Au,AA,Ao,Az,Av,AB,Be,A2,O6,Nc,UA,MJ],[3,0xa71b359d9d8550880e9,0x1ad9daab4c6bf87cc5e00,Aoc,Amp,Aod,Alg,Amp,Amo,Aoe,AlA,Al4,AlI,Ald,Alb,Alc,Arj]⟩,⟨[AjZ,Af,KM,Av,Az,An,AA,Ao,Be,BV,AB,Ap,Ay,O6,Nc,Ws,MJ],[1,AmZ,ApK,AuZ,Aog,Arn,Ak9,AmZ,ApL,ApL,Aln,Alz,Au0,Ak6,Ak7,Ak8,Aro]⟩,⟨[AjZ,AT,Bb,Ah,Be,LS,BJ,A2,Az,Ai,An,O6,Nc,Np,AA,OU],[1,ApF,Aln,AEB,Aln,AEC,AED,Alz,AEE,AuW,AEF,Ak6,Ak7,Ak8,Ak9,Au1]⟩,⟨[AjZ,AT,Bb,Ah,Be,LS,BJ,Ai,Az,An,A2,O6,Nc,Ws,AA,OZ],[1,ApF,Aln,AEB,Aln,AEC,AED,AuW,AEE,AEF,Alz,Ak6,Ak7,Ak8,Ak9,Au1]⟩,⟨[AjZ,Af,Ac,An,Co,AA,Ao,Ah,AB,Az,A2,P9,O7,W1,Abg,AO,MJ],[3,AlY,ApM,Ark,Au2,Alg,AlY,Aof,AlA,Arl,AlI,0x13e400c78759629d87e74,Alb,Alc,Ald,AmP,Arm]⟩,⟨[AjZ,Af,Ac,An,Co,AA,Ao,Ah,AB,Az,A2,Yd,Qc,MJ,Abj,AO,Yb],[3,AlY,ApM,Ark,Au2,Alg,AlY,Aof,AlA,Arl,AlI,Alc,0x15bb350a544a03a252f5e,Arm,Alb,AmP,Ald]⟩,⟨[AjZ,Af,Ac,An,AcS,AA,Ao,Ah,AB,Az,A2,MJ,Co,Abj,Abg,AO,Z9],[3,AlY,ApM,Ark,0x133eff9871496c828b4d2,Alg,AlY,Aof,AlA,Arl,AlI,Arm,Au2,Alb,Ald,AmP,Alc]⟩]
theorem AGj:WidePrice73.allOkay73 16 AGi=true:=by decide +kernel
@[reducible] def AGk:_L:=[⟨[AjZ,Af,Ac,An,Co,Ah,Ao,Az,PC,AB,A1,A2,UN,AF,Abj,Abg,Ob],[3,AlY,ApM,0x125a130cbbc47d701acdc,0x7a5680f1e3784092cfae,0xda14828780dbcfe4ab38,AlY,0x202a2246db9be358e9d48,Alg,AlA,Al7,AlI,Alc,0xd9092c57dcd2c07bc7a4,Alb,Ald,0x6f4699ca161336b36d0b]⟩,⟨[AjZ,Aj,Av,A2,Be,Ah,Af,AA,Ao,Au,MJ,BN,AB,Ar,Nc,Xl,KS],[3,0x2db5d6475c36a7c9f12c0,AEH,AlI,Al4,Amo,Aoh,Alg,Aoh,0x196587af806b56319afc0,0x2e9003d3e679dda89d9ea,-0x23fe38b992108071f61c0,AlA,Ald,Alb,Alc,AEI]⟩,⟨[AjZ,Ah,BN,AdW,Au,Af,AA,Ao,AB,MJ,Av,Be,A2,O6,Nc,Nx,KV],[3,Amo,-0x51b40f00ee47283be7480,0x5b6bac8eb86d4f93e2580,0x471b5df6dca1fdfb8c280,Aoh,Alg,Aoh,AlA,0x89fbb0629ee72d3c7ff6a,AEH,Al4,AlI,Ald,Alb,Alc,AEI]⟩,⟨[AjZ,Ab,Af,AB,AN,An,KV,AA,Ao,A6,MJ,BN,A2,O6,Nc,Nx,Ah],[1,-0xd9cb56e5030806c61200,AmZ,Aln,Al4,0x1248bc1c8b490fea60780,ApK,Ak9,AmZ,ApN,Aro,ApN,Alz,Ak6,Ak7,Ak8,Aog]⟩,⟨[AjZ,AB,Af,AZ,Az,An,AA,Ao,KV,BD,MJ,BN,Av,O6,Nc,Nx,Ai],[1,Aln,AmZ,Alz,Aog,Arn,Ak9,AmZ,ApK,ApL,Aro,ApN,0xa198e370a858fdd82280,Ak6,Ak7,Ak8,Aob]⟩,⟨[AjZ,Ao,BN,Af,Az,An,AA,Av,AB,MJ,Be,Ap,Ay,Ar,O7,Ni,KY],[1,AmZ,ApN,AmZ,Aog,Arn,Ak9,AuZ,Aln,Aro,ApL,Alz,Au0,Ak6,Ak7,Ak8,ApK]⟩,⟨[AjZ,CX,BN,Aki,Ab2,Be,AA,Ao,A2,MJ,AB,Af,Av,O6,As,NI,K1],[9,0x25f7ed4b4d748c7683700,-0x45c2006982640b3794d00,0xc1581bec97e68a8f5bb80,0xaf5a2c9948716d7c21080,AmP,AEo,0x59b3ff1519b753f920e00,0x533d280f495f7de49600,0x3f3eb7f54bd2acbd3dd3e,0x3799c5027bcaa0ddfc00,0xdc4247e7ece3b0c1a000,0x285753b327ca3e1e2280,AEp,AEq,AEr,0xdb54dfc8d2824a7b2dbb]⟩,⟨[AjZ,Akp,PC,AK,L3,Ab1,Ll,An,BF,BP,AN,BN,Ar,Nc,Np,K4],[1,AoP,Ak9,AmB,0x23548e048136b1f233380,0x1b705be181d00d8fdcd80,0x2039830369034f236b08f,AEK,Aln,0xa3e5356fa8407dcdd400,AoQ,0x20a9346a5af4e7d730800,Ak6,Ak7,Ak8,-0x53650abc442a78409edd]⟩,⟨[AjZ,PC,PA,L3,Ab1,BN,BP,Ll,AK,BF,AdB,AN,Ar,Nc,Np,K4],[1,Ak9,AoP,0x266b51d9f9de658cc1380,0x1e871fb6fa77c12a6ad80,0x29ed7feac4ec02a6da800,0xd55172c732bbb776b400,0x26670aae5a52b6588708f,AmB,Aln,AEK,AoQ,Ak6,Ak7,Ak8,-0x787638bdec06e37f46dd]⟩,⟨[AjZ,Uv,PA,MJ,BN,An,AA,Be,BF,AP,Ay,Ar,Nc,Np,Ab1,K4],[1,0x38f9be22837da505e2f80,AoP,0x2827999091d9c3f44abce,-0x185089b82888bd2eb2780,AEL,Ak9,AmB,Aln,0x1b674d8da13070c940780,0x44e94c4408596af42a080,Ak6,Ak7,Ak8,0x2c995618287c767c40100,0x9081edcdc9cc1bd6ed03]⟩,⟨[AjZ,PC,Ab1,AK,BN,BP,Ll,AU,BF,L3,AN,Bb,Ar,Nc,Np,K4],[3,Alg,0x44c9720898dff9ebedc80,ApJ,0x3f312240676bf620bb000,ApO,0x459d45d261e98fe2ef9ad,0x26e937ce256f8c021980,Apz,0x62427246b351b1f914a80,AEM,Arr,Ald,Alb,Alc,-0x9d6882e308a2ba5fa097]⟩,⟨[AjZ,Ab1,Ov,L3,BN,AI,AK,Ll,AN,BP,Bb,PC,Ar,Nc,Np,K4],[3,0x3cb1b8ce38da3f75b4880,AlI,0x5da29ab7a105476c61a80,0x2a61d83c951416a795800,0xcbde7d091b3c4dd89c00,ApJ,0x356dd35da1de1af67d1ad,AmP,Au3,AlA,Alg,Ald,Alb,Alc,-0x65ea682e2d0dbbc73c97]⟩,⟨[AjZ,L3,Ov,Ah,AU,Ll,Ag,BP,AN,BN,AkA,Ar,Nc,Np,PC,K4],[3,0x2341f4c982a8ceaa97a00,AlI,0x3749e218a5b4c5273c080,0x72a4f0ea5672303294680,0x2a9e25f27b9326598c1ad,0x17726a40161fe326a5a00,AlY,AmP,0x1c7b66fbf6216e7016800,AlA,Ald,Alb,Alc,Alg,AEN]⟩,⟨[AjZ,Av,PC,AdB,BN,Ll,Ah,BF,Bb,AN,IZ,Ar,Nc,Np,BP,K4],[1,AEO,Ak9,AEP,AEQ,AER,AES,AmO,Amz,Aoi,AoQ,Ak6,Ak7,Ak8,AET,-0xfdda37282e323e3cf75d]⟩,⟨[AjZ,Uv,AkE,PC,An,IZ,BN,Ll,AK,Az,Bb,Ar,Nc,Np,AN,K4],[1,Au3,Alz,Ak9,AlY,AEJ,Aln,AEW,AmB,0x1aa19c98430683e29cf80,Aln,Ak6,Ak7,Ak8,Aob,0x14fe4656a617b07a6c23]⟩,⟨[AjZ,Av,PC,AdB,Bl,Bb,BN,Ll,BF,Un,AO,Ar,Nc,Np,Ah,K4],[3,0x2c3b0324b4e38d7d6c000,Alg,0x7d65e2fa530f2e8b6f400,0x2523b56434798512b0600,Arr,0x2e47a45b41b8b4eb8600,0xb1f900bc119a07a1af5ad,Apz,0x429cb5a24eeb3d1fd7400,AEM,Ald,Alb,Alc,0x7af74f7d70b835cb4da80,-0x293000ecc54df748d5d97]⟩,⟨[AjZ,Bb,AkQ,K4,PC,Ai,An,BF,Ll,Uv,AW,Ar,Nc,Np,Un,BN],[1,Amz,0x103aa191ad41b9374ef80,AEX,Ak9,AmB,Au4,AmO,AEY,ApO,Au5,Ak6,Ak7,Ak8,AEZ,AoH]⟩,⟨[AjZ,Bb,Uv,K4,Az,BN,XZ,Ai,BF,Ll,AW,Ar,Nc,Np,An,PC],[1,Amz,ApO,AEX,AEZ,AoH,AoQ,AmB,AmO,AEY,Au5,Ak6,Ak7,Ak8,Au4,Ak9]⟩,⟨[AjZ,Cr,BN,L3,C9,Ah,PC,Ll,AK,A5,A2,Ar,Nc,Np,Ab1,K4],[1,Alx,AE0,0x2c2780290e4969eedf180,0x7a4936cca22cac8e8e00,Aly,Ak9,AE1,0x10abf64b5e65f265c9980,AlP,Alw,Ak6,Ak7,Ak8,0x1c9eba9944bffac39fd80,AlK]⟩,⟨[AjZ,Cr,Ah,Az,An,BN,Ll,PC,IZ,A5,A2,Ar,Nc,Np,CI,K4],[1,Alx,AmB,0x1b7b89ddafe3778915800,0x2799b091bcce52c084380,AE2,AE3,Ak9,AE4,AlP,Alw,Ak6,Ak7,Ak8,ApB,AlK]⟩,⟨[AjZ,JM,Ah,AK,AkT,IZ,BN,Ll,BC,PC,A5,A2,Ar,Nc,Np,K4],[31,AE5,AE6,AE7,AE8,AE9,AFa,AFb,AFc,0x1289384f1fb4d892ca1bd,AFd,AFe,AFf,AFg,AFh,-0x11c49523217222ce883a43]⟩,⟨[AjZ,BC,BN,AK,Az,Ll,F3,AkU,An,A5,A2,Ar,Nc,Np,PC,K4],[3,0x1ebd96407a4e8e8396e00,-0x2422f44842d201380600,ApJ,0xf0dd42ed95b11d39da80,0x131cd816cf229c927c5ad,0x20ffc584fe7bae9717400,AlA,0x40640b8d90bef654c9400,Al7,Amc,Ald,Alb,Alc,Alg,AEN]⟩,⟨[AjZ,JN,AK,BC,BN,PC,Ll,An,GD,A5,A2,Ar,Nc,Np,IZ,K4],[1,Alx,0x21f6c4359d0a2b60dfa00,0xf5c9384d33b68ba7d480,AE0,Ak9,AE1,0x1ccaeca43b0e013461d00,0x3db8b4d3246fd7062e80,AlP,Alw,Ak6,Ak7,Ak8,0xf88c58fc9896f2b3f400,AlK]⟩,⟨[AjZ,Cr,Ah,Ab,BN,Ll,An,PC,IZ,Ai,A2,Ar,Nc,Np,A6,K4],[1,Alx,0x35ba4dfb43d504f860b80,-0x26143ae7c188a1c970a00,AE2,AE3,0x43153a6f6cb1ca4999b80,Ak9,AE4,Al4,Alz,Ak6,Ak7,Ak8,ApB,AlK]⟩,⟨[AjZ,Cs,BN,GD,AP,MJ,AA,Uv,AK,A5,A2,Ar,Nc,Np,An,K4],[1,Alx,-0x5f5f7bd93fdd421bda00,AoI,0x849620e2ea135245e80,0x372759b68c3f1da610ce,Ak9,0x1f118b1f9312de567e800,0x2222f640935831d1a1980,AlP,Alw,Ak6,Ak7,Ak8,0x1d2350ba27aa0e15e5c00,0x47c4c818beae0522e723]⟩,⟨[AjZ,Cq,Av,Az,BN,BP,Ll,DZ,PC,A5,A2,Ar,Nc,Np,Ah,K4],[3,AlA,AnI,AnJ,AnK,AnL,AnM,Anj,Alg,Al7,Amc,Ald,Alb,Alc,AnN,AFi]⟩,⟨[AjZ,Cq,Az,PC,DZ,BN,Ll,Av,BP,A5,A2,Ar,Nc,Np,Ah,K4],[3,AlA,AnJ,Alg,Anj,AnK,AnM,AnI,AnL,Al7,Amc,Ald,Alb,Alc,AnN,AFi]⟩,⟨[AjZ,Bb,PC,Az,Ah,BN,Ll,An,BF,AS,Be,BP,O6,Nc,Xc,OZ],[3,Arr,Alg,AFj,AFk,AFl,AFm,AFn,Apz,AFo,Aoi,AFp,Ald,Alb,Alc,AFq]⟩,⟨[AjZ,Cr,BN,An,BC,Az,Av,Ll,PC,A5,A2,O6,Nc,Xc,AS,OZ],[1,Alx,Au6,AFr,Au7,AFs,AFt,AoR,Ak9,AlP,Alw,Ak6,Ak7,Ak8,AFu,AoS]⟩,⟨[AjZ,Cs,An,PC,Bl,AS,Ll,Ah,A5,BP,A2,O6,Nc,Xc,BN,OZ],[1,Alx,AFv,Ak9,AFw,AFx,AoR,AFy,AlP,AFz,Alw,Ak6,Ak7,Ak8,AFA,AoS]⟩,⟨[AjZ,Cq,Av,Az,BN,BP,Ll,DZ,PC,A5,A2,O6,Nc,Xc,Ah,OZ],[3,AlA,AnI,AnJ,AnK,AnL,AnM,Anj,Alg,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Cq,Av,PC,DZ,Az,Ll,BN,BP,A5,A2,O6,Nc,Xc,Ah,OZ],[3,AlA,AnI,Alg,Anj,AnJ,AnM,AnK,AnL,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩]
theorem AGl:WidePrice73.allOkay73 16 AGk=true:=by decide +kernel
@[reducible] def AGm:_L:=[⟨[AjZ,Bb,PC,Az,Ah,BN,Ll,An,BF,AS,Be,BP,O6,Nc,Ws,O2],[3,Arr,Alg,AFj,AFk,AFl,AFm,AFn,Apz,AFo,Aoi,AFp,Ald,Alb,Alc,AFq]⟩,⟨[AjZ,Cr,BN,BC,Az,Av,Ll,PC,An,AS,A5,A2,O6,Nc,Ws,O2],[1,Alx,Au6,Au7,AFs,AFt,AoR,Ak9,AFr,AFu,AlP,Alw,Ak6,Ak7,Ak8,AoS]⟩,⟨[AjZ,Cs,Ah,PC,Bl,An,Ll,AS,A5,BP,A2,O6,Nc,Ws,BN,O2],[1,Alx,AFy,Ak9,AFw,AFv,AoR,AFx,AlP,AFz,Alw,Ak6,Ak7,Ak8,AFA,AoS]⟩,⟨[AjZ,Cq,BP,Az,BN,DZ,Ll,Av,PC,A5,A2,O6,Nc,Ws,Ah,O2],[3,AlA,AnL,AnJ,AnK,Anj,AnM,AnI,Alg,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Cq,Av,PC,DZ,Az,Ll,BN,BP,A5,A2,O6,Nc,Ws,Ah,O2],[3,AlA,AnI,Alg,Anj,AnJ,AnM,AnK,AnL,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Av,BN,Az,Ba,Au,Zp,Ao,An,Af,AB,Be,A2,O6,Nc,Ni,Ln],[3,Aoe,AFB,Amo,Ars,Aod,AFC,Amp,Aoc,Amp,AlA,Al4,AlI,Ald,Alb,Alc,-0x1e127eb6c15b14400ea53]⟩,⟨[AjZ,Af,An,Be,Ba,BN,Az,Ao,AB,Ln,Av,Ap,Ay,Ar,Nc,Ni,Q0],[1,AmZ,Arn,ApL,Amu,ApN,Aog,AmZ,Aln,-0xa062a3ceb1e5c155a371,AuZ,Alz,Au0,Ak6,Ak7,Ak8,ApK]⟩,⟨[AjZ,Ba,Au,Av,AS,AkW,Ag,Bb,BF,BP,AP,Be,O6,Nc,Ni,Xx],[12,-0x72cdbfd98a91a0745fa4,0x293abeb1d4e3350919107,0x32a16ffead6f72f993b907,0xfcc489019dafd882ec000,0x12bcba1f5e1b27f1d0220e,0x48bb3f02cd88e066d2707,AFD,AlI,AoO,0x516ad881eb20f3cbd1661,0x293ace4482018e5e3fc00,0x9f0d5c78c025c7f1ea30,0x29404bc583fd86bf2688,0x605973d86de9e688ba00,0x275a20b8c228ae97e825c]⟩,⟨[AjZ,Av,Ba,Py,Adl,Ah,BN,Ln,X8,BF,BP,AN,O6,Nc,Ni,Xx],[1,0x1f6236a962dc0ae3d69c0,Amu,AoP,0x42e5464760c4b322cbd40,0x39a0fac6f6cd985321d40,0x638e7ab1bbb99af9fc540,0x4cd25c8854311be54840f,ApA,Aln,0x208ac019701aee3dcbdc0,AoQ,Ak6,Ak7,Ak8,0x15efa23d9c73d44cbce2d]⟩,⟨[AjZ,Py,Ba,AN,X8,BN,An,BF,Az,Ah,TH,O6,Nc,Ni,BP,Ln],[3,AFD,Ars,0x1d79003e1a71b80d26e00,Anj,0x236fd531ddbedd551a5a4,0xa914f6e72cd9d2ed56cdc,AlA,0x6681b05b6c4cf789048c,ApJ,0x3e8bc80d331fda307725c,Ald,Alb,Alc,AFE,0x36fa03ac18f4b149f1ac5]⟩,⟨[AjZ,Ln,Ba,Av,X8,BP,Ah,BF,Adl,AN,Bb,O6,Nc,Ni,BN,Xx],[1,AER,Amu,AEO,AoQ,AET,AES,AmO,AEP,Aoi,Amz,Ak6,Ak7,Ak8,AEQ,0xfdda37282e323e3cf75d]⟩,⟨[AjZ,Ln,Ba,Az,BN,An,TH,AkX,Ah,BF,X8,AN,O6,Nc,Ni,Aek],[1,0xbbcdc5573fb3f69b088f,Amu,0x8b92de5d142962c7ac8c,Aly,0x423e09a2ed74bfd58cf80,0x14d942af110a9e1027b74,AoP,AmB,Aln,0x11c5e978dde81de8c668c,ApA,Ak6,Ak7,Ak8,AFE]⟩,⟨[AjZ,TH,Ba,AS,AkY,BP,An,Ah,BF,AN,Bb,O6,Nc,Ni,BN,Ln],[1,0xd1e0ae840b83a32a2b74,Amu,0x152fd505e6b5dec497f2,0x88002c4550fdf6d6e20e,0x4b82d4a6d025c86d6438,0x1a605d7efc096e18ba59e,0x14f2cedc1a4415be253b8,AmO,Aoi,Amz,Ak6,Ak7,Ak8,0xf1f5b4bd86599596aea8,0x133e68f899eb5f7ffbcff]⟩,⟨[AjZ,Az,Ba,BN,Ln,AN,Ah,Xx,Ou,Bb,X8,O6,Nc,Ni,An,Aek],[1,ApF,Amu,Aln,AEW,Al4,AmB,Au1,Alz,Aln,0x18b8bae7500013c16f200,Ak6,Ak7,Ak8,0x23bd3bc6e5fcb23f52b80,Au3]⟩,⟨[AjZ,TH,Ba,AS,Ou,AkY,BP,AN,Ah,An,Bb,BN,O6,Nc,Ni,Ln],[1,0x87e33592e6bcfa5efb74,Amu,0x18e2e7dec2263401f3f2,Alz,0x96cc77a8bebf4bcc520e,0x45f6386186fd48915a38,Al4,0x14060a25e368006ece3b8,0xed828bf000144637591e,Aln,0xd81030cf864740e92aa8,Ak6,Ak7,Ak8,0x1164df8c2c3334e14dcff]⟩,⟨[AjZ,BN,Ba,BD,Ah,Ak0,Ln,Bb,BF,BP,AW,O6,Nc,Ni,Ai,Xx],[1,AEU,Amu,0xc9620b872b5155726c80,0xbc69a397c9817c1c6400,0xf59415c31eeed5495f00,0x66c40fadd0713821c28f,Amz,AmO,0xae53a0401454bdf0d380,0x4297652f6d91215f5080,Ak6,Ak7,Ak8,0xe7829e4175975ad84f80,AuT]⟩,⟨[AjZ,Bb,Ba,Ai,Bl,BN,Ln,An,BF,Ah,Az,O6,Nc,Ni,X9,Xx],[1,Amz,Amu,Aoi,0x4051c43e9d2294133600,AoH,0x19e27f73672f4b771cc8f,0x10bf970b698e276d1bd00,AmO,Au5,0x162ce5e5aac2487ce5700,Ak6,Ak7,Ak8,0xdd81c589d4d669aeb000,AuT]⟩,⟨[AjZ,Cr,Be,BP,Ba,BN,BC,Ag,AP,Ap,Ay,O6,Nc,Ni,AkW,Xx],[2,Aln,0x297858fb5bf42c3202a2d,0xc93ad62b48d7dc501ef1,AEt,0x1146f33acbf15ca184d53,0x1127cf43336b6f03502ad,0xb052f3fcbeeeeac93cd3,0x180d0403ccc726f588e69,0x127f5e3c4931aa32cc00,0x64e7bd16676bfacef8287,AoK,AoL,AoM,0x32007e6d85afa09c085ad,0x6902c8cb1b3ae86e25ba]⟩,⟨[AjZ,Cr,Ah,AK,Ba,BN,KL,BC,Ln,A5,A2,O6,Nc,Ni,X8,Xx],[31,AE5,AE6,AE7,-0x1289384f1fb4d892ca1bd,AFa,AE8,AFc,AFb,AFd,AFe,AFf,AFg,AFh,AE9,0x11c49523217222ce883a43]⟩,⟨[AjZ,Xx,Az,Ba,HR,An,Ln,Ah,X8,A5,A2,O6,Nc,Ni,BC,BN],[1,0x159dbe0ed710702d86dd,AuV,Amu,Aln,0x2fb572a219868a3638f80,0x115edf33ef34c3b88688f,AmB,0x107fe2c27f3dd74b8ba00,AlP,Alw,Ak6,Ak7,Ak8,AFF,AFF]⟩,⟨[AjZ,Cr,An,AS,Ba,BN,Ab,Ah,Ln,Ai,A2,O6,Nc,Ni,A6,Xx],[1,Alx,0xfcc8ffc8cc4b596f7380,0xcd22a9cb7fb452ca8a00,Amu,Au6,-0x32e665847983e6f619400,Aog,AoR,Al4,Alz,Ak6,Ak7,Ak8,Au7,AoS]⟩,⟨[AjZ,Cs,Ba,Ln,Au,BP,An,AX,AK,A5,A2,O6,Nc,Ni,BN,Xx],[1,Alx,Amu,AoR,Are,0x8574fb3c76672d6ed100,0x6a4b470a410f2a8cac00,0x54b66c111e2226cfaf80,0x23669fa97ca5505d77b00,AlP,Alw,Ak6,Ak7,Ak8,Arf,AoS]⟩,⟨[AjZ,Cq,Av,Az,BN,BP,DZ,Ba,Ln,A5,A2,O6,Nc,Ni,Ah,Xx],[3,AlA,AnI,AnJ,AnK,AnL,Anj,Ars,AnM,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Cq,Ba,Ln,DZ,BN,Az,Av,BP,A5,A2,O6,Nc,Ni,Ah,Xx],[3,AlA,Ars,AnM,Anj,AnK,AnJ,AnI,AnL,Al7,Amc,Ald,Alb,Alc,AnN,AoT]⟩,⟨[AjZ,Av,Bj,Az,Zj,Au,BN,Ao,An,Af,AB,Be,A2,O6,Nc,Ni,Lp],[3,Aoe,Ak9,Amo,AFC,Aod,AFB,Amp,Aoc,Amp,AlA,Al4,AlI,Ald,Alb,Alc,-0x1d796c619f4cfcbf737b0]⟩,⟨[AjZ,AB,Bj,An,Be,Az,BN,AS,Ao,Av,Au,Ap,Af,Ar,O7,Ni,Lp],[3,AlA,Ak9,0x16d79645aae82fba6ef18,Aob,Amo,-0xd110e4befb5582a43ce8,0x113aff7733e448672295e,Art,0x225cf5882c8d66767adb0,0x150675e197d1346bbee8,AlI,Art,Ald,Alb,Alc,-0x1e7d3a2e5dfbc1a6f580]⟩,⟨[AjZ,XB,Lp,Ah,BP,BN,Av,Bb,Az,PC,AS,Be,A2,O6,Nc,Ni],[3,0x65ea682e2d0dbbc73c97,0x1f77e76cb1c16afcb45ad,0x175698daa358ef1de4e00,0xd5b800071888e0801800,0x1ea25867503363319ea00,0x230fce10cac3ee839d80,AlA,0x24f8db052f18229b46680,Alg,0xbbf7fd544e0b375f6e00,Al4,AlI,Ald,Alb,Alc]⟩,⟨[AjZ,An,BN,Az,Au,OH,BP,Ao,Ah,Af,AB,Be,A2,O6,Nc,Ni,OG],[3,0x31f114c2788ce15019e31,0x429f12b442ef03cdec76,0x12b1ebf28604eec189967,0xb15dcfd7802521d79f97,Alg,0x89d7fbb99f22433914af,Art,0x23b6fe386796d5c93c3c8,Art,AlA,Al4,AlI,Ald,Alb,Alc,0xb5aef8a1c38d193903a]⟩]
theorem AGn:WidePrice73.allOkay73 16 AGm=true:=by decide +kernel
@[reducible] def AGo:_L:=[⟨[Agk,Gc,Az,Av,Ag,Aq,CH,AB,Be,Aa4,Agl,Agm,Sn,Agn,Ar,NB,Ago],[1,Ak3,0x1c4b21c682544a50342f55f7e5d000,0x355e83f7cee84b2e53eb2d0d98d800,0x4294bde88ab863c4f5196a35fa7000,Ak2,ArG,Alh,Amg,Ak1,0x7055aafd01544ed08f226eb771b00,0x9b4a468ac62e5da2358568eac8f00,0x31b8d2103eea6151f2515ccb35c317,AoU,Ak5,Ak4,Ala]⟩,⟨[Af3,Bi,Aah,An,Ao,Agb,Ap,AA,Gs,D5,Agd,GC,Nr,AK,QG,Gp,AgT,D3],[1,Ak1,Ak5,Aon,AvX,AvX,Ak2,Ala,AlJ,Aon,ApX,Ak3,Ak4,0x28e2b6bec11b468847c60653cc5400,AlT,AoZ,Aon,Aon]⟩,⟨[Af3,Bi,Aah,WG,AP,An,AA,Gs,Kl,Ag6,Wk,Nz,AK,QG,Ag7,J8,Ul],[1,Ak1,Ak5,Ak3,AoZ,Alr,Ala,AlJ,Alr,-0x39cb0ddd84738c1ef3e3f1d89df00,Ak2,Ak4,Ame,AlT,Alr,Alr,Aol]⟩,⟨[Agk,Bi,GC,Gc,AP,Av,Ag,A3,Ao,Ahf,Aq,Ahi,Gs,Ai,Bf,Wk,Ahj,GH],[1,Ak1,Ak5,Ak3,Ap9,0x1d0b4d3b5c997f2c884b3a776da800,0x32bdbe25dd54c7e7a624eabfd8aa00,Alr,ApV,ApV,Ak2,Ala,Alh,ArI,Ala,0x121b6bb8f643a22b645515623f48dc,Ak4,Amd]⟩,⟨[Agk,Bi,GC,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Be,Wk,Ahm,Ahn,Aho],[59,Ao1,Ao2,Ao3,AwH,AwI,AwJ,AwK,AwK,Ao4,Ar7,Ao5,Aqa,AwL,Ar8,AwM,Ao6,AwN]⟩,⟨[Agk,Bi,GC,Gc,AP,Ag,Au,Ahp,Aq,AA,Ahl,Ai,Wk,Ahq,Ahr,NB,GH],[41,0x839d1d1c502df85a8052b7c987a215,0x2e675d164bdd839a779e1506b006ac,0x41398e74ee1899f3ae8df43f54d580,0x3b860575e7b373845c24a7845abe660,0x4cc0dea78e98679efc1bd24b3499f80,AwO,0x4eac2934d85c5dae6239ac3e143800,0x5b44bb40dc155e90bff3754c3499e2,0x167efcea31199e380236c815be1140,AwO,0x2ad3512ed094b29fc3e86d7e3c42c80,0x269657d01ad56335f8c40c78413d13c,0x2105a461c8ee08312b1c16bdde460,0x18aeb8969b3c03d7e2d4049f2e1e80,0xd30910a148daba75d3618dea971e6,0x255f175d4d0d9410d9b81f439560b00]⟩,⟨[Agk,Bi,GC,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,Ahl,Gs,Be,Wk,Ahs,NB,Aho],[59,Ao1,Ao2,Ao3,0x55a2f2988b9c37fbd348fc7a5e4ae00,0x3a8f2c83ac2886c195b83c94e7b4e00,0x188bf691e613efbc42f572172ba9000,AwP,AwP,Ao4,0x28f946100f147187db027106e23600,Ar9,Ao5,0x10d46fbed839d59b23e3c76d83e2600,Ar8,AwM,Ao6,AwN]⟩,⟨[Agk,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Ai,Aa4,GV,HU,Aht,Ar,NB],[59,Ao3,0x38a67f777748d190668cfbd70a60a4d,0x383bfe8a7cb84e50e2f977a6ebf8400,ApP,AwQ,AwQ,Ao4,0x1a98592068a4c25c0f7ab7126cc600,Ao5,ApP,AwG,Ao1,0x28310d93f94d888ca4350974e50224d,0x1c16645219ec6b78b00385040c933b3,-0x2384cb302411ae1db08ec1f7cbbb80,Ao2,Ao6]⟩,⟨[Agk,GC,Gc,AP,Ag,Ao,Aq,AB,Ahi,Ai,Bf,Aa4,Ahu,GV,HU,Ahv,Ahw,NB],[1,Ak5,Ak3,0x10ef9303f0fe4c61d226d717902217,0x18f4a15b7c7d2b521ab76d08a60600,AwR,Ak2,Alh,Ala,Ank,Ala,Ak1,AwR,AnR,0x3ca4a01c58aa530878047c128cf69,0x9ad62753705d706ed085fe3f1ec00,0x283f061d797c79b5099894f8f2040,Ak4]⟩,⟨[Agk,Bi,AP,Av,Ag,Ao,Ahf,Aq,AA,Ai,AgY,Wk,AhD,AhE,Kp,AhC,NK,Ps],[1,Ak1,Amv,0xb08465c3a70e165f9772357814920,0x1b535a24f78aa36f3c833ee12406a0,AwT,AwT,Ak2,Aom,AwU,Aok,0x12e568f621837c74fbb9776a26eedc,AnO,Ak3,0x6a91a8fff60d59872595cc7b76c00,Ak5,Ak4,Asa]⟩,⟨[Agk,Bi,AP,An,Ag,Ao,Ahf,Aq,AA,AB,Ai,Wk,AhD,AhH,AhE,Kr,AhG,Ps],[1,Ak1,Amv,Amf,ApP,Amf,Amf,Ak2,Ala,Alh,Amd,0x16ec578b6bf7edd8a352bedef71cdc,AnO,Ak5,Ak3,0x689189eec3d39a8e8f0e6539600b4,Ak4,0x942181f3255f5b29ef1f948ce5100]⟩,⟨[Agk,AP,Aq,Be,AM,Aa4,Ah,AhK,Sn,AhI,AhL,AhJ,AK,AhM,AW,AhN],[1,0x1cf8e9b95f1e780cd388906f7e9800,Ak2,AmQ,Ap8,Ak1,0x9aa3c997f7ddcef2bd645185a0800,Amd,AnR,Ak5,Ak3,Ak4,Ap3,Ala,Ap8,Anl]⟩,⟨[Agk,An,Aq,AA,Gs,Be,Aa4,Ah,AhK,Sn,AhL,AhJ,A6,AhR,OQ,BE,G7],[1,Aoq,Ak2,Ala,Alh,AmD,Ak1,Ap5,-0x3153b5c771b2f051642f28e64ee000,Aor,Ak3,Ak4,AmD,0x3153b5c771b2f051642f28e64ee000,Ak5,0x416f701c9b84b5e0029446b98f9800,0x8cc1bf9aa48a5f704e10fc77d8e200]⟩,⟨[Agk,Ao,Ahf,Aq,AA,AQ,Gs,Ah,AhD,AhE,AhU,OQ,ZO,Sr,Yw,QG,AI,AL],[3,Aw2,Aw2,Am1,AmE,0x50a8d7e6ea1123ba0e61f486938600,Aqb,0xaa804c76bd1fe36207f3c22b54c00,-0x2055a8e76c9bd30e33329b0cd15e00,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,0x40acd0bbc8562668dda31a52839400,0x4b54d5833428249efe22567538e000]⟩,⟨[Agk,AP,Ao,Ahf,Aq,AA,AQ,AhD,AhE,AhU,OQ,ZO,Sr,Yw,AK,F4,AN],[3,0xe744264503b63543436e0af085400,Alr,Alr,Am1,AmE,Ap8,Au8,Am2,Am3,Am4,AnS,AnT,Ak1,Ar5,Aop,Anm]⟩,⟨[Agk,AP,An,Ag,A3,Aq,CH,AA,Gs,Be,Aa4,AF,AhE,AhU,OQ,ZO,ZF],[1,Amv,0x17938aebe7be6c9449ee04d443a000,0x1c23eea62b0f315a9068890351b200,Alr,Ak2,AmD,Ala,Alh,AmD,0xa53352347d6d27392e1a43eeaa44,ArE,Ak3,Ak4,Ak5,Aw0,Asc]⟩,⟨[Agk,Bi,AP,Ag,Au,Ahp,Aq,AA,AB,Be,Wk,AhY,AhZ,Ah0,Ar,Jw,NB],[1,Ak1,Amv,Ap7,0x6ba5f972ab1ee13a805218f519980,0x8162bbc9cc89a4d1b3de3d8384b00,Ak2,Ala,Alh,Amg,0xa15dd20693a76e9e12ddb6736dbdc,0x1d32b1a718d7fc5ce8255800818280,-0xc18f308e34d2feddcd180d5bc8180,0x647d34db0a4fdec239ec449735b80,Ak5,Ak3,Ak4]⟩,⟨[Agk,Bi,Gc,AP,Av,Ag,Au,Ao,Ahk,Aq,AB,Ahl,Be,Wk,AhZ,Aht,Ar,NB],[1,Ak1,Ak3,Ap9,Ar7,0x2dbe20c2efea292f60155e77292000,Ar9,Aw6,Aw6,Ak2,Alh,Ala,Amg,Aqd,Aqe,Aqf,Ak5,Ak4]⟩,⟨[Agk,Bi,GC,Gc,AP,Ag,Ao,Ahf,Aq,AA,Gs,Ai,Ah5,Ah2,NK,AK,DJ,Ah6],[3,0x9a1598b70035d195a8f6b1b3be027,Am4,Am2,Aw7,Aw8,Aw9,Aw9,Am1,AmE,Aop,Axa,-0x152a0d6a0c0fdd6ac4afb966633ab6,0x1b8a9cd6b345ddb7e7e2a024b9a49,Am3,0x14a3809d3760ea18836f03d345a102,Aw8,0x14467a5fc493fbd31c86f80a308426]⟩,⟨[Agk,GC,Gc,AP,An,Aq,AA,Gs,Be,Aa4,Ah,AhZ,Sn,Ah7,NK,A6,NX],[1,Ak5,Ak3,0x22e0f25010960d49a7362c70276400,Aoq,Ak2,Ala,Alh,AmD,Ak1,Ap5,Alr,Axb,ApX,Ak4,0xbc9c575f3df364a24f7026a21d000,Aol]⟩,⟨[Agk,Bi,AP,Av,Ag,Ao,Ahf,Aq,AB,Ahi,Bf,Wk,Ah8,Ah5,Ah9,Ar,Jw,Jc],[1,Ak1,0xffbb2c5bbb42d5d4f1eaa5914cc00,Anm,0x3449d9fae9008b3f71f06bd2ac3c00,0xfe0f7a51d3cde7ddd687efad81800,0x2c985352b101a5db9b26443d1e000,Ak2,Alh,Ala,Amg,Aqd,Ar9,Aqe,Aqf,Ak5,Ak3,Ak4]⟩,⟨[Agk,Bi,GC,Av,Ag,Au,Ao,Aq,AA,AB,Be,Wk,Aia,AhZ,Aib,As,IL,Aic],[1,Ak1,Ak5,0x8a27d73da3f4c63bd6e93f4e542e00,0x561d0d18f7c5c0815eb1ccf4bf3a00,0x2213423ceb0065a48b4e48166ad600,0x2eab376a542a19029e972597e97c00,Ak2,Ala,Alh,Amg,0x6f72d9d63e017f0e46574e0d52d0dc,Amv,-0x3ec77163cdb0b4000f663a28ca7c00,0x9dc756ba8e6e9dfb006a9d7356f80,Ak3,Ak4,0x561d8cbd477a95f0311bc3b25f8200]⟩,⟨[Agk,Bi,GC,AP,Ao,Aq,AA,AB,Gs,Be,Wk,Aia,AhZ,Aib,As,IL,AK,AI],[1,Ak1,Ak5,0x11391c25db1884633d058d8a131a00,0xc38ff1e9df9103c248c0a83c34800,Ak2,Ala,0xa6d67cff26c6eaff5f8c26723400,0x8e711630c8f4b2e61b3c7c990d00,0x4ff9d62ed6a9eb8460f8c48af8a00,Aqd,Asg,Aqe,Aqf,Ak3,Ak4,Axc,Axc]⟩,⟨[Agk,Bi,GC,AP,An,Ag,Ao,Ahf,Aq,AA,Bf,Wk,Ah5,Aid,As,IL,F4,DJ],[1,Ak1,Ak5,Amv,Aqa,0x10d9a672c0330bd27bdec3ceb77400,Asg,Asg,Ak2,Ala,Amg,Aqd,Aqe,Aqf,Ak3,Ak4,Alh,Aqa]⟩,⟨[Agk,GC,AP,An,Ag,Aq,AA,Gs,Ai,Aa4,Ah5,Sn,Aid,As,IL,Br,LW],[1,Ak5,Amv,0x28326eae9b5c915604d029ca927400,Ap3,Ak2,Ala,Alh,Ank,Ak1,Alr,Axb,ApX,Ak3,Ak4,Alr,Aol]⟩,⟨[Agk,Gc,Az,Av,Ag,Au,Aq,Be,Aa4,Te,Agm,Sn,Agn,Ar,NB,Aie,QG],[1,Ak3,0x4c39197a33ee3b2c25c6fffc0a900,0x9e64f0fc33616df27fd19c5974700,0x35e13d789ba8e417075a223f0abf00,0x6e5b3558c5a63e1b95de096e35100,Ak2,ArF,Ak1,0x1da04d30a113123b9639841c2dd00,0xb1c1cf23c6726d65855918a912e00,0x2feea0ea56b6a0b3e0b7e7b3bccb17,AoU,Ak5,Ak4,Ala,ArJ]⟩,⟨[Agk,Bi,Gc,AP,Av,Ag,Au,Aq,Ahl,Be,Te,Agl,Agn,Ar,NB,AhM,Aif],[1,Ak1,Ak3,0x3e4a4ba913f2ee1046f2faf533cded,0x7718a469746b21ca391397dc93901b,0x23da1fd106090306b7a016b032579b,0x83ba633454401e5eb3e730462d7db,Ak2,AmR,Axd,0x387023c5757fa3c761d49911089c9,AnP,AlS,Ak5,Ak4,AmC,Axe]⟩,⟨[Agk,Gc,AP,Aq,Ahi,Aa4,Ah,Tf,Ah5,Sn,Aig,Ar,NB,Aih,AK,N8,AN],[1,Ak3,Axf,Ak2,AmR,Ak1,Axg,Axh,AnP,Axi,AlS,Ak5,Ak4,AmC,0x1768965059f992857847a1da1048c0,Asf,Axj]⟩,⟨[Agk,Bi,Gc,AP,Av,Ag,Aq,Ahi,Bf,Tf,Aii,Aig,Ar,NB,Aih,DJ,Kj],[1,Ak1,Ak3,0x2b754fb89dfa44f3ffb3adfa074fed,0xc61bb6c2d3f637f500238f7ecc61b,0x36af1bc17c01ac22fedf63ab5ed59b,Ak2,AmR,Axd,0x9ce00e1d400329b3887b88f74b3c9,0x646fea57ca8385ec26a6efe642a00,AlS,Ak5,Ak4,AmC,0x1b10a223bb3cab02327dbfff8f55db,Axe]⟩,⟨[Agk,Gc,AP,Aq,Ahi,Ai,Aa4,Ah,Tf,Ah5,Sn,Aig,Ar,NB,Aih,AK,I2],[1,Ak3,Axf,Ak2,AmR,Axj,Ak1,Axg,Axh,AnP,Axi,AlS,Ak5,Ak4,AmC,0xa520eeb27ff22019795799e6bb340,Asf]⟩,⟨[Agk,Gc,AP,Aq,Be,Aa4,AhZ,Agl,Agm,Sn,Agn,Ar,NB,AhM,A6,AhR,QG],[25,ArM,0x85caf2d22293326b847a36955c1000,ArN,0x431e330d8394b72793faa6f0385400,ArK,0xbef057344fd9b0de87294d351da00,0x112e0520f48cd829d340574f711ae00,0xae71faa55a0df9bcedf792769b0000,0x3e222402ec074d4da6433b39de7e53f,-0xd03915bbe7d6418cafe5ad54fae280,ArL,ArO,0x1422a8ea744636f245fe654810e600,-0x15a014137cccc085e18abea4ca5000,0x4c904c8364c452c47528b8d9d2fa00,0x3256a64a22af895daefbfd342a3f00]⟩,⟨[Agk,Bi,Gc,AP,Ag,Au,Aq,AB,Be,AhZ,Agl,Agn,Ar,NB,Aij,Aik,Aif],[5,Ann,Anp,0x1cb7c6040f2532385cb21170ef5a568,Axk,0x94e4645de2673298d1f5f65e373bb4,Anq,Amq,Axl,-0x2346165b696fc65c9d24dfaaa561da,Axm,Anr,Ano,Ans,0x785486509fb97e8cf6d08dcb977bda,Anl,0xde7bcf668030667247d6ab4796738e]⟩]
theorem AGp:WidePrice73.allOkay73 17 AGo=true:=by decide +kernel
@[reducible] def AGq:_L:=[⟨[Agk,Gc,AP,Aq,Gs,Aa4,Ah,Ah5,Sn,Aig,Ar,NB,QG,Ail,Aim,N8,AeA],[7,AoW,0x22cde08c344cb87d87b781b64aa2a00,AoX,AwB,Aoj,0x146a788ebf1430302d45688c89e7400,0xf9d281d61010868d0fbd3191ac8800,0x23ff0c6aafdb8927be20a7516f1c1a1,-0x667516241dd210c02dc40ccef25280,AoV,AoY,AwC,0xa001d6ba6737bc73a75301aa1cc200,0x8fb444f90e27a9c240a9e63f4c700,0x5d2298d73a428f272b4272a1c23e00,0xc533a9aecbb89acc3d83f245fb400]⟩,⟨[Agk,Gc,Az,Ag,Aq,AB,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aik,N8,D6],[5,Anp,0x15d5b9018c92d6ae1021201f684a00,Axk,Anq,Amq,Axl,Ann,0x550e6ff53649b83059abae20f21a00,Axm,0xe09c220e2f6d61efac07691475d773,Anr,Ano,Ans,Anl,0x8a81c38b5efc15349c9afe1b300000,0x5bc4a8435d0bca811bab2538f7bc00]⟩,⟨[Agk,Gc,Aq,Gs,Aa4,Ah5,Sn,Aig,Ar,NB,QG,Ail,Ain,N8,AK,Aio,FH],[1,Ak3,Ak2,AlJ,Ak1,0x2b5a48f76229fed28092d058f7940,0x1051898c79a409c3b5025c9ba27997,ApX,Ak5,Ak4,AlT,0xe70c4e622498d4c7351217fa65c0,AnQ,0x11034647dbab33d2380426a8db65c0,0x2b0d8743dc7935630a84f8ff1f0d00,Ala,0x1ce189cc44931a98e6a242ff4cb80]⟩,⟨[Agk,Gc,AP,Ag,Aq,Gs,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aik,Ab,A6],[1,Ak3,Amv,0x193e9b06d578a08056d0e2b9177400,Ak2,Alh,AmD,Ak1,Axn,0xf8e12b5e6eacf61a89668098da400,Ash,AlS,Ak5,Ak4,AmS,-0x2d5d1176ffb434a845e1cef1b32a00,0x8507e7fec51bb13732c70bf04b600]⟩,⟨[Agk,Gc,AP,Aq,Gs,Aa4,Te,AhZ,Sn,Agn,Ar,NB,QG,AX,Aip,AK],[1,Ak3,0x47216eccd3b35b2fb7106c13339a00,Ak2,AlJ,Ak1,0xbcdf7f03de9d9147be47b79970000,AnP,Ash,AlS,Ak5,Ak4,AlT,0xe7f5ae63f3ccb66c1c167a4870c00,AmS,0x4537703288e61c530ab72eaad05400]⟩,⟨[Agk,Gc,AP,Aq,Gs,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aiq,Aip,Ab,A6],[1,Ak3,0x49d2d1c2d5064d81fced583e23a600,Ak2,Alh,AmD,Ak1,Axn,0x28ccadbcbc636fe1ff674ac2a51800,Ash,AlS,Ak5,Ak4,0x1130bddc408fbdb9079e53cf771800,AmS,-0x5fda4784aaa575a8f3839463e21200,0x218f1986c1ca5b93c9fd53781c2a00]⟩,⟨[Agk,GC,Gc,AP,Ag,Au,Aq,AA,Ahl,Gs,Be,Aa4,Te,Agm,Sn,Air,NB],[211,0xeecf42f5ddd7e3b709ef1b0970ea24,0x14fab53c3e88b1849f8f38513f94480,0xad695565e74cc391eb8e30206c13c00,0x22b34a11427f08990dc4ec4cd6a1ae00,0x39a2c13359896d142d3fd57a32c1200,0x1d5b2e2e3a4d1e06c0dcbf181ef7bd6,0x35230e3360a6f3a68471a4b29cb00,0xa69f2352765aa833053079f65a9700,0xfee9fe508297a32424335e62469300,0x3c30232857b922f6c16faf2c898d600,0x2a55444a470ec93f736bc6d261deab7,0x23cda60cd89ef72d3f7429ad1ce1b00,0x2c0c03de99d217d3752f9f3a5e75600,0xb0b5e8ebbd1e894eba0af806ccd43f5,0x2ca512a118e0f34522287f699069480,0x43e0f6e8f32402ffa7808c79e4e642]⟩,⟨[Agk,GC,Gc,AP,Ag,Aq,AA,Ahi,Bf,Aa4,Tf,Ais,Ait,Aii,Sn,NB,Aiu],[65,ArS,ArT,0x4652eb0183724d7365b5c5473c52c80,0x6f6b39c8c8c00cfba01c0d8d44af1c0,ArU,0x197633a8b03b82d68c44794cd8bad0,0x1113046032326ad60dfe8974fe2b10,0x16a19f745116628eb4896591cc97d80,ArR,0x730250f6f5113f5c68dd4537ee70d0,0x345a1d94c7e9c20f82c8a0ee92560,0xde1aab2f51dd3faf880e835573df30,0x81bc41c82877d5b627fc1154393ad0,0x2ff5e1f15b2ab9da99d6bd7229074d7,ArV,0xb842cf675661a394ad217abf189b60]⟩,⟨[Agk,GC,Gc,AP,An,Ag,A3,Ao,Aq,AA,Gs,Be,Aia,AhZ,Agl,Sp,S3,Ns],[1,Ak5,Ak3,0x14eb0c8eca35954584560185de3c00,0x4c886dde19f06189122b75dcd7400,0xe2e08e4e4aeb9566d885e19088a00,0x264436ef0cf830c48915baee6ba00,Avv,Ak2,Ala,Alh,AmD,AmE,-0x6faf2e0a3303c0211701575249400,AmD,-0x30fa553b901ae1abdf02859c5a0e9,Aw1,Ak4]⟩,⟨[Agk,GC,Gc,AP,An,Ag,Au,Ahp,Aq,AA,AO,Gs,AhZ,Agl,Sr,Yw,Ns],[3,Am4,Am2,Aw7,0x4bb520a19a68ee0e89e82f3aa39780,0x613be44388a588c00f2aabba331e00,0x1586c3a1ee3c9ab185427c7f8f8680,0x56b094cc46ad522e6dd5eac4ece80,Am1,AmE,Axa,Aop,-0x1586c3a1ee3c9ab185427c7f8f8680,0xab0b1086566f06bb787bf26f1e980,-0x724fd77645bb89e682fcd99d5d7ae,Ak1,Am3]⟩,⟨[Agk,GC,Gc,AP,Ag,Au,Ahp,Aq,AA,Ahl,Gs,Be,Aa4,AhZ,Agl,ZF,Ns],[119,0x86af20e94c95a9ad999f1dceba38d4,0xbd4fa3b748e9bed600e0b22e731a80,0xa9ac76bc3bf52306025a89a214af080,0xd9733e6be6301b78c27eadbc8fa4c00,0x14b6f4652e5000a95752cb97385ef00,0x152f30675657af08a87e8f0b87e1780,0x108e6b5585950c14cb67df08c02d15e,0x21d438d4b52984881194352eae1880,0x3e03f572d0769fbbb678a2ad796180,0x8fc4456b48703665ac1343ca3b3700,0x21f1e5b954a8b782ac2f371df8a5e00,0x35f4cf47a96b82629b25b86f925abc,-0x32c89ac755f14e30481a788a596eb80,0x17eb37555d5f980de4bb831ea804280,0x1480b65fe0719ea8b17bde01e0a0b4f,0x2648474f35693d243400ea864337da]⟩,⟨[AfX,Bi,JA,IN,AP,Ap,CG,Abf,VT,AhF,Ae,Ad,Aix,Aiy,Nu,Aiz,Ag7],[3,AlZ,Al0,AlU,0x19b74b700487b7aa60,AlV,0x8a0c3d3660c7d54aa0,Axp,Axp,Aqh,0x6eecc2876739312240,Asi,0x60e5a902e8c2c4320,-0x4587efdaa95159c538,AlW,Asj,0x947eebda9d0913d8e0]⟩,⟨[AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,Bd,VT,Aix,Aiy,Nu,QG,AiA,GX,AiB],[45,0x4271ae9413c69527789,0x7a0d5ba75e7aeedc1c,0x3422d6b011aabe212c,0x20acd993f5470034b94,AxI,0x149a1d0264ae3d54b00,0x235ac3d47a60915fb40,0x13fd9860b55734cb480,AxI,0x7f050f578f235cde400,-0x24391c8107b6fb06900,0x5722443538bd55e1ee,0x16fcc894b8fe64b9140,0xa959409a3af85ab00,0x32bed22e934d226e880,0x11746d2c781484d100]⟩,⟨[AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,VT,Kl,Ad,Aix,Aiy,Nu,GX,AiC,AiD],[5,Ask,Asl,Asm,Asn,0x20a1ccc1e93e2978e0,0x2fa36060a27df74dc0,AsC,0x1e6a70f939a7a76790,0x2375bc8af96821150,AxJ,AxK,AxL,Aso,0x3d92008aadd6cf7f90,0x1a1b0a34ba98212d8,0x17bddb80cc19b8928]⟩,⟨[AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,VT,Ad,Aix,AiE,Aiy,Nu,AiA,GX,AiF],[105,0x9b0942042e24b15c195,0x11cc9d5dbdc742d56ec,0x79a69f9ad3e3bba2bc,0x4c3dfbae91a5ab25b04,AxM,0x65c0d6173a1257a8900,0x1cdb4a3f6de512da200,AxM,0x7b9abead7fad7922000,0xaaa477aec8178620f40,0x110bfc4fb18754ba860,-0x5485428267559f0f500,0xcb4ff47c2f0f1db9d6,0x2b067d51da3c046140,0x37b88cf5ea6eb748b60,Ass]⟩,⟨[AfX,Bi,JA,An,Ap,AA,Gs,Kl,AiJ,DV,Nu,AK,QG,I0,Ag7,J8,TC],[1,Alo,Als,Apc,Alp,Al8,Al5,AlM,-0xd4bfcf9c041beea00,Alt,Alu,Apb,Aml,AsE,AlM,AlM,AlM]⟩,⟨[AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,Ahm,AiQ,Aho],[3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,Aov,An6,Ax8]⟩,⟨[AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AiS,EP,Aho],[3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,Aov,An6,Ax8]⟩,⟨[AiO,DN,Az,Ao,Ahf,Aq,AA,AB,Ahi,Gs,Ai,Bf,AiT,GV,Ex,AiU,Ar,EP],[129,0x9574eff8bb2dbaa35c,0x26a85785ee9fc99d1f8f,Ayg,Ayg,0x5dab3c86036522b9464,0x2cdccebcf939aa6000,0x100063f37da8156cd40,Aqm,0x13736c4bced7bfe84c0,0x139fc9257d0e365f7280,Aqm,0xbe7916976be3efd78cd,0x9f316f65a9cdd858471,0x11ee55f6bb6de5e1fb8f,-0x11de1bef9a58588a700,0x15de206bda87179880c,0xf9c8a1655e63074366]⟩,⟨[AiO,DV,DN,Az,An,Ag,Au,Aq,AB,Ahl,Ai,AiT,GV,Ex,AiV,AiW,EP],[1,Als,Alt,0x3f36ddcf6c99877c0f,Ax1,0x2b35ff37e0f96eb680,Al8,Alp,AlL,Al8,Am5,Alo,0x13beb08b9dfdbf8bf1,0x15bc16a1e74de3f80f,0x298c3edd28ec0bf400,0x92409f926dcf72500,Alu]⟩,⟨[AiO,Bi,Az,An,Ag,AhB,Aq,AA,AO,Gs,Aiv,AhD,Kb,GZ,I7,EQ,Ps],[3,AlZ,Am7,0xe83b16c0bbd4dab180,0x10d069819db37c4cf80,AsH,AlV,Amj,Aou,Ami,0xaf45740e9ba2b39146,Aos,AlU,0x48de81aa3f5d5beaec,Al0,AlW,0x4c584bb5fc469bcb00]⟩,⟨[AiO,Bi,Az,An,Ag,Ao,Ahf,Aq,AA,AO,Gs,Aiv,AhD,Ka,Kb,Kt,AiX,Ps],[3,AlZ,Am7,0x708f31f8f985247780,AsI,AlM,AlM,AlV,Amj,Aou,Ami,0xc9dd6e021c26316546,Aos,Al0,AlU,0x47617a0ae5fe91d9c8,AlW,0x52fe4a32dc677b4000]⟩,⟨[AiO,Az,An,Ao,Ahf,Aq,AA,Gs,A1,Ah,AhD,AF,Kb,Ai3,Ps,OQ,Ai4,Yw],[3,0x74a36542dd638ebaa0,0x2143c958b122d9dc70,AlM,AlM,AlV,Amj,Ami,Aql,0x40fdf0b4865384960,Aos,0x4f4b68a048624a9b10,AlU,AlW,0xf17f54608be3a4278,Al0,-0xa0ff8d95b297c2c50,Alo]⟩,⟨[AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Aiv,Ahq,AhZ,Ai6,Ar,DW,EP],[3075,AyB,AyC,AyD,AyE,Aqw,Aqw,AyF,AyG,Am6,AyH,AyI,AyJ,AyK,AyL,AyM,AyN,AyO]⟩,⟨[AiO,Bi,DV,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Aiv,Ahq,AhZ,Ai7,As,EP],[3075,AyB,AyM,AyC,AyD,AyE,Aqw,Aqw,AyF,AyG,Am6,AyH,AyI,AyJ,AyK,AyL,AyN,AyO]⟩,⟨[AiO,Bi,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,Ai8,Ar,EP],[3093,AnV,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,AnW,An6]⟩,⟨[AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,Ai9,EQ],[3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,An6]⟩,⟨[AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,Aja,Ar,DW,Jf],[3093,AnV,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,AnW,AnX,An6]⟩,⟨[AiO,Bi,DV,AP,An,Aq,AA,AB,Be,Ah,AhZ,Ajc,As,Gd,A6,AhR,DQ],[6,0x8dbf524cf6fcf9edce,0x10460c3872ff530c48,0x5898a47a0cd54c2636,0x344797bc2465171bf00,0x45b5035dc6fdde4e58,0x77a2274d434471000,0x1a6217ff7a6b09ec00,0x5cedbc4c2587a5c800,0x1bd1f73e790e7e3d700,-0x821bbac95577bb9aba,0x8634cd278a78b051f,0x6f3941779d27fc028,Alp,-0x252dfe7d2ff015d2ba,0x608e877f72d98f863e,0x732046d1388109a8ca]⟩,⟨[AiO,Bi,DV,Av,Ao,Ahf,Aq,AA,Bf,Aiv,Ah,Ah5,Ajb,As,Gd,F4,DJ,Kz],[3,AlZ,Al0,0x13ff93fff08a6e7b880,AyP,AyP,AlV,Amj,Am5,0x72be4d120da841b946,Am7,-0x7a6d03edb18ffeaa00,0x43de5a121aede8080,AlU,AlW,Ami,0x4bf625c79ecc2bc600,0x722b56734d6315d200]⟩,⟨[AiO,Bi,DV,An,Ao,Ahf,Aq,AA,Bf,Aiv,Ah,Ah5,Ajb,As,Gd,F4,DJ,HX],[3,AlZ,Al0,0xeffaefff467d2dca60,AyQ,AyQ,AlV,Amj,Am5,0x22bffd124b7e87cb26,Am7,-0x526ddbedd07b21b2f0,0xe3dafa119f415be44,AlU,AlW,Ami,0x23f6fdc7bdb74ecef0,0x55d0718c18053b0150]⟩,⟨[AiO,DN,Az,Au,Aq,Be,AiT,Ah,Te,Agl,Agm,AiY,Ajd,Ar,EP,Aie,QG],[51,AyR,0x75b956ed79605dbf400,0x266534ac2167e11c980,AyS,0x2420af043c28d23b400,AyT,0xa9db1b01ef2b3d63d80,0x12387d6358a1f231c80,0x13f6cde55365cc5f580,0x3ca088395a0cbc5d480,0xe88ffe150d43fb3c103,-0x3ce9f23ab1be81c9f00,AyU,AyV,AyW,0x397bccbd742b0a43a00]⟩]
theorem AGr:WidePrice73.allOkay73 17 AGq=true:=by decide +kernel
@[reducible] def AGs:_L:=[⟨[AiO,DN,Az,Au,Aq,Ahl,Be,AiT,Te,Agl,Agm,AiY,Ajd,Ar,EP,Aie,AhM],[10167,0x2e0347bd63dbd29968c4,0xb9c374efbf74dc25d79c0,0x6fa76861e47796cecf40,0x1cd66a6c839a763f9917c,0xd90999190c5758288c0,0x1ef59d9db8d9f1ff41680,0x3aa3ee24270d97c50900b,0x89ef57b80eb576500040,0x2fe859c6caf5c8a1eb6c0,0x2099bc6780c3782cd5040,0x90edbf078d5a0c4340047,-0x28a70e41bf52632356d00,0x6bb7a7e3a52f0734ca94,0x4ce671215ef13b5442ea,0x2357fd866083ab1cb80,0x21b7d3a857ce582b13c0]⟩,⟨[AiO,Bi,DN,Au,Aq,AB,Be,Aiv,Te,Agl,Ajd,Ar,EP,Aij,Ajh,Kh,Aji],[51,AyT,AyR,0x6759b3f4083e598d2c0,AyS,0xe041cbfb908dd45600,0x315e4c0873f01012400,0x1a5c01f2fed583e5226,0x29265e1a3a692ece620,0x377f870a5cb043df7a0,-0x15311b2e0a68c844f00,AyU,AyV,0xeca4c443ab8bba7f60,0xe7a9969923a218c500,0xb78fbd3c2c4a09b34c0,AyW]⟩,⟨[AiO,DN,Az,Aq,Gs,AiT,Ah5,AiY,Ajj,Ar,EP,QG,Ail,Aim,IW,AK,Ajk],[21,0x185486522a60bf208c,0x490665f80b9887bf800,0xf3f98bc838788a1234,0x1e7e01c8fc508265a00,0x1f01da00d60756ac051,0x4468ca62f14ab3b8000,0xa2bbdc7d21f272d7ac5,-0x1d1be3c1f4f34f58500,0x38f52ac5927da2aafc,0x28a9974c09696c585e,0x18b88c891989183a000,0x3006c4a4e28289a9400,0x209cd5fce473767e00,0x443ebcbabd933a57000,0x75b2e28b4fe8661ac80,Apa]⟩,⟨[AiO,DN,An,Aq,Gs,AiT,Ah,Ah5,AiY,Ajj,Ar,EP,QG,Ail,IW,AK,Ajl],[1,Alt,0x97ec4b8f3d98578c00,Alp,Al5,Alo,0x56b29f9574b16a9000,AsH,0x2e56aa7f1e813d5ff1,AsL,Als,Alu,Aml,AsH,0x3bc2db1fd30591ce00,0x2fa3dc87f0bd70a80,Al8]⟩,⟨[AiO,DN,An,Aq,Gs,Be,AiT,Ah,AhZ,Agl,AiY,Ajd,Ar,EP,Aik,Ab,A6],[3,AlU,0x714a9988f534e86400,AlV,Ami,Aqn,AlZ,Am7,AyX,0x7c9344e7d723bb6c00,AyY,AyZ,Al0,AlW,AsD,-0x183a540a491156a2480,0x30f42c2fcbe44d4800]⟩,⟨[AiO,DN,An,Aq,Gs,Be,AiT,Te,AhZ,AiY,Ajd,Ar,EP,QG,AX,Aip,AK],[9,Aqr,0x64cee36c96bbff7a00,Aqq,0x3fb0936efc5fa46700,0x60eee2d2e5610b1200,Aqo,0xf2f0e9c7fa3dae1a00,0x23fcfd818d1cfea4400,0x165903dfa4894d80b79,-0x73e9f4d018aff01500,Aqp,Aqs,0x181d6f6fc4bf158500,0x7ee8e455d9d28fc200,0x59b99d79f27354c00,0x3b535cea8f528fd0e80]⟩,⟨[AiO,DN,An,Aq,Gs,Be,AiT,AhZ,Agl,AiY,Ajd,Ar,EP,Aiq,Aip,Ab,A6],[3,AlU,0x34f0f761e25084e200,AlV,Ami,Aqn,AlZ,AyX,0xb8ece70eea081eee00,AyY,AyZ,Al0,AlW,0x16f6f5deeddf003200,AsD,-0x1bffee2cba3f9cda680,0x6d4dce56dec8b0ca00]⟩,⟨[AiO,DN,Az,Av,Ag,Aq,AB,Be,AiT,Te,Agl,Agm,AiY,Ajd,Ar,EP,Ago],[9,Aqr,0x46d832dfb9fc87bd000,0x2a3636426db7e562180,0x28418b0402c14356400,Aqq,AsF,0x8b649a72384b78ac00,Aqo,0x1bc588020041213c00,0xaebe787082317da000,0x9381e2d6b8f62ee400,0x290a5a03b70bff28b79,-0xabfdf73c5038050d00,Aqp,Aqs,AxV]⟩,⟨[AiO,DN,Az,Au,Aq,AB,Be,AiT,Ah,Te,Agm,AiY,Ajd,Ar,EP,Ago,Aip],[261,0x12e63a9fd3344b526cc,0x33bd0c01e59c552f2a80,0xa9b8305045604ddda00,0xbd842126f5023464ff4,0x47bab13e94d302f9a00,0xfca657ef0608cab7c00,0x1816027c13f7fc77e881,0x4d39232722c3958e1000,0x735fa66540571d56c80,0x13b7740ce68480276f80,0x46275098a20fed91b8b5,-0x12b09f8730444166f540,0x2c3e713978a629c963c,0x1f9605867e2b08bb7fe,0x11c9fc252b1aa3db740,0x14508c43ae9beac060]⟩,⟨[AiO,DV,DN,Az,Au,Aq,AA,AB,Ahl,Be,AiT,AhZ,Agl,Agm,AiY,Ajm,EP],[1137,0xc0bda0bc91ffff9974c,0x5254e1f60ad5190bd9c,0xeae5113b7c7467b58b80,0x453df28422b59786780,0x33997dfdeaccec0efe24,0x330c215f9608bcb16c0,0x13879cc39d1e3bd83200,0x258266b81b426cf4140,0x44c9fae25dc7e9378c00,0x68ed1f6bf8d4430187fd,-0x46c5b39f1e3f1be0b240,0x525fb212fa70e9c9e9a0,0x1aedc25824680121af20,0x35dd903e6dd5cc81e161,0x22378c1fa2da4e152780,0x89994ffa7222757d506]⟩,⟨[AiO,DV,DN,Az,Ao,Ahf,Aq,AA,AB,Ahi,Bf,AiT,Tf,Ait,Aii,AiY,EP,Ajn],[27,Aya,Ayb,0x561582f93ba325f7420,Ay0,Ay0,Ayd,0x12c4d8366bd54a1600,Aye,0xee0c2d74f15f5b200,0x1a22dcf56a8e26a0400,Ax9,0x866f042a734426c600,0x1e006967aefd0006ef8,0x46dd80e951e4a1ec10,0x116d691b52445205aab,Ayf,0xc6e4f6e578090cc98c]⟩,⟨[AiO,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Ahq,AhZ,Agl,Ajo,S3,Gg],[1053,0xb280560b2d6096eeb5c,0x4c3fc061803ce943b6c,0xa57dcaa725ce48de7c00,0x1b5744eff6aea3aa6968,0xb40ba6a238a1b726d28,Ay1,Ay1,0x2fc997cec9eb09e6b554,0x43245aa85520f495a28,0xaa697cf132e25dc5b40,0x40f24131a144dd641920,0x4f51a6db6297cf5f48,-0x5c49862197f3810e8288,Aov,-0x675bb014e70a453a66c3,-0x612ca8ebc3526d5686b9,0x7f6eea276fc81a6738e]⟩,⟨[AiO,DV,DN,Az,AhB,Ao,Ahf,Aq,AA,AB,Bf,Ah8,Ais,Ah5,Ait,Ai4,Yw,Gg],[1275,0xd822524db74f06fb1c4,0x5c5306d7c9f3b0b0134,0xecd5f8505af881f385e0,0xd072e3ff44aac1fbf60,0x507db4ebcbe53b56b020,0x794fd168f68dc3aec60,0x39dcc14b57adbb08080c,0x5a057ea987d73dbd9c0,0x11421f7083de50b4f400,0x4de963b70cb1aff31700,0x24745bea9e3e2f8de1e0,0x31833a75e2a5b5a4c0,-0x725dbfa1aaefdf80f8e0,0x30244ab1ca686da98ae0,-0x5b2c560bae54a18756a0,0x27386ff04bac547ca1d5,0x9a4cae1e3f249d6ac02]⟩,⟨[AiO,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Ahq,AhZ,Agl,Ajp,Ai5,Gg],[525,0x58ff12d4b4e44e2b29c,0x260411e062372aa2dac,0x52828bb16bd4400bbc00,0x1151f867ca281a1000d4,0x53a59b575a264f879f4,Ay2,Ay2,0x17d35ea68d83c57bc714,0x218175d656fcdeb3874,0x5534be7899712ee2da0,0x1cd3ee790c8f3bb41250,0x27627883080574ea84,-0x2e25e6e0d6b755c41324,0x12e11114a770813e3124,0x35ad9120c01d2496122,0x3072e4a14e6b776cc7e9,0x3f88fc66ceb4b94a12e]⟩,⟨[Af1,AA,DX,An,Ao,Aq,AB,A2,D5,La,E5,Gh,AK,A5,I1,Df,D3,TJ],[1,Ale,Alj,AlO,AlB,Ali,Alm,Amr,AlO,-0xad969c480849b13f32c6583,Alk,All,Anx,Ams,As2,AlO,AlO,AlO]⟩,⟨[Ajq,AA,E5,DO,AP,Ag,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,DM,AG,U1,CT],[885,As7,As8,As9,Ata,Atb,Atc,AAs,AAt,Atd,Ate,Atf,AqG,Atg,Ath,AAu,Ati,0x5872f70c1cce740e117d15ce00]⟩,⟨[Ajq,AA,E5,DO,AP,Ag,Bh,AH,Ao,Ar,AB,BS,Ai,DM,EB,ME,Gj,Bm],[123,0x7a503980c770ab7bb96c873e0,0x107105c07da4b49a1070c2661,0xb780e2a3975a0cc1d97f3d96,0x17998b077e58b0e644f7fd26f0,0x25499847dcf17c06b4072e46c0,AAv,0x2ca92829b4560732eaf15cd80,0x2590a6387116d133f81c01620,0x3d768566aaf626fbbc44150a4,0x40424df3d3055069a146d120,AAv,0x11c19b36ccd5c8faaf79ba6d40,0xe4bf5dc065c8c75c7b3c48220,0x10bea0cc5c314426846ab670,0xd1129f33425035fef81c6871,0xa3e6b911c7e5bd49f60ae2c6,0xf149f660da11eecf3638b0f00]⟩,⟨[Ajq,AA,E5,DO,AP,Ag,Bh,Ao,Af,Ar,AB,BS,A2,Bf,DM,Ow,Gj,CT],[295,Atj,Atk,Atl,Atm,Atn,Ato,0x19247869d54e177c6cd6f166a0,0x1382f34503d53543dac5377000,Atp,Atq,Aoz,Atr,Ats,Att,0x2f482043d1f6ad7632f07a88b,Atu,0x1d7ba7aeb444d15a05d45c9a00]⟩,⟨[Ajq,DO,AP,Ag,Ao,Af,Ar,AB,Ap,BS,Ai,Bf,D2,BJ,Ey,Dh,As,Gj],[57,0x5509c6afb68763920721fd52,0x524cbb8856da497068f922400,0x8645a86d927edfe98514e9c00,0x37f983c7f02ed33fe8dbda760,0x269104cd00756c0ed9c8a1a00,0x1c7b9b7a812d633c7676f704c,0x19909a26ad50c730f558a280,0xba3bab384c49665b375e2b80,AAw,0x7477fb1bcc5af99e2a15d2400,AAw,0x38ae8b09ba14fe4c113ec80a0,0x3cf2660fda9e956219d9d3800,0x5af736acb934d109f2d483200,-0x60e32a8e6369da95603f1dab,0x79e85c997e22e3ae866349fb,0x4bf44946adce5df6913d3d62]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Ar,Ap,BS,Ai,Bf,D2,Bp,BJ,Ey,AT,EZ,Gj],[1,Alj,Alk,0x13946150a9f9d0d7c1e96320,0x3280ec4b376d295d08b2b440,0xcbbaf3ad234ba8eddc4af90,Ali,AlN,Alm,Azz,Alm,Ale,0x7d8bcfd5d82ee6f21657730,AqH,0x14c2db1e80b77a8e3fa17530,0x678faa45dfc5f67c3c76f40,0x416189d7414d42d2c602b6b,All]⟩,⟨[Ajq,AA,AP,An,Ag,A3,AH,Ao,Ar,AB,AO,A2,DM,Abw,D9,EX,Gk,BG],[1,Ale,AoA,0x4efad72c09216d50e3bfb906,Anx,As6,0x429f1567cf9324b8d682fa,AlB,Ali,Alm,Amx,AlN,0x26259ec59388cb14a8c00854,Alk,0x104cab05709b95361f9ced9b,Alj,All,0x11ca980d038780808b87117d]⟩,⟨[Ajq,AA,AP,Ag,Ao,Af,Ar,AB,Ap,Ai,BH,DM,Ac,GO,Abw,Fj,Ajs,BG],[89,0x5880d01ca949333c62c9534a0,0x11369b23995fc70098a90b6a00,0x107e1ff5e296a3cfa51230ec00,0x46f23f03584d10a3e8a37fb60,0x2bc3db8d7f30113360d1d6200,0x2c79242b118eba62e5e22c5cc,0x6e9b9bfe8d56a265f91aac80,0xe83a6de75f85d7dd0c464b80,0xc64fbae193e2e3e02eaeb0800,0x2709af52818165dd8cc5e00,0x116874649336f1f514a00a8760,-0x25d1f00cea2cb045897fef82c,0xbe58d871e8e124a03921c45b,0x84c767a21404ccdf84667992,0x5f5a6a8eaf84e91ea41bebf13,0x76986072d97c9bb26505cba2,0x738c6e8fef5348369ff46fd00]⟩,⟨[Ajq,AP,Ao,Ar,AQ,Bf,AM,D2,Ah,Ac,Do,Gy,Os,XA,AK,C8,AW,J5],[1,0x31f7345d386330effc795580,AlB,Ali,AsR,Amn,Az7,Ale,Az8,0x1b0562232cee00b0e2a457f4,AqH,Alj,Alk,All,0x5c09824c8dad67e074620980,Alm,0x5f32a7171160d9bcfcca8580,Az9]⟩,⟨[Ajq,AP,Ag,Ao,Af,Ar,AB,Bf,A1,D2,Ac,Do,Os,XA,C6,C8,Aju,J5],[97,0x11ed7ead861de1e503fc479800,0x1227fdae1e04c658b40abb3200,0x7f4d593c7a15997e9fca1be60,0x61ad7ca7e69fb3fe39c8d6200,0x3078865735a7102c81bcf9b2c,0x55e2b2f6e036bf1961ac6080,0xd535e97475a674cd8b0fa200,0x102849176cea6a0d2d23627a00,0x6075616165164078772bf61a0,-0x293839673e813ead95dbf988c,0x33da3572612e2f5057dee6c34,0x90b6cfdeab642732e3b798a2,0x8141663de4682b2159f7ef32,0xcf74f7680390b4dca5d162f3,AoB,0xc1e86256d5e0eb0546c802e80,0xb8c2b65afe505e0ef257fbf00]⟩,⟨[Ajq,Ao,Af,Ar,Ap,BS,Bf,D2,Ah,Ac,Do,Os,XA,Br,EJ,C6,BE,G7],[21,0x161a17ad6dfc34cd27cab0d60,0xfb039bcc4d2d8e3808db6d80,AAH,0x449cb8581c1b0ac34a4b1d80,0x1bd358f7fb92cbb969d07c80,0xf741f7205abc010693856000,AAI,0x48280326dc486d2d2dbeff600,-0x585bba970d88d6a34abe4de7c,0xb39cc3b12665eb26232e56c4,AAJ,AAK,0xdb6e9e285f29354d29b4e380,0x504f38b0781b92ee89d7ce000,AAL,0x8766fa854f0cf914eb9a67b80,0xee4dae1dd080a2767ee61ac80]⟩,⟨[Ajq,AP,An,Ag,Ao,Ar,AB,Ap,Bf,D2,Ac,Do,Os,XA,Br,C6,BE,Ev],[3,Apo,0x1763ddca8cbdc38ff6fbfde00,0x1345d84cd9151dd199231f400,AlR,AlE,Al9,Al2,Amm,AlQ,AqJ,0x19a8ae3de0e9fd0572bd7a1c,AlD,AlF,Amm,AlC,Aoy,App]⟩,⟨[Ajq,AP,An,Ag,Ao,Af,Ar,AB,AO,A2,D2,Ac,GO,Abw,DR,US,BG,G0],[1,AoA,AoB,AqB,Apm,Anc,Ali,Alm,Amx,AlN,Ale,Apn,Alj,Alk,Atx,All,0x155230f20bc3d87af44e5d00,0xf067e98f2c7174d3d91bc67]⟩,⟨[Ajq,AP,Av,Ao,Af,Ar,AB,A2,Ai,Ac,AF,Abw,DR,US,C6,GA,Ba],[1,AoA,Amx,Apm,Anc,Ali,Alm,AlN,Amx,Apn,AoB,Alk,Atx,All,Alj,AAM,-0xfe92289779a1a7828c545a0]⟩,⟨[Ajq,Ao,Af,Ar,AB,AQ,A2,Ac,Abw,US,C6,GA,Dq,Bj,AK,A5,AI,AL],[3,0x393aaeeef3bf9c3f6dd33720,Apo,AlE,Al9,AAN,Amw,-0x29021db626ccc503e3ae7c24,AlD,AlF,AlC,An7,An8,Ale,0xad68b4f7d9e86b750d935c00,Am8,AAO,AAO]⟩,⟨[Ajq,AP,An,Ao,Ar,AB,AQ,A2,Ac,Abw,US,C6,GA,Dq,Bj,AK,A5,BT],[3,Apo,App,AlR,AlE,Al9,Aoy,Amw,AqJ,AlD,AlF,AlC,An7,An8,Ale,Aty,Am8,App]⟩,⟨[Ajq,AP,Ag,Ao,Ar,AB,AQ,A2,Ac,Abw,US,C6,GA,Dq,Bj,A5,Ez,AU],[3,Apo,Aty,AlR,AlE,Al9,Aoy,Amw,AqJ,AlD,AlF,AlC,An7,An8,Ale,Am8,App,AAP]⟩,⟨[Ajq,AP,Ao,Af,Ar,AB,AQ,Ac,Abw,US,C6,GA,Dq,Bj,AK,AN,Ci],[3,Atw,0x249e4956c6ee2dabd44cf720,AlO,AlE,Al9,An9,AAD,AlD,AlF,AlC,An7,An8,Ale,AAQ,AAR,Al2]⟩]
theorem AGt:WidePrice73.allOkay73 17 AGs=true:=by decide +kernel
@[reducible] def AGu:_L:=[⟨[Ajq,AP,Ag,AH,Ao,Ar,AB,Ai,AM,Abw,US,C6,GA,Dq,Bj,AK,F2,Jh],[3,AAN,AAS,0xc7dd40376eb96e2a8388ee,AlR,AlE,Al9,0x192c0ce3e7c48c5594aafe94,0x3d312859edf20350de78b46c,AlD,AlF,AlC,An7,An8,Ale,0xd3c478a0339fbb9d16942c7e,AAS,Al2]⟩,⟨[Ajq,AP,An,Ag,Ao,Ar,AB,A2,Ac,Abw,US,C6,GA,Dq,Bj,A5,BE,Ev],[3,Apo,AAP,Aty,AlR,AlE,Al9,Amw,AqJ,AlD,AlF,AlC,An7,An8,Ale,Am8,Aoy,App]⟩,⟨[Ajq,AA,AP,Bh,AH,Ao,Ar,AB,Ap,Bf,DM,Ah,Aj,BO,QY,As,Pd,Gj],[9,AzS,0x55ab530360e2f1bacb0ab2600,0x928b50b121d6330a69436780,0xbb1eee5465ee1c7fb7dfef00,AzV,AzW,As3,AzX,Aoy,0xcfdb3a9bafea0ae557966460,AzU,0x2a0958aa9b4611aad32ab9480,-0xfc8303beff947c9f83ea4780,0x8ae278504d2c6db8917acce5,AzT,AzY,AzZ]⟩,⟨[Ajq,AA,DO,AP,Ag,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,DM,BO,Dh,As,Gj],[885,As7,As9,Ata,Atb,Atc,AAs,AAt,Atd,Ate,Atf,AqG,Atg,Ath,-0x5872f70c1cce740e117d15ce00,AAu,As8,Ati]⟩,⟨[Ajq,AA,E5,DO,AP,An,Ag,Bh,Ao,Ar,AB,Ap,AO,DM,B1,BO,Di,Gk],[5,Ant,Anu,Anv,AAT,AAU,AAQ,AAU,AAV,Ana,Amn,Aox,AAW,Apq,Anb,Apr,Aps,Anw]⟩,⟨[Ajq,AA,AP,Ag,Ao,Af,Ar,AB,Ap,Bf,B1,BO,AS,Dj,As,Pd,YU],[3,AlQ,0x8654fa235ac81ced6989b190,0x3fbbb346d08036ec31dd18e0,0x37fceaa917d0ab4685b1ed64,0xceaf1ae887a7dd77ceecb64,AlE,Al9,Al2,Amm,0xe34912118a06487e9d2bc70,AAX,0x2208f1920f19872bf153aef4,-0x28465eee25dc912aec0f21f,AlC,AlD,AlF]⟩,⟨[Ajq,AA,E5,AP,Ag,Ao,Af,Ar,AB,Bf,DM,BO,Dk,At,Ge,AZ,Fa],[5,Ant,Anu,Atz,An9,AtA,Anb,Ana,Amn,An9,Apq,Apr,Aps,Anv,Anw,0x77eb61798d1fcf47e178da80,AAY]⟩,⟨[Ajq,AA,E5,AP,Bh,Ao,Ar,AB,A2,Bf,DM,B1,BO,Dk,At,Ge,AK,AI],[5,Ant,Anu,AAT,0xb4caba427989ba4f0fab00,AAV,Ana,Amn,Aox,AAZ,Apq,Anb,Apr,Aps,Anv,Anw,0xcfdf66a7fa019d11a57c1500,AqG]⟩,⟨[Ajq,E5,Ao,Ar,AB,A2,D2,Ah,BO,Do,Dk,At,Ge,ET,AK,AN,CJ,AU],[1,Alj,AlB,Ali,Alm,AlN,Ale,0x1dba47d54a78d54e80ccc200,AlO,AA0,AtB,Alk,All,Anb,0x54d5bf70c5b799037a011a00,Amx,AlO,0x33afba73b3519e9b1ffc1000]⟩,⟨[Ajq,AA,E5,AP,Ag,Ao,Af,Ar,AB,A2,DM,BO,Dk,At,Ge,AK,A5,DI],[5,Ant,Anu,Atz,An9,AtA,Anb,Ana,Amn,0x584e6a8b8e1e92a6eb8b1000,Apq,Apr,Aps,Anv,Anw,An9,AzL,An9]⟩,⟨[Ajq,AA,E5,AP,An,Ag,Ao,Af,Ar,AB,A2,Ai,BO,Dk,At,Ge,ET,E7],[3,AlQ,AlC,0x882d0a9ad9dbaed2ec4917b0,AA1,AA1,0x45a30ac54183649959a934c0,0x36fa340ce36e003a248b8ba0,AlE,Al9,Al2,AAR,AAX,0xb68f2afbecbc5dab0240fc7,AlD,AlF,0x6f6ac4f5094c776af7280f30,0x31872225b7dfd264480a5c70]⟩,⟨[Ajq,AA,E5,AP,Ag,Ao,Af,Ar,AB,A2,Bf,DM,BO,Dk,At,Ge,AK,DJ],[5,Ant,Anu,Atz,An9,AtA,Anb,Ana,Amn,Aox,AAZ,Apq,Apr,Aps,Anv,Anw,Aoz,Aoz]⟩,⟨[Ajq,E5,AP,An,Ao,Ar,AB,A2,Bf,D2,Ah,BO,Do,Dk,At,Ge,Br,EU],[1,Alj,0x4b3d2b4d7515174650c43f00,AAa,AlB,Ali,Alm,AlN,AqE,Ale,AAb,AlO,AA0,AtB,Alk,All,0x1f8e06c1b97b4b09c86c2900,Anb]⟩,⟨[Ajq,DO,AP,Av,Ao,Ar,Bf,D2,Ah,BQ,AS,Bl,Do,Dl,As,Gj,Dy,A5],[3,AlD,0x11287428a365e463cb27fdc80,0xc394cad5809948be20f92880,AlR,AlE,Apd,AlQ,0xf0b3a7c972628a7e09b45b80,0xbb76af63899ef3b0562880,0x451fae75738c0223587c9a80,0x2f0d2f6d02f4017ab2c0a380,AtC,AtD,AlC,AlF,Al9,0x3dbfef035e510a532a0d6080]⟩,⟨[Ajq,DO,AP,An,Ag,Bh,Ao,Ar,BS,Bf,D2,BQ,BO,Do,Dl,As,Gj,C8],[3,AlD,0x3137b93b4ac157e121c34600,0xc423638d17a153260047e6a0,0x13c888e8ee9ffbfe7ad5346c0,0xc0d745cc97de8cf0bf00cc0,AlR,AlE,AzN,0x1b27874346918b0e43164d40,AlQ,0x558af42249d778a6f34c1200,0xe732beadac46a704c92af200,0xab8c89813a20c0cddaea8400,-0x2ba1e324708a9c1cdebbe209,AlC,AlF,AzO]⟩,⟨[Ajq,AA,DO,AP,Ag,Bh,Ao,Ar,Ap,Bf,BO,AS,Dl,As,Gj,Ce,Dc,Ajx],[15,Apg,Api,0xacbedd37b20efac8d0d112440,0x17ac451007209fa3311c02200,0x3562b085a3397875aa0e5e760,Apj,Apk,Aqz,AAW,-0xf7a3aabc975f1bf56833ce30,0x122c3d1c0d923d5d3324e6880,As1,Aph,Apl,0x2abc3abd15a8dddaf2828c5b0,AsS,0x5397a6f5385574793441a3890]⟩,⟨[Ajq,DO,AP,Ao,Ar,A2,D2,Ah,BO,Do,Dl,As,Gj,A5,Ce,Dc,IY,AeB],[21,AAJ,0xfe504452a25fcc00d23bd9200,0x669ddf0a9295be9a73cf9fe0,AAH,0x172e2f2b0881a0189dd481000,AAI,0x965d098bf53f90cb992e30c00,0x79115a72735d778e30c4d4000,0x10896f5717aa484766b0fcd800,-0x31b2874d5419cade9b0ddcc3f,AAL,AAK,0x12e463a586bfef6c692fcf280,0x4e67a45b0d8a962ca0a5b6e00,0x4442bcf23c849bcf4cfe9500,0x2770968252e8139abc107ea00,0x6cb220ec7d766be5302cad80]⟩,⟨[Ajq,DO,Ao,Ar,Ap,Bf,D2,BO,AS,Do,Dl,As,Gj,Dc,IY,AK,Eu,Fi],[249,0x1737b8c5de777db62f6bce6d2,0x4c0bd9dc680ef8ade389dd560,0x7c6ccf9de3756e2312fa3714c,0x32d8b65394d40a43027c3cb80,0xb73c5047fa1909e728c08e000,0xf79c297b554e3bedfa7e0b8a0,0x115e49b2da586baab990ce3800,0xc765e8a9de68bac47017a0600,0x336070f2749716039a3073a800,-0x754c3b175134ac664403f5ceb,0x2148b43abfe986958b6da283b,0x14bccd44fb3e3d05d87f092e2,0x36391808e81a49e30b21bc00,0x30289827316ae1f90a06f7aa00,0x3220d7e42e835bfe2e604a0400,0xdd7c5c8f1fe124f4f4f6de80,0x1ab3d3c700e8f5664dad85c000]⟩,⟨[Ajq,DO,Ao,Ar,A2,D2,BO,Do,Dl,As,Gj,A5,Ce,Cl,IY,AK,Eu,FH],[1,Alk,AlB,Ali,Amr,Ale,0x64ad5adaee9487c434a6040,0x1db14a4060cdad6de32bb880,AtB,Alj,All,Ams,0x4afe3a185831c2a0c4d46c0,AqD,0x203d9f6f43227e0488e772c0,AAY,Alm,0x95fc7430b063854189a8d80]⟩,⟨[Ajq,DO,AP,Ag,Ao,Ar,A2,Bf,D2,BO,AS,Do,Dl,As,Gj,Dc,Ab,Br],[1,Alk,AoA,0x291d19c22ccf4b61247b0880,AlB,Ali,AlN,AqE,Ale,AA2,0x233f33689a1548f459d9da00,AtE,AmF,Alj,All,AmU,-0x4d227441d596829dba516f80,0x102eee53656125e3034bcc80]⟩,⟨[Ajq,DO,AP,Bh,Ao,Ar,A2,D2,BQ,BO,Do,Dl,As,Gj,A5,Ct,AK,AI],[1,Alk,0x33c3afb21f68aa7a83960a80,Azg,AlB,Ali,Amr,Ale,0x183fa2b2645e5b14092ac180,AsQ,AtE,AmF,Alj,All,Ams,AmU,0x7fd019423ed7db85b3498500,AzH]⟩,⟨[Ajq,DO,AP,Ao,Ar,A2,Bf,D2,BO,AS,Do,Dl,As,Gj,E7,Ct,Ab,Br],[1,Alk,0x83bd61f08016c1e964bf8b00,AlB,Ali,AlN,AqE,Ale,AA2,0x4c5c4d2ac6e494557e54e280,AtE,AmF,Alj,All,0x1bdd07c5fe27de2d6bff5f80,AmU,-0x9f5ca7c62f35196003478080,0x394c08159230714427c6d500]⟩,⟨[Ajq,DO,Az,Av,Ag,Ao,Ar,Ap,AO,Bf,D2,AS,Bl,Do,Dl,As,Gj,Db],[3,AlD,0x671abe08fb45620557447400,0x1214f5354e4d85d3e0320d500,0x141fb4ea33a7e10cf36235780,AlR,AlE,Al2,0x2e57621f0bccde2c5c7a6780,Apf,AlQ,0x48c8ffe2653c1ce5ca2b6500,0x2e51b8bd9f6a6287026a7b00,AtC,AtD,AlC,AlF,Al9]⟩,⟨[Ajq,DO,Az,Av,Ag,Ao,Ar,A2,D2,BO,AS,Bl,Do,Dl,As,Gj,A5,Db],[3,AlD,0x533aa30eb54a3e37c28af680,0x170cfbf3dfcc4ec745606cb00,0x12e1b33a8f482ed01a169da00,AlR,AlE,Amw,AlQ,Apf,0x66992859ce34d29a2941a140,0x2461ab407c6cd0a0380dbc40,AtC,AtD,AlC,AlF,Am8,Al9]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Ar,AB,BS,A2,Bf,D2,BQ,AS,Bl,Do,DT,Gj],[195,AzB,AzC,0x1f453b3ac2378ba36918a45f00,0x1b373d4bf4aea1d34e70d49f00,AzD,AzE,0x890bee3536d4084aa59f5480,0x7955708056ecc925e7cc0b00,AzF,0x74f38d6e66bc8d316695ad100,AzA,0x2474bccccb19eadfad5da4200,0xd2f4fd9e0ce9e58834c27c900,0x1d887f22906b8e2202a16a100,0xb4cfa9de299af7dfad7f06400,0x507c8de041b935d26ba274e49,AzG]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Ar,AB,A2,Ai,Bf,D2,BQ,EB,AS,Do,Gj,DU],[1725,0xe694f940a3a1fdce50b6bf4c7,0xa0d862c08ffb0747928b3c9da,0x13fb423d2044d562a5022d90b00,0x356b263a13ec62bb4662334100,0x20ed3a481b520c71d84d9edee0,0x35dfb106de6ff41efe62b338fc,0x8c414922b28ef4daade834480,0x14b743e90ecd9f120d99502980,0x47e805a87e5126c2a0859efe00,0x29c663f630bf2dd4a24d461500,0x6b35edb84ae9645baab9462720,0xdeccbfcbaea649c3619c20700,0xddd2ec0c24b428fa59ab400,0x9736bc4a96066802f77202c600,0x3b93edba396c7c51f87e3cfc00,0x8fa9d812512a8afd51073342a,0x24a7e82f43754874b6e1c2e637]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Af,Ar,AB,A2,Bf,B1,BO,AS,Dp,Ba,Gi],[3,AlC,AlD,AtF,AtG,AtH,AtI,AlE,Al9,Al2,Amx,AtJ,AtK,AtL,-0x3d2831ebc8c27fcc1e54dc30,-0x2fbb679c66ce4f687a4fd0e0,AlF]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Af,Ar,AB,A2,Bf,B1,BO,AS,Dq,Bj,Gi],[3,AlC,AlD,AtF,AtG,AtH,AtI,AlE,Al9,Al2,Amx,AtJ,AtK,AtL,-0x2d3f0f6251286553f58f9690,Ale,AlF]⟩,⟨[Ajq,E5,DO,AP,Ag,Ao,Af,Ar,AB,A2,Bf,B1,BO,AS,E2,DS,Gi],[3,AlC,AlD,AtF,AtG,AtH,AtI,AlE,Al9,Al2,Amx,AtJ,AtK,AtL,0xd6cca4f61f43063a4050b50,AlQ,AlF]⟩,⟨[Af2,AA,E5,An,Ar,AB,Ok,D5,MD,La,Gh,AK,P6,I1,Df,D3,TJ],[1,Alv,AlG,Apu,Alq,Alf,Amt,Al3,Alf,-0xcf6901ab6b56d950df512c75741d0cb7075ccf,AlH,Apv,Aoa,AoE,Al3,Al3,Al3]⟩,⟨[AjB,AA,Pd,AP,Ag,A3,Ao,As,BS,Ok,Bf,Ajy,Bp,Vn,MD,YC,U1,GI],[1375,ABT,ABU,0x3f248f1dd3a57047d23e8e6d243d95c2baa738ce34,0x7ed0439a1e22755241187448706755ef519da5b7aa,0x227a9cfa981a6599bcd5ea205c6ca433d294d888b8,ACr,ABV,ACs,0x1d7c85240800e27b4bdfdf80eb8e106838d244cb53,ACs,0x24bb3c26b3302cbe4cd2c48ff497cbf38c4a8b92f8,ACr,0x34c03c19433eb5dfa5d2a977a9a13b77de79145e,0x9b5bba7ffc31319c9e68dccc89c88f1ea4c5e019,0x1bd0c68dbb8190ddae364c2362de1990dbb814bcf,ABX,0x2b0252fa31b7105f7686a8cfcd934fa6ea8873d72e]⟩,⟨[AjB,AA,Pd,AP,Ag,Bh,Ao,Af,As,AB,BS,Bf,Ajy,MD,YC,AG,U1,AjC],[1475,AqR,AqS,AqT,AqU,AqV,AqW,AqW,AqX,AqY,Apx,AqZ,Aq0,Aq1,Aq2,ACt,Aq3,ACu]⟩]
theorem AGv:WidePrice73.allOkay73 17 AGu=true:=by decide +kernel
@[reducible] def AGw:_L:=[⟨[AjB,AA,Pd,AP,Ag,Bh,Ao,Af,As,AB,BS,Bf,Ajy,MD,YC,Ow,Gj,AjC],[1475,AqR,AqS,AqT,AqU,AqV,AqW,AqW,AqX,AqY,Apx,AqZ,Aq0,Aq1,Aq2,ACt,Aq3,ACu]⟩,⟨[AjB,AP,Ag,Bh,Ao,Af,As,AB,BS,Ai,AjD,GW,Ey,MD,YC,Dh,At,Gj],[4425,0x3a305a7200df38aa4e8153b20f34e37d1afcade284,0x7840ca8b07369d0b71a41d80ef4df2b1e96100c4d8,ACH,ACI,ACI,At1,0x22631ba337ff41e4febed4b1fb4ee978588363600,ACH,At2,At3,0x3775dfe1f2155c096260b8c3b47607220900c1311c,0x931b0c7a03640e1dac39b2b55f180b621cb94ed59c,At4,At5,-0x8eccd9e2bf530cf9940f973a14af68d0818a7d37f,At6,At7]⟩,⟨[AjB,Pd,AP,Ag,Ao,As,BS,Ai,Bf,AjD,Bp,GW,Ey,AT,MD,YC,EZ,Gj],[25,Anz,0x544924c23f540d6ed98612cbbd213ca2250b0658,0xfb93ce483e92677059c908214bbc3a2290d79e30,ACJ,AmK,AmL,0xfe59b282481a2ebffc06d1f22624c7d8f3dd9490,AmL,AmJ,ACJ,ACK,0xba5fdce51921ac5e97ead2cf2385f3975ceb9092,0x3802d1ff9b65cfb7f4b4c2884d228ac6c9341c28,AoD,Ama,0x1a1a4e171c2729a0284714252e5e44bf4af89614,AmV]⟩,⟨[AjB,AA,AP,Ag,AH,As,AB,Ai,AaQ,Ajy,Ac,MD,YC,AjG,D8,Ge,AaN],[13275,ACv,ACx,ACy,ACz,ACA,ACB,ACC,Aq4,ACD,-0x6b19a36a0f7e49bb2f0bb16b8f838e9c6127dde9f4,ACE,ACF,ACw,0xd9cd05a826b9ad79e9389883fbd03fe206e6c7dfaf,ACG,0xf3ec56f4fb5959e1f039aa2f96ab8583637edcd53c]⟩,⟨[AjB,AP,Ag,As,Ok,Ai,AM,AjD,Ac,YC,AjH,XA,Jp,Aav,AW,DJ,F2],[1,0xa018607e4bd2a9ae4dd40cd581e09f401d1bcc0,0x18494c9dd47af918037d7c0e016b012e2270ea8,Alq,AtZ,0x16dc506e9e61bb83a4c0ab01dca717ca485a7dc8,0x1ae7a28e5b8e20fc063eb036d75534bc8ce20d80,Alv,0x6e7257f13980bd93894102b5bc8edb2b8f9ea64,Alf,ACZ,AlH,AlG,Alf,0x39a013796dde3711b5a22a1a6418f6d9b4cc46f8,Al6,Apt]⟩,⟨[AjB,An,As,BS,Bf,AjD,Ah,Ac,MD,AjH,XA,Br,EJ,P6,Jp,BE,G7],[1,0xe312fa7313c4f8e3af64ec6a216930a535d7490,Alq,Alf,AoF,Alv,AqP,-0x16a63d0f28358d8b4a8351c33673e8a105ff75ec,Alf,ACZ,AlH,0x3642ec0e23dca028f4e98fc66e898d9eec583b0,0x1690d3e6b84f0fff244dc67b4b06e9984d960ed0,Ama,AlG,0x204d973ee6d085707c4cf7b94b4d555a62d064c8,0x3dc0851c57daab3183077594df614e3eb00a1370]⟩,⟨[AjB,AP,An,Ag,As,AB,Bf,AjD,Ac,MD,AjH,AjI,XA,Br,P6,BE,Ev],[1,Al3,At0,AqP,Alq,Alf,AoF,Alv,ACW,Alf,At9,AlG,AlH,AoF,Ama,Ane,Al3]⟩,⟨[AjB,Ao,Af,As,AB,AQ,Ok,Ah,Ac,MD,US,Jp,AjK,AjL,Oj,AK,P6,AL],[3,ADg,ADg,Ang,Amk,0x2c29455cd6aa7ca9cf343440ebcf159356d12b70,AB2,0x797ed881d2c5c0a17bf701cd0b269c7970ed8c8,-0xf3336cd9ad994fa39d7425ead42cf67405e5edc,Amk,Anh,Anf,Alq,Aq9,Alv,0x1ab480c6b3b3100e56ac68698f396acde0171ae8,AB5,0x1b030e356e3ac69d97fe47fdbbd92b489b3e3198]⟩,⟨[AjB,AP,As,AB,AQ,Ok,Al,Ac,MD,US,Jp,AjK,AjL,Oj,AK,P6,BT],[3,Ara,Ang,Amk,0xceaf18a51ba038ce675f49be633fc58e5815298,0x67578c528dd01c6733afa4df319fe2c72c0a94c,0x1588c37bdc6943d3289ed3b49007b879ef382c70,ADh,Amk,Anh,Anf,Alq,Aq9,Alv,ACb,0xb80a4f804eeb40989d335a52af8065881d07d90,Ara]⟩,⟨[AjB,AP,An,Ag,As,AB,Ai,Ac,MD,US,Jp,AjK,AjL,Oj,P6,BE,Ev],[3,Ara,0x3c37be1f21423db2887393ac50055b3e9a0352b8,0x26aefaa344d8f9df5fd4bff7bffda2c4aacb2648,Ang,Amk,ADk,ADh,Amk,Anh,Anf,Alq,Aq9,Alv,AmN,ADk,Ara]⟩,⟨[AjB,AA,Pd,AP,Ag,Ao,As,AB,Bf,Ajy,B1,Vn,Aj,AjQ,MD,YC,QZ,Gj],[9625,Aua,Aub,Auc,Aud,Aue,Auf,Aug,Auh,Aui,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Auq]⟩,⟨[AjB,AA,AP,Ag,Ao,As,AB,Bf,Ajy,B1,Vn,Aj,AjQ,MD,YC,Dh,At,Gj],[9625,Aua,Auc,Aud,Aue,Auf,Aug,Auh,Aui,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Aub,Auq]⟩,⟨[AjB,AA,Pd,AP,Ag,Ao,As,AB,Bf,Ajy,B1,Vn,Aj,AjQ,MD,YC,Di,Gk],[9625,Aua,Aub,Auc,Aud,Aue,Auf,Aug,Auh,Aui,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Auq]⟩,⟨[AjB,AA,AP,Ag,Ao,Af,As,AB,BS,Bf,B1,AjQ,AS,MD,YC,Dj,At,YU],[100,0x254c62dc649d09b1713ed9328eeb631ec514eef80,0x4615564976c41be65483dcead3049bb84ac1bd168,0x16a38bf677fe77b0368fd02ab2a059caf6bf06fd0,0xcc99260ee920cd164a836e54e5a51df5aedd2a0a,0x1efdded194a2ec096a31cb093c08aef0e2e7703a,0x11e739b177f9754aeead86f98c48069e2128c4a00,0x20e0bec4e5409f84104921daa517f1684975fdd0,0xac9bcd210963b358022e9b5d7f9162b3b36bf90,0x17eccbeef55f9c3b98b1fce28afecbcb4c9d42e20,0x56cda39eaa3ef0867028d1a5d4ce378265fadce8,-0x1cad0a5bbefa2790a7b25b618acc1de0bf4984b78,0x13169807e1f3148d184e2f420673507ccd0534252,0x24f0eb5325bf42601cf6671c3293a758c5ecf7b0,ABQ,-0x1a111b046e5f0d498489b28e558f5d4f54e8608b,0x326011ef4812a797eacb954cdb90acd8aeb4777c,0x2fbdef2e9543e3727c7967eecb6abc50586cb700]⟩,⟨[AjB,AA,Pd,AP,An,Ao,As,AB,Bf,AjD,B1,AjQ,MD,Ge,AK,PE,ET,AN],[1,0x2fccdee127a962b4334c2a7e1a153386d3c4a18,AlG,0x45da53ecfffdd8ade9a8d9006bff16ccd3212d8,0x21b65a5a05a45fba17a651047a24f1389886018,0x289186c7f39bda560b29b6b49857735386fd75c,Alq,Alf,0x1d48cd250c61fe57de7f224bd3a7a3794c23b7c,0x2faeff7c02de6430c5a6a55f7cc04519dd14cc8,0x1448c363f9cded2b0594db5a4c2bb9a9c37ebae,-0x31919089062feb82e413fda61fd35d230fa272a,Alf,AlH,0x117a278d2c6fcfe4e5ab59c76c785f3b24dfa23c,Ama,0x68e41272e37f92d0388661bb2dc36e72bd6c7b2,0x95b08ad051a8446efb493e6bfa3286792ac5abc]⟩,⟨[AjB,AA,Pd,AP,Ag,Ao,Af,As,AB,Bf,Ajy,AjQ,MD,YC,Dk,Ge,AK,DJ],[25,AmJ,Anz,0x130bb314209c5ba884e2262823744424c93535b78,0xdf732d2d625017d3751864b65092c89e1ce4d18,ADl,ADl,AmK,AmL,Aq7,0x7a2a3365a613b6ba352794d9c2e2031eb9bae754,-0xafc94321cef2799fb95d37f30ca179125a038688,AoD,Ama,0x1063a2e1f38beef088d4ff453f268941ed98f33d,AmV,Apx,0x50161365f97408b156954468e0a649e5278e7b00]⟩,⟨[AjB,AA,Pd,AP,Ag,Ao,As,AB,Ay,Bf,Ajy,B1,AjQ,YC,Dk,Ge,AK,Ot],[5,AmG,AmH,0x300d3ed6c8df386a67265c3eed3092bcb1557d00,0xfb00860971c86c9e6bd9f1d6545503affb13e50,0x19c9fc6cd890a694ea8dd54fd553c1d871dcc430,Amy,Al6,0x65b890836264647b4fb99e0daba41255f55ac1f0,0x16434269f04e91d57c9886ef17dcd0e43f78b8d0,0x186ed714546a57bed76e50f85a2d33d2f1f22e44,ADm,-0x232840a05c96e51ff1df71970286b1d078671ae8,Al6,0x3472093971bfc9681c4330dd96e1b7395eb63d9,AmI,0x205d367631c2b1a08068bd2187eb4281b1a43eb0,0x2e2d2627ef2f12f8243400e33f38912ef768359c]⟩,⟨[AjB,Pd,AP,An,As,AB,Bf,AjD,Ah,AjQ,MD,AjH,Dk,Ge,Br,P6,EU],[1,AlG,0x13d861f2f2c01abc5cf2a6c89516d339e0f837c8,At0,Alq,Alf,AoF,Alv,AqP,Al3,Alf,0x49e7b576b32a2c4dee30f99faef12673c133bfc,AtY,AlH,0x488834588e95058c805dbfa27a6f4a3498954a8,Ama,ADm]⟩,⟨[AjB,Ag,Bh,As,AB,Bf,AjD,AjS,AS,GB,MD,YC,AjH,Dl,At,Gj,Mh],[141375,0x2ac23008e9ce5dd5e7fed62666d26a49436b9d2dc458,0x71cef7f072dd52d44f8abd4bef54920528a8d84ac78,0x62deaedbd04ddf7e8f96cc249e72c28bc39ee3da980,0x244192ffc516e6627d2bb3174d621f2b1e6d989cf0,0x5970a0007b6e2d0954ce8f982ed3b6062bf36ffb6a8,0xcdfa96f49ca23c47ab24d3f6f4c46aa32ce05ab2120,0x2e6833b51b5d35f4274494f217eafb6337011407518,ADn,0x9b24202572666c611cc7baf05c6d7e01d90622b076c,0x387ca1b7adc08ab714001653419e445015779ec744,0xb8a81a4d3e62bbaf31509689ed0e8746d4795409a4,0x221ae52b513568d6a5f1a344df5c713d72bf4614b414,-0x95eeeb3f0c86fc8b6de6c86a048a2f4fbe5a47f1f99,0x116320b0b2c45050734e5c7c1318a36899ecd1ed909,0x107a7279f80cfa9517ee775b6fbdcb174b4525f9c40,0xcce32905270c6003c824f9c5e14aac6bcb835a33f8]⟩,⟨[AjB,AA,AP,Ag,Bh,As,Bf,AjQ,AS,MD,Dl,At,Gj,P6,Ce,Dc,Ajx],[5,AmG,0xd6c7ec5680664dff7d90e25056c00233a8aee1d8,0x1c848082185504b6e5e15090ec87f517ae4f0448,0x424a9f83589a363e5e70a19a4d484cfedf91dc3c,Amy,ABN,-0x16f0d5163261b9408628491ad57017e6ff6e03c6,0x128f08cfe36b656d96344feeae9846ff7a3b8780,Al6,AnA,AmH,AmI,AnB,0x339301e02d0f434bee55531d615fc96f3c434506,ABO,0x6642ad691e2f7efeb2ce484c1d85c51b8227bdba]⟩,⟨[AjB,AP,As,Ok,AjD,Ah,AjQ,MD,AjH,Dl,At,Gj,P6,Ce,Dc,IY,AK],[1,AqK,Alq,Amt,Alv,0x1fde4bd3dc8530ea989002072c989380a6a4c28,0x5cf953ff5f4aa372372d61555c79f71426c659c,Alf,0xed48ea2fa34bbb3603369378de8574e7990cf74,Amb,AlG,AlH,Aoa,0x3a0a8ab9cdd1f4775d3d5814f86c576aefd5c24,AmW,0xabeb684fa0f2132ca476c741518f87279b2738c,0x1663007b3de118067b6f82a249f43ea520174048]⟩,⟨[AjB,AP,Ag,As,Bf,AjD,AjQ,AS,MD,AjH,Dl,At,Gj,P6,Dc,Ab,Br],[3,AB6,0x1b9a5ebf89ff7835285ded595c09e47ea5e96c70,Ang,Ane,Apw,ADo,0x15a0b087d0a67f092bc2ecf803ad48d686aa87f8,Amk,Aur,Aus,Anf,Anh,AmN,AqO,-0x3476583768fe4ae51831b10c0699973232a21158,0xb9f2a7febe9546e46e5ac2aab8f3ee284d8cb38]⟩,⟨[AjB,AP,As,Ok,Bf,AjD,AjS,AjQ,MD,AjH,Dl,At,Gj,P6,Ct,AK,AI],[3,0x2d6750c7f2fec3883c2a52dc518db12fab5463e4,Ang,0xb0963f5964b109516d1d3201ab8bc9a79b8f576,0x4204f0900846211f5d060b01598be89f5c286b4,Apw,0x115d1e00f399e0539ebe78381499325afda26064,0x296a453ccf029e19dd8e063c15704a9748d77e10,Amk,Aur,Aus,Anf,Anh,0x10149028725cc2d82d6a0e775296c4c688c8c9ba,AqO,0x521bec1a890520cb8ad32b104625b4ecfe5c576c,0x1fddf146670c16eab56262194b1dfafa2ef19404]⟩,⟨[AjB,AP,As,Bf,AjD,AjQ,AS,MD,AjH,Dl,At,Gj,P6,E7,Ct,Ab,Br],[3,0x5bc61553cd7d110a08309ed6d33074c90b952b88,Ang,Ane,Apw,ADo,0x313b0f475aa5f73e5420da515fb72d552c93f468,Amk,Aur,Aus,Anf,Anh,AmN,0xe80d3457372369716a3e9e13684c89f314f33a0,AqO,-0x6bab15b67cfd3b4f68ed8bbebead602f7e74ea38,0x2739893f75e8cca36f439984079923612ac237a8]⟩,⟨[AjB,AP,Av,As,Bf,AjD,Ah,AjS,AS,GB,MD,YC,AjH,Dl,At,Gj,Db],[75,ADp,Aut,AnD,AmX,Apy,Auu,ADq,Auv,Auw,AnC,AmN,Aux,ADr,AnF,AnG,AnE]⟩,⟨[AjB,AP,Av,Bh,As,Bf,AjD,Ah,AjS,GB,MD,YC,AjH,Dl,At,Gj,Db],[75,ADp,0x3a2e605d9edc47dde0339cff15a434d639767ced4,0xb596bb4f5501ec8fe56ceb8cbbf7f5e0bac73064,AnD,AmX,Apy,0x9a82f9e32a7eb8a44afb0446021eb4da773fcd10c,0x65a5a9043e87d90bbaba88ef23a337aa6034d99c,0x1939286575d53eec45dac53369dfe170c413eca80,AnC,AmN,Aux,ADr,AnF,AnG,AnE]⟩,⟨[AjB,Pd,Ag,Bh,As,AB,Bf,AjD,AjS,Vn,GB,MD,YC,AjH,DT,Gj,Mh],[5121375,0x275dc2abe6e8b1ef2fd7e9135069d20e91205f8a4ae9,0x69d851e500a39a2f994d2b76acf63e0a2b06f10c69610,0xf4c39b72f4d122f0838714e3ef8a31b3e13a33bc2440,0xdfd9b3dff031548973de344f57f8e09e4e6218d8f980,0x36552afa4b4753451b1695bcd91883003b9be8a9580,0xd38fc5fbdd3a5dd07a15c3095dfa7d10654138b8b780,0x1d25ae167df11701e5c0eecfaa1f12949cdf709195d20,0x6a3291c520057126bb505bd32530ee4263784bfe9d9c,ADn,0x1624e1a20b0dcb0f8c03c0e7989c62e4d05a6a8240320,0x8043d9c107f9cb4b6299833225a9a5d4c68e45388dc,0x1a1b4b5a02ebf276822252a35e5d6b381b6a6fe6a30c,0x4db2a8c65d869aa3e18ab04b28df950a6c33923c3d454,0x14f9aa707a99628c12a590e39cd098b37106cecaa4709,0x254ef34ffd5d8e16e8a508b7e3fed01a6265aeced440,0x1b8bef397d323c428f225a7d92c9fa65d26a1b4b66fc]⟩,⟨[AjB,Pd,AP,Av,Ag,As,Ok,AjD,AjQ,AS,MD,YC,AjH,DT,Gj,Ce,Dc],[15,AtU,0xb787089cee1fd250894c3903c6f812b29f27c1a8,0xc9729ec036c4138a466a8729c990daaee37dcd20,0x89538848635429d7d5d13e6f8cc8bec15d32f9d0,AtV,0x5621448f7358327025b3f4c92795440f13cfbd94,AtT,0x21702e26870a533d20556cfb9d357d6683ddb268,0x6b732131c4974bfbe6ca3c88d2f9b478c0f88378,0x2189132410c5c6b3609483c2ef693d1d5376540,0x474348aca3a4463d2d3b97fe3cbfa1de515b728,0x73013a5ae47fb386bc38edb87da369205e83a454,0x2a41f8481579ab3756eecf7eb18144b63724f5a1,AtW,0xb051754ea92f31f404644f3f68b7b7e05c2460,AtS]⟩,⟨[AjB,Pd,AP,As,AB,Ok,AjD,AjS,AS,GB,MD,YC,AjH,DT,Gj,AX,Ct],[840,0x1a726fd0d2a364c95b447b2ec0125abe8eeb8b878,0x3f004f046c7ce015a01c0dd55badc68add3a7e0cf6,0x966317d2bc95d9423b4b3a969a5d04637cf00d400,0xa8b408ff518dfed35e5a8dee4ae0ac5d48921732,0x12d746ff613b4b08883f5d8c00a8a6e34c55717860,0x1394e71a1b38d849f50dcba0f16ec73cf444970f00,0x14a26b342947df81af351b559af77f575c87edf42,0x16c2791b2165458a6bc93486775b261f5195e0ec52,0x8dbb837de4971a9eb24deeaa4377da3e50f072aa,0x755fc2fe3ab43773d207cd2a45f055e6a41e2600,0xf96b7e5c3cbef5d61e5093f9d49eb68a1cc010c0,0x79583d3f427cf64ca030537890457b55d1d943280,0x5f2ea22c81ad779fa2c789e0f5de3aa09a53b473e,0x191083f874c3a435b48c89c3c464d61094d2ace00,0x34f0c17a0563afbac217acac80110eed02b75a63c,0x630b9c2d92f2973b48fee99ae7d73009bc260fc7]⟩,⟨[AjB,Pd,Az,Av,Ag,As,GY,Bf,AjD,AS,GB,MD,YC,AjH,DT,Gj,Db],[75,AnF,0x439decd0f33d85ca424a792221633a6912d923e40,Aut,Auu,AnD,0x7b5a3fbd66959e934ac2af40aef1b11e65d75c70,AmX,Apy,Auv,Auw,AnC,AmN,0x64cd0208e340f163aae91203a781d3bfb68857c64,ADs,AnG,AnE]⟩,⟨[AjB,Pd,Az,Av,Ag,As,Bf,AjD,AjS,AS,GB,MD,YC,AjH,DT,Gj,Db],[75,AnF,0x462fce24e560a3c2a92e87737a5d98c45fa2f5d10,Aut,Auu,AnD,AmX,Apy,ADq,Auv,Auw,AnC,AmN,Aux,ADs,AnG,AnE]⟩,⟨[AjB,Pd,AP,Ag,As,AB,BS,Bf,AjD,AjS,Vn,AS,GB,MD,YC,Gj,DU],[173200,0x154d1f956e39e35dfd0895e1bfd7ed169fdfcf862f0,0x1a1c3fedbc110cc3aadc7bacdd670219c39174dc7a28,0x1cf4999b90f0042c0ea3a301b4f2f48af1f9d31ecf8c,0x79206254afb3bd8ef6ce053059174cc5d857d24a800,0x6c7843b8b7cd8fa9a554070f4631cb6e018605a661,0x8f6aaff7b2780e50be631a5ef52f54f83d3b1028d5,0xa57ef31c1d2fdd2a4bdc8553509f075dc3954574e38,0xfc58ccdb18b67594822d357a0ef08a9c2d61a0c5e00,0x342d6d5ee0ad741715521be475c40604bfeb317b721,0xe837d7da454009c5b21499a70ecb24944f533cf6e,0x64842bf30e37b045788e66f377c9a60e89cb610284f,0x1242438b4ad0d7a4de94102301f9ab99842ce6b82b1,0xebff193f873a4e67af065010c02d055ee84051b3f0,0x3b6e52e9d0075167c614ae2ccdfa31e325605f8990,0x14301063729df4ed29225632b983e220f963f861c00,0x35cd4ade70f3a73952394cc74f31017b2e9cf0c70e6]⟩]
theorem AGx:WidePrice73.allOkay73 17 AGw=true:=by decide +kernel
@[reducible] def AGy:_L:=[⟨[AjB,Pd,AP,Ag,Ao,Af,As,AB,Bf,B1,Aj,AjQ,AS,MD,YC,AjT,LC,Gi],[75,AnF,0x35afd20be2043b514adfde50334eba21dd827f920,0x49de54a588fb578e9d12fc5616833e066a98e248,0x964986eca002c23de69306bab5ee1b13a6342542,0x27e0a0dca5e7cd356dc081b3d42bd183e28ff2b2,AnD,AnE,AmX,0x37347307fd0d7a843c69428370e124c7e1d21948,0xa1d2104ef8cd7822820bb1a7a7984c8878353970,-0x1564e023b7d88cd4f64c11d21f4d2b24f79313be0,0x10fc5bd082955a57c59af19cee73c3a43981cfc02,AnC,AmN,-0x1bbf7ae31cafa59605fbbd77d998b3cfe40793a2c,-0x1bf94a254b75c74514ef22e5eb308a5713cfb33a0,AnG]⟩,⟨[AjB,Pd,AP,Ag,Bh,Ao,Af,As,AB,Bf,Aj,AjQ,AS,MD,YC,AjL,Oj,Gi],[75,AnF,AC0,0x1db45f058b56f58b398b93ecef68ba334f8a67a8,0x31af3453fd58ee43cff855764bfdd44d7e7049f4,ADt,ADt,AnD,AnE,AmX,0xb261cc6af7eb1ce3c75e78cf16423df7a25aa76c,-0x150c8c3877dd4410ef8503014cfef61d515cf6c8c,0x11ad03a7028bebdfd3290f3e93102db385ee09aaa,AnC,AmN,-0x11bbba558391d1a19c1de989914170f8e6561dfa4,AmJ,AnG]⟩,⟨[AjB,Pd,AP,Ag,Ao,Af,As,AB,Bf,B1,Vn,Aj,AjQ,AS,MD,YC,DS,Gi],[475,0xef48553096589c119b47052d12ef35053dd9378d,0x153928115e61dace64dde5aa377ae63ddadfdb69de,0x281be87ba6f105d6dcbd1e940d0f5a3c7505a8020,0x3d49a7801ea301c4bbfa0dec1ed6d3865d622849c,0x10b214af13a8c08d9e25193dcaf17dcbdb779c488,0x550a520af9e0ed23edb841215a561f6f1d81a5f80,0xcc2955ba6e31104bc9e9e8bd54b99f9539592306,0x71ea27cb45a71b538da4b7b82956e30e4ba7f0670,0x164bc968857d209b8eea7a5729f2aadd40f54600a,0x1157c70e083d4e1e15d1a1054726c227ef3cad6,0x3b32e91054d82b59e75e46e938166f462c466a332,-0x8835f133cb243bef1c8f320f53498deb8c9d3667a,0x676fc315e1817d4d26bc61554e52cf61aae135ebe,0xae6dfacf3a7c00d6179f6f78d25ede9b98ac31f4,0x20fbd03dd5408e1b5661c7757fb205611d885194,0xb12ad596dde9ee0ad9ea87b026de16d228236f1a0,0xe2c6301d4502785fcf40adae463afe7da4046540]⟩,⟨[AjZ,Ac,Az,Af,Au,Cj,AA,Ao,An,Av,AB,Be,A2,Qf,O7,W1,Abm,MJ],[3,Arp,Amo,Amp,Aod,Arq,Alg,Amp,Aoc,Aoe,AlA,Al4,AlI,0x43a4138f01a66ff69cf4,Alb,Alc,Ald,Arj]⟩,⟨[AjZ,Ac,Az,Af,Au,Cj,AA,Ao,An,Av,AB,Be,A2,Yd,Qi,MJ,Abr,Yb],[3,Arp,Amo,Amp,Aod,Arq,Alg,Amp,Aoc,Aoe,AlA,Al4,AlI,Alc,0x611757bbd0b080434dde,Arj,Alb,Ald]⟩,⟨[AjZ,Ac,Az,Af,Au,Ql,AA,Ao,An,Av,AB,Be,A2,MJ,Cj,Abr,Abm,Z9],[3,Arp,Amo,Amp,Aod,0x3954009da0a70e46d352,Alg,Amp,Aoc,Aoe,AlA,Al4,AlI,Arj,Arq,Alb,Ald,Alc]⟩,⟨[AjZ,Ac,Az,Af,Au,Cj,Av,Ao,An,PC,AB,Be,A2,UO,O7,Ar,Abm,Ob],[3,Arp,Amo,Amp,Aod,Arq,Aoe,Amp,Aoc,Alg,AlA,Al4,AlI,Alc,Alb,0x49f035350c8fcefee8c,0x232453cadf40750c8c00,0x1e127eb6c15b14400ea53]⟩,⟨[AjZ,Bb,Az,D3,AK,D5,BN,Ll,IZ,BF,K4,AN,Ar,Nc,Np,An,PC],[1,Amz,0x4240bc4d82f2931d08580,ApO,AmB,ApO,AEU,0x3201290ae21c42fe5108f,0x32061abbd5b0d9e5b9600,AmO,AuE,Aoi,Ak6,Ak7,Ak8,Au4,Ak9]⟩,⟨[AjZ,AkD,Uv,K4,Fc,BN,Ll,AK,BF,PC,Az,AN,Ar,Nc,Np,An,Gn],[1,AoP,0x22ad13166f3f69c7c2f00,0x374f419d78d32ede6ce3,AEV,-0x203deac144a81f092700,0x3d8aa3274949b075a28f,AmB,Aln,Ak9,0x1132088a874c05b2ff980,ApA,Ak6,Ak7,Ak8,AEL,AEV]⟩]
theorem AGz:WidePrice73.allOkay73 17 AGy=true:=by decide +kernel
@[reducible] def AGA:_L:=[⟨[Agk,Bi,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Be,Wk,Ahx,Ahy,Ahz,G1,IL,AhA],[59,Ao1,AwH,AwI,AwJ,AwS,AwS,Ao4,Ar7,Ao5,Aqa,AwL,Ar8,0x9374a2e65bc94a3c12caaa603a6700,Ao2,Ao3,0x33bc864d33e269ca4aec437e2e4fc,Ao6,0xa3deaaf4faf17cd996ee22bbdd6680]⟩,⟨[Agk,Bi,AP,Av,Ag,A3,AhB,Aq,Ahi,AO,Gs,Bf,Wk,Jw,Ahy,G1,IL,AaL],[1,Ak1,Ap9,0x345564cb349dcaebe0fd78bd2e800,0x31215eb6f2bfcdbfc98134911efe00,Alr,0x19c5f6eea94fa27dca3b62eb9ac00,Ak2,Ala,ArI,Alh,Ala,0xee2acdb2119addbab0da904cbf0dc,Ak3,Ak5,0x61defdcb9ddad6aed91eb80ee0f34,Ak4,ApW]⟩,⟨[Agk,Bi,AP,Ag,Au,Ahp,Aq,AA,Ahl,Gs,Be,Wk,Ahx,Ahz,G3,AhC,NK,AhA],[67,0xd7137a7f704b1f363bd8580ae3e367,0x5f4337798462f10787b9d66b67b3880,0x9067dfaa03d9752a087117f4c316000,0x1661fee778fcd111abc1c22ff796b00,0xc769b6ab47f8581f58f94bb2afb180,0x952563f35b292a24bccc490c2401b6,0xec23431f52b86d81a425272b98080,0x273448d1bd53355f452a04aa928180,0x50f1bb858bbe1a530f2282abf20300,0x131ca19bf9e237fe472109850aeb600,0x13015279f7120bff42b5c696ddb0094,0x7f91271c9ca8804a193d65f8d56b80,0x6a964035b708fb9474a988e45eec80,0x31972fa3a51e5b53859724c5067b60,0x4bd49e5ca1703af62d9e6d495e1764,0x158dcdcbca2c317ba4cf096bdcb3e2,0x9c2d6fd95c2756e7fa40ada96567e0]⟩,⟨[Agk,Bi,AP,An,Ag,Au,A3,Aq,AA,Be,AhF,Wk,Ahx,Ahy,Ahz,AhC,AhG,AhA],[1,Ak1,Amv,0xa22cea672736557b0f80cbe666ce0,0x1d034d023f7538dad2968bb1f64480,0x27bbdcafefb01a81ed1b8dd5e3e80,0x93cd90655c8aa35b24921f57bd500,Ak2,Aom,AwV,Aok,0x1ffb163cc71dc9cc5eff78efe90dc,0x30532eff7d7550abdb2f5979c2280,0x6c3560c4e234f0911a5916853d80,Ak3,0xb58835a0de8357e2346f3ad0394c,Ak4,Anl]⟩,⟨[Agk,Bi,AP,An,Ag,Au,A3,Aq,AA,Be,AhF,Ahx,AF,Ahy,Ahz,AhI,AhJ,AhA],[6,0x1342b316e006ba32b51ed63677c04e,0x8c01a63efc7e4b07dbc570c7bc7400,0x36d1c3bb495eca37d40065c96adaac,0xa215a5b6b21429744be778d1ce35d8,0x8e75e96948c741a671a6e8339c46c,0x376d162602b3fd422db6cbc0e6fe00,0xd5b3a9f586707984e0aa704e87a6c,0x3ed289e5bcb21c129cf0c11e49340,0x216cbc3d839346bb224504498cb100,AmC,0x101f803c029a21a3ac41c9feaa3e24,0x9fe76f2fe394f0fddafd5caf8d44c,0x1097b39c3f7d82dd22a1cdbe0845b,0x98b8b7b42101687902dbfd7511900,0x5c0f64c9e8c7984e1ae950c20446d,0x1ee21b68c5fa8bad572102095acc4,0xa9506b50607eeb56257dcb3319d5b]⟩,⟨[Agk,AP,Av,Ag,Au,Ao,Ahk,Aq,Ahl,Ai,Aa4,AhF,AhK,Sn,AhI,AhL,AhJ,AaL,Ac7],[1,0x16ae14f01ac886e11da910c8f95020,0x31a455c6c113ad5169eb1a07739bc0,0x3776fd3e8965155792cf15615f7b40,Aom,AwW,AwW,Ak2,Aom,AwU,Ak1,Aok,AnO,AnR,Ak5,Ak3,Ak4,Asa,Asa]⟩,⟨[Agk,AP,An,Ag,AhB,Aq,AA,AB,Bf,Aa4,AhD,Sn,AhI,AhL,AhJ,AaL,Br,Ac7],[1,Amv,0x17fbaf6634e653d0d6d250a3cf5700,Ap7,0x1343af49d6d12eb4fbf6a5f2df500,Ak2,Ala,Alh,Amg,Ak1,AnO,AnR,Ak5,Ak3,Ak4,AwZ,Amg,AwZ]⟩,⟨[Agk,AP,An,Ag,Au,A3,Aq,AA,AB,Be,Aa4,Ahx,Ar,Ahy,Ahz,Yn,AhS,AhA],[1,Amv,0x12be6c9f27ff7e1cb402e248169c00,0x1c68a938a77d5b0bdfd9276070a400,0x44ba927c6e29b14f709e5d1ef2000,Alr,Ak2,Ala,Alh,Amg,Ak1,ApV,0xf326416a5927b6dcdc31b9fe5d38,0x2e9754fb67909196729697571994,Ak3,0x86e38c5719ceff4f2bc87a03088e9,Ak4,AmE]⟩,⟨[Agk,AP,Av,Ag,AhB,Aq,AB,Ahi,AO,Bf,Aa4,AhD,Ahy,Ahz,Yn,AhS,AaL,Ac7],[1,Ap9,0x479914150b6ef9a0dcf41eb00dd00,0x325599ab902ce0ab19409ef04cf300,0x2d09a6388020d132c63208de7a100,Ak2,Alh,Ala,Ank,Ala,Ak1,AnO,Ak5,Ak3,Asc,Ak4,0x7d9caed6e54ef2908c06901da8080,0x47c1585a41c503660eea601c5a148]⟩,⟨[Agk,AP,Av,Ag,A3,AhB,Aq,GY,Ahi,AQ,Bf,AgY,Ahz,Yn,AhS,OQ,AhT,S3],[1,0x143aee776b5b4a6f28c56bb73eefe0,0x2c8c42331c2311d5e13b8830ad160,0x2be0dce55094be2327761a93719fe0,Alr,0x1cfeb5cc7e7996cd8382cf490e180,Ak2,0x4ea989a86a15b7efebe540946afa0,Aom,0x2732678af6d3c71f4e3a511ba6040,AwV,Aok,Ak3,Asc,Ak4,Ak5,Aw0,Aw1]⟩,⟨[Agk,AP,Ag,Aq,Be,AM,AhK,Ahz,AhS,OQ,AhT,Sr,Yw,AK,AhM,AW,AhN],[3,0x39ec075f9ee1d158f716e2056db000,Am0,Am1,Asf,Ar6,Anm,Am2,Am3,Am4,AnS,AnT,Ak1,0x62eb26d8c06a5f7672fb02ae7c2200,AmE,Ar6,Amq]⟩,⟨[Agk,Ao,Ahf,Aq,Ahi,Gs,Bf,Ah,AhD,Ahz,AhS,OQ,AhT,Sr,Yw,Br,AhX,BE,G7],[21,Aw5,Aw5,0x2ebf4d2db5689a95112548912dac7a,0x10e9ea0c9f1c42a28cb6f8ea9d8e00,0x195edf12eeaa63f3d312755fec5500,0x5fd82e4785a02443c80cd7dc277a00,0x24fd5396d267d631c2eaac6886bba00,-0x2d6aacc408ce5f26224db660492aa00,0x2168682f67384eda78a01f719bd780,0x6c175feeb4ece8deb0f38720bdcae,0x17c48d5658cf1df175766eac02bebc,0x2eeb542d3dd5ebf64ebe9055b390dc,-0x1f63c17711c5be3ea07fcc41d8c922,Aoj,0x4eee443ae683e1a13b55def189ec00,0x2d14027af3f6c1c8236244ab1b6d800,0x428f1153cfb1b27152326d858e1c200,0x7ec4b605c2b0287552e5bd735196800]⟩,⟨[AiO,Bi,Az,An,Av,Au,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahx,Ar,DW,G2,Gd,AhA],[3,AlZ,Am7,0x104d89d5d0ae1ff800,0x109a3e2b9a3f976480,0x3520ae16f5b85a9c00,Ayh,Ayh,AlV,Amj,Ami,Am5,0x45135db0bb809f6546,0x13e6871a97e7a59600,Al0,AlU,Ayi,AlW,Ayi]⟩,⟨[AiO,Bi,Az,An,Ag,A3,AhB,Aq,Ahi,AO,Gs,Bf,Aiv,DW,Aby,G2,Gd,AaL],[1,Alo,0x297ac72d854ba38400,0x1d80c00c5beeec6e80,0x586dd79fd05f35c280,AlM,0x27e0b7c46bc17b000,Alp,Al8,0x21ee6f967fdb56b800,AlL,Al8,0x2c9311bb263ce289c2,Alt,Als,0x134611f6282ea517f4,Alu,AsC]⟩,⟨[AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,AhF,Aiv,Ahx,AbA,G4,I7,EQ,AhA],[3093,AnV,AnY,AnZ,An0,Aqu,Aqu,An1,An2,Am6,An3,An5,An4,Ayj,AnX,0x528e3b038c5ed1d1dcc0,AnW,An6,Ayk]⟩,⟨[AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,AhF,Aiv,Ahx,Aby,AbA,Qp,AiX,AhA],[3093,AnV,AnY,AnZ,An0,Aqu,Aqu,An1,An2,Am6,An3,An5,An4,Ayj,AnW,AnX,0x31c92d67e0cdae16a1c4,An6,Ayk]⟩,⟨[AiO,Bi,DV,Az,An,Ag,Au,A3,Aq,AA,AB,Be,Ahx,Aby,AbA,Ai0,Ai1,AhA],[3,AlZ,0x2524a9decff5e7b9c,Am7,0x8f4e5e338601633f80,0x6f0c0b3201d12afb80,0x252be4eb4236425000,Ax7,AlV,Amj,Ami,Am5,0x1be0ebb071a8b1bc00,0x5d0bb7e4c804b0a88,AlU,0x2529cb59547c6ecd46,AlW,0x14e8b0c4553e854d00]⟩,⟨[AiO,Az,An,Ag,AhB,Aq,AB,Ahi,AO,Bf,AiT,AhD,Aby,AbA,Ai0,Ai1,AaL,Ai2],[3,0x7c7055888fe2ea8c00,0x4b36432b538b066180,0x1094986df711da14780,0x14c61f6e947605fa00,AlV,Ami,Amj,0x802d66c2f9fd0e1400,Amj,AlZ,Aos,Al0,AlU,0x21afdbe62efe507e9d,AlW,0x489b3a7b922c784300,0x31603f194fee947a64]⟩,⟨[AiO,Az,Ao,Ahf,Aq,GY,AA,Ahi,Gs,Bf,AgY,AhD,AF,AbA,Ai0,Ai1,AaL,OQ,S3],[5415,Aym,Aqv,Aqv,Ayn,Ayo,Ayp,Ayq,Ayr,Ays,Ayt,Ayu,Ayv,Ayw,Ayx,Ayy,Ayz,AyA,-0x1f3b6fba454bad718dabb]⟩,⟨[AiO,Az,Ao,Ahf,Aq,GY,AA,Ahi,Gs,Bf,AiT,AgY,AhD,AF,AbA,Ai1,AaL,OQ,Ai5],[5415,Aym,Aqv,Aqv,Ayn,Ayo,Ayp,Ayq,Ayr,Ays,0x106320a2e5b63b98c21c2,Ayt,Ayu,Ayv,Ayw,Ayy,Ayz,AyA,Ayx]⟩,⟨[Ajq,AA,AP,Ag,Bh,Ao,Af,Ar,AB,BS,A2,Bf,DM,Bk,GP,Ajr,Fk,Ge,Ck],[295,Atj,Atm,Atn,Ato,AAx,AAy,Atp,Atq,Aoz,Atr,Ats,Att,AAz,Atk,Atl,0x32fe0d23fab4e4d0af27bd4ed,Atu,AAA]⟩,⟨[Ajq,AA,AP,An,Ag,AH,Ao,Ar,BS,AO,A2,Bf,DM,Ac,Pd,GP,Fk,Ge,Cp],[1,Ale,AAB,0x13eddbe1bda7477603c2b600,0x713cd24671ec7d0001f4b180,0x64f526ef8ac0430b6e4e200,AlB,Ali,Alm,AAC,AlN,Alm,0x27a55d7bc322229cde137260,Apn,Alk,Alj,0x100703dbcc17e45b0b45f82d,All,0x122a87ba8f6dd66298dbec00]⟩,⟨[Ajq,AA,AP,Ag,Bh,Ao,Af,Ar,AB,BS,A2,Bf,DM,Bk,Ajr,Fl,EX,Gk,Ck],[295,Atj,Atm,Atn,Ato,AAx,AAy,Atp,Atq,Aoz,Atr,Ats,Att,AAz,Atl,0x5a6cdc7f2c35833bf1a47cd12,Atk,Atu,AAA]⟩,⟨[Ajq,AA,AP,Ag,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,DM,Bk,GP,Ajr,Fm,Ajs,Ck],[885,As7,Ata,Atb,Atc,0x392fac87fba2e73c11b891149e,0x284b1d19873840925b836330be,Atd,Ate,Atf,AqG,Atg,Ath,0x11bb0c196ebc810c531a2df342,As8,As9,0x98fa276bf01eae720d7737ec7,Ati,0x161cbdc307339d03845f457380]⟩,⟨[Ajq,AA,AP,An,Ag,Ao,Af,Ar,GY,AB,Ap,AQ,Bf,D2,GP,Ajr,Gy,XA,Ck],[6,0x13bc9755ca015be1916798d8,0xa21d5724dca53e2861c2c3dc,0x120d37226b5713a5445d94770,0x16778942ff3f0160d02488770,0x5da24acb87d7b1c7f2c22a64,0x40509d5acbace9098886d824,0x2ff89a11b12405734e41a008,0x973f9af508cd867ddf68b94,0x7f33dfdb597a7ebd516ff00,0x139a7dd00807b9eea7832d00,0x86f5bf640a2bc4c244f61824,AzR,0x4bba37e3039b42ef633808e8,0x658bbe909f4fd15b02155cf,0x8f38e2d718783be877cd74c,0x67c5b4f8a0eaf17a1626123,Ali,0xf4c4a167b7c80d4379e2d1b]⟩,⟨[Ajq,AP,Av,Ag,Bh,Ao,Af,Ar,BS,Ai,D2,BH,Ac,Do,Gy,Os,XA,Cp,Ajt],[3,0x91c99422991d291e53492150,0xf953de04132f8cffe90d08e0,0x13da43db7b9306a0a2a77a3a0,AqA,0x37c92f9f88c971d5efbb7ca0,0x292058e72ab40d76ba9dd380,AlE,AqA,0x6ede5281dfc03810c487ab40,AlQ,AsZ,AAD,0x3352dcaf08f1556015c4e800,AlC,AlD,AlF,AAE,AAE]⟩,⟨[Ajq,AP,Ag,Ao,Af,Ar,AB,Ap,BS,Bf,D2,Ac,Do,Gy,Os,XA,Cp,Br,Ajt],[177,0x21df18841ef1be3104daaecc00,0x2d099ea6dd608a11ec37fe7400,0x9e2e5399e76431aaf5c372c60,0x681fbbd20c754f8be1e613200,0x58725c109e9a6a0c9848ff0ec,0x8ded1014c5a234a7b287d480,0x2424d7f78ece3ed004d9daf80,0x5c9a94a7a757a5055b9e8e00,As5,0xb0030e10bb18c4d14306523a0,-0x4b3716ee89cecebe11745dc4c,0xbd418dc570f9ead2504617800,0x17a8e2d050e6c5738e4ad94e3,0x10810e23c951dae749ce2cf42,0xebdba02c519bc576eb6d52d2,AAG,0x7c76cd7690c46acc45b335200,AAG]⟩,⟨[Ajq,AP,Av,Ag,Bh,Ao,Af,Ar,Ap,BS,Bf,D2,BH,Bk,GP,Ajr,DR,UT,Ck],[30,0x5a721a3c0b440c375ae7c8a89,0x7ac2c3e41299e0cb2cbcdf6c6,0x9cc09c2272dfc2fa9c9628cba,0x1b67c85caf8fc92a21a452723,0x27732bb387cbf8df349ca040c,0x1e49a5804cfe9a23b36a168cc,0xefdb025875b41b4087482028,0x55f12cca3716bdcc92f614b8,0x263dccebcdd44b1f931fc177,0x1633ce0e48b5245eb2145e20c,0x1dd520c1c040f1a14c71e28c0,0x80cdad94b5fed3dcc66883,0x95d7455605957ef31aafeb34,0x4029741ae4125ce2979292ba,0x2cc1c6e337a592b8a570347c,0x3e5ba94b11387c51a77257f70,Ana,0xbcdee670ed9ea35b6a1ad1ee]⟩,⟨[Ajq,AP,Ao,Ar,AQ,Bf,AM,Ah,Ac,Ajr,UT,C6,OR,Dq,Bj,AK,C8,AW,J5],[3,0x95e59d17a92992cff56c0080,AlR,AlE,Azu,Apf,0x130619b9682500988d63fcc00,Aqx,0x5110266986ca0212a7ed07dc,AlD,AlF,AlC,An7,An8,Ale,0x1141c86e5a90837a15d261c80,Al9,0x11d97f54534228d36f65f9080,0x6193d13672b72e0566c6780]⟩,⟨[Ajq,AP,Av,Ag,Ao,Af,Ar,BS,A2,Ai,Bf,D2,Ac,AF,Ajr,UT,C6,OR,DS],[1,AAB,0x685089542f084077e4110780,0x38f9e6ef956988c4cc7a2380,0x1181971b6609d4812a28fc60,0xc9ea4ddf15808616dc9c400,Ali,Alm,AlN,AAC,Alm,0x7d5f80a16a23236aa69bb3c,Apn,AoB,Alk,All,Alj,AAM,Atx]⟩,⟨[AjB,AA,AP,Ag,Bh,Ao,Af,As,AB,BS,Bf,Ajy,Bk,MD,YC,AjE,Fk,Ge,AjF],[1475,AqR,AqT,AqU,AqV,Aq5,Aq5,AqX,AqY,Apx,AqZ,Aq0,ACL,Aq1,Aq2,AqS,0x739cf95a9456559f326e41f1353b7c4529ece1df1,Aq3,At8]⟩,⟨[AjB,AA,AP,Ag,Bh,Ao,Af,As,AB,BS,Bf,Ajy,Bk,MD,YC,Fl,I9,Gk,AjF],[1475,AqR,AqT,AqU,AqV,Aq5,Aq5,AqX,AqY,Apx,AqZ,Aq0,ACL,Aq1,Aq2,At8,AqS,Aq3,At8]⟩]
theorem AGB:WidePrice73.allOkay73 18 AGA=true:=by decide +kernel
@[reducible] def AGC:_L:=[⟨[AjB,AA,AP,Ag,Bh,AH,As,AB,BS,Ai,Ajy,Ac,MD,YC,Fl,I9,Gk,JH],[3075,0x47aecdff915dcea105a4c96d2aac627f22c43b44a0,0x9023817e7dd47efc85b48854353cbc12f5f6ae0d88,0x9ae29987b6a8c0775eb2d49ef7b688b56fd7644648,Aq4,0x5f64fd2a3b978949532b1e2727e3f096fd1cc5830,0x226862e112936d6c02b57f67999a6cb7e7ba59e380,0x2f84b2c252a0d22d242fd633fb4bbe1235d60da28,Aq4,0x89f147cdbebb40c79c62360a29650f0025bab59f08,0x9f62960e37ebdd8c9fe458976fbd8afca54376a41c,-0x18cefa769438bbbee2668152c4ada8fd2c332d9e54,0x46ff0443cc8b9390b7a98e2a3133c59e9c636c064,0xceca14253ed58cbe9e6180f7f28f4f0e6988fee4,ACM,0x60d0a277de83da17f73f42efb5fa0c306fc2d5a25,0x5bc107ad86de7920073953beeef121ea69f0efb40,ACM]⟩,⟨[AjB,AA,AP,Ag,Bh,AH,As,AB,BS,Bf,Ajy,Bk,MD,YC,AjE,Fm,Ajs,AjF],[20100,0x1d48f99f0aff4c9c51ea5888b236d0d328bd6fa0b80,0x39e8284cf47d1da5179a3a2ce3c79e652a82d2bb4dc,0x50a6e526afe33fc79fa4ce8e6d9d371daddf32ce050,0xd78d3c4c087c5bac1eeecde91408e25853408f6c48,0x6ed7cc31eb0aaa90669291da6055bcb755d49164e4,0xe0e8c4c5732dd17d5663ef9ef248d3228090261a00,0x3bf792568268e3916a47a81b919e50cfca701205c,0x1e8961e41edf23829bc05a92b91879e5d6849f9004,0x12c8ec1e9ea811aacae3bf8ddf220e029f277983720,0xfaa9946289ef8399ed73a075dada228a184fe9a458,0x50c6ae44792b3920608fc63f47cc1b9b0b3e345c94,0x1d0128c448a32b1d76bd76f523b5ee64b3670e7930,0x547b2453e62869e3ba75e1f4e7c708e1fc4923730,0x278d6e14df96a5964759d839586497b6212bb1d05c,0x51d738ff9570ef1f4500c2d3badfba70faa130347d,0x257c20cb93324d94e3bb529a7db6cddb156d5baf00,0x7964a714750794b58c5a9b0d134452271bcce204d9]⟩,⟨[AjB,AA,AP,Ag,Bh,Ao,Af,As,AB,BS,Ai,Ajy,Ac,MD,YC,AjE,Fm,Ajs,JH],[4425,At3,ACN,ACO,AoG,Aq6,Aq6,At1,ACP,AoG,At2,0xf684b76c729b2975fda24d7e9f631fc5296579f674,ACQ,At4,At5,At6,0x5c935b145e877b9b84f7852e00d347619eaa565c2d,At7,ACR]⟩,⟨[AjB,AA,Pd,AP,An,Ag,A3,As,GY,AB,AQ,Bf,AjD,MD,YC,AjE,XA,AjF],[25,0xb4cb9a7615525131eb5d4eadab87c5027f7345c,0x1279459592e628ba7c93bed9836af5ac9ef2a18,0xd108018634474999eb5a6ef80b49131f60de4ff0,0x243e2135b615c0b5658c08f97be2a72c739f1d950,0x201c332c83e0d0422397cd17a428d556bf431ab68,0x3f6362986ca3852671712d7a2e08a43282ec07fc,AmK,0x31f16f31f225538517214df3b1453fbfab7d3c6c,AmL,Aq7,Aq7,0x89e4d1ca311f01b2a6458fdf60f5102aec5c8784,AoD,Ama,ACS,AmV,ACS]⟩,⟨[AjB,AP,Av,Ag,Bh,A3,As,BS,Ai,AjD,Ac,MD,YC,AjH,AjI,XA,JH,AjJ],[25,ACT,0xe4a8e093d18c8cf4727caf51b52853cbdd768b38,0x22705b3e4649caf39e66999b79fbf4add6cbe1f90,AmL,0x94a114d36acef7e9d70eaa952a85cb7f89fa7100,AmK,AmL,AmX,AmJ,-0x21744f2ed8242afbb3a9a05fda4e7da024b11bc,AoD,Ama,ACK,Anz,AmV,ACU,ACU]⟩,⟨[AjB,AP,Ao,Af,As,AB,Kc,AQ,Ay,Bf,F0,AjD,Ac,YC,AjH,XA,Jp,Aav,Ot],[255,0x23f1df8a27685b6280fc50078e7c6a29517506d00,ACX,ACX,0x2da739848b88eb18ad6db1c925b7aa79a15b28980,0x2908a04d0682e37fb2ee3a4f39de094a6e50ad18,ACY,0x88591aabb82762ba06745af9dff7b75ece02df7b8,0xba0eaae2847154a378a7eede2449a6c65ef9fc150,0x15f9286439de4f33f72ba6fe61942f224b4070d10,ACY,0x5f1c627ecd5d3f1e13f9dd0db93ea328102894920,-0x20eaa9fafe1bd264eb75467051225bd94861e01e4,0x6f59218dbfb0adbf96ad1d7d3eeb6ceb5f1ee2e8,0x1305ad4c8f790c9f9d985f69250c8708033b50ea0,0x79bdeeb6c96d1d9723cf2f6db9e9c699ae486c40,0x8074fa889162c4f696ba5650c97db8c223e5ca49,AB4,0x819bc94f1c1a99e6fa760a08d840f5dd78689d6d4]⟩,⟨[AjB,AP,An,Ag,AH,As,AB,Bf,AjD,Ac,MD,YC,AjH,AjI,XA,JH,Br,AjJ],[75,AC0,0x484a24aa3de78488e26acb59858f2e2e4011d2a50,0x605499858ba270c66ac76746ec7a80043dc950238,0x8d0d10744a533de92e543f1d9a95a627dfa1c70,AnD,AnE,AmX,Apy,-0x9ae6e3ac3355bff908be78a72374830d90dba634,AnC,AmN,0xf0a456453017413e69c662c6501a27a0b1e93d94,AnF,AnG,AC1,AmX,AC1]⟩,⟨[AjB,Pd,AP,Av,Ag,Bh,A3,As,BS,Bf,AjD,Bk,MD,YC,AjE,I8,UT,AjF],[25,0xde2fafa2140255eb58ebc01d9b4116ecc77e0,ACT,0x82dea6724c1a2fe2657b3904fdc9567de24cafec,0x1c53b04a8640da50fb765f4e403de1a1cfe67c054,0x3cdbd38a720cb3a76a3b39945e4867eb531229cc,0x96b859c658513a999249449b282ab3598c4582bc,AmK,AmL,Aq7,AmJ,0x2fd9b524898663bd39e48566cf1e24733605a6c0,AoD,Ama,0xc8a2180d7e369c09bfd5697350a7724bce0a5ff,0xd3120154aecdc60f5938de32bb4b47dc62bfa21c,AmV,0x2469191822855b79da3a0a8e9abfd54ce917017f]⟩,⟨[AjB,AP,Ag,Bh,Ao,Af,As,AB,BS,Ai,AjD,Ac,MD,YC,AjE,I8,UT,JH,AjJ],[4425,ACN,ACO,AoG,Aq6,Aq6,At1,ACP,AoG,At2,At3,ACQ,At4,At5,At6,0x2d633142e9276a5af715eb2ea4a298c6e2105a79a0,At7,ACR,0x4c1231e4c3ed837a70ef8cbff380e147d818c118ad]⟩,⟨[AjB,AP,AH,As,GY,AB,Ai,Bf,AaQ,Ac,AF,MD,YC,I8,UT,Jp,Jq,LC],[9015,AC2,AC3,AC4,Aq8,AC5,AC6,Aq8,AC7,AC8,AC9,ADa,ADb,ADc,ADd,ADe,ADf,-0xd22730382d4b35d093aae95f43a975ae2b3b8c0a20]⟩,⟨[AjB,Ao,Af,As,AB,BS,AQ,Ay,Bf,Ac,AF,YC,UT,Jp,Jq,AjL,Oj,Aav,Ot],[1653,ADi,ADi,0x127f0b71bf4f0060c6439867e4ed9c98cebcd6a880,0xbb1552fb4174e3830775bf750ce2a9bb3df2c5e8,0x8a2945323dca11f7577b63953ef4d08a150ce310,0x466be624a937e4d3944bddb9883636d76049392d88,0x4910aa45d3a74b1298a0bce1bbfee5990f3b2bc3b0,0x848ede6320693642f9074702e247eec297206ba10,-0xd5609c2dd8a247cd71ce0de11cffdaeced4d496cc,0x53fbcf47e10e2542d4c0fc27e39b1e052dcb1bbd0,0x2d1cc51fa4100d2b8d0bc8bf5acf319653264d3f8,0x3152c92f537d56576609966a6279a1977ca23c6c0,0x340b409bd905314e11c5d8ce489925c59ebb679a3,0x62a5925ea6faacaecc132cd4c4f3432ef94478d80,-0x41c3b6e9c4a71dc9dd621de32df7821f50d850900,0xcd839b9a868a3d16d3d29d65efa576a1dca3fbc20,0x18c8db9ccc1c1dd3e71cb68eb611b9f1fdf652b00,0x356fb0f8c5a7f670acf9944e97206b678e033228dc]⟩,⟨[AjB,AP,Ag,As,Ai,Bf,Ac,MD,YC,UT,Jp,Jq,AjL,Oj,AK,Aav,F2,MH],[75,0x2ee724450036b7b610cd1fc28d0ccea7c88724c40,0x71d79723d4006fa0905c3581a6a5958841714b38,AnD,0x2a90204bfff5734a251db70662d55a88ce768900,0xa3bf4f7619e5b437dd952b5dd4ffdc693187c628,0x205b7fc3abd8b78a39360bcb3e3dda35c3137ab4c,0x16774580b9b08abc0ea198beb0864bf5ff673ca4,0xa4897307eb0994f1daf6fedad4679b8a41a5164,AnG,AnF,AmK,-0x2fbdef2e9543e3727c7967eecb6abc50586cb700,AmJ,0x5e43c20a64cc6c80f41bf37276d1ec15132848a70,AnE,0xce4f6fc219db278202b2e26437d536f1fffe4f28,0x7e1dc9fb4d2a3a9d5d45da01115f6733d4639f480]⟩,⟨[AjB,Ao,Af,As,BS,Bf,Ah,Ac,MD,UT,Jp,Jq,AjL,Oj,Br,EJ,P6,BE,G7],[3,ADj,ADj,Ang,Amk,Ane,0x255276f67ceaa1133591b246976c7494da75d7b8,-0x2b9e657c91f0204055e3b762d6a2bdd15e82be84,Amk,Anh,Anf,Alq,Aq9,Alv,0xa2c8c42a6b95e07adebcaf534b9ca8dcc508b10,0x254915970890858380d98611612d81b2c867a060,AmN,0x4894740bcdc107efeb40a945152f03fd74f58b18,0x70449a42537e686fec23a70a37f8f686f5ab5090]⟩,⟨[AjB,AP,AH,As,GY,AB,Ai,Bf,AjD,AaQ,Ac,AF,MD,YC,UT,Jp,Jq,DS],[9015,AC2,AC3,AC4,Aq8,AC5,AC6,Aq8,0x75af8ba4943e990429bbded930217519dac52fb3c0,AC7,AC8,AC9,ADa,ADb,ADd,ADe,ADf,ADc]⟩]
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
