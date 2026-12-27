import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.ProbePrices72
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Pay73J
namespace ProximityPrize.SubmissionBinaryLower.Pay73J0
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 8000
private abbrev _R:=FQ.R
def AfT:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (2662759744632494426326503121783520) (.sub xv0 xv1)) (.mul (2662759744632494426326503121783520) xv1)) (.mul (-4428032495803813017734775025327040) xv2)) (.mul (1015970674912372686270001941580552) xv3)) (.mul (1198045572989533822597385571082968) (.sub xv4 xv5))) (.mul (-2214016247901906508867387512663520) xv6)) (.mul (-269337344204118655206504182293816) (.sub xv7 xv5))) (.mul (226414847845246389536551117529251) xv8)) (.mul (44433926629548486608064419287392) (.add xv9 (.mul (25) xv10)))) (.mul (-291022638309616688641654433491088) xv11)) (.mul (162524620952835502011048974500117) xv12)) (.mul (91404971061708821706138069414431) xv13)) (.mul (116942819719996370078889625643923) xv14)) (.mul (22790900616419565966079674428097) xv15)) xk0
def AfU:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (302010598874448928930171725126553942891435040) (.sub xv0 xv1)) (.mul (224783315121039717356218917007599706821613440) xv1)) (.mul (-306815421495652497876132764902714000469617280) xv2)) (.mul (58552139570094313621760485837463800965815804) xv3)) (.mul (153756862674200442472584460149470368698941572) (.sub xv4 xv5))) (.mul (-212309002244294756094344945986934169664757376) xv6)) (.mul (-13130663330447107987455021079494331056315780) (.sub xv7 xv5))) (.mul (47182466286452782680885587865425125876335702) xv8)) (.mul (4938726200661235346677529357762631445144576) (.add xv9 (.mul (25) xv10)))) (.mul (14050493181391420738365173965767282816609904) xv11)) (.mul (9104019420464828801287044240973008524595956) xv12)) (.mul (2621248127025154593382532659190284770907539) xv13)) xk0
def AfV:_R:=.le (.k 32) (.mul (4) (.add (.sub xv3 xv4) xv7))
def AfW:_R:=.le (.mul (-9) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv13
def AfX:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (714409930403648) (.sub xv0 xv1)) (.mul (714409930403648) xv1)) (.mul (-1301995009454720) xv2)) (.mul (241962165294188) xv3)) (.mul (409035339433172) (.sub xv4 xv5))) (.mul (-650997504727360) xv6)) (.mul (-21449742927508) (.sub xv7 xv5))) (.mul (175427333388497) xv8)) (.mul (14548323296192) xv9)) (.mul (35848894991328) xv10)) (.mul (86946883270548) xv11)) (.mul (32870232494305) xv12)) (.mul (11424013516956) xv13)) (.mul (14491147211758) xv14)) xk0
def AfY:_R:=.le (.mul (2) (.k 32)) xv0
def AfZ:_R:=.eq xv0 (.k 32)
def Af0:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3288617369579490662193751943841185504194723200) (.sub xv0 xv1)) (.mul (2707518421567395252294355281131289463217869152) xv1)) (.mul (-4280274126520916568284679417193801678199494752) xv2)) (.mul (720047889117587582545002470095494844274825776) xv3)) (.mul (1802915942915881494281141316916167549856580208) (.sub xv4 xv5))) (.mul (-2522963832033469076826143787011662394131405984) xv6)) (.mul (-192374664900911420780191662576440164400806672) (.sub xv7 xv5))) (.mul (509948726084945049716707401642387972298469346) xv8)) (.mul (57906318308028911257069714466430788856201184) (.add xv9 (.mul (25) xv10)))) (.mul (107795778905060364279351850577329844244707029) xv11)) (.mul (12871914064708761458758315396994423302333476) xv12)) (.mul (28688037950961079469227031074493621330535338) xv13)) xk0
def Af1:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (24332046951658396740510750826423117879089472) (.sub xv0 xv1)) (.mul (24332046951658396740510750826423117879089472) xv1)) (.mul (-39162487189724716413545146326484261367600320) xv2)) (.mul (5764177270314458478060499533431480326778392) xv3)) (.mul (17727945795322082710364449503830621571129928) (.sub xv4 xv5))) (.mul (-23492123065636541188424949037262101897908320) xv6)) (.mul (-2057581671233907485244252214608462101437928) (.sub xv7 xv5))) (.mul (4464129481062023708277076860558987055818963) xv8)) (.mul (558382882072579399733842856467558273056448) (.add xv9 (.mul (25) xv10)))) (.mul (868805271520970485002372891275637956313752) xv11)) (.mul (330858559400479368442229234199845700423102) xv12)) (.mul (257197708931236855138788415425494994779473) xv13)) xk0
def Af2:_R:=.le (.k 64) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Af3:_R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.neg (.k 32))
def Af4:_R:=.le (.sub xv1 xv4) (.mul (2) xk4)
def Af5:_R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def Af6:_R:=.le (.k 32) xv12
def Af7:_R:=.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.neg (.k 32))
def Af8:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (302010598874448928930171725126553942891435040) (.sub xv0 xv1)) (.mul (224783315121039717356218917007599706821613440) xv1)) (.mul (-306815421495652497876132764902714000469617280) xv2)) (.mul (58552139570094313621760485837463800965815804) xv3)) (.mul (153756862674200442472584460149470368698941572) (.sub xv4 xv5))) (.mul (-212309002244294756094344945986934169664757376) xv6)) (.mul (-13130663330447107987455021079494331056315780) (.sub xv7 xv5))) (.mul (47182466286452782680885587865425125876335702) xv8)) (.mul (222475219057418387458924611961759855685946240) xv6)) (.mul (4938726200661235346677529357762631445144576) (.add xv9 (.mul (25) xv10)))) (.mul (14050493181391420738365173965767282816609904) xv11)) (.mul (-115053521492613953006624156739600577225609994) xv12)) (.mul (9104019420464828801287044240973008524595956) xv13)) (.mul (2621248127025154593382532659190284770907539) xv14)) xk0
def Af9:_R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 32))) xv14
def Aga:_R:=.le (.add xv15 (.mul (2) xv12)) (.add xv3 (.mul (2) xv7))
def Agb:_R:=.le (.sub xv12 (.k 32)) xv8
def Agc:_R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv12))) (.add (.mul (3) (.sub xv15 xv0)) xv6)
def Agd:_R:=.eq xv12 (.k 32)
def Age:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (24332046951658396740510750826423117879089472) (.sub xv0 xv1)) (.mul (24332046951658396740510750826423117879089472) xv1)) (.mul (-39162487189724716413545146326484261367600320) xv2)) (.mul (5764177270314458478060499533431480326778392) xv3)) (.mul (17727945795322082710364449503830621571129928) (.sub xv4 xv5))) (.mul (-23492123065636541188424949037262101897908320) xv6)) (.mul (-2057581671233907485244252214608462101437928) (.sub xv7 xv5))) (.mul (4464129481062023708277076860558987055818963) xv8)) (.mul (39162487189724716413545146326484261367600320) xv6)) (.mul (558382882072579399733842856467558273056448) (.add xv9 (.mul (25) xv10)))) (.mul (-12183728032222425699499831730466938769908504) xv11)) (.mul (868805271520970485002372891275637956313752) xv12)) (.mul (330858559400479368442229234199845700423102) xv13)) (.mul (257197708931236855138788415425494994779473) xv14)) xk0
def Agf:_R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv9 (.mul (8) xv15)) (.mul (4) xv5)))
def Agg:_R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 64))) xv14
def Agh:_R:=.le (.sub (.add (.mul (2) xv11) xv4) xv0) (.add (.mul (2) xv3) (.mul (2) xv7))
def Agi:_R:=.le xv4 xk8
def Agj:_R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def Agk:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (714409930403648) (.sub xv0 xv1)) (.mul (714409930403648) xv1)) (.mul (-1301995009454720) xv2)) (.mul (241962165294188) xv3)) (.mul (409035339433172) (.sub xv4 xv5))) (.mul (-650997504727360) xv6)) (.mul (-21449742927508) (.sub xv7 xv5))) (.mul (175427333388497) xv8)) (.mul (1301995009454720) xv6)) (.mul (14548323296192) xv9)) (.mul (35848894991328) xv10)) (.mul (-383120178704458) xv11)) (.mul (86946883270548) xv12)) (.mul (32870232494305) xv13)) (.mul (11424013516956) xv14)) (.mul (14491147211758) xv15)) xk0
def Agl:_R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def Agm:_R:=.le (.mul (-2) (.k 32)) xv15
def Agn:_R:=.le (.sub xv17 (.mul (2) (.k 32))) xv14
def Ago:_R:=.le (.mul (7) (.k 32)) xv15
def Agp:_R:=.le (.mul (15) (.k 32)) xv15
def Agq:_R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) xv17)) xv15
def Agr:_R:=.le xv17 (.sub (.mul (4) xv11) (.k 32))
def Ags:_R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) xv16)) xv15
def Agt:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (0) (.k 32))
def Agu:_R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (1) (.k 32))
def Agv:_R:=.le (.mul (3) (.k 32)) xv15
def Agw:_R:=.le (.add xv5 xv1) xv0
def Agx:_R:=.le (.add xv0 xv3) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv6) xv7) (.mul (3) xv5)) (.mul (4) xv1)) xv3) xv2) xv5)
def Agy:_R:=.eq xv7 (.sub (.add (.mul (2) xv4) xv2) xv8)
def Agz:_R:=.eq (.mul (4) (.add (.sub xv6 xv8) xv7)) (.mul (5) (.k 32))
def AgA:_R:=.le (.add xv0 (.mul (3) xv5)) xv6
def AgB:_R:=.le (.add xv2 xv0) xv8
def AgC:_R:=.eq xv4 (.sub (.add (.mul (2) xv7) xv6) xv9)
def AgD:_R:=.eq (.mul (4) (.add (.sub xv3 xv9) xv4)) (.mul (5) (.k 32))
def AgE:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (2662759744632494426326503121783520) (.sub xv0 xv1)) (.mul (2662759744632494426326503121783520) xv1)) (.mul (-4428032495803813017734775025327040) xv2)) (.mul (1015970674912372686270001941580552) xv3)) (.mul (1198045572989533822597385571082968) (.sub xv4 xv5))) (.mul (-2214016247901906508867387512663520) xv6)) (.mul (-269337344204118655206504182293816) (.sub xv7 xv5))) (.mul (226414847845246389536551117529251) xv8)) (.mul (2885308350881092582233492317914272) xv6)) (.mul (44433926629548486608064419287392) (.add xv9 (.mul (25) xv10)))) (.mul (-291022638309616688641654433491088) xv11)) (.mul (-1058311852653117886552416271010948) xv12)) (.mul (162524620952835502011048974500117) xv13)) (.mul (91404971061708821706138069414431) xv14)) (.mul (116942819719996370078889625643923) xv15)) (.mul (22790900616419565966079674428097) xv16)) xk0
def AgF:_R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def AgG:_R:=.le (.mul (-6) (.k 32)) xv16
def AgH:_R:=.le (.sub xv18 (.k 32)) xv14
def AgI:_R:=.le (.sub xv18 (.mul (2) (.k 32))) xv15
def AgJ:_R:=.le (.mul (-2) (.k 32)) xv16
def AgK:_R:=.le xv18 (.k 32)
def AgL:_R:=.le xv18 (.mul (2) (.k 32))
def AgM:_R:=.le (.mul (0) (.k 32)) xv16
def AgN:_R:=.le (.mul (7) (.k 32)) xv16
def AgO:_R:=.le xv18 (.mul (3) (.k 32))
def AgP:_R:=.le (.mul (4) (.k 32)) xv14
def AgQ:_R:=.le (.mul (15) (.k 32)) xv16
def AgR:_R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) xv18)) xv16
def AgS:_R:=.le xv18 (.sub (.mul (4) xv12) (.k 32))
def AgT:_R:=.le (.sub xv17 (.mul (2) (.k 32))) xv15
def AgU:_R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) xv17)) xv16
def AgV:_R:=.le (.sub xv17 (.k 32)) xv14
def AgW:_R:=.eq xv12 (.mul (3) (.k 32))
def AgX:_R:=.le xv17 (.sub (.mul (4) xv12) (.k 32))
def AgY:_R:=.le (.sub xv19 (.mul (2) (.k 32))) xv15
def AgZ:_R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) xv19)) xv16
def Ag0:_R:=.le (.mul (4) xv12) xv19
def Ag1:_R:=.le (.neg (.k 32)) xv15
def Ag2:_R:=.le xv4 (.k 28)
def Ag3:_R:=.le xv4 (.k 30)
def Ag4:_R:=.le (.mul (3) (.k 32)) xv16
def Ag5:_R:=.eq (.mul (4) (.add (.sub xv3 xv8) xv4)) (.mul (5) (.k 32))
def Ag6:_R:=.eq (.mul (4) (.add (.sub xv7 xv4) xv6)) (.mul (6) (.k 32))
def Ag7:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv7) (.mul (4) xv6)) xv3) xv0)) (.mul (15) xv0)) (.mul (42) xv2)) (.k 31)) (.mul (15) xv3)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv6) xk1) xv0) xv3))) (.mul (2) xv8)
def Ag8:_R:=.le (.sub xv4 xv0) (.mul (2) (.k 10))
def Ag9:_R:=.eq xv12 (.mul (2) (.k 32))
def Aha:_R:=.le (.mul (-4) (.k 32)) xv16
def Ahb:_R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (18) xv14)) (.mul (10) xv5)) xv9
def Ahc:_R:=.le (.mul (11) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv13
def Ahd:_R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (32) (.neg xk2))
def Ahe:_R:=.le (.mul (32) (.add (.neg xk2) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Ahf:_R:=.le (.mul (4) (.add xk0 xk1)) (.sub xv15 (.mul (2) xv5))
def Ahg:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3288617369579490662193751943841185504194723200) (.sub xv0 xv1)) (.mul (2707518421567395252294355281131289463217869152) xv1)) (.mul (-4280274126520916568284679417193801678199494752) xv2)) (.mul (720047889117587582545002470095494844274825776) xv3)) (.mul (1802915942915881494281141316916167549856580208) (.sub xv4 xv5))) (.mul (-2522963832033469076826143787011662394131405984) xv6)) (.mul (-192374664900911420780191662576440164400806672) (.sub xv7 xv5))) (.mul (509948726084945049716707401642387972298469346) xv8)) (.mul (2792223850573734451923730639294407763715055392) xv6)) (.mul (57906318308028911257069714466430788856201184) (.add xv9 (.mul (25) xv10)))) (.mul (-1330439996343200125570493280735111286801888684) xv11)) (.mul (107795778905060364279351850577329844244707029) xv12)) (.mul (12871914064708761458758315396994423302333476) xv13)) (.mul (28688037950961079469227031074493621330535338) xv14)) xk0
def Ahh:_R:=.le (.add xv15 (.mul (2) xv11)) (.add xv3 (.mul (2) xv7))
def Ahi:_R:=.le (.mul (-15) (.k 32)) xv14
def Ahj:_R:=.le (.mul (-10) (.k 32)) xv14
def Ahk:_R:=.le (.sub xv17 (.mul (2) (.k 32))) xv13
def Ahl:_R:=.le xv3 xk4
def Ahm:_R:=.le (.sub xv17 (.k 32)) xv12
def Ahn:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (4) xv15)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def Aho:_R:=.le (.k 32) xv13
def Ahp:_R:=.le (.mul (30) (.k 32)) xv14
def Ahq:_R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) xv16)) xv14
def Ahr:_R:=.le xv16 (.sub (.mul (4) xv11) (.k 32))
def Ahs:_R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) xv15)) xv14
def Aht:_R:=.le (.mul (4) xv11) xv15
def Ahu:_R:=.le (.mul (-13) (.k 32)) xv14
def Ahv:_R:=.le xv3 (.k 20)
def Ahw:_R:=.eq (.mul (4) (.add (.sub xv4 xv3) xv2)) (.mul (5) (.k 32))
def Ahx:_R:=.le (.add (.k 20) xk1) xv4
def Ahy:_R:=.le xv3 (.k 22)
def Ahz:_R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (18) xv11)) (.mul (10) xv5)) xv9
def AhA:_R:=.le (.add (.mul (2) xv12) xv15) (.add xv7 xv4)
def AhB:_R:=.le (.mul (4) (.sub (.sub (.add xv15 (.mul (2) xv12)) xv7) xv4)) xv16
def AhC:_R:=.le (.sub xv15 (.k 32)) xv13
def AhD:_R:=.le xv16 (.sub (.mul (4) xv12) (.k 32))
def AhE:_R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) xv17)) xv14
def AhF:_R:=.eq xv7 (.sub (.add (.mul (2) xv12) xv15) xv4)
def AhG:_R:=.eq (.mul (4) (.add (.sub xv6 xv5) xv4)) (.mul (6) (.k 32))
def AhH:_R:=.le (.sub xv5 xv0) (.mul (2) (.k 10))
def AhI:_R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (64) (.neg xk2))
def AhJ:_R:=.le (.mul (64) (.add (.neg xk2) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def AhK:_R:=.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.neg (.k 64))
def AhL:_R:=.le (.mul (-15) (.k 64)) xv14
def AhM:_R:=.le (.mul (-10) (.k 64)) xv14
def AhN:_R:=.le (.mul (30) (.k 64)) xv14
def AhO:_R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) xv17)) xv14
def AhP:_R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) xv16)) xv14
def AhQ:_R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) xv15)) xv14
def AhR:_R:=.le (.mul (-13) (.k 64)) xv14
def AhS:_R:=.le xv4 (.k 44)
def AhT:_R:=.eq xv3 (.sub (.add (.mul (2) xv2) xv1) xv4)
def AhU:_R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv3) xv0) xv1)
def AhV:_R:=.le (.add xv2 xv1) xv0
private abbrev _I:=Int
def AhW:_I:=0x230d5c2a5c6e61ae606efbd5160
def AhX:_I:=0x9f8cdbe3f8d1
def AhY:_I:=86946883270548
def AhZ:_I:=32870232494305
def Ah0:_I:=0xa63dc44809c
def Ah1:_I:=0xd2dfbae93ee
def Ah2:_I:=0x7ca32201798734fb8b565fcfcd2a9a354bfa0
def Ah3:_I:=0x668f0974d3b145b4043541e2a7c828afec0
def Ah4:_I:=0x298bb6007dd7bc53d91cca9a99b8de11c3fe0
def Ah5:_I:=0x3f5ede32927502400b0af6f3b040
def Ah6:_I:=0x6928147f154b250b214cf37f420
def Ah7:_I:=0xb29c1d4881f8dab81b3fb9c20a3
def Ah8:_I:=0xaa14d5eb1850d30af4f22c1e7b82a1e32c00
def Ah9:_I:=0x803595f83c45e86fe9bd19e4115
def Aia:_I:=0x481b163f405f7ed36168d12b21f
def Aib:_I:=0x5c406a13fea09a5f4fa5a71eb93
def Aic:_I:=0x11fa95f21ed2a7084d0bb962ac1
def Aid:_I:=0x38b19ca3b2c59bae51a60eb4d3d635f66400
def Aie:_I:=0x16ddec9de6e978c2356e34e838dff90c596fe2
def Aif:_I:=35848894991328
def Aig:_I:=0x4d56f52a72e1f7bee5aed2d0892329ad7f6d5
def Aih:_I:=0x93c327d9e153a22b91749eaa386bf28b2424
def Aii:_I:=0x1495290fd8c1e5d842db7f4dd38ad476c63aa
def Aij:_I:=0x9f93070d38d1d97d7ed4fe28ac484e88298
def Aik:_I:=0x3cc4e50b0cc8350e5e134de2ee37620cdbe
def Ail:_I:=0x2f3d60ced0440cab401dffcd71bfcddfd51
def Aim:_I:=0xd3b4ba463c0
def Ain:_I:=0x333ee5c051e64c983531255808860c8b68d3
def Aio:_I:=0xe5938dc39477aed1aca13cba890
def Aip:_I:=0x1a0eb0539ed77437cc5313410cffc82cf9ac20
def Aiq:_I:=0xaf42ccd3ce27e867e22aeb296e0
def Air:_I:=0xe804df7f58a5e73cb10c78719b697d087e47f
def Ais:_I:=0x1bb49778da3fae682b45ddbfea943d7a16c6c
def Ait:_I:=0x3dbf7b2f8a45b188c8927de97aa07d6452afe
def Aiu:_I:=0x13986ececd8cab1d13914bd4a85337b6278dc
def Aiv:_I:=0x5a4577bdda1d5e82b21252fa80c85029c0b9
def Aiw:_I:=0x133ad1c5e7b13d11c0c9fc5a7f7587a0fc40
def Aix:_I:=0x658e26b595610a5308549d59d0e15a2ef8d02
def Aiy:_I:=0x21da0ce731cb037102c6df1df04b1e0fa8456
def Aiz:_I:=0x11b780f327ddc0a67983e4988232f0dcff400
def AiA:_I:=72741616480960
def AiB:_I:=0x241c0db7b40934400c9f8acb814b9c6b9423b0
def AiC:_I:=0xcfba8e027536ada33d8ff505009c5658d3f60
def AiD:_I:=0x68824ef99d98e5f0685c3f18d7112920d2f4
def AiE:_I:=0x1e1727e9f35f1f80e6061ba8d5981ab89593
def AiF:_I:=0x180a0c1e8b4d1b94fbd374dac33f
def AiG:_I:=0xb3e30fae9a710d009c69832024a0d050c460
def AiH:_I:=98610697482915
def AiI:_I:=34272040550868
def AiJ:_I:=0xed3bb24666bc
def AiK:_I:=43473441635274
def AiL:_I:=7274161648096
def AiM:_I:=-0x177a03608a51fa2f5867827599a2
def AiN:_I:=0x2b0baa94abd670c7505e3b62f9b0
def AiO:_I:=0x4499c5d9b4bc6a46a04a9eb8aa9feb250c4fa6
def AiP:_I:=0xd85142bdc11e7c7a243a738165d
def AiQ:_I:=0x114c13e3bfbe1cf1deef0f55c2b9
def AiR:_I:=0x35efc1d65c77f518e7232c28043
def AiS:_I:=0x48381b6f68126880193f1597029738d7284760
def AiT:_I:=0x97a316b658265115039c16e58ec11266c34f2
def AiU:_I:=0x3768696e67025431ef651612adf0a65183ca0
def AiV:_I:=0x59f187d74d3886804e34c190125068286230
def AiW:_I:=0xef925d381b00
def AiX:_I:=526282000165491
def AiY:_I:=0x217d457d985ea902851bf2d461e9
def AiZ:_I:=0x1deb91527aa758c787c7efa7a04d8eb987c8
def Ai0:_I:=0xb64eaf2126589f2b1a39e9a8caa6262693a
def Ai1:_I:=0x8db8226c70cc2601c059ff68553f699f7f3
def Ai2:_I:=0xa6393c4b3506fc95ce2f423809d1f2f48b5e0
def Ai3:_I:=0x200cb2f4822765c84150a496d46e8cb6f9c0
def Ai4:_I:=0x99bcb140f5b2e5c89f937008199225a23a79
def Ai5:_I:=-0x792c877047db
def Ai6:_I:=0x61d029f463a0
def Ai7:_I:=0x16e4f910c8edccdc2babd7c6bed0
def Ai8:_I:=0x6c5429271c1b9cc025dea06283e2d542bc6b10
def Ai9:_I:=0x1c58ce51d962cdd728d3075a69eb1afb3200
def Aja:_I:=0xe2c6728ecb166eb946983ad34f58d7d9900
def Ajb:_I:=0x2dc9f22191db99b85757af8d7da0
def Ajc:_I:=0x1186ae152e3730d730377dea8b0
def Ajd:_I:=0x352682d9779941f36c8badc98698d296fdc00
def Aje:_I:=0x1e3e010b16f64543a6f854a0fbc235c0b4b50
def Ajf:_I:=0xb040e6e65f20
def Ajg:_I:=0x14c5db003eebde29ec8e654d4cdc6f08e1ff0
def Ajh:_I:=0x336e0d31c60479fda69ad5549fa9db21dbb80
def Aji:_I:=387585596505664
def Ajj:_I:=0xc6796ea1d840
def Ajk:_I:=0x28ea18e4ffd9caa9d901c56f75f63c72129540
def Ajl:_I:=315887806523008
def Ajm:_I:=0x11713edc14b14d5bfaa93923f2feb
def Ajn:_I:=0xa62ed801f75ef14f64732a6a66e378470ff8
def Ajo:_I:=0x4e2c10fadc865ca764f939c326ff5886ed0460
def Ajp:_I:=0xa14ab03b25217168cfd718afe9611eae6e70
def Ajq:_I:=0xb4b0f97595d26f22a61362dbd3b901a3e954
def Ajr:_I:=0x589584bfc754c3405f9376fa8afeb450fc400
def Ajs:_I:=0x334784ba69d8a2da021aa0f153e41457f60
def Ajt:_I:=0x36c4e002306c78a076ad697cf260
def Aju:_I:=0x70aa52c2d495362a4833c6d36507
def Ajv:_I:=0x9024a5bf3ddaf134ec72d520015b
def Ajw:_I:=0xc853ba53de2d3b2edd3778745b0d
def Ajx:_I:=0x1c178a4a502924fcf86251aa2cd9
def Ajy:_I:=0xfc9f764f28cfcf2f667a619110
def Ajz:_I:=0xc8bcb4974807cf691112059c2920
def AjA:_I:=0x79196d218ca54c0b9dbb129b5c312bfd64930
def AjB:_I:=0x160505c06acbb2b358b96f7de2034bfced6d
def AjC:_I:=0xa44ea006914569e164083c76d720
def AjD:_I:=0x7942f571e56ef91a13aa0113dd70
def AjE:_I:=0x61f381e5a28878db97777316a84c40
def AjF:_I:=0x21e12ec60c1774d67f23a28937b2b04ebbbfc
def AjG:_I:=0x8fa62e3f9340
def AjH:_I:=87803969407232
def AjI:_I:=0x258fb2efb9a87b18c97a6695d1127
def AjJ:_I:=0x40ea4c60c4a11643033cfc919030dafbc23ce0
def AjK:_I:=0x236f01e64fbb814cf307c9310465e1b9fe800
def AjL:_I:=0x285dcf0b2ee1c403df3e5b891ebb0ea9cc310
def AjM:_I:=0x31ddf23421c193f737a28f6cb5d6988a8cf8
def AjN:_I:=0x12fd879373fe90947d660856ea714ea404b6
def AjO:_I:=0xec32e40a11543f584095ff0338bf055f295
def AjP:_I:=0x1b06df13db990d39ec5587f600411
def AjQ:_I:=0x54469edef07b6ef6e926f4fe868b
def AjR:_I:=0x97576e2ca39b914f44b3673c57f361be19480
def AjS:_I:=0x1fe3e81c148f27920ded6845b7287e5a98400
def AjT:_I:=0x1003a7cc1997f7ef909f5bab82a9e3eb90c1f
def AjU:_I:=96619130581824
def AjV:_I:=0x8450f46be580
def AjW:_I:=-399696473413521
def AjX:_I:=43644969888576
def AjY:_I:=0x151fef8487dbfa27ed89b547a2f15
def AjZ:_I:=0x19179692e900f9ed222240b385240
def Aj0:_I:=0x4a7c63da046a8f928cebd724cec0
def Aj1:_I:=0x26f2faa075fa408e9b8afdf0f01d5030a7be20
def Aj2:_I:=0x32727a0ee133db1a6c3bcd141d512094b3180
def Aj3:_I:=0x34e4b4293dcd35609456bc9ec7755ef876ec66
def Aj4:_I:=0xa34b9b66063ee747a3102296d00ad043499d4
def Aj5:_I:=0x2f042e5d8c44a13967698b37cdbda9c069b5b
def Aj6:_I:=0x10dd49785e7a99380ea9e44b036f138792690
def Aj7:_I:=0x1cb348545d8c782ade72f314b38d3f5635da0
def Aj8:_I:=699861607107456
def Aj9:_I:=0x286ba725f724fdb35be355b149d0
def Aka:_I:=0x20dc8667b6a77b937a680c17c4a0
def Akb:_I:=0x253e31ed023547c94675eb926760
def Akc:_I:=0xcbbda7b6394197c5908517c68fe0
def Akd:_I:=-0x5e214a09f13f1da8948ffcf3026
def Ake:_I:=0x6d28d05424509bf86262a6812de0
def Akf:_I:=0x634ab14ed53f79c1605bbe01c440
def Akg:_I:=0x16e4a280db28b588b8fe1aff2eee47
def Akh:_I:=0x19f751c04ea6d5b467b1fea0a0138acb1a7ec0
def Aki:_I:=-0xf0909e7e19cf4b565cf29d6d2982e48086410
def Akj:_I:=0x64e4f41dc267b634d8779a283aa2412966300
def Akk:_I:=0x1c1b7a734821aa0818707c7d05b9208c9eaf0
def Akl:_I:=0x6e191cc215fa7d80bb9f2d756a107bf0a321
def Akm:_I:=0x602618dd86763158c3f1edc47d4ba624ed40
def Akn:_I:=408895141183616
def Ako:_I:=0xdc30d960d8c0
def Akp:_I:=0x478b8a5473e720300879024d144a0
def Akq:_I:=0x3453bc943e13e813effbab6bd8fc1
def Akr:_I:=0xac87ae86b6c59e386d6d9d74de20
def Aks:_I:=0x12d51aa10b2dd157332939fb4d3d0
def Akt:_I:=0x7b0c0c960dd3c2b8f970d172c3a3
def Aku:_I:=0x106ede48e139b5dad8258ce18b7811
def Akv:_I:=0x93df8c9fb703d7177ec3f4f574993
def Akw:_I:=0xbd30198b012f5c957656b7ba01c77
def Akx:_I:=0x24dee5818936008c06010b2f5adcd
def Aky:_I:=0x76d00e25ebce4bc71017c1515630dcd3621180
def Akz:_I:=0x42e16aa54e80a05e40b3c4101609c73d2d1400
def AkA:_I:=0x3e519100bcc39a7dc5ab2fe7e6954d1aa5fd0
def AkB:_I:=0x71633947658b375ca34c1d69a7ac6becc80
def AkC:_I:=0x4ed2deb73fe10659491d706f6dcec2e857d580
def AkD:_I:=0x550a6af58c2869857a79160f3dc150f19600
def AkE:_I:=0x293a7517f29e98e1b86efb440f7b541205c0
def AkF:_I:=0x1dee0722c6e21093533ef1bb0e0eb4884400
def AkG:_I:=3637080824048
def AkH:_I:=650997504727360
def AkI:_I:=0x4a0285609b280
def AkJ:_I:=0x2c067ef03f6c740
def AkK:_I:=0x63043b2f04d6d384114121dcc3640
def AkL:_I:=0x554737cd0c39ff4d07505458de00
def AkM:_I:=0x74d73337dec5459a96c74770f40
def AkN:_I:=0x23c5c52a39f39018043c81268a250
def AkO:_I:=-0x178852827c4fc76a2523ff3cc098
def AkP:_I:=0x47e26602df8e5e529bc39a73fe1e0
def AkQ:_I:=0x1f4d0c84f2b51e1503b4f101b8e060
def AkR:_I:=0x189e525da01b9e3561f5e1917c1760
def AkS:_I:=0x350d4b61d4608cfb689a6078b0e10
def AkT:_I:=0x1c6e944230872f33f0ad444b0ac43373449ed6
def AkU:_I:=0x23bac1b6b8ccccaf737c32aad8ddf5234bbed12
def AkV:_I:=0x78d7df125381131a46e12965d646f11f171acd
def AkW:_I:=0xe6e0ee447012ad64134637e9f828aaf968784
def AkX:_I:=0x20291028c2aef721e876f6e99a88ebf995bb9a
def AkY:_I:=0x705e6cb2fe925c16ef056efe8e74d2ba4eb80
def AkZ:_I:=0x122d1fa0370e6264aefc98a3a340e127c5bf20
def Ak0:_I:=0x2541f815dcac91fd8bf77453b1091c14da6f20
def Ak1:_I:=0x569324bc80f3a38e060df27d2fc803df5deba0
def Ak2:_I:=0x3ac94c6c68a601573ab3e37df8f9a72276a94
def Ak3:_I:=0x10ed067398e581b881636f8ef8258f07d422b
def Ak4:_I:=0x1c35b56b54292d88d7a5b9ee483e990d0c39d
def Ak5:_I:=0x72cb2f196f02829827946ce36a2817d2afa60
def Ak6:_I:=0x59ca156854a631b9f9bcd5312a2c1d98cc00
def Ak7:_I:=0x420f11414063181a0a2c4e79a609e3f6c847
def Ak8:_I:=0x99d68e2f3d89e88e064fe2d3fbac3d07e20
def Ak9:_I:=0x21ba92f0bcf532701d53c89606de270f24d20
def Ala:_I:=0xcfe0e648783d01460dd30dca911597e0103964c
def Alb:_I:=450998022181952
def Alc:_I:=0xf94c179434c69
def Ald:_I:=821755812357625
def Ale:_I:=285600337923900
def Alf:_I:=0x7b8f1784aad74
def Alg:_I:=362278680293950
def Alh:_I:=473831709784512
def Ali:_I:=21822484944288
def Alj:_I:=0x95940e25b943f
def Alk:_I:=493053487414575
def All:_I:=0x9bd9e8038924
def Alm:_I:=0x4a22a7b6001ac
def Aln:_I:=537733424869920
def Alo:_I:=0xc5b1bf3aaaf2
def Alp:_I:=0x6f03c810e8bc0
def Alq:_I:=0x22791f42b1b2a85
def Alr:_I:=0x675957b06259d5
def Als:_I:=0x23eb3878d09b4c
def Alt:_I:=76947991694434980
def Alu:_I:=0x70b6e0589ecd60
def Alv:_I:=0x24d0c5e652663ae
def Alw:_I:=0x2d8ff7128565c6
def Alx:_I:=0x111d8600af21e5b2251630f70bbe0
def Aly:_I:=0x8117eb01ffc3f966ffdb0f233980
def Alz:_I:=0x3a6b999bef62a2cd4b63a3b87a0
def AlA:_I:=0x2ebedba9fa04213e2f21ad9dc8aa9
def AlB:_I:=0x12df16d28dd8fe31527e6ebe49e1d
def AlC:_I:=0x1824dbc33ba40866f1d85abd0a779
def AlD:_I:=0x218e063ff7c64bd54a2c7dc6b087f
def AlE:_I:=0x5fded2f64963c9d9f6df97903f070
def AlF:_I:=0x92c7f1f1630e390a33d0be8c4c20
def AlG:_I:=0x4b4953e5e1121b72c2a1184d3083
def AlH:_I:=0x4963f8f8b1871c8519e85f462610
def AlI:_I:=0x3157251b75f896774203e70e5520
def AlJ:_I:=0xd4783e55cb7139ca1f7a7e7a538
def AlK:_I:=0x6928147f154b250b214cf37f4200
def AlL:_I:=0xc0f4c762a4e967c984f0081db0217b
def AlM:_I:=0x63a9569939c460c5977b655b20efeb
def AlN:_I:=0x8a81e3d3fc9d45eb66f35a4872f3fd
def AlO:_I:=0x1b2fdb5061916af672957d81b93120
def AlP:_I:=0x1bf26e913fe0936902882e3f9408d0
def AlQ:_I:=0x9ebb050439a6bfdef85b7afcf8b90
def AlR:_I:=0x136c469d616c7292e7bbfa76a90209
def AlS:_I:=0x174b47e6bb769bd4841c9344677e46
def AlT:_I:=0x1e6e33e630271ba2eec8a480a3a834e16ceed0
def AlU:_I:=0x28b6f382a830a5972f41ce15a44fa8c6461cf20
def AlV:_I:=0x84e9ef55ce2d0de8d6909385ca95d797c7da51a
def AlW:_I:=0x1c1897106bbc170059708295c1d1c624074ab61
def AlX:_I:=0x35ade57a26db61e9d3d75da3d67f371c8c2114
def AlY:_I:=0x5c76f0dfca75be0f86723225b21ff64df7825f0
def AlZ:_I:=0xf3ec51c5d5ba1193da15120fcdaeb1d362bad90
def Al0:_I:=0xb0c59ed2c9b187dce5cf8161c61becb47c5d30
def Al1:_I:=0x40b6731011c46eca7827d840d7669e12c6d730
def Al2:_I:=0x8becb527d9a3aa7830ea39d49504fe20de0a4a0
def Al3:_I:=0xf17c11e2db75f6a75df759a29d828ac7433460
def Al4:_I:=0x77a2feac1be707f9049bd3f45d96f2f26034c2
def Al5:_I:=0x6192f957e4ac4bea921dc5fbdbe75878770a0
def Al6:_I:=0x4812e1655e3b97e8bbd75d636940e2ff6593c0
def Al7:_I:=0x2438dc3aefe347f26e5c44d8fb4fab8ff28780
def Al8:_I:=0x9dbb12e4b536fde47fb230e7acdb804fd7380
def Al9:_I:=0x4b486984cb5f52ac1294604a4683f250d27d0
def Ama:_I:=0x104972d48413ff1dfcce7db90ec2f36938ea80
def Amb:_I:=0x56dd0f1815bffb4a99a29e85a40fbcdbda380
def Amc:_I:=0xa9424083f8f711350de25b95b177964e495ae
def Amd:_I:=0x20a8b8ae013fc7db209cd3b7c3355cda41ec4
def Ame:_I:=0x1150a0f28030ba4f9acf96e5d65b33f9792f20
def Amf:_I:=0x38774df4bed1c2bad3e60ee4b229d08338ea4
def Amg:_I:=0x9673c791c0db9d847e1e8a4c2bf8859aebdf
def Amh:_I:=0x130aa7420c0231ef918fdd80d72a40e8cea706
def Ami:_I:=0x1fbc6c18beae5339f29a712c11466c2eadc10a
def Amj:_I:=0x19a3c25d34ec516d010d5078a9f20a2bfb0
def Amk:_I:=0x1c19034c589884bbb328fdb71736dbe3a54c0
def Aml:_I:=1818540412024
def Amm:_I:=581378394758496
def Amn:_I:=581932931847680
def Amo:_I:=896222374783200
def Amp:_I:=714409930403648
def Amq:_I:=5362435731877
def Amr:_I:=5661629223069440
def Ams:_I:=9105548443417024
def Amt:_I:=0x6150105e6a39c9
def Amu:_I:=0xbce542447779
def Amv:_I:=0x474c4f9f7ab56
def Amw:_I:=0x25507e5315a354cbbe4ca05efcce0
def Amx:_I:=0x2ebc7ae325e8823dd5e94fc6c8
def Amy:_I:=0x1f09299ad72c667d100ceefa00d0
def Amz:_I:=0x175e3d7192f4411eeaf4a7e364
def AmA:_I:=0x3c159e1a2fdb52c0e02e32e4d1db0
def AmB:_I:=0x9cfb35bcba3bb83bcff302438af43
def AmC:_I:=0x3f5fce8d9793ee77c89d1fd6e8d3f
def AmD:_I:=0x51149d3b92cb27adc50097e200c33
def AmE:_I:=0x70af18cf2cf9714a5c6f33c173375
def AmF:_I:=0xfcd3dc9cd1724ce4bb74defb93a1
def AmG:_I:=0x34940a3f8aa5928590a679bfa10
def AmH:_I:=0x37d0c926a89dc4598883ea0ca32f
def AmI:_I:=0x168876f3c41dd7a20e70c15d7a9b
def AmJ:_I:=0x1cd421263f92303dc8e3c43999df
def AmK:_I:=0x2810bedd92d5d8a2f90b18174569
def AmL:_I:=0x59e4edba9a1d4329813a9eed5c5
def AmM:_I:=0x2af81315ebb5f430446f16614735f0
def AmN:_I:=0xdf752b8e0d3faeb7a6c3856e6c40
def AmO:_I:=0x7ebdbc6524ea04801615ede76080
def AmP:_I:=0x5025db0843492928c2c18c75e840
def AmQ:_I:=0xda51a0a848a137f0c4c54d025bc0
def AmR:_I:=0x25e8d3e196d7ec98c526a05b45e828
def AmS:_I:=0xbd5e10ebb6bad393030ec5107630
def AmT:_I:=0xf55d85288704abc4a308e2d39a0
def AmU:_I:=0x239fad227e5397021cfbd903e79f620
def AmV:_I:=0x3b427f402f7139273d635e4c6caa460
def AmW:_I:=0x4de5c338b4fb2a733bebcc7828d9d7
def AmX:_I:=0x59d13e96db4ce47886aa74ebff8680
def AmY:_I:=0x1c951a987f230244b8b5a926a588be0
def AmZ:_I:=0x2c1307b993c1ed7d2dca1e75be8a920
def Am0:_I:=0xaae439121e994707f78686daa6340
def Am1:_I:=0x107d28e176b6446b11f3e387c3ad0e0
def Am2:_I:=0x2b1187580738b09f427708a31e67460
def Am3:_I:=0x17a6a662d83564cff35eabeb6146
def Am4:_I:=0x205970b942450daa94848d85e9a60
def Am5:_I:=0x8c17e330a9282dfc6a4330fa792c0
def Am6:_I:=0xd6a29efd5bb56090196b06e73cde0
def Am7:_I:=0x21daa4131d13daccd13f556b27a1b24
def Am8:_I:=0x24132c227446ac7f770c43c4807620
def Am9:_I:=0x3015766229fa6c92f891c34d3933fc0
def Ana:_I:=0x40a047354a9ecb784d96320c309650
def Anb:_I:=0x54d8c8590c0b5b7577140bef3042ac
def Anc:_I:=0x43f7a448f3eb8b681e75b9c44efad0
def Ane:_I:=-0x5fed53ba3d53e98d514b230de976b0
def Anf:_I:=0xa461a689974ab2c25b55e8e121a0
def Ang:_I:=0xc5246e80a8c6be36b4d4487bedf17c
def Anh:_I:=0x6b3045242a66660e5a7498008a99df69e33c736
def Ani:_I:=0x16a879d36fa83394ed4a37c3182d4d35d455067
def Anj:_I:=0x2b4a2cacd5038082c39d2a7bde87a00ec3968c
def Ank:_I:=0x607b307a480ce565b964e4bccf9ac3ecc132ce
def Anl:_I:=0xfd295c8e9447728c2c47275bedb792aa0d9d0
def Anm:_I:=0x144977eecac4bd1749db1855c2702340f349e0
def Ann:_I:=0x53176c00fbaf78a7b23995353371bc2387fc
def Ano:_I:=0x1cce3ea91097e202f69d71c60ee53e902e1930
def Anp:_I:=0x1a7f641b6ae64608bcb5d5e860f5f543f8ca90
def Anq:_I:=0x72559f15828f5bcb0b2708891c5fdd3dbf2f6a
def Anr:_I:=0x182b2c9d43e69d6ba7c6a1e12adafd0637d229
def Ans:_I:=0x2e2cfc74166a22ad9d74719531a1bbcb7b4b4
def Ant:_I:=0x824971a21a354516fd9f604540fee8e0e05ca0
def Anu:_I:=0x66e9cd4f3bc97d394e497c8521b62651df252
def Anv:_I:=0xb48c4496842e05403f1db5f9867a0e19e4b270
def Anw:_I:=0x406de94f5079f5306089af9a05c48f33d387c0
def Anx:_I:=0x16e1f33e454fd2ba2e94db9726aad24fc8f2e60
def Any:_I:=0x51627cf3011b1051ff1d3b63c1137496a2e7d4
def Anz:_I:=0xb56279dba62cb981cd2e51ddd8377056b2e4a2
def AnA:_I:=0x2c030e5b077bbb422711aad5f8225533474720
def AnB:_I:=0x42f43196bf817814367b7e77c3a2442df27178c
def AnC:_I:=-0x3f2a498cee4e6310e17fab1e5fbe79fbb321c4
def AnD:_I:=0x128062f2e90fb732cbfefa4c1f095184d8d280
def AnE:_I:=0x2d0a6879b4690d686b9c0ba94ac1bc901dc80
def AnF:_I:=0x326757127b9a7370c0f337b6f8ee599682830
def AnG:_I:=0x61fa2a0a03bf579161d67b2749a0168ec5c4c
def AnH:_I:=0x1c6ab12967f9e3bd492b4f51e3e64889a35180
def AnI:_I:=0xf232da43194a98173b762536b86257fac9260
def AnJ:_I:=0x5aba032144e2cfcaf4e8fde2f346a1421e1f0
def AnK:_I:=0x1767c2ebd96d5d6122eb8043b323efc8d357f76
def AnL:_I:=0x4842189a95f6b6fb3827c7a02cb2dd6fb1dab4
def AnM:_I:=0x2732cd4d2e9aa0a38673d02b06771b4f5b2400
def AnN:_I:=0x14ce0298c144c4c81f0a391fbbae2a799f6aa3
def AnO:_I:=0xbfbb33c31573c412077a8254adb1427fb89890
def AnP:_I:=-0x172ae2b9f0b1ec370dd3630926d674f9322f4
def AnQ:_I:=0x47b6d6465ce010264ed3146f07cef6d1f3f0
def AnR:_I:=0x4d8865cadabd30cf62ba69273c59ec2f4c10
def AnS:_I:=0x264143fabb6510a0b70dd0cb3f69cab384d0
def AnT:_I:=0x4ef935138791569dd164dc4784afc5b75a8
def AnU:_I:=0x10dad2516ef173eba962658514eccede99060
def AnV:_I:=0x39b07551b713b735425df50f7e6096e2f4c0
def AnW:_I:=0x1175175973e5675ad4ac5ae2b143325129940
def AnX:_I:=0x79d5c5518d0ea317e0debaece85441db98937a8
def AnY:_I:=0x123aef367b618c3201fc8ef06b8adad701b0
def AnZ:_I:=0x245ba362922894a908f20492d9d2568688ac0
def An0:_I:=0x589ddc78d5334b7af45ff86de47e0b7cba45
def An1:_I:=0x10057497042820a6dfbb4bf4292cfc5209cd00
def An2:_I:=0x3836f4e69043541030e0f8fa0b7241193d5e0
def An3:_I:=0x4b7adb58130495b8876b33f591b89dc2189c0
def An4:_I:=0x3a05c3fe9f1f2e5db2bed912e0756b70ef080
def An5:_I:=-0x91c6a49e3fd5ed7b065eee2455fd8f607fd2
def An6:_I:=0x454ede58ce737dc97576d8c234595001f6c804
def An7:_I:=509191315366720
def An8:_I:=0x78f4220feca0
def An9:_I:=290966465923840
def Aoa:_I:=289857391745472
def Aob:_I:=0x83cfd76f6ce0
def Aoc:_I:=481636757664576
def Aod:_I:=58193293184768
def Aoe:_I:=0xb1c43ddbc90
def Aof:_I:=877136666942485
def Aog:_I:=0x9579fca85465
def Aoh:_I:=57120067584780
def Aoi:_I:=434734416352740
def Aoj:_I:=72455736058790
def Aok:_I:=-0xbd55939f70463
def Aol:_I:=-0xf165306509b
def Aom:_I:=950779131825792
def Aon:_I:=665545828023552
def Aoo:_I:=0x63a567ef1c6c0
def Aop:_I:=0xd168e09b36925
def Aoq:_I:=690274882380405
def Aor:_I:=0x67ca1dfeccf24
def Aos:_I:=0x9a38ca09933c0
def Aot:_I:=0xda31119e8ccc
def Aou:_I:=304314091446918
def Aov:_I:=0x4b9590a337bc840
def Aow:_I:=0x20af54ee0fe87c0
def Aox:_I:=0xd6489cad85d00
def Aoy:_I:=0x196359426ef3bc0
def Aoz:_I:=0x365d62138bbbbc0
def AoA:_I:=0x5d82be68857c
def AoB:_I:=782521949434932
def AoC:_I:=295832092448745
def AoD:_I:=0x769dd923335e
def AoE:_I:=0x6344d603f7c49aa2d71a4f32774e0
def AoF:_I:=0x35c8408be143a8d14746ef1b6150
def AoG:_I:=0x3fbfcde2cefd57889603236c6720
def AoH:_I:=0x1f93eec9e519f9e5eccf4c32220
def AoI:_I:=0x787decd19dbb6fc76b7d81ac7ba0
def AoJ:_I:=0x15e8599a79c4fd0cfc455d652dc0
def AoK:_I:=0x3a2f98d6d611272086cc894cabd3
def AoL:_I:=0x5c94ab008a2653a6b0bcc8cfed40
def AoM:_I:=0xf71a3bd8c2aedfa8dcd8baa5140
def AoN:_I:=0x77355533cc2dee19dde4c1c6d90
def AoO:_I:=0x603b649a491c7dd38573030b74e0
def AoP:_I:=0x1dcadc99c57268e7a8979f75f9d0
def AoQ:_I:=0x106e4333db53bdc9bd34060be250
def AoR:_I:=0x103faeabfb10d5ab0936d2f849f8e0
def AoS:_I:=0xc724655ae63e85133d3d3d51bde0
def AoT:_I:=0x6b514f7eaddab0480cb583739e6f0
def AoU:_I:=0x43423a884c7f10376d933ccaa6230
def AoV:_I:=0xa7725b73f9d94d0c998bbe25e98d
def AoW:_I:=0x439964db4c5986e62b5244186fd1
def AoX:_I:=0x567c6372beb690b95aab4caccd9d
def AoY:_I:=0x78323c98b88189e8eb214845d03b
def AoZ:_I:=0x10daec92fce57c97c83afdcc814f
def Ao0:_I:=0xd73a54e75b3033e491d728eee070
def Ao1:_I:=0x7acb5421d95b165e92bbcfb56701
def Ao2:_I:=0x31929f4b7c41a73152f80fcda755
def Ao3:_I:=0x3f6c48edbf0e6a2186c1e2e51f51
def Ao4:_I:=0x5824d71aa9700fccf0b201cccbe7
def Ao5:_I:=0x18192f5d1f8be327e24c4d227f20
def Ao6:_I:=0xc5c47167530d2d5b4f80f73d64b
def Ao7:_I:=0x9dd571767612483026aed9c03e30
def Ao8:_I:=0x350eb9021ee914db72f7fe310acd0
def Ao9:_I:=0xd43ae4087ba4536dcbdff8c42b34
def Apa:_I:=0x351e0f9572dc4e7287de9f9e94e
def Apb:_I:=0x4e244ccfb8dcdfb08bebe144e475
def Apc:_I:=0x1f8bd9bbac29c77c7a9ddb82ded9
def Apd:_I:=0x3817719c9a5e95b0f642bb53c793
def Ape:_I:=0x285c2e68bf664389b2d8791d7105
def Apf:_I:=0x7dda199ed7c2913a1b5211b2b47
def Apg:_I:=0x3eb05322538a8ac9fa89e341b3640
def Aph:_I:=0x2612aefd748080e19f6f8377995a0
def Api:_I:=0x15d9a616cee2c1772aaa74be2e6a0
def Apj:_I:=0x1e5fd84b6c1717d5325e18be3c7019c
def Apk:_I:=0x1fa2d28d854fe4bc8df8842f96f4240
def Apl:_I:=0x1a15c913bbe4d50a8c311170304320
def Apm:_I:=0xbc855cdc7962a5c65dcd47f335140
def Apn:_I:=0x8c948b0dd0664099a48ec41713ac
def Apo:_I:=0x7566bba4f5f5274efe45414439dac
def App:_I:=-0x24c500ebe23ca795da083eceeced8
def Apq:_I:=0x314c9adaa3ad21908870a6a4a26833
def Apr:_I:=0x9f27e2257d21a6f239cf216a12a30
def Aps:_I:=0x387f4fe321897405997badf1e7b70
def Apt:_I:=0x1bb9ea5df250b85467c4bdee05dcb9
def Apu:_I:=0x237904ca1038e15c06304272e05565
def Apv:_I:=0x6e9cb0849ba201a41203218e10967
def Apw:_I:=0x6fba95c7069fd75bd361c2b73620
def Apx:_I:=0x59021ed04167f80d3db042e4f300
def Apy:_I:=0x2b41bcd743aac605cee8d551b91060
def Apz:_I:=0x6936527ae7ad5cbba4c8bcfae9a0
def ApA:_I:=0x7a24da87f891f0c58dc56a40eceefa52d256d60
def ApB:_I:=0xa24bbf765625e8ba4ed8c2ae13811a079a4f0
def ApC:_I:=0x25e2d5ea3d7b5fe5f1834f616e587b3eeb2680
def ApD:_I:=0x386bd56f094e61a413b948ddfa0624681777c30
def ApE:_I:=0x3adb33298e627f577d1ad0da49f4f17ad4e960
def ApF:_I:=0x288b31b1cab8918b9a9683c832c48f9b42a190
def ApG:_I:=0x4fdd138575d40b38748cc36066138ca2ba5360
def ApH:_I:=0x67dd47013a9b56d19ec7fa82804e2b2c69fb00
def ApI:_I:=0x847cf489167f5e2baf8d2d89e4cdca53dbf4d0
def ApJ:_I:=0x2f62f718fb8bf9569120c727bc9c55c01d08ba
def ApK:_I:=0x129450404b9db21dcb698afcae35fa5a08aae7a
def ApL:_I:=0x3ed6a7327d57994b1a9e0b496f6c91dcf788d1
def ApM:_I:=0x780e90610713f3c3662ec0ea4dd7b5110d5d4
def ApN:_I:=0x152bef43f10f0e6d56037fa4da8fd2a48adbda0
def ApO:_I:=0x21c183e0663f49042067649d9ce6346e6f3e60
def ApP:_I:=0x7b348274279f21e112eed29a83fcdef37eb04a
def ApQ:_I:=0x10b9315ce01d8abfb652576f3be0cca0810fa2
def ApR:_I:=0x175e966046c959ef2a2031f6f677fce9fe3ee0
def ApS:_I:=0xbfef2323a5415db9bcc5efd75cdc2cfa389860
def ApT:_I:=0x846d5421911fa84b440bc5ccc9fd43d8a0b9a0
def ApU:_I:=0xc983b52f82e9782f76db323e7535c2bcd429f7a
def ApV:_I:=0x770bf288e62ecb006e49823b7c0bba4faf10728
def ApW:_I:=0x9f019a81146ad955b4ecf19531c59d0a55e5c48
def ApX:_I:=0x24c8d3c48ecfc6cd3534c049eb7475201ac9cc8
def ApY:_I:=0xc0d89e1c58fae95e8367596357199eec3d730d8
def ApZ:_I:=0xa3d07a27fccab11e47a63990cd91ff6f2507b8
def Ap0:_I:=0xca4eb9bc58327a84a1a77fe19d1b258d6a26a8
def Ap1:_I:=0xd424d09741b612f84a294f6b979c36f80651aa0
def Ap2:_I:=0x616b39479cd60f77797652e2b535dc940adeb48
def Ap3:_I:=0x9f1b9bc183ab09d248f8288b0cbd13b1f5930e0
def Ap4:_I:=0x2a98e5086146757424814a1cdb885df48f2f351
def Ap5:_I:=0x59a05fdf242771296d3ef240abe4086a6165410
def Ap6:_I:=0x6e605565ed9bad1c8c28450d7e232ac012915e
def Ap7:_I:=0x4a3991e331e4a2525d5542e87460c6481253fb0
def Ap8:_I:=0xbbe11c45d69297195dfd286e23e36e18f3f51e8
def Ap9:_I:=0x12cc03fae13a947f9a8ab302d67ea0a455f4ff34
def Aqa:_I:=0x79a90415b59efd038f6223a83e65dd3c6179ad8
def Aqb:_I:=-0x143c26a3caf19faa4e764e4beab720258a591f58
def Aqc:_I:=0xff7ede5392611f13493d99c3657d884ebb231e
def Aqd:_I:=0x488f4476d262b8fb5e8aaa5af3ad2ec75448e0
def Aqe:_I:=0x106009488eca0c68e95d7ea96fb8af9e19080
def Aqf:_I:=0x319668e6a9f0620a8b1150d4dafe0908ef7d9fa
def Aqg:_I:=0x9916e1afa5daf8d328df206d630a233f15036c
def Aqh:_I:=0x1baeb97bee4a7d041dde152e4b6f98594ed400
def Aqi:_I:=0x2c13eb77b3805725d0f2f28450e1cf24631a55
def Aqj:_I:=0x26e2b0cab6df93ee2f29fa1272eff623e8d00
def Aqk:_I:=0x3037b5b49872ff3c80551b716c43a5a7300f0
def Aql:_I:=0x6894900b3d9dbbf11326831e2642adb8d9780
def Aqm:_I:=0xb12b097f8ea98680bf26edf515fd68a1f8800
def Aqn:_I:=0x1f2abb4e19f14f5c16a8dc6a81d75d8dda21a0
def Aqo:_I:=0x17d067d3057066d52239edd22252a50585e40
def Aqp:_I:=0x1b812a7bd874f2cbd2419548533d086cb8b85e
def Aqq:_I:=0x54e9e02ad00c3ad354caf3442ebdf16aab664
def Aqr:_I:=0xa827f00dff142aa8a733f7687220e8ecec1c0
def Aqs:_I:=0x2d04d5a9b3b1e468928221ef2d5387223b1420
def Aqt:_I:=0x2e104f4501408e7da256ebf2ec1e0bd831400
def Aqu:_I:=0x92cfcaaf89bafa4c26efc0529c0651552d944
def Aqv:_I:=0x1872d06e15bd4998bae4f6792d8b95b5f9877
def Aqw:_I:=0x33f1e2d780922eeed06ec4b183119bec6b8d60
def Aqx:_I:=0x9736053772cf5a5242d9a724eacb0cc387890
def Aqy:_I:=0xfc04b35c6a044133c4c01692dca7bff08c8f0
def Aqz:_I:=0x11a5485c7ba18cda6237e4a777ad112901c934
def AqA:_I:=0x71633947658b375ca34c1d69a7ac6becc800
def AqB:_I:=0xa1462caef063579f64cc91d2fa18e3af3d780
def AqC:_I:=0xdc2117c9dd3ab6990f0ac37ae9aea70b36a80
def AqD:_I:=0x1621ce98b0d3b9c9c3001a3cd4f909e9e0e480
def AqE:_I:=0x8d0c8b18a4cde3ac363ca1a76938fd413d211
def AqF:_I:=0x12eaedc594737229e8966ce78afe6c37c32900
def AqG:_I:=0x5eb1227227c3c944891111180480b108d946ba
def AqH:_I:=0x1961f37b0137c2498b9fafa33cff45589a3ed9a
def AqI:_I:=0x136c854ae11c8b450480db0c2a45b34a7f7833a
def AqJ:_I:=0x12e2ab9a741c10f182040936bffdafb3dca6766
def AqK:_I:=0x172067c391bf4d9739a4821de25d827116203e
def AqL:_I:=0x5ef7e161939a7ecb3833ba2e17179e11638b30
def AqM:_I:=0xe00cd3ab2b91ef884df4e50b2f107d99e29ba
def AqN:_I:=0x176ce6496f50c0aa7e8ce5d6f99c1bc4edc9e60
def AqO:_I:=0xb0881a4e0b66b142a5553ed062db018cf358
def AqP:_I:=0x26cacedc7adb4352fb802426cbc55a3fe4eda96
def AqQ:_I:=0xd4ed32fd48d24f3d332599d807fb9ba98199a2
def AqR:_I:=0x50bb9e165dc38807be7cb7123d761d5398620
def AqS:_I:=0x11a1647236192946b81a0b0ba24c369e2a680
def AqT:_I:=0x33b043dc91d375df9726f0c4d2e69d74dd60
def AqU:_I:=0xb9f02e45db1c6312bdaec2f5a777c3bdb940
def AqV:_I:=0x7baf5f47d7dbcaa5294cf1cc2e71fc361140
def AqW:_I:=0x401965e9044ecb9082a1492da8dd196df380
def AqX:_I:=0x315bc12c34bad622a2df09acb2eddb929890
def AqY:_I:=0x99e37b5158f4fd4a7c5e1e5ed3093706bf80
def AqZ:_I:=0xd02f855d4cb7972a5817a7b5a2a092f659d93
def Aq0:_I:=0x288454ca5b6d4838dd34148853be5bf092898
def Aq1:_I:=0xf6dfe27ce3ed578a5e2e6c69e7c0fe543d3e
def Aq2:_I:=0x1a0a5166a9c002b2b51185ba8c99d254aaec0
def Aq3:_I:=0x5974675db1db85f8987154ef662d64b3848ad
def Aq4:_I:=0xbfe959482e147377b479df329e1b345d5191
def Aq5:_I:=0x1dcafcaf69c67f8a5355d44f42ca71640ee0
def Aq6:_I:=0x2759ab6e31c8bad8223714af08032d91aaf50
def Aq7:_I:=0x86d6928b778b9f5d4b132c28a76676f4c830
def Aq8:_I:=0xf737d580a0c3fb289366ce0968679e5cc20
def Aq9:_I:=0x468256805189dfebc2e49d4bd3599bf8f240
def Ara:_I:=0x1cd3613c2e118b159deba50184cb670e6af6b
def Arb:_I:=0x59c2b3f76ff60a569757cef6e0e8ac2c9758
def Arc:_I:=0x222ec0d637309dd814eadbcfa5ff27273bae
def Ard:_I:=0x1a928674552647205410dfe38ffbe3cde7d9
def Are:_I:=0x23ea6ef688427a4a63e52213aa780bd6b800
def Arf:_I:=0x869bbc6955d8ab7c4585e6797c36b566e5c0
def Arg:_I:=0xe4040c250868c52dfe2cfc39036cf2310c19563
def Arh:_I:=0x1f82b22f5f519f21716574890cd827990dd43c40
def Ari:_I:=0xd067fe9b31dedf157be3c912d7db3255cc62780
def Arj:_I:=0x136b9b3da951964660eb07beef10b2ff3b60700
def Ark:_I:=0x116ef16ab025bad4a079722a0c975d51895eb720
def Arl:_I:=0x30890962eeb08544be6d93d8348a48872ea940
def Arm:_I:=0x1605e389bfbebc78843d296ddc8ba07af0ff5da8
def Arn:_I:=0x1283b5a00def4b1d3719bf06f67774f53817fa20
def Aro:_I:=0x9468aa801b3f67503b4a7b0741993e134499b94
def Arp:_I:=0x2c605219044a137c6f325941ed91079ecb92718
def Arq:_I:=0x10e63d35e7a8f90923d75c4bd880f4cb557135e
def Arr:_I:=0x199bcc70090817e81a7a48093852f86781f74c0
def Ars:_I:=0x2e980902d0a975b2a254b6e4097a8311228e00
def Art:_I:=0xd231098e358bc89eb8f97aff0def7cf7bef381
def Aru:_I:=0x300af7644cc7e7ceb1de130287fdabc2b245d
def Arv:_I:=0x9599d69c6544bbe5a6e7ae462183c99fa6e8
def Arw:_I:=0x38f896ba5bfbb1bd78321904bf53ebec0e22
def Arx:_I:=0x2c498ac1e33fcbe08c1c1fd09aa3d101d7bf
def Ary:_I:=0x704e85885a37b1d7e13facf4a90e2c6a70078
def Arz:_I:=-0x4543f4f988c63f2dbc857144e2bf7875fb4e0
def ArA:_I:=0xb3f9b6e233040534b12a9845c3b811761c3e
def ArB:_I:=0x4c1a0eadf70ad3c07d4426df0b138a869bf00
def ArC:_I:=0x47dccfc82c4b200012f6a3bd12195
def ArD:_I:=0x21f4f149098aeea0ed6b83f66d50
def ArE:_I:=0x87d3c524262bba83b5ae0fd9b540
def ArF:_I:=0x2414405d9a239d8afc423c35d4250
def ArG:_I:=0x1017306358357b3435f46dac0b0af3
def ArH:_I:=0x67ef0b112bc9a5ceaf68157f2beaf
def ArI:_I:=0x84f8d8e6d2057e8361cdc5e348ee3
def ArJ:_I:=0xa188f7c1998fb05d30ddcb6c50a130
def ArK:_I:=0xb8cd3d2acee0c4094fe99251bcf45
def ArL:_I:=0xcb2cfe0e12cf98f3235644c02d13b0
def ArM:_I:=0x7ac60686e643e7f7d2fb0d058d20
def ArN:_I:=0x24d63b3568d0e389198a8a6da572d0
def ArO:_I:=0x1035d513df07d86934175be5e0d00
def ArP:_I:=0xe48a07ae0479ec449456d64994c0
def ArQ:_I:=0x139ac4b4152bfe41b785eee420832c0
def ArR:_I:=0x328641d90f3b1acc58fff8fe24b60
def ArS:_I:=-0x593ad88bd61c34be609faf7b008b02
def ArT:_I:=0x19ea3221fe6da2c2f70de6373a031
def ArU:_I:=0x53480c98f27fd12be4f0f2a7b8e50
def ArV:_I:=0xcf5e21866407187f4e63de2c4a9500
def ArW:_I:=0x4cad399caa3175ad72f2c6e22020
def ArX:_I:=0x14ebba242a9c2d3dccdee3039cb0
def ArY:_I:=0x2344f30063e3a82ae7a8f6cf4540
def ArZ:_I:=0x1fdfe6f1677eabc44b0191b63390
def Ar0:_I:=0x8faede09e90dee81f55b9ef74c0
def Ar1:_I:=0x5b93e44323b73370aeaf5f1afb40
def Ar2:_I:=0x8c3570a971b986b981bbef54580
def Ar3:_I:=0x42304224a11b25150eadfcf15019
def Ar4:_I:=0x461ab854b8dcc35cc0ddf7aa2c0
def Ar5:_I:=0xb1a0eecfbb9090e72948657f530
def Ar6:_I:=0x1186ae152e3730d730377dea8b00
def Ar7:_I:=0x1e0038eb2dd4ccbcec93b43397b61
def Ar8:_I:=0xc1c8cbc9fd00a4d815c9b223eb35
def Ar9:_I:=0xf7ed1d15bc4f9ee0260d312291b1
def Asa:_I:=0x15890030b21fbe0acc42c3594ee87
def Asb:_I:=0x5e33e7b1d868a684a32a44ccab20
def Asc:_I:=0x305172fab2d620e64f0f82392e6b
def Asd:_I:=0x268fc8cfd9f01a5d37ff153355030
def Ase:_I:=0x2bd0b334f389fa19f88abaca5b80
def Asf:_I:=0x2f19f3d8ec345342519522665590
def Asg:_I:=0x8c3570a971b986b981bbef5458
def Ash:_I:=0x49420802bd4f11b5832d2330962db
def Asi:_I:=0x1d931c1ff1672b04b2f3fdcab0eb7
def Asj:_I:=0x25d66b82336fdf5117aaf18b99f4b
def Ask:_I:=0xc6d1b4493bff8adaebf8ffc568fbf
def Asl:_I:=0x3495fa82d0b8ac55e6de8f9e8b19d
def Asm:_I:=0x4ef1d4f8bcc0f0bed0063e7d550
def Asn:_I:=0x963ea27e26989064de97b80844350
def Aso:_I:=0x2361d34aa07b86f29270faca778d90
def Asp:_I:=0xe607acd5fe94610858d854a66060
def Asq:_I:=-0x9885fd00b00a3522fa1728eb4d8e2
def Asr:_I:=0x75fc7804ea466826799cf0978929
def Ass:_I:=0x5e29852537e516b3ffce21e882310
def Ast:_I:=0x365caeec635301ddaf1f6f1299b5
def Asu:_I:=0x8112d12965ecd60f0bb10d3d395cb
def Asv:_I:=0x341b9313b58502a6c164bf282b867
def Asw:_I:=0x42aa8ca873020f8ee08eb5c533d3b
def Asx:_I:=0x190054663d388d2135b5ec10fba1f0
def Asy:_I:=0x2366ffa25b61d4c39c77571733d20
def Asz:_I:=0x5ca6b960638e84f8dfe9a7b5d082d
def AsA:_I:=0x108b77fd2133d90b1b8f2eee9fe450
def AsB:_I:=0x3d3bce929a2f590546a660ac00a400
def AsC:_I:=0x1954a79a9ccbc49703b033fcfce60
def AsD:_I:=-0x10f72c70c3f53dcc36e2cd46fc0612
def AsE:_I:=0xcfe165bf8463ab4ffad78f84e579
def AsF:_I:=0xa5e7a172564a7d5585c084e2cd010
def AsG:_I:=0x2843803b0f6cfd5b0dde8349840
def AsH:_I:=0x215ad622de3be37b121b49488d28
def AsI:_I:=0x47d76f04f486f740faadcf7ba60
def AsJ:_I:=0x2ad413bea4612a4ac9244068ca70
def AsK:_I:=0x153916cda5f6d5249463327a04520
def AsL:_I:=0x158df45f648e8af42e4f9f96cb0d60
def AsM:_I:=0x21adfaae0fe1d5d63d5c9fa3d62370
def AsN:_I:=0x84f28e0ac7c146f43743899858140
def AsO:_I:=0xbccc726eea396ba4b2a084f658a80
def AsP:_I:=-0x836a9c698da8f72d88731cfc9c3a6
def AsQ:_I:=0x108dd722a538d7c3a320d55814720
def AsR:_I:=0x15e6605b8d26ab6d5de690706a9de0
def AsS:_I:=0x1b62700118363c503b56b4be79300
def AsT:_I:=0x50c9c0dcbcf18fd8f7a5776123a0
def AsU:_I:=0xbcaea23cd34c3cdb917516ec9a0
def AsV:_I:=0x12d3ad00c0a5497728cb9c42f3510
def AsW:_I:=0x1f5e793ac50a0f25dec14eca2a5030
def AsX:_I:=0x5e9bf13c72a88c1d7dca262748040
def AsY:_I:=0xe73ea00a362715eddb66e9ea614c0
def AsZ:_I:=-0x7b337acf9fff1848a9d919f6ab126
def As0:_I:=0x134a31aea5a4b34751d84ccfdcaa80
def As1:_I:=-0x6e0befd4886044bdee65338740276
def As2:_I:=0x105a2aee536638863afea591b3cec5
def As3:_I:=0x699fad96a74be2c7a3b08a662eb69
def As4:_I:=0x87225b6349fd42219daba7ce01455
def As5:_I:=0xbbce7eaea04a677bef6400ed155c3
def As6:_I:=0x13a83520a871dd507958852e723ce0
def As7:_I:=0x1a5611a5ab2692ad28dc2c8f8a0b7
def As8:_I:=0x8af3c9309d7b40ce67ca3ec7deca0
def As9:_I:=-0x48d8b8130e170f97172b7a48f8ba2
def Ata:_I:=0x1241a000baced2e0278f2329a620
def Atb:_I:=0xa77a5331c15e6a4ca599e5b8f25c0
def Atc:_I:=0x7147802f96c868433028f5554d2d0
def Atd:_I:=0x5d60f95c0ed7cb92d92f46a6bd800
def Ate:_I:=0x856b588b78ef8dec486d252234a0
def Atf:_I:=0x57a16669e713f433f1157594b700
def Atg:_I:=0x6295933723f672ba6f3824474de0
def Ath:_I:=0x1ecebe013b3d03da42c18b5648560
def Ati:_I:=0x10f5f4c1708d73b8feb1576ced430
def Atj:_I:=0x8c785614ec2c0ce4100052c79eb30
def Atk:_I:=0x212933a15351ad0927dafedea6c02
def Atl:_I:=0x148ce1254a45971bf91c409ec6830
def Atm:_I:=0xc88d8fb97fd65f57a06518fc3bcf0
def Atn:_I:=0x4941d79c2d29de356cc05429d2f0
def Ato:_I:=0x1551f8b06f17be76833744853af5c0
def Atp:_I:=0x1bf3cfd0b2f4e111f196444b5c4f60
def Atq:_I:=0x72b5200b82a1b8ff4a37cc229f2fe
def Atr:_I:=0x1731d553cf894530bba1f3d26137d0
def Ats:_I:=0x1477a70fc6cf1d3e92727f38389a0
def Att:_I:=0xf0719118c9db7b7a4844a561b8c0
def Atu:_I:=-0x1c5d8e1ff20cbc38dd07917feed2
def Atv:_I:=0x8d86c8b24832fece187b077b7c8
def Atw:_I:=0x5299c8896ae274bf1e7356b1e370
def Atx:_I:=0x3b117606ee92ad54f94f577522d8
def Aty:_I:=0x32175a4d35bdeea369134f0c0b08
def Atz:_I:=0xd36e9bcce8d408aaa8a38b567320
def AtA:_I:=-0x10b795c8b9a485630832792390c2
def AtB:_I:=0xb112b2e63766793a3d39ae6e0880
def AtC:_I:=0x7defcd29d524c2e11a193c0365e0
def AtD:_I:=0x8348c0c4a58adf81e5e1fee08ae0
def AtE:_I:=0x5bcbb8a5c980a374297d547bb479dc
def AtF:_I:=0x44761802bc8796c89458c3dc2ef8
def AtG:_I:=0x38d3087e361ed64c1c4466b14e6330
def AtH:_I:=0x1c0acee11a08e9a5e0f7a99c07458
def AtI:_I:=0x2c3ef2021341a3461c9e1ba41108
def AtJ:_I:=0x183a1db2f719cb00944b9ba97b8c60
def AtK:_I:=0x84a45575a766a188bc02ab2f97cc8
def AtL:_I:=0x62468907de44ee978e1625479ed358
def AtM:_I:=0x2cfe1e0fc4b841aaa20fb2c7fa91a8
def AtN:_I:=0x4a5a36df61d812659b85c475bda20
def AtO:_I:=0xa79b6b6093e94b9a38cd2de385520
def AtP:_I:=0x96181e73b1eed6758747a4f19f140
def AtQ:_I:=0xcfba9b5ad9655d5606b6cf160a0
def AtR:_I:=0xb1d85a771f58d5281e0e0311e80
def AtS:_I:=0x333584a5e30942b4c0e223e94e240
def AtT:_I:=0x11acc9b9ba8347cbb5cdae32eaa0a
def AtU:_I:=0x3b7c7329d4f13733af824b5333340
def AtV:_I:=0x1e1725c2260848046bd02cab228e0
def AtW:_I:=0x2f0cc0c89fb05f43fb6e40c361cb0
def AtX:_I:=0x404328f8541fb3150620cdb1530
def AtY:_I:=0x7cae32fa8149a623bd5b92668120
def AtZ:_I:=0xb51a5c3032e4f8af9ce81522470
def At0:_I:=0x302c320eb217d3949552a06cea980
def At1:_I:=0xe12ea7a04cd889769100bcdfa426
def At2:_I:=0xe11ec100123e029f78e21cf81d10
def At3:_I:=0x3c32f22de57908183ebe09d4314f0
def At4:_I:=0x1e7406450ad5f688772d78f4a9cb0
def At5:_I:=0xac067bf425ae3e27f1be9058f2efdb
def At6:_I:=0x4572969d4b6ff996768183f51adfb7
def At7:_I:=0x322e00550108416d482896914f52cb0
def At8:_I:=0x7b7b9c40e58d14ae498f313fb8ec9d
def At9:_I:=0xfe18c4805f0ebc907048dfb9b36be0
def Aua:_I:=0x4b91b6f7bb4ed7ca1e85d3d79c7c0
def Aub:_I:=0x33e4fd7a15347e9f599054f05bc9d60
def Auc:_I:=0x14619d7404a9b5feca72f0def1e8d0
def Aud:_I:=0xd60f0a087fc59f5b84df38d791790
def Aue:_I:=0x15e4fffdbfdb6d88c00a4d3b5b922f6
def Auf:_I:=0x58d9ca2ae1ed8eae6c25fbc5873c4b
def Aug:_I:=0x1150e90b01cfc2ffeeb49abd18d829
def Auh:_I:=0x64df12e95506b15be223d4b255f0a60
def Aui:_I:=0x1201b89907a1c96b2945e37a60498c0
def Auj:_I:=0x9cb9de30cc3a3bf4e83e659fed490
def Auk:_I:=0x1135f1065b9e25bb5b882cfb45914e1
def Aul:_I:=0x6f2b42dca48f3ad8853e49fc2fe2b5
def Aum:_I:=0x5763fa412eef3f42b533b1813dc4e60
def Aun:_I:=0xc5aa9da7276d07cc0aadbbdacf7107
def Auo:_I:=0x18c51c9f12e1a874d2e8205d13caf20
def Aup:_I:=0x4f4107ec970f5141a1480d3b3ada0
def Auq:_I:=0x4ac89fc1a2d381dd3be9569bcc608a0
def Aur:_I:=0x2320e19ce7e0e693662697a3fadc70
def Aus:_I:=0x12e9c76ba78087a62226843f1b7eb0
def Aut:_I:=0x293a6bb1cc05c2c264094ef9befc692
def Auu:_I:=0x8e3a8f8bb3a23c00d21bb5182e2331
def Auv:_I:=0x1bb8070db9e565e59c49036150a6eb
def Auw:_I:=0xb8fb4ffbf26c74056f3536103f37de0
def Aux:_I:=0x254046ed17ed796356a57b0fdad4800
def Auy:_I:=0x13973bc61987477e9d07ccb3fda920
def Auz:_I:=0x3317f72d1a77e9f7a969658f6f500
def AuA:_I:=0x1306683373a6d97ddce4b6d71504c0
def AuB:_I:=0x164d75864759695b545aee8d8847e
def AuC:_I:=0xe0bd2f024a9567133743c82a2c500
def AuD:_I:=0x13e6e96e6322ff4287f415ff776b80
def AuE:_I:=0x2e0188f79950e034de91aa87ace0
def AuF:_I:=0x140859eeafd01340a6365ccde6f60
def AuG:_I:=0x29c517b5ec40252f039b380712ac0
def AuH:_I:=0x31f478a6eff6714da18191c54a660
def AuI:_I:=-0x32b68649caf7d79bf2f819b8f086
def AuJ:_I:=0x273770d9a086e767a542e0558980
def AuK:_I:=0x10cfaa9f7075762887a1a9b7a8240
def AuL:_I:=0x17c0e7b3bf797666eb7ce6d432aa0
def AuM:_I:=0x104b35d7b0f74f680ed397100d3a0
def AuN:_I:=0x7a18b80490d91d83daa08ffba4f6d
def AuO:_I:=0x314a84353d0147b27f96a6fc7c331
def AuP:_I:=0x3f100883ab0fc98727723d3e0097d
def AuQ:_I:=0xc608765e09ada708228243b986c80
def AuR:_I:=0x57a4a184b133c9e480c844b2e7d5b
def AuS:_I:=0xc4a4c808312002eacab03ba739ef
def AuT:_I:=0x3d46a0540ad2c991f2387e85a6d80
def AuU:_I:=0x51c31d33b5709582e4564854b746fe
def AuV:_I:=0x1d576be8c516b80213064729ed18d40
def AuW:_I:=0xc32afa0cbd223d4e610aa0192700
def AuX:_I:=0xe4f1baa7d94a0099b4b66dc37420
def AuY:_I:=0x1a5bda1297132c1ccedac4c453b04
def AuZ:_I:=0x46f3f32888a02e6fda1c03c223d2
def Au0:_I:=0x25a361dc5d8176e3b333610d47b60
def Au1:_I:=-0x17544631dfecd6da17e7fa3110740
def Au2:_I:=0x10f783325b738bea0f8e27972f1840
def Au3:_I:=0x17eb7241a0d699fd35f9c5ed8d5d94
def Au4:_I:=0x1b4e1d2314d80437d35b2561d219a0
def Au5:_I:=-0x931403af88f29e576820fb3bb3b6
def Au6:_I:=0x236acfa4165d488505f0ab89c192
def Au7:_I:=0x81ff615e170733e5ae843e74e82c0
def Au8:_I:=0x77543c64cb3801a5be39536a3ba7
def Au9:_I:=0x9cd36d1630461a0a1556146200210
def Ava:_I:=0xa3863a676ae12b05c8ac90a96e8dfc
def Avb:_I:=0xad7d1713bf00c0018e00d359368ae8
def Avc:_I:=0xed1b198943f7890c77d4a791b7c463
def Avd:_I:=0x1cbfd9002309b646756afc16626980
def Ave:_I:=0x54ae28b9f52e8f18da0739b93b03960
def Avf:_I:=0x3f76ae2f90199c067ca7524dbed2160
def Avg:_I:=-0xe81b95d1041ee1e1f0540c7a379b38
def Avh:_I:=0x2fd76ad5ef84c84749c2126cd65d30
def Avi:_I:=0x10fb9a4ca7cb9a7ea2b52d6e0c8270
def Avj:_I:=0xaa9b602d5a36237da3dbea40e19ab5
def Avk:_I:=0x855997f4999c9b1c0b754854349349
def Avl:_I:=0x213fdcadf4e0b2c769fc5ea86b14d7
def Avm:_I:=0x2e0e00c2fe63b5e7b36eb3f2de92f30
def Avn:_I:=0x68a779287c27d027dff756d7b1f82
def Avo:_I:=0x4b1f65df7350f63192f4cd2ba224e
def Avp:_I:=0x1489d400d228ad3c2c81078edae40
def Avq:_I:=0x8f1714a8e7ce406010f2049a28940
def Avr:_I:=0xf285eae3caddf23427540227bae0
def Avs:_I:=0x5617552957ace18ea0bc76c5f360
def Avt:_I:=0x360dbe27b7321a73d8ab0fec00822
def Avu:_I:=0xa88d3dbde0f6ddedd24de9fd0d16
def Avv:_I:=0x95f053cb271da4872c5be11a60d940
def Avw:_I:=0x4feb1875c30ebba756d992a281980
def Avx:_I:=0xbf4dc33e07e13a2b1d7f13111e00
def Avy:_I:=0x7c2a7a3f380034f64667c76ca800
def Avz:_I:=0x9b24b50b2d332e3e268f58e2c2a40
def AvA:_I:=-0x1006b2bf0788bd0dfd37a33c822a
def AvB:_I:=0x1fdd18a40ab720a5f0f5921a4068c0
def AvC:_I:=0x9ac0ae04a0c0618f1521404048e59
def AvD:_I:=0x1977b4f6c72832f8b210a2f8d1fc0
def AvE:_I:=0x6c3cc118ce6ad8a0f4c6b4a17c6f0
def AvF:_I:=0x12f0859050e811186f0e0d5c85420
def AvG:_I:=0x23d62780e713c16c24ac2c5c6fffe0e0
def AvH:_I:=0x3bbe2b508c341765d25c6f75aba6c8
def AvI:_I:=0x1c1875ff676cfb7526334e74982b4
def AvJ:_I:=-0x12f0859050e811186f0e0d5c85420
def AvK:_I:=0x2c9f4f8ae356e6669edc7927888a
def AvL:_I:=0x13051351bd024a3228064b4070dc0
def AvM:_I:=0xdcc810eaf3e27245b3ff7f77ce384c
def AvN:_I:=-0xa3e4f803313f74f56fc0dcd2387180
def AvO:_I:=0x87ef4891e7d716d03ceb73889df5a0
def AvP:_I:=0x8497eb7e3e8a56e06c0bebd07f9120
def AvQ:_I:=0x12c0765e61d47492a716dc39ded60
def AvR:_I:=0x43e00f34e3c6643b30deb6e33527c0
def AvS:_I:=0x14f83812e530be02627cc677098c2
def AvT:_I:=0x1a4a051fc552c942c8533cdfd080
def AvU:_I:=0x117bb1af884c2428d8ac46942b49
def AvV:_I:=-0x259183b9e84e72fa8ece7b490846
def AvW:_I:=0x14d78b18bdd2e7c3043024b6896e3
def AvX:_I:=-0x466e0a219ef5ee8e09368760cce6
def AvY:_I:=0x3035ee3933b0543be5778ca3e828
def AvZ:_I:=0x2ddd431e67046e49ea93e1f9674fa
def Av0:_I:=0x11af9300b4f85c492652aa1058ef0
def Av1:_I:=0x72994c45e8d67a13f9e736e54c7460
def Av2:_I:=0x2b70d12806d7307bb6e5441272508
def Av3:_I:=0xac3660e097d3ea7c1c658b4988098
def Av4:_I:=0x5de7258ed81f5a3f0b1ed3052aa120
def Av5:_I:=0xf2bb3f319c169798a62fa5c9472010
def Av6:_I:=-0xc5bd0bc6b77895ab433fb135de94e8
def Av7:_I:=0x367e052a0fe1bd1df17e9082d63cc8
def Av8:_I:=0xe2bd5c273a3161fa8e6943587941c
def Av9:_I:=0x1603432eee1df75ecfacfc3ccad904
def Awa:_I:=0x507eb0a0f3d1fce274a7c88b89d62e426bbc20
def Awb:_I:=0x5bf1c2d74bc6cca014f6a9c1b2093ab8995340
def Awc:_I:=0x49484025a0914928c346c426845c0dc8e4df00
def Awd:_I:=0x42ef9e26df81972e004e3ca7a159966915110
def Awe:_I:=0x370d78acd2c6e4330561327c3877da0b09b6f0
def Awf:_I:=0xc8a43fefeb81e11ac21b4c30421d55b7873c00
def Awg:_I:=0xe29b91b03a28b6cf29cd4ad0e230e082a1bac0
def Awh:_I:=0x11ec44b84d6b94a667ad236b352a5a72901819d0
def Awi:_I:=0xa37d010e4007cd466f57a21354bc34db76e4800
def Awj:_I:=0x2e40c9af196b92cbb18d16f66283ae0c0dc8a0
def Awk:_I:=0x1d1626ec84200e7e9daf33db98644f3fef3830
def Awl:_I:=0x10096b5d75f84f691058c44036e2a9a88dc81e70
def Awm:_I:=0xa0190e3e20c94f8f2784c8680f58c61c449a70
def Awn:_I:=0x5fc14ed536f1a9ad3fbd7d8c6e29e2e3b684826
def Awo:_I:=0x143dc22a1c1123d6f61cc12c93e433e868599bf
def Awp:_I:=0x26ac136e05f8e371671185868cc4407a6a756c
def Awq:_I:=0x6d1d825e292636a9a79be0a0666f163c5580c60
def Awr:_I:=0x9735797141e68acc34dc15342d6c9f027c55710
def Aws:_I:=0xadf90a220ef7649f1d28906763b621ea64b7a0
def Awt:_I:=0x56309bf25babf27997f72515e5d559b15e157e
def Awu:_I:=0x56fc8511077bb24f8e944833b1db10f5325bd0
def Awv:_I:=0x112aa2c2954b844d13dde31aca1f5ecc1e9070
def Aww:_I:=0x99ca99c4922ee374fe9b4e32055a7279b5920
def Awx:_I:=0x13797d503afd20474dc57ef8780ea81853df10
def Awy:_I:=0xfb892ac8ec0830584bbc45fa719fb387d7ceb6
def Awz:_I:=0x352bc88d2efb5a533de830ef5e482ca7479b27
def AwA:_I:=0x65962b65cae97f7df4002d1506ca36bfa8d8c
def AwB:_I:=0x11ea19397d341fe65c791d3cb8efd99eeba6560
def AwC:_I:=0x1c900d2056845179a543cb4a49af18ac36bea0
def AwD:_I:=0x68401f9d5c9a57be727b4fbdd224bca6a64666
def AwE:_I:=0xe268c3ae5054e04adf6e785816f7211a8484e
def AwF:_I:=0xa62ed801f75ef14f64732a6a66e378470ff80
def AwG:_I:=0x9bdfba15660ab898dcdc09e6d6277ad54627140
def AwH:_I:=0x76a675fd80e83d6b4d4445aaf9fd0b02d7d3f8
def AwI:_I:=0x18f51619b4d24381a46bfd0e1fe61bf2da3a0e0
def AwJ:_I:=0x1f28c8805e61cd3ee2d597f3f34aa68d52fe8
def AwK:_I:=0x48b47e80dc398992bbf2628e8d03849f16fc8
def AwL:_I:=0x9bcbea81d7e9023a6e2bf7c3c07540c29ef880
def AwM:_I:=0x8ac25d0d4c42b86314a744e3278b0a242959e0
def AwN:_I:=0x49b12f88dd266629de3028805f49c998cc398f52
def AwO:_I:=0xf93d3c15cc3a37663230656209f251501fa746d
def AwP:_I:=0x1dc2feb6d2726859e67c0d3528fd3e0a2677804
def AwQ:_I:=0x4254b1541188ddb5ef755d41ceba66b2c4d2eda
def AwR:_I:=0x24229d90cbdc0aaf22b639f07cf6dff96ac4bd0
def AwS:_I:=0x2ebd2cc08d92b3de544063edeceff9d3fc7dc0
def AwT:_I:=0xe0bcd965fd24b82dde0addfd1ce9a5749d700
def AwU:_I:=0x12ea5f394a3dcaf9b318fdbd865f3ea334b3100
def AwV:_I:=0x1bb756093d5d0d18c3c680db4f0c366ab6b5130
def AwW:_I:=0x1d56cb2542477a740a41a0c5590d6f17685cff0
def AwX:_I:=0x30a25b2138db139f6a6ec8aa24ac032e3ea0e80
def AwY:_I:=0x275e14d0d1893f69d2d06ced9397d5a12af800
def AwZ:_I:=0x14daf0602704349fa88b51be2046634aff16e0
def Aw0:_I:=0x3bdb83da1e977a9cd1c36d202d227a11882880
def Aw1:_I:=0x2f7b1925221b205fd38e9e678b1c6b820490
def Aw2:_I:=0x17bd8c92910d902fe9c74f33c58e35c10248
def Aw3:_I:=0x1479b55809a9bece9bd4d1c5025ab44f1bfbfb1c
def Aw4:_I:=0x167948f0995078d163011632e94a908ba958
def Aw5:_I:=0xcdcd518d1e353ed3e0dfdc29ffdfc16f24eef2
def Aw6:_I:=0x2b80e9e7e09f1b5b613256954d23c77197ad7d
def Aw7:_I:=0x531dc66a8ebf0b3881d1993fbfbcb86e44544
def Aw8:_I:=0x144fc7b755452d640719be1278ba87fc8354130
def Aw9:_I:=0xb93e718e9ed1149a59b779bc6fe1782cf80fa
def Axa:_I:=0x1874f1fc216c3b4f622fe69ee5ddc52ef8f3290
def Axb:_I:=0x19c2505d6f05cee85d24ab9c83ebb95265f7420
def Axc:_I:=0x7968c985f3abc78c4da98dfaffcc6ab47e5160
def Axd:_I:=0x907036ded024d100327e2b2e052e71ae508ec0
def Axe:_I:=0x618e8e1d3d732463a9971af92fa7401d6a01e8
def Axf:_I:=0x144937de3d7256f4f1030eed7d0f446eacb3060
def Axg:_I:=0xc149bbedf16ddf91219d0ece114dad9b7a9740
def Axh:_I:=0x101926b333811042a24bf06347dbbe6f78b6b60
def Axi:_I:=0x8992c708cde64e4d981983b31db9031cb0f6c4
def Axj:_I:=0x48e36237500830eb0a4f48a43549e9d75d14a06
def Axk:_I:=0xf6852d774e3045b07c1d3ff8b52014d9062c6f
def Axl:_I:=0x1d6fe0f067e3a94eadfa3b9be93d8151b8332c
def Axm:_I:=0x419b72e282ea0ca1551ba5c8124a853a97dade
def Axn:_I:=0xbf444eee3458c498176614ef4763330200750c4
def Axo:_I:=0xc2bee5224de342c909b6f5b4b09290f346b6a0
def Axp:_I:=0x81d498c189422c860679f9232061b5f78479c0
def Axq:_I:=0x4775836d7199995ee6f86555b1bbea46977da24
def Axr:_I:=0xf1afbe24a70226348dc252cbac8de23e2e359a
def Axs:_I:=0x1cdc1dc88e0255ac8268c6fd3f05155f2d0f08
def Axt:_I:=0xbd5add3b7e598015e27cb099f754e52d9cc3bb
def Axu:_I:=0x40522051855dee43d0ededd33511d7f32b7734
def Axv:_I:=0x1cbe6b928b35dfbf6f2a7ca62e2e7dccaf8085d
def Axw:_I:=0x8a05a545f699ca6d110de883674af6358bb10
def Axx:_I:=0x5d7a59811b2567bca880c7dbd9dff3a7f8fb80
def Axy:_I:=0xd24adddbaf176c837f76c3888ae59d868be610
def Axz:_I:=0x953e420c1bf56769fee065d1f9d911b4cf0050
def AxA:_I:=0x4d6fa583c88ed7bf662da94b4fb9c62cceec00
def AxB:_I:=0x169b963f4a91eb6e3a68405d8783448ab3df60
def AxC:_I:=0x55a35d0583a3cae40351ccc5bb6bb67351f5d0
def AxD:_I:=0xabef0e2db46d3946216d396ec2503084397590
def AxE:_I:=0x1fbd62538bf4d637a5a36de2bca4e09dfa0e26
def AxF:_I:=0x23876dee5e6420d50c72ecbc0eb202d78327e1
def AxG:_I:=0x7a921958ff5197a9d580d55f3137d5923dad40
def AxH:_I:=-0x8df75b5a50b5d75703538fa83c4e791a09e44
def AxI:_I:=0x15071ff668d9c26141622534f4fb6b06fb4362
def AxJ:_I:=-0x907036ded024d100327e2b2e052e71ae508ec0
def AxK:_I:=0x18864a9b2193cf9d231c6c4be97d51c04c9e24
def AxL:_I:=0x21d60b429242dc63847c7c3b3bff623be7bfd3
def AxM:_I:=0x40a5616f529496f30fa3056a78af3a1cdfcfc
def AxN:_I:=0x45b115c115812141fba3a0d87030249a7e24720
def AxO:_I:=0x362a66e6884dccf297bcc96a870e098e75e700
def AxP:_I:=0x803c6b62cf966093fe88bd5cd3f06fac5dcde0
def AxQ:_I:=0xd29d045b8915163b8b1021024be1962e53f500
def AxR:_I:=0x624e93e56fce97170c8dd20a4215a7e69754e0
def AxS:_I:=0xa011785150624d4f760372598e1fcf56720f2e
def AxT:_I:=0x209acb02d4d8c607197a8a663ac4c3e1129a940
def AxU:_I:=-0x624e93e56fce97170c8dd20a4215a7e69754e0
def AxV:_I:=0x3cee4a22f578bb14834252604cd1694851fec6
def AxW:_I:=0x79d28344f06dfc4b15eca99bad580fc69a91c
def AxX:_I:=0x90141f6eed4d48e9d4007b20c8cbcf3f6b9a6
def AxY:_I:=0x1b52803a3c87a0de69626b06961e7adc14917c0
def AxZ:_I:=0xf9464402f30e69f716acbf9f9a55346a97f40
def Ax0:_I:=0x3eaedb4dd3e0f34bbfb1a9a18e6685f09904d8
def Ax1:_I:=0x73196bb98ddd568c283c8a68ac210296e831c10
def Ax2:_I:=0x199fb16fb473769164e0689a34fc8f5eac7a260
def Ax3:_I:=0x1455ed56b9550a7461c487ce750f0ee56e916e19
def Ax4:_I:=0x26da406a7a0f4d9414aef9f821f5e23635f0b74
def Ax5:_I:=0x64939d3d9b82cf029c333204be128e67f17cd740
def Ax6:_I:=0x6d9fcbcfcb406beebe998000abb01525366122a0
def Ax7:_I:=0x43e417b0e7e5a5df89be868beb77687f9b2bce0
def Ax8:_I:=0x6ae4acff2986f56d36a799d07d3f55c1225fc80
def Ax9:_I:=0x40d6f342d94a7bd86d26528283c961cce6b59b00
def Aya:_I:=0x3a0cb6f754c028a6054deaefc21bcf82750305a0
def Ayb:_I:=0x6033a4744c7439090ac8a494f74642c0f443b1ca
def Ayc:_I:=0x111f7962760d3dc510a125c63e17f36220f45860
def Ayd:_I:=0xbb5b15f7685ef5aa1877b3c551e39e6d8ec58190
def Aye:_I:=0xcfd0e1a463ab400dfb2170a97dcf60970a33ef0
def Ayf:_I:=0x854970ae3ead93b7ffa9c2983d54942400ee660
def Ayg:_I:=0x297f5401d2bf0794c0bc5dc42b622a1cbc9d300
def Ayh:_I:=0x8a3f6aa130eb28b244d03de752f75b9098c57512
def Ayi:_I:=0x2f52254d81eedb1256ef1214c732ec53e144b3fc
def Ayj:_I:=0x569785bfaae7bbf6d1456e926af70fd7aff4a32
def Ayk:_I:=0x3aa27eb32898e14ee0ea8c68d52d7863bf9c0
def Ayl:_I:=0x13a0dedb4def26ced70c2ffeec048e3e3421b9da
def Aym:_I:=0x5129f270b8e4695525ad13555ccb83a1680ce60
def Ayn:_I:=0xa0cb0036ffdf7a17d5c96f4ba644b903df780
def Ayo:_I:=0xf037828917859cd793403e318eb3edab4980
def Ayp:_I:=0x1e06f05122f0b39af26807c631d67db569300
def Ayq:_I:=0x9c24704f7bb399ff14b13fb15a4da297403e0
def Ayr:_I:=0x5afa02ad55d1993fb77677a075c9e0ca143a72
def Ays:_I:=0x118de343ed78ae9f61877e992c1fe1e8836efc
def Ayt:_I:=0x94e89b58b4d64246335fab523376befb122ee0
def Ayu:_I:=0x1b178b99ef3c9e0c9ae921258c3350274c8cd0
def Ayv:_I:=0x985d54f7f07312647b6e4785f94fb1062cc00
def Ayw:_I:=0x50de3b44be0fa4aa6a306a55be08c7d011fb1
def Ayx:_I:=0x4c2eaa7bf83989323db723c2fca7d88316600
def Ayy:_I:=0xd8a07265a9a0248662a1e8f351d20e18a9a80
def Ayz:_I:=0xf306626fe1ffb7e40b553235548f1ef8be80
def AyA:_I:=0xc461d6a658049eb7b04f72e5a2b51e4e37100
def AyB:_I:=0x4456e90075b93d71ad4100ecdbe1c48689a80
def AyC:_I:=0x5484ead5339da9cbef1a1b7ecae9918b4d280
def AyD:_I:=0xb8fc9442a54472c3d11d301aa612a70ca480
def AyE:_I:=0x17b1e4078023015b0146176abcb1885e3610
def AyF:_I:=0x1a93416cbbcca0f9b645d6e4c34c694b7ee00
def AyG:_I:=0xa4a8d8a0bde4daef7a5d34d2e4ad274a67a60
def AyH:_I:=0x23f3d075b153e46e1cc3b733d6e84849eb4620
def AyI:_I:=0xc10b92639294263d295c472528780a5b09c20
def AyJ:_I:=0xf7dd375e6ce5a46dd9618aceec2f66eb9e290
def AyK:_I:=0x3d50ab06a0ae79cb1861e5a86e769554cba3c
def AyL:_I:=0xdb7be204a4b827a4c9f218f9b61f28307f20
def AyM:_I:=0x19b7c58ab727e8d2117be4cbc9964a234e60e0
def AyN:_I:=0x4e123827bdd9ccff8a589fd8ad26d14ba01f0
def AyO:_I:=0xfc3c624a660347841d2b01649295a2e77f780
def AyP:_I:=0x2a85357ac61434c2bd3c8b079ee0a878cb00
def AyQ:_I:=0x6336d21e78d9d0710ee299bc72b6de6f2f00
def AyR:_I:=0x773c23ac1ad3006436932952af0c65e1d0780
def AyS:_I:=0x45d1ba9cd6b2b71915ba2c2dbf9aee004b0f16
def AyT:_I:=0xd78cc2e2d50b5a3fd73e42233b9364d3b3174
def AyU:_I:=0x72475973b474cda6fdc07d8686c057081fd0a0
def AyV:_I:=0x680c1bbeb07af3e67f3b56f97c775332b16180
def AyW:_I:=0x74ee5311a0b7911788667e54f4e9cf4c2e400
def AyX:_I:=0x3e0fc25285f430f9da6c990c3889b71cb47f3
def AyY:_I:=0x53417b0710b1a447fc709ccacf61ce3e352510
def AyZ:_I:=0x3ae223671eeb916ce75a1958c640ed4df3ac0
def Ay0:_I:=0x55d39b37ae15f409b6c9f99685c1580037690
def Ay1:_I:=0xaa14d5eb1850d30af4f22c1e7b82a1e32c0
def Ay2:_I:=0xb684f520836624e0428f3bb83f086547ee890
def Ay3:_I:=0x5df342ac8c18aec063d7605c3e8a839aa6b80
def Ay4:_I:=0x1918232c43ca70e40631756e178150c59b7f0
def Ay5:_I:=0xecf65a525c8d1817137019d1920dd26d99e5a
def Ay6:_I:=0x2db9028d34f2e4992da85b9ade1781fe5c4ac
def Ay7:_I:=0x43609d8e7c9a1b0af6346dfaa6e2cc4ae2940
def Ay8:_I:=0x183dae204d1104d5d8bc39a82c1948c3a9a860
def Ay9:_I:=0xbeb8ecce3a5d5dab746f450617c2c56c9de40
def Aza:_I:=0xa2686999ee0da00d81335686b5751ea447c40
def Azb:_I:=0x2600b69a8983fdf0a337255a77c6e2a02f7880
def Azc:_I:=0x18cdb4879e36741c43b8a66f1cadb79bcbc00
def Azd:_I:=0x4f0d6d23718c109f28a87b402ca0f0b7b614c
def Aze:_I:=0xd2a21765a799dc864a2ac19dd728bb0c1705
def Azf:_I:=0x78283fb45a1ebc0d99812a3921a848004d930
def Azg:_I:=0xd9d10ca953d0850d23e480ca96d0c45acf700
def Azh:_I:=0x830caf300e2b2c2528dec40eed9ee8edb9bb0
def Azi:_I:=0xc9d50b37ea68d4135c37c9ad99a74950fcf50
def Azj:_I:=0x77cfe1e356db285ec10e070fc5a0ad61295900
def Azk:_I:=0x1e18494b4b783b21b43e35c209dcadec627c80
def Azl:_I:=0x1c8f903ee994490977d374e768ee454e1c5b80
def Azm:_I:=0x66dc1a638c08f3fb4d35aaa93f53b643b7700
def Azn:_I:=0x22e25f8b50888b32d0b617fa1b43c986b2a70
def Azo:_I:=0x35b3253476cc380d8edd5f006fbaeaca49990
def Azp:_I:=0x666b4194038bf8a5ba8e602b0a83205344480
def Azq:_I:=0xd6f69dd0ad5acaf0be4ea48e8f95fee19ae70
def Azr:_I:=0x10ecaf43d32a7fb0c7b796632f8be45219a500
def Azs:_I:=0x77791b287f7d0d16cf52bab480fe651006bddc
def Azt:_I:=0xb10e74c5869dce4e1800d1e6a7c84f4f07240
def Azu:_I:=0xb658fa6edd1c70f13650a27b9144a84806500
def Azv:_I:=0x13058267eab0ccaf3d94cc43e3943cd8486be5
def Azw:_I:=0x9215d50999c8b35653d2ed8e81e31af7eec1c
def Azx:_I:=0x15e1b7a6e755553baa5b989e3026f57948700
def Azy:_I:=0x1f878c494cc068f083a5602c9252b45cefef00
def Azz:_I:=0x1639271d9b2841dc998379099b91a906908b6771
def AzA:_I:=0x31a5303a996144f190eebc0e6ab9ce2ba495b80
def AzB:_I:=0x3b5a8fd0194c8723dbe4c4187ae052e5b5ef749
def AzC:_I:=0x6ec17dfe77bbd5ecb386ccc39daadcd274044
def AzD:_I:=0x1858f8d6eef6c88e634dd2426afb2f295275a
def AzE:_I:=-0x1858f8d6eef6c88e634dd2426afb2f295275a
def AzF:_I:=0x220969453c4f8687a10b01fa3ed53721ee50
def AzG:_I:=0x7717ba68ebebb333ac7f395c30d29951a3c08
def AzH:_I:=0x15429abd630a1a615e9e4583cf70543c65800
def AzI:_I:=-0x54a84220d6c7fa00034df13620235d663827d
def AzJ:_I:=0x1b7ac364024043f5c670c157380cb3207177c84
def AzK:_I:=0x773b85fbc4240634dc6efe6dbf53e4643159300
def AzL:_I:=0xe91a438d775ccc36142445dc95c56bb4ef70d20
def AzM:_I:=0x69c4be71a8bbb510a452790062421296408a40
def AzN:_I:=0xacb418e79528993c67cc9bef6d61f186cc970
def AzO:_I:=0x84be798b065da2e3b92d22de5cf21e6f5229c0
def AzP:_I:=0x29bc3f5da59e3288a2be7211d19ff76fb69d3c0
def AzQ:_I:=0x71aa3d6ca28b4ed3af10c277de798f16948f280
def AzR:_I:=0x8e6a5848a47b157a70aea8a8f3ec0577deebdce
def AzS:_I:=0x231f71f150b726e1d129fac352e379ba8a79840
def AzT:_I:=0xcb1b3ee9e74b2cd78f4de17b0ea88d6ae618680
def AzU:_I:=0x169051f35a4f2d4f11e5df3b588d5342ce94000
def AzV:_I:=0xee8337fcaf1957f45d7f9bdebf34310592b400
def AzW:_I:=0x9aa01dc89d088d33127c5d02eecce0f2c03ba44
def AzX:_I:=0x3cc6c26e774638761e9010e916ef8c76852cccb
def AzY:_I:=0x7e976aeb3cdf2f8947b7b25d4a98e86a8d436f
def AzZ:_I:=0xbd87602ee9b043f35108d8f9ea070779cd40
def Az0:_I:=0x2ce50ab42a5318dcfcde6a9895160ecc6600
def Az1:_I:=0x5a18fa4645cadb46a2acadeefa74b2b7f860
def Az2:_I:=0x2cf8c3eba69c4340271a60c8092834143118
def Az3:_I:=0x27573447423f958bbcef95e91980e8e8b1920
def Az4:_I:=0x1d0606814a8e6ec98f62aaf31f9d318b5eb3230
def Az5:_I:=0x92dc22370773319771e56ad3b0cc75b0c00
def Az6:_I:=0x501246fc7ff7d7add31cca598d517399d3c9b
def Az7:_I:=0xf955bb04a8c7e3d4162ccd1f8d30fab4c0d8
def Az8:_I:=0x5ef3a5e143f8d2e672fe29b294368934178e
def Az9:_I:=0x27a100e242646465e7bbe2b33814710b4c9e0
def AAa:_I:=0x8c89644068a852287a326e711c9da2bf196b0
def AAb:_I:=0xa03f7ec68ac4fce9469336f22628bf92e0c0
def AAc:_I:=0x2267d8fca6de47383aa1be34b12526bb32fa5
def AAd:_I:=0x49cfe743256a53cb942edfb101bbb1adbce9
def AAe:_I:=0x317bebc5e28eb269b86d95ef329c7279ec00
def AAf:_I:=0x123ab190f0587659ff61ad210a8171566e40
def AAg:_I:=0x30130c6ec33b18ac61f8f6e23ea5d31276a0
def AAh:_I:=0x1cdaa71f40adef7df751a5b1c791ba5143e80
def AAi:_I:=0x7bf82dccaaa2c9e901e4b53475d654a586e0
def AAj:_I:=0x156ac07fe7ab4f8c54c930b93defa66c34ff0
def AAk:_I:=0x125b8446e0ee6632ee3cad5a76198eb6180
def AAl:_I:=0xee0a135d304cc80f1c48775c2d5ad701b60
def AAm:_I:=0xb731e41f23eefca8f05f0fa339c8b1f67ec0
def AAn:_I:=0xc31df0694b93962c34cd19a2e2848b18c540
def AAo:_I:=0x2a230dcb955ba1cd2775fdccb450052c7e8f0
def AAp:_I:=0x17a3c9d799a4f779ecda1d8cc92923bf7d50
def AAq:_I:=0x16d6537daa9b5a2693db652594a66a7240ee30
def AAr:_I:=0x223c7b35695a7376b00fde365281043426d430
def AAs:_I:=0x2e8f9ed5b4bceb9c7e9e535ea4b10ced7850
def AAt:_I:=0x1dc1426ba6099901e3890eeb85ab5ae036c0
def AAu:_I:=0x166b848423d4c1829745805683baa57cfddc5
def AAv:_I:=0x45d05315c8dbcf26e77d2f31cb5fa25b9228
def AAw:_I:=0x1a962434d59797364928721348383ae5a032
def AAx:_I:=0x2cde94231c9d8e7ec1d74cd3296791ccf740
def AAy:_I:=0x9a232842eb91e2e76d120c712e1713ea7dfb
def AAz:_I:=0x14aada5a7b1dc58aec0d1fe9e1c3ea11ed37
def AAA:_I:=0x15d4609c07d73ea3f731866dd46b16f52ff
def AAB:_I:=0xc39a1a7f7d6849cae4adef6e860804e7ad60d0
def AAC:_I:=0x1cfc72f3ded368e1ab1769502bee92e19287108
def AAD:_I:=0x1262cc1c2bacdeb22d260d76de8f425e5ac0
def AAE:_I:=0x92dc22370773319771e56ad3b0cc75b0c0
def AAF:_I:=0xc867b02196ce7c78afb7f2280880a7c13540
def AAG:_I:=0x233b3df4384e54a8a491c9ac85dc289fd8111
def AAH:_I:=0x6db514d91710458647326ebbf671b5fd9c88
def AAI:_I:=0x29c75d7798c9a479e0ad458c03c61368d72a
def AAJ:_I:=0x207a328e2f2ec8b5bc149fdd3e33dd89e27b
def AAK:_I:=0x142a9c7b53739427b9bc83437cefe367cc0107d0
def AAL:_I:=0x4c03de4f8b388410edc0b1e9a87f2095d775
def AAM:_I:=0x1672855a15298c6e7e6f354c4a8b07663300
def AAN:_I:=0xe0c81a62c4c425dd9947edb8b9b6df1d2a60
def AAO:_I:=0xd91095c4dcbcaf4987dfab8a63faa7818d40
def AAP:_I:=0x490cd8ea20227d630fb460f3435a86a5e39e0
def AAQ:_I:=0x4357900e3f7ca54b7b4d9fe4dfa116329900
def AAR:_I:=0x329076f44cd45bc2fc27308f3ec66c9bcb120
def AAS:_I:=0xce244977bd18fc689a2ae8544d68a45a1cc0
def AAT:_I:=0x81ab51e95bec22ccaa8af583cde99e694540
def AAU:_I:=0x8ec88eca945ca5d26d9ad8c2b750a150cc100
def AAV:_I:=0x2975549d3d980dff240c5138687110029d4220
def AAW:_I:=0x11f5377b44213d2531f29109d53c05eb5c00
def AAX:_I:=0xe1a82bc9b8f14798c7d850e14436161636b450
def AAY:_I:=0x162465a2bd0165b773c866188b506e3f0c128d60
def AAZ:_I:=0x288ec57c0abe43ee8682bb3b5e9f036618b30
def AA0:_I:=0x4f36c1bbb2c2e3b90e5b1741a15caaad0cfac
def AA1:_I:=0x7d6c1ef67bd2b3738db9719b57241d99605a0
def AA2:_I:=0x4eb356dc639175b0446e295e10065b2355ea0
def AA3:_I:=0xcf0a0266eb1bf8e3cf7c09c3fd6b89a75c6780
def AA4:_I:=0x7bac1ac80a2db8f06b888a26192e8f3787020
def AA5:_I:=0x4911c737ff34c7fbda435e7f205f0ff7d6640
def AA6:_I:=0xa142973ecd5531ce50187fcbe6ee0a128b80
def AA7:_I:=0x11de20759e2bc0051596eaa6af307b1e6fe0
def AA8:_I:=0x3672d41c5704b161b88437ad890e6d541f603
def AA9:_I:=0xc044ef9cebce3693c64fe4412da38b0340c10
def ABa:_I:=0x5abd0ad5a58acddd427c071066b9d063e910
def ABb:_I:=0xbf2140a984181dd0a6301b5226eadd55d0a60
def ABc:_I:=-0x6b44c271ffc91f777df542f9fc77572d4798
def ABd:_I:=0x468cb4ef0ab330010de055c57e383157035b0
def ABe:_I:=0x6cf7fa0c20ec5a0f44789600d244ab3aeac0
def ABf:_I:=0x4091335bbd94b85f43f482c11d1ad82da99e
def ABg:_I:=0xa98c377e0c5ef71556c24e0b370cd370ac18
def ABh:_I:=0x323136dbbd484d75f41fdfca48dbcabdd261
def ABi:_I:=0x4c30b9a7b65a8fb610615331b3d125e7cac58
def ABj:_I:=0x2e58ef4cbe8021400110fe2e71da439541300
def ABk:_I:=0x2b391b4dc94eb64438d8fc8144a334cdc1c0
def ABl:_I:=0x42a2fbb2469511e18f71b02b7a92d4dc799d20
def ABm:_I:=0x6fd26ee9dd2ae81e4a5947fc7a42d3e27bde0
def ABn:_I:=0x147effe64c39b06abc516b58172b100aa58160
def ABo:_I:=0x10aa0671e94763ccfb91a06282ad23d5c4580
def ABp:_I:=0x1497effd87a0028569f5b88cd44692f224640
def ABq:_I:=0x15c87ee624b3b09312f0c6e0e46f7939c7c7a0
def ABr:_I:=-0x24ad282154a1f158db1108c84bf7dcdd996b8
def ABs:_I:=0x233af57d77e7d0e9456d5bc37313a32d8d0820
def ABt:_I:=0x2541f66f70e76652658758ef56f3b6c7e8bc0
def ABu:_I:=0x1613873503a4bb46382d034b708a1e9eabe06
def ABv:_I:=0x945424f38f182274ce6db112cada7da1d926b
def ABw:_I:=0x11294c2b21a8b89a364ae5eda252adca5066d
def ABx:_I:=0x39f8698fcda43c0297136054c696448777138
def ABy:_I:=0x6be2040cabf0564947a380ef9c2783923de27
def ABz:_I:=0x2f3d60cebaf7c31897ac540d67d32292bbd0
def ABA:_I:=0xbee72fff6d3cb46bf70ff331d94887df73580
def ABB:_I:=0x93e880ec4f20d513a146a1ff5bb837a378e60
def ABC:_I:=0xbd387b50f88b9a66a819003c19be725aa0e0
def ABD:_I:=0x7563eceecb76c4fba18ef80622ccfc28a8ad8
def ABE:_I:=0x2dc82b4fe359557b36f580ba161c63ab2c2e0
def ABF:_I:=0x440a7c9b9fcc0db69b6288fdcd0e283ee76c0
def ABG:_I:=0x1f2b275e0e9325b1eb47c12ebbf4691650640
def ABH:_I:=-0x7c417182300f61c6cc4381f7d880695824ca0
def ABI:_I:=0x186cd67c1dbc78e3ce2ffc62d39d6ecfaaef6
def ABJ:_I:=0x5e7ac19d75ef86312f58a81acfa6452577a
def ABK:_I:=0x1f100601e070f921c18dcf42b0fc5760c1b40
def ABL:_I:=0xd7adefe5f571a9df89884e817bc8a0816aa0
def ABM:_I:=0xc5c87fca47f15b7012f8e8d0d034b8691780
def ABN:_I:=0x397917ca77ad706ef515dde883c652d603ffe0
def ABO:_I:=0x10f702dea7f45696c85689bc3828ece24e518
def ABP:_I:=-0x193d5aeda598bc1c1da31ed168948cfb986
def ABQ:_I:=0xd1d116d161531d93efa874db32af84d90860
def ABR:_I:=0x8ba8bacb9f2b3ad6a562d7158a1992894ca0
def ABS:_I:=0xd9fce13a5d43c8dafeff678c7be65074b300
def ABT:_I:=-0x30978c34bff1f9d3acca4f6171ff2fcad546
def ABU:_I:=0x1e7aa06514c5b07959525bfddcab33e5e4360
def ABV:_I:=0xa64c9d5dcb7052fb67d876c7a8ffb2ffd5a0
def ABW:_I:=0x25672d026167a8867acd0d6d8ff798875da0f
def ABX:_I:=0x100310c523a38e82c7a9ff40b4c9816149aa08
def ABY:_I:=0x61901bb8bd856d2e1108fe0b5472ea6aa500a
def ABZ:_I:=0x13009357e6ac8e057a02a66d37f896bae9f0970
def AB0:_I:=0x2600f7f74c13b9ac0287d66b07bcdb93326d00
def AB1:_I:=0x63e3811c6fb18134d948c75869b2c7d1a0450
def AB2:_I:=0x40c42312202c19b32978b96e79ab9180cf9f0
def AB3:_I:=0x6044836470a67ff553b4772c339a0f7b391760
def AB4:_I:=-0x8239392a9ab7780623a4c20053bc31f65e8a70
def AB5:_I:=0x5710a1fc5e56569e982746c687d47839247634
def AB6:_I:=0x597b48ffb694f6e393abadbfe9042127364b0
def AB7:_I:=0xa4a7a42e8fdd9ae802c180c6e35e59526fe40
def AB8:_I:=0x4bd78a6c085d4056eff029aed59eef865b10b
def AB9:_I:=0x16d5d91b0322788514efdbab775b910f2b8c0
private abbrev _L:=List FQ.C
@[reducible] def ACa:_L:=[⟨[AfY,AfZ],[1,1]⟩]
theorem ACb:FQ.allOk 1 ACa=true:=by decide +kernel
@[reducible] def ACc:_L:=[⟨[Af3,Bs,Hz,Kw,Af4],[1,-4,4,4,4]⟩,⟨[Af7,Bs,Hz,Kw,Af4],[1,-4,4,4,4]⟩,⟨[An,IB,Fv,Ahw,Ahx,Ahy],[4,8,-4,1,4,8]⟩,⟨[AhK,Bs,Hz,Kw,Aa2],[1,-4,4,4,4]⟩,⟨[AJ,Ao,M6,AhT,AhU,QA],[1,2,2,-1,1,3]⟩]
theorem ACd:FQ.allOk 5 ACc=true:=by decide +kernel
@[reducible] def ACe:_L:=[⟨[AJ,IB,BM,RS,Bs,C5,AbS],[10,12,-6,1,-6,2,10]⟩,⟨[AJ,IB,BM,RT,AbP,Bs,C5],[10,12,-6,1,10,-6,2]⟩,⟨[AJ,Gb,BM,RU,PR,Bs,C5],[10,12,-6,1,10,-6,2]⟩]
theorem ACf:FQ.allOk 6 ACe=true:=by decide +kernel
@[reducible] def ACg:_L:=[⟨[AJ,Ao,Bg,Aw,AdX,AhG,AaV,AhH,QD],[80,242,82,10,40,-10,1,80,2]⟩]
theorem ACh:FQ.allOk 8 ACg=true:=by decide +kernel
@[reducible] def ACi:_L:=[⟨[AJ,Ao,Av,Aw,M2,Agw,Agx,Agy,Agz,Aci],[16,16,4,4,12,8,2,-6,1,10]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Wo,Mj,Lz,Agz,Aci],[8,16,8,4,4,12,2,-6,1,10]⟩,⟨[An,Ao,Dx,Wo,FU,Fx,Ag5,Cg,Ky,Bo],[56,8,8,8,24,-4,-1,4,20,24]⟩,⟨[AJ,Ao,Bg,Aw,Er,SV,Ag6,Ag7,Ag8,KK],[60,102,102,30,20,40,-10,1,80,2]⟩,⟨[AJ,Ao,AhV,CO,Fw,Li,FZ,GM,Kk,QF],[62,42,42,25,50,-10,15,1,5,2]⟩]
theorem ACj:FQ.allOk 9 ACi=true:=by decide +kernel
@[reducible] def ACk:_L:=[⟨[An,Ao,Dx,AgA,IE,AgB,AgC,AgD,AW,Ky,QE],[60,8,8,4,8,24,-4,-1,12,20,24]⟩]
theorem ACl:FQ.allOk 10 ACk=true:=by decide +kernel
@[reducible] def ACm:_L:=[⟨[AfX,AA,An,Aq,AB,Ap,Ay,Ad,Ak,Aa,Ar,As,At],[1,AhX,Alb,AhY,Aim,Aif,Aji,Aji,AiW,-0xdc1034e9546c,AhZ,Ah0,Ah1]⟩,⟨[AfX,AA,An,AB,Ap,Ay,Ad,Ak,Aa,Ar,As,IC,ND],[1,AhX,Alb,Aim,Aif,Aji,Aji,AiW,-0xdc1034e9546c,AhZ,Ah0,AhY,Ah1]⟩,⟨[AfX,AA,Jy,An,Ao,Af,Aq,AB,A2,Rj,Jz,IP,AK,A5,N3,Agi],[1,AhX,AhZ,Alb,AjH,AjH,AhY,Aim,Ajf,Aol,Ah0,Ah1,Aom,AjG,AkH,0x9fb6e8d01200]⟩,⟨[AfX,AA,Jy,AP,An,Aq,AB,A2,Rj,Jz,IP,AK,A5,N3,BT],[1,AhX,AhZ,AiW,Amp,AhY,Aim,Ajf,Amq,Ah0,Ah1,AkI,AjG,Aji,AiW]⟩,⟨[AfX,AA,Jy,Ao,Af,Aq,AB,Ae,Rj,Jz,IP,AK,AN,N3,Ci,AL],[1,AhX,AhZ,0xde54b8d61290,0xde54b8d61290,AhY,Aim,18956448565360,-55751429182207,Ah0,Ah1,305216722264016,Ajl,632041056162000,Aif,469954470747312]⟩,⟨[AfX,AA,Jy,AP,An,Aq,AB,Rj,Jz,IP,AK,AN,N3,Ci,BT],[1,AhX,AhZ,AiW,Amp,AhY,Aim,Amq,Ah0,Ah1,AkI,Ajl,Aji,Aif,AiW]⟩,⟨[AfX,AA,Jy,AP,An,Aq,AB,Ai,AM,Rj,Jz,IP,AK,N3,LR],[1,AhX,AhZ,AiW,Alb,AhY,Aim,0x70ef7094a340,AiW,Amq,Ah0,Ah1,0x42f38e5750f40,Aji,Aif]⟩,⟨[AfX,AA,Jy,IM,Az,An,Ao,Af,AB,AO,A2,Ae,Am,Rj,IC,ND],[1,AhX,AhZ,Ah0,299781627098432,926387588094848,AjH,AjH,Aim,Ajl,Aif,Aom,475389565912896,0x5d00fd86e135,AhY,Ah1]⟩,⟨[AfX,AA,Jy,IM,Az,An,A3,Aq,AB,A2,Ai,Ae,Am,Zh,Agj],[1,AhX,AhZ,Ah0,335109698204352,0x3ba8854a5e200,AiW,AhY,Aim,Aif,Ajl,986107202931712,Aji,0x5d00fd86e135,Ah1]⟩]
theorem ACn:FQ.allOk 15 ACm=true:=by decide +kernel
@[reducible] def ACo:_L:=[⟨[AfX,AA,Jy,IM,Az,Av,Ag,Aq,CH,A2,Ad,Ak,Hd,IP,A5,DD],[1,AhX,AhZ,Ah0,An7,Ajj,AiA,AhY,AiA,97173667671008,AjU,Aj8,Ai5,Ah1,61324772679680,AiL]⟩,⟨[AfX,AA,Jy,IM,Az,Aq,CH,Ap,Ay,Ad,Ak,Hd,IP,AK,DC,DB],[1,AhX,AhZ,Ah0,AjV,AhY,AjV,Aif,Ako,314843980024704,AiW,Ai5,Ah1,AjV,AkG,AkG]⟩,⟨[AfX,AA,Jy,IM,Ag,Aq,A2,Ad,Ak,Hd,IP,A5,B0,CA],[1,AhX,AhZ,Ah0,AiA,AhY,60802859430528,An8,Aoc,Ai5,Ah1,24953964439200,0x633cb750ec20,AiL]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Aq,Ap,Ay,Ad,Ak,Hd,IP,C0,CI],[1,AhX,AhZ,Ah0,654674548328640,436449698885760,AhY,Aif,AjU,Ako,Aj8,Ai5,Ah1,AiL,AiA]⟩,⟨[AfX,AA,Jy,IM,Az,Aq,Ap,AQ,Ay,Ad,Ak,Hd,IP,B9,CI],[1,AhX,AhZ,Ah0,363708082404800,AhY,Aif,AjV,AjU,Ako,Akn,Ai5,Ah1,AiL,AiA]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ax,Aq,Ap,Ad,Ak,Hd,IP,CC,CI],[1,AhX,AhZ,Ah0,0xfdc633784ac0,339830568303936,48309565290912,AhY,Aif,Ajf,Aj8,Ai5,Ah1,AiL,AiA]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,CH,Ap,Ay,Ae,Ad,Ak,Hd,IP,DB],[1,AhX,AhZ,Ah0,0xe78dabbcd1a0,36370808240480,AhY,AiA,Aif,23877514100864,AiA,0xbb1c9c45df60,Akn,Ai5,Ah1,AiL]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ag,Ax,Aq,A2,Ak,Hd,IP,A5,CC,CZ],[1,AhX,AhZ,Ah0,0x97f2d60e9cb8,61357396519712,AiA,An8,AhY,Ajf,Aj8,Ai5,Ah1,AjG,5455621236072,Aml]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ag,Aq,CH,AQ,A2,Ak,Hd,IP,A5,DD],[1,AhX,AhZ,Ah0,An7,24986588279232,AiA,AhY,AiA,AjU,Ajf,Aj8,Ai5,Ah1,AjG,AiL]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ay,Ad,Ak,Hd,IP,Dd,C2,CI],[1,AhX,AhZ,Ah0,0xc1bfaf0bb4a0,0x7169f6135700,AhY,Aif,AjU,Ako,Akn,Ai5,Ah1,0xf1f31e0720,519582974864,51958297486400]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,Ap,Ay,Ad,Hd,IP,Es,Cz,CI],[1,AhX,AhZ,Ah0,31731048446544,38119151365216,716351034639664,AhY,Aif,876290261583840,631937929044752,-0x93674772361b,Ah1,0xd1d6000f720,AiL,567513115959008]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,Ap,Ay,Ad,Hd,IP,Es,Cz,A6],[1,AhX,AhZ,Ah0,31731048446544,38119151365216,716351034639664,AhY,Aif,876290261583840,631937929044752,-0x93674772361b,Ah1,0xd1d6000f720,AiL,567513115959008]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ax,Aq,A2,Ad,Ak,Hd,IP,CC,CI],[1,AhX,AhZ,Ah0,0xdd2b7ad17ee0,0xf3dd87012580,84158460282240,AhY,Aif,AjG,Aj8,Ai5,Ah1,AiL,AiA]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Aq,A2,Ad,Ak,Hd,IP,A5,B0,CZ],[1,AhX,AhZ,Ah0,327337274164320,AiA,AhY,60802859430528,An8,Aoc,Ai5,Ah1,24953964439200,0x633cb750ec20,AiL]⟩,⟨[AfX,AA,Jy,IM,Az,Aq,Ap,Ay,Ad,Ak,Hd,IP,D7,B9],[1,AhX,AhZ,Ah0,Ajj,AhY,Aif,AjU,Ako,Akn,Ai5,Ah1,AiA,AiL]⟩,⟨[AfX,AA,Jy,IM,An,Ag,Aq,Ap,Ad,Ak,Hd,IP,Dd,A6,A9,AE],[1,AhX,AhZ,Ah0,969518528353344,678552062429504,AhY,Aif,Ajf,0x6b4168cc3580,Ai5,Ah1,AiL,Ajj,302905222974272,630242497138592]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ax,Aq,Ap,Ad,Ak,Hd,IP,C0,CI],[1,AhX,AhZ,Ah0,606364983037728,339830568303936,48309565290912,AhY,Aif,Ajf,Aj8,Ai5,Ah1,AiL,AiA]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Aq,CH,A2,Ae,Ad,Ak,Hd,IP,A5,DD],[1,AhX,AhZ,Ah0,Amn,Ajj,AhY,AiA,97173667671008,AiA,AjU,Aj8,Ai5,Ah1,61324772679680,AiL]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ay,Ad,Ak,Hd,IP,B9,CI],[1,AhX,AhZ,Ah0,Ajj,AjV,AhY,Aif,AjU,Ako,Akn,Ai5,Ah1,AiL,AiA]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,CH,Ap,Ay,Ad,Ak,Hd,IP,DB],[1,AhX,AhZ,Ah0,0xa5653186dee0,AiA,36370808240480,AhY,AiA,Aif,23877514100864,0xbb1c9c45df60,Akn,Ai5,Ah1,AiL]⟩,⟨[AfX,AA,Jy,An,Aq,AM,Ae,Rj,Jz,IP,AK,AW,BD,BF,N3,GU],[1,AhX,AhZ,758054900292224,AhY,0x4097817bf7c00,Aoc,78104052212837,Ah0,Ah1,820358251790144,894208942449472,AiA,Aim,AjU,22344398193440]⟩]
theorem ACp:FQ.allOk 16 ACo=true:=by decide +kernel
@[reducible] def ACq:_L:=[⟨[Af0,AA,An,Av,Bn,AB,Ay,Ad,Ak,MD,Aa,Aq,Ar,As],[1,Aie,Awa,0x225545852a97089a27bbc635943ebd983d20e0,Aip,Ah4,AiS,AiS,Ajk,Ah4,-0x2049be90a0702e0307f0e6e73f818d0eb9da30,Aig,Aih,Aii]⟩,⟨[AfU,AA,An,Bn,AB,Aq,AQ,Ay,Ad,Ak,MD,Aa,Ar,As],[1,Aiy,0x6dd81f7d2a5edda1be31bc7e5a6f088d61c00,AiU,Aid,Ajp,0x2a42756a99ced4e5f78d0dbf6574c8c5a6940,Aqe,Ayk,Ajh,Aid,-0x2a02545f2993a010c9030490ccb8b9144ddfc,AiD,AiE]⟩,⟨[AfU,AA,Jy,AP,Bn,AB,Ok,AM,Ae,Am,MD,OE,Ahc,P6,PT],[1,Aiy,AiD,AqB,AiU,Aid,0x18bb7375fe319e1b98ee6269cd7c3303c53c0,Ajh,AqC,0x149f937470799943acd3c7ff9441daf9898680,Aid,0x4029509591b135e14c90e12b32eb220aa2bb0,AiE,0xea6c8724bdf87050bf0f0decee62118de550,0xe51443294531de05f4c4e5d1097b6e6f32380]⟩,⟨[AfU,AA,Jy,AP,An,Bn,Af,AB,Ok,Ae,Am,MD,Ahc,P6,Ahd],[3,Aix,Aiu,0x24df15819a654c2ea825958507fcc4790a00,Azk,Ak5,Ajh,Ah8,AjR,AnH,AqD,Ah8,Aiv,AjA,0x14acbf61c12e3b1f6e1ef724d1a4d34c82870]⟩,⟨[AfU,AA,Jy,An,Bn,Af,AB,Ok,MD,Ahc,AK,P6,N3,Ahe,Agi],[3,Aix,Aiu,0x17cf66ba9452112e2e1300acfaef6f4ca00f80,Ak5,Ajh,Ah8,AjR,Ah8,Aiv,AnH,AjA,Azl,0x43da7b010220ac079de171ce823f545b010b0,Azm]⟩,⟨[AfU,AA,Jy,Az,An,Bn,Af,AB,Ok,MD,Ahc,P6,N3,Ahe,AL],[1,Aiy,AiD,0x39a38c0b14a33a89d27db8a1ac1cea0f1f20,0x3335a0ca01c5fc52dd47301585419029a2240,0x60237befb3a68baba26533f384fc8eb6200,0x370845f2774eada643c2b0deba6ba9c2cdaa0,Aid,Aj2,Aid,AiE,AjL,0x9bed3a1039b663db1c3a4b06f50deaec33da0,0x20170eb8ce08da96f7aeeb0accb7344c36c98,0x71aac4a59fe78ef524ad3d478f9922268d460]⟩,⟨[AfU,AA,Jy,AP,An,Bn,AB,Ok,MD,Ahc,AK,P6,N3,Ahe,BT],[1,Aiy,AiD,Ajh,AqB,AiU,Aid,Aj2,Aid,AiE,AqC,AjL,Akj,0x1254fd3c30352f2d66be3ed31e1c49db835f0,Ajh]⟩,⟨[Af1,AA,An,AB,AQ,Ay,Ad,Ak,MD,Aa,Aq,Ar,As],[1,Ain,AzZ,Ah3,Az0,Az1,0x86fe04fa701df4239f8b18878f8ac1845e60,Ak6,Ah3,-0x422b6500f72a502dade6ab2a76428c4f6e18,Aij,Aik,Ail]⟩]
theorem ACr:WidePrice73.allOkay73 14 ACq=true:=by decide +kernel
@[reducible] def ACs:_L:=[⟨[AfU,AA,Jy,Az,Av,Ag,Bn,CG,Ok,Ad,Ak,MD,AfV,AfW,P6,B4],[1,Aiy,AiD,0x7c0486a61710448d529b402b8f64960afac00,0x89ab6daeab36ebbf5ba5c948518264224ae80,Aiz,AiU,Aiz,0x146b89bdbe43277f79d3c54deb7aa2df49e80,Ayp,Al8,Aid,Ajq,AiE,0xa56deba0bf11068ecd653c2ece490f463010,Ai9]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Ax,Bn,CG,Ad,Ak,AR,MD,AfV,AfW,Cc],[3,AiO,Air,Ais,ApE,Aj1,AlT,Ajo,Akh,Ai8,Awm,ApF,Ah2,AkT,Ait,Ajn]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Ax,Bn,CG,Ad,Ak,AR,MD,AfV,AfW,Ca],[3,AiO,Air,Ais,ApE,Aj1,AlT,Ajo,AiC,Ai8,Awm,0x42828372195f674002488268d2d81a665d2050,Ah2,AkT,Ait,Ann]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,Ax,CG,Ad,Ak,AR,MD,Af2,AfW,Ca],[3,Ai4,AiZ,Ai0,AAi,AqV,AnR,Ai3,Aj6,AAj,0xb717cfde9478caaaab2898b642fe57bee210,Aiw,Ak7,Ai1,0xcd1e12e9a7628b68086a83c54f90515fd8]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Bn,CG,Ay,Ad,Ak,MD,AfV,AfW,CY,B3],[1,Aie,Aig,Aih,Akh,0x85df3c4dbf032e5c009c794f42b32cd22a220,Aip,Akh,Awj,0x3b3c728f40befda5e5661646b28d73719b0800,Ajk,Ah4,AiT,Aii,Ajn,Ajn]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ax,Bn,Ad,Ak,MD,AfV,AfW,B7,BK],[1,Aie,Aig,Aih,0x6ab433e9fc8c63202db36da7ef1fdef17d9570,Awb,ApB,Aip,AiB,Aky,Ah4,AiT,Aii,Ajg,AiC]⟩,⟨[AfU,AA,Jy,Az,Av,Bn,CG,Aq,Ay,Ad,Ak,MD,AfV,AfW,CY,B3],[1,Aiy,AiD,AjK,0x3115e8eee3e2287efc12524dc683afd14ea80,AiU,AjK,Ajp,0x4175f23772ac34e7e56fd0f7363c5f6f67b00,0x532d732a9a89f58e5ef3b58fb86f504c66f00,Ajh,Aid,Ajq,AiE,Aja,Aja]⟩,⟨[AfU,AA,Jy,Az,Ag,Ax,Bn,CG,Ok,Ad,Ak,AR,MD,AfV,AfW,Ca],[3,Aix,Aiu,Aqo,Ajd,Al9,Ai2,Aiz,Aje,AjA,Ay2,0x71813a0e0d954e4c7d606909b18cb3059e9f0,Ah8,AjF,Aiv,AkB]⟩,⟨[AfU,AA,Jy,Az,Av,Ax,Bn,Ok,Ad,Ak,MD,AfV,AfW,B7,BK],[1,Aiy,AiD,0x865b6560230154f63f7193ee7c4926ff5dc10,0x8ca1aa2f9b3b4beabbce8c35a918952e11aa0,Ay4,AiU,Ajp,AjL,Al8,Aid,Ajq,AiE,Ai9,Aiz]⟩,⟨[AfU,AA,Jy,Az,Av,Bn,Aq,AQ,Ad,Ak,MD,AfV,AfW,B6,BK],[1,Aiy,AiD,Ajr,0x367dfa8410acf630fcb213b8991313d5e3f80,AiU,Ajp,Aj2,Aj2,Amb,Aid,Ajq,AiE,Ai9,Aiz]⟩,⟨[Af1,AA,Pc,WJ,Az,Av,Ag,Ax,CG,Ad,Ak,MD,Af2,AfW,Cc],[3,Ai4,AiZ,Ai0,0xf2f697c23accc9032a6c04bd0ff792f67570,0xedfcd3eb2053fe34510e9f1134427ca1dd20,AqV,AnR,AqW,Aj6,AAh,Aiw,Ak7,Ai1,Amj]⟩,⟨[Af0,AA,Jx,Ng,Az,Bn,CG,AQ,Ay,Ad,Ak,MD,AfV,AfW,CY,B3],[1,Aie,Aig,Aih,Akh,Aip,Akh,Awd,ApC,Awe,Ajk,Ah4,AiT,Aii,Ajn,Ajn]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ag,Ax,Bn,CG,Ad,Ak,MD,AfV,AfW,Cc],[3,AiO,Air,Ais,0x636664db591b10e317b154a27cb98116178af0,0x5116636395712317352d079065891f36854320,Aj1,AlT,Ajo,Akh,Ai8,Awf,Ah2,AkT,Ait,Ajn]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ag,Ax,Bn,CG,Ad,Ak,MD,AfV,AfW,Ca],[3,AiO,Air,Ais,0x7d5db69ba7c1e6977f6353431ccd0be13209b0,0x850506e432bece80049104d1a5b034ccba40a0,Aj1,AlT,Ajo,AiC,Ai8,Awg,Ah2,AkT,Ait,Ann]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ag,Ax,Bn,CG,Ad,Ak,MD,AfV,AfW,B3],[1,Aie,Aig,Aih,Ano,0x1b0776768725b65d11b9ad3021d85fbcd71660,AiC,ApB,Aip,AiC,AiB,Akz,Ah4,AiT,Aii,Ajg]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,Ad,Ak,AR,MD,AfV,AfW,Cw,Cb,BK],[5,Anq,Anr,Ans,0x7028a18d6d3e87fe3357c602d1f82850113448,Anv,Ant,Anv,0x12b49934298f5651018d121a0e1ac6257a8ca80,0x231d81f7ef8dbcc72ab1b2af8c8481da389980,AiC,ApJ,Anu,Ajn,0x7ca32201798734fb8b565fcfcd2a9a354bfa,AjJ]⟩,⟨[AfU,AA,Jy,Az,Av,Ax,Bn,Aq,Ad,Ak,MD,AfV,AfW,Cx,BK],[1,Aiy,AiD,0x40b64c1da1ed891fa99d80cb30f9fd07c8080,Ayn,Ayo,AiU,Ajp,Aj2,Al8,Aid,Ajq,AiE,Ai9,Aiz]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Ax,Bn,CG,Aq,Ad,Ak,MD,AfV,AfW,Cc],[3,Aix,Aiu,0x8420a105da407918538ae24bcb3bac11dab80,Ayy,Ajd,AnE,Ai2,AjK,Aje,AjR,Ama,Ah8,AjF,Aiv,Aja]⟩,⟨[AfU,AA,Jy,Az,An,Ag,Ax,Bn,CG,Ok,Ak,MD,AfV,AfW,P6,Ca],[3,Aix,Aiu,0x103834bf8660691601df444077ae2c0dbff00,Ayz,AyB,AyA,Ai2,Aiz,AjR,AnD,Ah8,AjF,Aiv,AjA,AkB]⟩,⟨[Af1,AA,Pc,WJ,Az,Av,Ag,CG,AQ,Ad,Ak,MD,Af2,AfW,B3],[1,Ain,Aij,Aik,Akm,0x4f5446a3b57154bc1b04dfb066c0d435f460,AkE,Ai3,0x19d821ee48e9baefcb93786269734eba6eb0,AiV,AqY,Ah3,AjB,Ail,Ajs]⟩,⟨[AfX,AA,Jy,Ao,Af,Aq,AB,A2,Rj,Jz,IP,AK,A5,N3,AL,Agi],[3,AiX,AiH,Amp,Amp,AiJ,AjX,Amm,-0x93ce834cf6e1,AiI,AiK,0x3b976e99c5a80,Alh,Alp,0x4ce8a7ab83cc0,75825794261440]⟩,⟨[AfX,AA,Jy,Av,Ao,Af,Aq,AB,A2,Ae,Rj,Jz,IP,A5,AL,Ur],[1,AhX,AhZ,0x427b21681dcc0,455135811710336,455135811710336,AhY,Aim,Ajf,AkH,-0x629bda04b9bb,Ah0,Ah1,AjG,0x3ea4253eced80,842721408216000]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ax,Bn,Ad,Ak,MD,AfV,AfW,Cx,BK],[1,Aie,Aig,Aih,0x3047bbf94b95024a4462f0be86f3e6a881f840,Awb,ApB,Aip,AiB,Aky,Ah4,AiT,Aii,Ajg,AiC]⟩,⟨[Af0,AA,Jx,Ng,Ax,Bn,Ad,Ak,MD,AfV,AfW,FG,Cy,AK,B7,BK],[4855,0x1b1aac2669635c12b234d0d600e9f9c293428d70e,0x5babc238808bb717555e68010d8c9db695ba2183,0xaf24a18c510491888438aad0e340734ccca66bc,0x6178381e6c78345169e5ffa38dd06aec07c01ae90,0x1ee2c9201d9680d0e33fb8226ad86dd4cf2ff52e0,0x2acd00826e75a8deaaf65b1397110f37c3670ced0,0x3fb80240fb2ee24f821c7df57ccb82a249cca0380,0x313e898a35296649a2a810659f950fb82ebf6120,0xd514af74e107c9b566bf65a8331eeeeb255ecc7e,0x18658cdbb87c53df85bf0bb4cf6dde3588961d06,0x10ac281c8f75ef7d072409223d5cfad5bb9f5980,Awh,0x16d5bdbfbd5afa49819bc9602eb04e9fa5273e700,0x6b3000ccd291e7e69a6e4c79aa02d69874796c0,0x24c01e5fc86c0acf33fab0d3a07db64b66fff9060]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,Ay,Ad,Ak,MD,AfV,AfW,FG,DA,BK],[43,0x3d746be85c937489ef982e3018d9ed51305caf6,0xcfd9b2e214bf49d10945d690708e80024675c7,0x18d1c7b198d90c3d516e96a6977a21bd5f120c,0x3dc9565c55aa74a6a99777f39a1cea1793faa10,0xd3ab3e94e6a285ed3a730997fbb0e3935b0c350,0x460779e0bae30855f51f43bed2ef69f8defe960,Awi,0xb2c9e564d3dca30f5998960c95d94eced992290,0x4f1f71d3123332e23c11643cceee8da1627a980,0x6fa779215233ca21577d607f7d20d4cfbebaa0,0x1ff63940b478250ba187b780b6ff50ca096dfa6,0x3750de5a968919b533ade62128851aff34bd8e,0x33eea3809d4dab68cf63fd414027159634fd80,0x37d3bc90a919e510abbeb03fbe906a67df5d50,0x656e1757333bb2c8b50f4aa3714c56295f7f1e0]⟩,⟨[Af0,AA,Jx,Ng,Ax,Bn,Ad,Ak,MD,AfV,AfW,FG,Cy,AK,Cd,BK],[7125,0x27c6e9a86bbbffdf53914468336f19e84b536ed0a,0x8688535766f6b24440e8ab165f8cfa6f9cb8d639,0x10108694230c4cb0869752c3f79454657a94ddf4,0x6f3c951619a6878a16a697607cf2bc9c798de34b0,0x2d53ad18753e28594f9c426e17ecaee4bc0e396a0,0x3ed00c9c9d5c42b3a9f5461f1f58d687e22054170,0x56444ea7ff21d4eff0af9b7e7eeed25cf17bc1a80,0x4844d707bae755c89a9ae52e0d8663ca473dc560,0x1227e3219fd621d97422efa43a861244efad8c75a,0x23cdb6fd60bcc920bfcc70e2110a6eb4dbb1da72,0xd5c2853f695fb56322bc2d7bbbf757e4c9d9a00,Awl,0x23b5f446b86a1511f1e54c8913286d335b5a63000,0x359800666948f3f34d37263cd5016b4c3a3cb60,0x259ba6d9fe3b9b4d9f9451c46c753f880e26dbe20]⟩,⟨[Af0,AA,Jx,Ng,Ax,Bn,Ad,Ak,MD,AfV,AfW,FG,Cy,AK,Cb,BK],[7855,0x2bda36f410035c04f0570896169204ab1ec3ff77e,0x9450f2c917b0380ba697f368c9fddebd288eb19b,0x11b5e113c658d52cf6d4195068f938371b59ec9c,0x7ab5bd77b979c459181c3c2dc5daaeadef40db610,0x31f88b455c6d4e6fc16690bc8fddc4f1c00d869e0,0x453f8c8e7ad266a39435353ba443f0488e6730550,0x62b82d77b760cd876012f7543209b74c2c5b06880,0x4fac5d579154e8b90c2ca6c9db2bf65e31cbea20,0x1414a3db5b6bf95f86e4b66a7347d5b3bb58f266e,0x2778cc6ed3be57b76ab6cf724fde0cd286c60d36,0xf3ef5abb389cd6d18d7a03f2d04fc80e1b14c80,0x13bd2e85612f18e14921a50e1db572f2830f30d0,0x20243566c753a25778e37d8365092d57a56448e00,0x1acc003334a479f9a69b931e6a80b5a61d1e5b0,0x283ea7e75b3964de9999ea73458804209c2e24f60]⟩,⟨[Af0,AA,Jx,Ng,Ag,Bn,Bd,Ak,MD,AfV,AfW,FG,Cy,Bo,Bq,AE],[201,0x11f43ec7fa4d4fd07bf3878a54a7da8ab238d872,0x3cb9467e54336b84e2564385bbac9bb9390cd3d,0x74043a4a11eaaa5435349093a64cc16f3f6044,0x36ea496a18f7a5983d5b9fa45ac217016dd2d240,0x14758871a7b72a3fcf6d3a1e1334d42b50082520,0x12e6af2e283cd159869b82a685ad93e04f8aae20,0x2670e4ff5dc5edd288a023829bbc9a375c891180,0x209eb1e662ce62ddd5779b1362b2265bf2e26e0,0xbe451e895243344e5c418f157739e410b957882,0x10291d3d71303d76cc7e56f41b1800d141a407a,0x239b08da13868f526e36008d9d12264f04ff340,0x104f58f33167316eeabbcd89b159132df971370,0x2b1079bd4729ddf19656b83197ad7e7bd46ad3b0,0x2f41c56883a5e51457d843ffd863757192ef0200,0x6cf6d8e3ed17c997e8854a9482d239f994c8cba0]⟩,⟨[Af0,AA,Jx,Ng,AP,Ag,At,Bn,Ad,Ak,MD,AfV,AfW,FG,Cy,GX],[67,Awn,Awo,Awp,0x75961eb1e7580d81a549ecdb724297b126604c0,Awi,0x42bebae9e971d9faa16955fbd7cbe51a88d8a08,Awq,Awr,0xa8e8b79a40166acd76b687ed12a244bbaeb7580,Aws,0x3967b28f2814de0f71fb433a92315c9e4fc1e56,Awt,0x8dc01ceb7816b6b7904b49e3eea6a66b552180,Awu,0xdcfc329b1ff85ce453baa8be865c3a7f91f2ae8]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,Ad,Ak,MD,AfV,AfW,FG,Cu,B7,BK],[377,0x21acd174890dd2d600af4be9fbc1d5c32fb5c3d2,0x71e50f0b832ec5d8203e747519f4c86080a7fad,0xd99a65afdcd429d22934bda8ad16f82ee83904,0x30673747780d637c1282873a7dd9851fd29dde00,0x84bdda732d649368c0bddceb51c76531d7968f70,0x265fa1ab24eb4a262be6575acc24adca3bae7b20,0x352d503388218df25296f365b168595a6d288e30,0x638c13013c19b9bcd580a46fe3e26307dda57b00,0x3d2ebf06b952b4577abb665dac613f0829a10e0,0x10d480dde2db3d3b7fccc3298e83ef175a249262,0x1e4fa97856358b7b7a753e799c8772e2e9ec55a,0x16fc70b5d2f1b328053daa706c824eae2654d00,0xc5ae2fb54951d18b60458693a52d717349a630,0x123c7c8808143d1307595ac59bddc86ce036240,0x47bc75b24ec71c74f259b8229e40abcd30c07880]⟩,⟨[Af0,AA,Jx,Ng,Av,Ag,Ax,Bn,Ay,Ad,MD,AfV,AfW,FG,Cu,BK],[3,AiO,Air,Ais,0x838a93998e0aa2e9839f933d0cf1676701f340,0x55fbabd87a4d24e3570159c67574b0c690c240,0x19e480222be0b3f3fbdcae90168130a77dad7d0,Ajo,0x194b3feddcb4a5db31732c837a64b9309a22400,0x136ae289601c0cb99b178047e57089ec78d7d10,Ah2,0x2eec827026948a6d9fb75f843fe6656ae31256,Ait,0x93ef716fb06ad9cd7850d9c9a9118fbcf39c0,AkA,0x12e58ddecb4cb56d804d2e1eae65968896eb740]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ag,Bn,Ay,Ad,Ak,MD,AfV,AfW,Cu,B5],[11,Awy,Awz,AwA,0x282a927579aa1293106755e0779e3ab22cfc110,0x2b141d1bc844f6314916973d4df9ca70fde5aa0,ApH,AwB,0xdf282742b67420002c6a0baf5ad183ca742ca0,0x1fcc8aa86179f4ec0a10ffc963ba87a84979ee0,0x3478cdc1b9a223ade6681673372b9bacd59d700,AwC,AwD,AwE,AkA,AwF]⟩]
theorem ACt:WidePrice73.allOkay73 15 ACs=true:=by decide +kernel
@[reducible] def ACu:_L:=[⟨[Af0,AA,Jx,Ng,Ax,Bn,Ay,Ad,Ak,MD,AfV,AfW,FG,Cu,Cd,BK],[3405,0x13025c430384f5b2f20aad5b4bc7b0389419520fa,0x404ad9ae59a078c3614f649ffb008b158a7e0f11,0x7ad5ab90cfa0563fd7dac225e1073c904afb2d4,0x5f4d3a54d6623acfddac4940327e7060dfb2ce2b0,0x15a955f4837b7b4ca28acf71839e6197e34d665a0,0x534ba959fc6102d72937f4f92bb5f7da07f34e700,0x47aa66d4448a682b131a5b0de246a6e5320f91f70,0x81c96dec45dcb31e8844aaab9aa3d2caf0683b00,0x2289743c489ce73e73ec3f2ca4e9fe1b24bd9660,0xae2db17f20e279e1075587e779540e660bdaadca,0x111c3f327c60afe1d71417c3e26ad8befca99c22,0x180fb716d5dd8fccdfa2ab0f624c1724ff4f3b80,0xd1b3dfb94abbc64d1dfd46916469106524c6b70,0xb194b06d45c93466ae61dcdf5d12568aadbaa0,0x41c32e318b2b4bfe4c18f004a7a4c185a63b78080]⟩,⟨[Af0,AA,Jx,Ng,Ag,Ax,Bn,AQ,Ad,Ak,MD,AfV,AfW,FG,Cu,BK],[67,Awn,Awo,Awp,0x16cb9baa0a194c57c92fb17702d53a881843ad00,0x2757c4717f4c0fb4ec496d480f35b7c2074d6610,Awq,0xd077bcd2fa9ff9791038e80da286fd78031bec0,Awr,0x444a5ad10f4feeb264e4cd3ea6568ae8a80c300,Aws,0x4ce12fdf6311fe56bfc0c2330a4004b6a3a0f56,Awt,0x1298c076d4fffb8f1fe7741a7af1be72df41a00,Awu,0x1a055d8de506a7ffea8fdf4e7fe5596571c89700]⟩,⟨[Af0,AA,Jx,Ng,Ax,Bn,Ad,Ak,MD,AfV,AfW,FG,Cw,AK,B7,BK],[5455,0x1e742e4f8ab68f4325087596053ec8bde25c710be,0x66ffff22385fd0e1cc0383e299a344517fe4a4bb,0xc4c9b7e2bb8651c9e607400ed28443542e71b1c,0xa4151656ba36ccab42738f5995815553ee7839ad0,0x22b3eff45d5b10570fade374723fe5a765c2abde0,0x30171c84d75502060ccfb9e86681a2a1859a47350,0x40f8b577de3f5a680c0d0fedbb7997fc32e7d1c40,0x375480b34798805feaf5c8134519a43fc8f51620,0xfbf73b652667561301eacc2510e531f2ee9a3d2e,0x1b69665f8abcbb0ab38a32dab5eab454ee9fb376,0x19023c2ad730e73b8ab60db35c0b7840996f0640,Awh,0x29ab616c89b5db524c5f7934a6001a83b63649f80,AwG,0x52f046287b40071a458ab27cd7361efd819007520]⟩,⟨[Af0,AA,Jx,Ng,Ax,Bn,Ad,Ak,MD,AfV,AfW,FG,Cw,AK,B6,BK],[2875,0x100ce5051503fff2d0e0cac2bf6bb51edb06b7f16,0x3648f9353b82fb94cdd72598bf41de50f7610a17,0x67b70b08be5863e3f4a88b1e1a7a44ce09ee04c,0x3bf22d24f49ca5d7441659e51e351f00f1ea0dc10,0x124a2f63b18dda62ea3a8f93b8cfc8d1117f00b60,0x195870e0e12e35dcb4dc3bbbb750c25ac28acc990,0x21dcf096a1c0f02e4f8d2ec3da34635fc7a509b40,0x1d29404f78545d001a74657563c5f25f184158a0,0x77eff6605cc696fad3926ca7179e99ee16d26846,0xe7272424f7499043b6d70eaf06b82011e43462e,0x6c056af9fe398f8b1cce6aa6b7dbaa9cacde740,0x4d6a48665c982f67f6c721c4480818237be3b10,0x104d670b0f30056345dd59c956f37f5ccd39c7480,AwG,0x1ad5c7a5d94fce9cdafe3d340957e5bb6bf0eaba0]⟩,⟨[Af0,AA,Jx,Ng,Ax,Bn,Ad,Ak,MD,AfV,AfW,FG,Cw,AK,Cd,BK],[8925,0x31d37023cfb59970ac0c32a8406d86da38a119a1a,0xa8850a148e72ffa3a4d7febb03d0ee405b385fe1,0x141f7ac45704a0bcc8ee0ebf94710b66dceafb14,0xb5c06b963b29663e1fdbc75896c42792a0c0f9570,0x38c72195348bd6ebd4e6c4642e23165c7fc65d7a0,0x4eae60a3d7fa4e29cf81629d8daa90c528ba02ef0,0x64acd8d48895aae08d0952d71ca11657faab530c0,0x5a86bc82f234a40b73840c36fe14216115dee460,0x172a20af45ee6262a61dedfa860987238b948db6a,0x2cd94388d77dfea2492de653c480f1130dce9dc2,0x141c7f039679944ee3f8a982273d3028176b8140,Awl,0x3b80ced05a658bf48d8ea0c11f6f3286b1a6d8b80,0x4defdd0ab3055c4c6e6e04f36b13bd6aa3138a0,0x5114e85256af9892aa8600c6d666e8d7944fdaa60]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Bn,AQ,Ad,Ak,MD,AfV,AfW,B6,BK],[1,Aie,Aig,Aih,AjJ,AwT,Aip,AiB,AiB,Akz,Ah4,AiT,Aii,Ajg,AiC]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,Ad,Ak,AR,MD,AfV,AfW,Cy,Cd,BK],[13,ApK,ApL,ApM,AwU,AwV,ApN,AwW,AwX,AwY,ApO,ApP,ApQ,Ajg,Ah4,0x8ed041a1b09597603a52f873706b7b5d11b920]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,Ad,Ak,AR,MD,AfV,AfW,Cy,Cb,BK],[1,Aie,Aig,Aih,AwZ,0x20666fc0cd5f15b89018666b6a6d64056bc870,Aip,AiB,Aw0,AkY,Ah4,AiT,Aii,Aw1,Aw2,0x9460ae940a94c52b751daf0392b8cff64e420]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Ax,Bn,CG,Ad,Ak,MD,AfV,AfW,Cy,Ca],[17,0x184bcb67c558104e58c51836bc6df89d1f06e02,0x522c647d1a10173ad409bffd91b55c48576425,0x9cff5a577f68dc4e4a8be894dbf2b1b3d6664,0xd3958644f854944fc0bdb06a208a7d51b66f38,0x57b12ffe69cb49fd6cd7ef83aaf5e6f1a6f4c0,0x131758251ee4715c5f85753aa9a696074ce3490,0x1baf9b58d8c4eb7b491844751dcfc4afc946e20,0xfaee1b7bcd2c70d48139ad33f7ccfa506e12a0,0x265dce932f49c7840d698378396056324d65eb0,0x3cdbb297cd3297f6b378e476129cf27b1373620,0x2c24716085b5381916ae974443546bf2e03de0,0xa11d4821bda8b62653d5d853e7ad238d2f8412,0x15de7ba0d64e0435c7093742b0c381be329e4a,0x6a6a6be9c2323eccd07403daeaf35d7095008,0x148f6d42339f4ad4fdc00f30994eaad88913e]⟩,⟨[Af0,AA,Jx,Ng,Ag,Bn,Ad,Ak,MD,AfV,AfW,Cm,Cy,Bo,Bq,AE],[15,0x15700dd4087ae13612175199b551f97b93d8e3e,0x488185d7cbb3d842f753e5a38090f712a7767b,0x8a86f55c433e6808d85d54bf94e5336271e1c,0x478518fb98fb3d293ae7e484d59da2b6e3ee80,0x186dc54e64e9fcf44f8de20cfc2fcbaa2a115e0,0x21da4cdc38c8a0fc0bd5921ec936e2a4dae1750,0x35e1a2d49fe62909bacff72a03a3655ab886840,Aj1,0x6ab8de10149e3e55cf4f82fe3a2b57a581d1ce,0x134bd67edb35c77abeadc758f652272f59d6f6,0x71667d892cdef892d9d5d4b6588551ef774e0,0x8d7e18b5ec838f9895973075fc22869e0afc0,0xd59aa6f0d3fb948b34a22f366830eba503b6b0,0x9efc58a48165a4346c43037245c3bf97d4bf60,0x286fd53ab5b3346163d6e39fb38fbafdc57e3d0]⟩,⟨[Af0,AA,Jx,Ng,Az,At,Bn,A1,Ad,Ak,MD,AfV,AfW,Cy,GX,B6],[1,Aie,Aig,Aih,0x13967fbe61b5e0751501ffab2d35a946e5a418,0x5f31ad518ae53fe0054d0f36db8f275b16fe8,Aip,0x382f36597f492e0b7782b77f473a695d275c0,0x20991a521c14a15f55275f538cd7f5d5c1adf0,0x3f5e773fb68c0d7d893b9898219620a75a9e40,Ah4,AiT,Aii,Aw4,0x14b03d680bfc08488fe9e5ffb7fc8b2627ea28,0x135e46713556d69cd65e53ea1e47c60027698]⟩,⟨[Af0,AA,Jx,Ng,Az,At,Bn,Bd,Ad,Ak,MD,AfV,AfW,Cy,GX,B5],[1,Aie,Aig,Aih,0xf067a403ee54eaa433eaf8a1d87d975536818,0x9ceb8b8fa609b4290a730019e6718381a3748,Aip,AkY,0x19933386ec2b7b9de6370863a3f0a8aa1cc270,Akz,Ah4,AiT,Aii,Ajn,0x10d49f842a49c103ff9786f1874e6563bf22c8,Ajn]⟩,⟨[Af0,AA,Jx,Ng,Az,At,Bn,Bd,Ad,Ak,MD,AfV,AfW,Cy,GX,Cd],[13,ApK,ApL,ApM,0x11af6e92c3b180fe64827a5619c27ff62b5b500,0x4512e97405f0818b6f2cf32ba3104290593178,ApN,AwY,0x19a5f931aea29c821e7e168f133733104c55bf0,0x33183c6e45f3a796079bcf78fde580885150680,ApO,ApP,ApQ,Ajg,0xfb413fe6880f58557c50588ca713938e95e298,Ah4]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Bn,Ay,Ad,Ak,MD,AfV,AfW,B6,BK],[1,Aie,Aig,Aih,AjJ,0x5643e905c7e4b402f71fc376d465d32e721e60,Aip,AiS,AiS,Akz,Ah4,AiT,Aii,Ajg,AiC]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Ax,Bn,Ad,Ak,AR,MD,AfV,AfW,Cu,B5],[11,Awy,Awz,AwA,0x12a083e79587977a6bdc0a41d0a15579ae093c0,ApH,0x6f9413a15b3a1000163505d7ad68c1e53a1650,AwB,0x18d3496e4bc653ec08adaf6be8e3fb89f5d8890,0x25e8006deb33499543401b320b054292aa4c000,0xe90cd53ce6eda18a327fb412c26591a2b51700,AwC,AwD,AwE,AkA,AwF]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,CG,Ad,Ak,MD,AfV,AfW,Cu,Cd,BK],[1,Aie,Aig,Aih,0x179f7915f77d4d2b170051269e2f47dc432f68,0x225a9404e80eeacfb0e3750f8711c920aae8d0,Aip,0x2fced739a21b90b6cf2057477edae96476030,AiB,Aw0,Ah4,AiT,Aii,Aw4,0x33a6112de3923c4ce650dfc5a614baab13c4,0xc1aec06c156462205faf47252ecdbc018a1f0]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,Ad,Ak,AR,MD,AfV,AfW,Cu,Cb,BK],[13,ApK,ApL,ApM,AwU,AwV,ApN,AwW,AwX,0x5b4cb8516ed6ead2a2346a2ed3beeb375ff580,ApO,ApP,ApQ,Ajg,Ajg,AwL]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ax,Bn,Ad,Ak,MD,AfV,AfW,B6,BK],[1,Aie,Aig,Aih,Ano,AwT,AiB,Aip,AiB,Akz,Ah4,AiT,Aii,Ajg,AiC]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,CG,Ay,Ad,Ak,MD,AfV,AfW,CY,B3],[1,Aie,Aig,Aih,0x15c857dde0aebc4187ad1ad625fdf164892db0,Awd,Aip,Akh,ApC,Awe,Ajk,Ah4,AiT,Aii,Ajn,Ajn]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Ax,Bn,Ad,Ak,AR,MD,AfV,AfW,Cw,B5],[5,Anq,Anr,Ans,AwH,AjJ,0x32b7abd4faebd8ba38a3bcd6661858226038b0,Ant,Anv,0x10ad46d1236a4d9ee9732a3581993f4d9c7ac10,ApI,AiC,ApJ,Anu,AwJ,AwK]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,CG,Ad,Ak,MD,AfV,AfW,Cw,Cd,BK],[9,Aw5,Aw6,Aw7,0xcd24fc8dd07ffe6649237dfca833c4bffd7070,Aw8,0xea8432f0959315f62eebad4974fe0994c70d20,0x1bc515e9d12ca61f02603bf634780cedf6ff20,Aw8,0x21ab7a2ab13534f835fded62196364a9dc96c80,ApR,0x554bbcc691958d9bd207cce1204c9a59cddc82,Aw9,0x10daf6b472fc5a9d0a40d0a62ef7ec68bf020,0x1c599f624b37be24b675752d9621547bddd38,0x74d8efe161eec1abd2a0f9d2d057f091f73a60]⟩,⟨[Af0,AA,Jx,Ng,An,Ag,Bn,Ad,MD,AfV,AfW,Cm,Cw,Bq,A9,AE],[5,Anq,Anr,Ans,0x397348e7d359d1308c12a51cbf4cc997407f6b0,0x25693268531eaca2031a24341c358c4af519500,Ant,Anv,AiC,0x2d175a389013d52ec876fb86b27cd32deb3302,Anu,0x7585c67be4d407f4eec253686cb3b6d6c458,0x5cd8bc659d277612a865c2b0b61d52084792c,AwI,0x161cf694f56da8183dedcf8ae9140901f79691c,0x3515a6f0b953448eec6235e9a62dbd67da77a70]⟩,⟨[Af0,AA,Jx,Ng,AP,Bn,AB,Ol,AM,Ae,Am,MD,YD,OE,Ahc,PT],[25,AkU,AkV,AkW,0xbdb3bae14cbc67cb3958edd82faf66ba055f260,AlU,AjJ,Axa,0x3fedc6e5cfc44ca96312c47e2850be723d09340,0x12be5a6e7b236227236f546c081180646f86e160,0x1a9ab9ae32f2e3d940d3b701a8876ae8ec0c4080,0x31434b1b9084c757e31e547dc9e05cc93763d0,0xfa70145341c4eeb201ea813c6507e328ad910,0x57ad4ee5bb3886aedd27a9333d251deae7e91a6,AkX,0x138d3f0051c917a4be5c8de5e946a65be91d4820]⟩,⟨[Af0,AA,Jx,Ng,AP,Bn,Af,AB,Ol,AaR,Am,MD,Ahc,AK,P8,Ahd],[465,0x29891acad06e1458c30d2e19cf4ed35f6e743982,0x8c7af3521aac7301bf328cecc918deb424758e5,0x10c657b62c248e9912334d433307c138ebca564,0xcd7f210d50c408ef3107cdd6c0f8f20a03eabea0,0x149e663d9fdb959d7652497d5c7dc27b7c71eb60,0x1ab6480a43a9c47be3d09c7bcc1ed81e350fbac0,0x46cf11ab05f9199cf9f2675945256151ef0eb20,0x422beb6829d83057415b27b0d75cc460f2d30830,0x18d3bf94a33ebd27123a18dd95bce041ca5e40,0x981290f8c9707ff7696694df28bb41cd99cb4920,0x4b76c596e494dd144d5d4c02d138cb5e45005e0,0x2562ef95c8b8327dd170b23c5d3f2bebbe107ca,0xf1c83eaab084a94ed0a116b6ff308d39ac8ddb60,0x447fc55e19261212eb109a059d6679671dcbde30,0xa0a01475ef6fb3ce5330f1905b2d93fec82572e]⟩,⟨[Af0,AA,Jx,Ng,An,Bn,Af,AB,Ol,MD,Ahc,AK,P8,N3,Ahe,Agi],[3,AiO,Air,Ais,0x11a662ac7db4fc15136f91f121378c73955c9a0,Ak0,Ajk,Ah2,Ai8,Ah2,Ait,Axb,Ai8,0x153669cfd37c4997dd6c2911369a85fdbb095e0,0x2e35e72aa777273b6358810638f461c6faf1ee,0x51d431c9ffb39553b2038adeebec78e4252a80]⟩,⟨[Af0,AA,Jx,Ng,Az,An,Ao,Af,AB,Ol,MD,Ahc,P8,N3,Ahe,AL],[1,Aie,Aig,Aih,0x711afe3e9768cc4962fb6866140cecc7b90d8,0x3841f7ed6923578cc682d5a87271125cd8b38,0x15ed18754a78e336a2de68b4ca3743119479f8,0x2ffbc8c8e950576e6f317bf5d7370b3e8e2618,Ah4,AiB,Ah4,Aii,AiB,0x7833e4385162bfee8870918cd9ce4415b66d78,0x17fd67d8077efcb6957f0ee0e9a0090875a310,0x67094175bc173ba17492ae720faee54997dd08]⟩,⟨[Af0,AA,Jx,Ng,AP,An,Bn,AB,Ol,MD,Ahc,AK,P8,N3,Ahe,BT],[1,Aie,Aig,Aih,Ajk,Axc,Aip,Ah4,AiB,Ah4,Aii,ApS,AiB,AiS,0xbfe75a5cd2ae6daf9b2afe373d24638d2198a,Ajk]⟩,⟨[Af0,AA,Jx,Ng,AP,AH,Af,AB,BR,Bd,MD,OE,Ahc,AK,H6,BZ],[189,0x10e1d7b0937a5e2761725d0f71fd5ade1e0799da,0x3919330056d0d3e7ef9211a3f53ef5c51713b41,0x6d17146bdb5abeba2a631923aba7b210b9ae94,0x521318972b4182e5c1db577710dd8f975de8f810,0x109232dd079489846a2cbac5de7da35099c18c8,0x133cd82dbc4510cd31d955370698d6c9345413a0,0x779a4ac056a580687619dc8c14f7bf7f4f3e50,0x173280b2577dee035fe8a3cb622dfffb28bea10,0x11c5cec06a9c87b78636865029a336fcf2e990a0,0x1eac255e5ce84609e74a4194237d7bf31db2860,0xd0093eade79300b0d54aaa4a3b5bed7739bc59e,0xf321f50b30726b0a95c0cfc752d7edbb059482,0x2efa5d79f5507745d2c246e5bb87fb12f78e9fc0,0x569d9ac09dfaef9075a32187b73ca6f4d7e17860,0x23257a05ac6b235c92b592ba21de27fbcbc1e8e8]⟩,⟨[Af0,AA,Jx,Ng,Ao,Af,AB,BR,Bd,MD,OE,Ahc,Bq,EJ,A9,Bi],[93,AlV,AlW,AlX,AlY,AlZ,Al0,Al1,Al2,Al3,0x233a7c0a2ab1620159510d055e8d866e6153456,Al4,0x87e14df6d887638b8967bc50878e943fb19cd70,0x650cb3137cbd7ed0ac01608b3686128e220c240,0x28d8b68f99af0a27728967b918f3fcfd879b4ef0,0x2ec91878cdaf1741a7acb2a088d6a173f6d300f0]⟩,⟨[Af0,AA,Jx,Ng,Bn,Af,AB,BR,Bd,Am,MD,Ahc,Bq,A9,G5,Ahd],[165,0xebd0981c5d47ad52c700819aca85b84f5a51caa,0x31d90c045c0ba4ae0a09ade06863a9dcd321749,0x5f3cc8af6e3ae78614c02a43b65d9353ae4b34,0x24e29a4c1baee50c5e51309bfc1701636e7b3e0,0xe7d4e0123a5ef9730cc785f2d9f6beec6043cc0,0x3fb01ae8e63782f3e3b32c4b7f61358633a060,0x16cc0a9fc2b89432ccb45bd0ed1e13c91018b00,0xf840de4ef5bf473856c8da3718e7d3639a755a0,0x51a994b857c394c9fd7e5dfa035a2933a322460,0x1ac70c4e511c0c620aef8e95a51427217352b60,0xd44237736b4f9246317790d29587af08dc3c92,0xe174d3af3306b3058a147e662bc9bf9a8a5caa0,0x477e4b106acfb3b6dc58876e1ce14b5ba1eea820,0x323bdbbc7b8f6e986e0d2475a6cdbc0bf4c1ed40,0x3e80897d648508b81213edcfb8456a60bd30a46]⟩,⟨[Af0,AA,Jx,Ng,Az,An,Ag,Bn,BR,Bd,MD,Ahc,Bq,Dg,X0,Ahe],[3,AiO,Air,Ais,0x461bc320d45c0dcd7e6095e4e367f6bdfabca0,0x2725398aa873f10aaa8180a3d75e0036db94180,0x1f7954dfb87b1b0ad1d12b9ef13fd4e178181c0,Ajo,Ah2,AiS,Ah2,Ait,Anw,0xd838a4301ab2c7ba3386182a3bc2a8fe30bb40,0x191b82dfdf48833fb9c6dc0fb503dacf65692e0,0x523f57dd5694f32fc1442fb7ed94d346adbbce]⟩,⟨[Ahg,An,Bn,Af,AB,A1,J7,Ah,Ac,AF,MD,Hs,Jl,Oq,Ahp,AK],[3,Axy,Ak0,Ajk,Ah2,Ai8,AiO,Al7,Aki,Axz,Ah2,Ap6,Air,Ais,Ait,AxA]⟩]
theorem ACv:WidePrice73.allOkay73 15 ACu=true:=by decide +kernel
@[reducible] def ACw:_L:=[⟨[AfU,AA,Jy,Ag,Bn,AB,AQ,Ok,Bd,Ak,AR,MD,YC,AfV,AfW,Ahz],[2375,Ayl,0x3c990eaadc5157d39582fcd5f7340348f8515ac,0x137ae8922b3ed50cc86a89e28a3135895b050e00,0x20209aa1f3da69b1b43f2cfc74bb396fe3da7060,0xab1a470f3e754ceaff70e52291ccb90c3a3880,0x1ec733853c939b2683e303e8aee9ccf8d4ba2f00,0xbec7009c5af20a149e5674316e2318676ce4ec0,0x6ee5371b13559e3f0183562812569ebe71d9180,0x329d1a1b9fe14627d3930739c4c44ac3272f3500,0x3e60eeff3ae0290370d9e0768a50b94b200a1d80,0xd038c4f216b1146165f6f99df12c39db8003d0,0x13dbeff4098d632ecd18498d1a81c14c559b830,0xa2325e8b6de02a8638dbec2f9b5a3ace1a4214c,0x11728d34b70d77d44d602aa9b55961fe673a6c5,0x162dd7d237111fa63380aad4d077b95949f8380]⟩,⟨[AfU,AA,Jy,Az,Bn,CG,Ok,Bd,AaQ,Ae,MD,YC,AfV,AfW,FG,CL],[375,Aqf,Aqg,0x50b367fd03888dc9318f6aea21f07cb833b9820,Aym,0xd9fc84484bb9cb56b1a60f7b68cb9318ccbac20,0x35d10a639067f15af9d679fd4f2897a84c26db8,0x144ec7f9cde4a25183f044e8580cbaccad2b330,Aqh,0x12e25b1dee52c5f28b1187f70b4421be4bfe4e50,0x1f7afd0652ca1287cb73a08aca61e2b04c6218,0x33912f6d781564848e269f0017ece65ba019e8,0x3d1a36493f1774004d8907284413caaa60050bc,Aqi,0x1af4d099f32a93a789aecc95173de45b15f750,0xc75d09581d07d23fa650b75c6232b691d0ef040]⟩,⟨[AfU,AA,Jy,Ag,At,Bn,CG,Ok,Ae,MD,YC,AfV,AfW,FG,Cx,CL],[1025,0x878a0da9ae5dd8c77c1e4356df1cc35cb0bdc56,0x1a271be35700130a791d958a2751bb5ac6ca2f4,0x1d6964c703b66bbe32947da0586f684390593b00,0x265a13ebef283caf8ec969878eabd7f75b73c80,0xddd90e230a70531bef83bd60ca7089ec60abca0,0x3d432c7deb38d4b3b851953fdb4334cc56413300,0xc9fc5ab593b0a044cb5b701d8961d3736113180,0x228a9aa6a289f19ecc5046b36dd49b3649441780,0x7b8ec19ec6a6ae0b08da1652a56d587c6b2670,0x6770628ca8228649ec0fca8f5ebf55931b3d90,0x137e81bfee7a772f44600998ca1f47ca497e5734,0x787ab6cfb76fdd2318fe74beff3602fd0ee193,0x15c2d02e7f4aa2e0237fda08b81a0eb251a0d00,0x717f9215b7649a2a7a74f07102165707c33200,0x37cabc8d3b110d1118d46ae383c538d1b8040f80]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Ax,Bn,Ok,Ak,MD,AfV,AfW,P6,Cx,B2],[1,Aiy,AiD,0x223243204d9326c0861614e2a6222b6bb4180,0x56794d85f94464dcb397ac082eeee125f8280,Aiz,Aqj,AiU,Aj2,Al8,Aid,Ajq,AiE,AjL,0x15429abd630a1a615e9e4583cf70543c6580,AkB]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Ax,Bn,CG,Ok,Ad,Ak,MD,AfV,AfW,Cc],[3,Aix,Aiu,0x65e29ffac34a33d4ac928daacf79765126030,Ayq,Ajd,Al9,Ai2,AjK,Aje,AjA,Ama,Ah8,AjF,Aiv,Aja]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Ax,Bn,CG,Ok,Ad,Ak,MD,AfV,AfW,Ca],[3,Aix,Aiu,0x8951a1e11305b5219f9a56dbd3df580b24830,0xe302741c1b2a9c98fac0d2136319660b3d3e0,Ajd,Al9,Ai2,Aiz,Aje,AjA,AnD,Ah8,AjF,Aiv,AkB]⟩,⟨[AfU,AA,Jy,AP,Av,Ag,Bn,CG,Ok,MD,YC,AfV,AfW,FG,Cy,CL],[25,Aj3,Aj4,0x915776970e22c6738e80532c81905d2097bb00,0xb7af61b6922f4d052b9758ba9ab5b7cc394cc80,0xcd2e9d0948ca08da1e0f65d19b87c61c51a3300,Ak1,0x3cf1a3ff9725cc1769673d74c3ccb5eb9fc5000,AkC,Aqk,AjL,0x1a203425a353b2dbdd5f08792855d6d1f4b5e94,Aj5,AkC,0x2c4ac25fe3aa61a02fc9bb7d457f5a287e200,0x3cae0f23ce75e50c385f70830c84b589667a980]⟩,⟨[AfU,AA,Jy,Av,Ax,Bn,Aq,Ad,Ak,MD,AfV,AfW,FG,Cy,B7,BK],[4855,0x281fe4ab491511e443ba99160c820971af03bafa,0x7bdff47bfebceb0c24b2d70a016b672fd80b16c,0xc282dd1dca1250cd0eacc57e8d9d2fd1fe04280,0x857569dc87c0e477bc0e7ebdc53e16e3f4697280,0x41acd277cc38d2abf0316159c40bee233ea5be60,0xbf2df7431ad2d3dcabda845302300dcde106e10,0x3bcb908d030ee70421aa21e4877fd90e4107c280,0x5294715cd162157b475f8ae2d1281cc5570c0880,0x4333061a483619b76ee7440e75d737963c27c00,0x1034f89ce826faf5ea19c4c33662a5baaee5500c,0x23aa925f5d680fe758a5dd68eeac7a2c29ca6d5,0x1691828f995508e1fff158dafb32e0e49aba400,0x1842d2c0c4d503262656a5eb67a37e8f5988380,0x956b04c5f4609b5911cfc1bd3481d3bc48ba80,0x31ea61303305db6ae2957f1d16ac7183d90b0e00]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Aq,Ay,Ad,Ak,MD,AfV,AfW,FG,DA,BK],[43,Ayr,Ays,0x21b2c456be07753dc8cd4741599d9699da1640,0x1537647aab9a73474969cb78adcb35a94e61dc0,Ayt,Ayu,0x8029bd75fd1c5470b45dc23bc6b250129fb580,0xc7a886c2fbc9870f5d0f9843f2232f98f12b40,0x6023f134457d5e4e4f26de6937df80de204680,Ayv,0x27357a60541938fe0ea733e72da98bb507d11c,Ayw,0x46de03cc9f770299e60f926208cbc373fd000,Ayx,0x8a699f6ba7747114955669e7792df9be8a2400]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Ax,Bn,CG,Aq,Ad,Ak,MD,AfV,AfW,B3],[1,Aiy,AiD,0x26230ab0e620e825f357a9e66dad93bc49280,0x48357b77388ab6d77635f8511b4604b2e3380,Aiz,Ayo,AiU,Aiz,Ajp,Aj2,Amb,Aid,Ajq,AiE,Ai9]⟩,⟨[AfU,AA,Jy,Az,Av,Bn,AQ,Ok,Ad,Ak,MD,AfV,AfW,Cy,B5],[1,Aiy,AiD,0x4270238fd57f927047ae993be83f073cbd300,0x2254a47cac08c803e2b730a29be6f000162a0,AiU,0x2acfa41f6ba8318a7fb55a0699b441a29abf0,Ajp,AjL,Amb,Aid,Ajq,AiE,Aja,Aja]⟩,⟨[AfU,AA,Jy,Ax,Bn,Aq,Ad,Ak,MD,AfV,AfW,FG,Cy,Bo,Cd,BK],[45,0x5f35444a3c0af9add7cf538433d3448c09431e,0x125ee7e1e0b3e06b425837175dce043ac514e4,0x10fcbc3b92f5517b98d61001d005f6630710240,0x9bd5a88681b68ccc714c4e148934d3c542a820,0x1c5a20fa6586e0ef6c88cf56ec061264a969b0,0x8de1f749d961d83a506830c892742ba237b380,0xa7ac922a05b8b88cecbef21c46296f458d28c0,0x9f73888c66cbc5da45a3095c93ca77c4f9400,0x24306f3be289b27fa9434017dba0463fb936f4,0x54a12041fc7b889a86f12dcad8bbcb2724ad7,0x236a9b11b99da7b4908ebdb9bb4607af49998,0x2946d83c6776fccb531bca6927e2f0a9b31cc,0x17a4068e1674f8858480822878fdb6f0441c3c,0x6687cac4ca7d105a29e49b63055b7342195e,0x5b33636ee608ca100956e7f107eb6cc58f3300]⟩,⟨[AfU,AA,Jy,Ax,Bn,Aq,Ad,Ak,AR,MD,AfV,AfW,FG,Cy,Cb,BK],[3515,0x1d0ccef2a68ae7840b1209980125765c0fb708d2,0x59af5325d56e25d2be8ea965a10f89fb5b07c3c,0x3bdcaa2d6ed6fde8129085c42549b78a3ce6e380,0x2f8c69f9ee05cfa09a200f6127a473ba13c868e0,0x8a69c81bc16d2302a1dbe5ff759688045065bd0,0x2b4a9d1ea4e230163cc1918d32e88ea59b70a880,0x332935ee60a27932ffcab4c3124bf9d71c4afd40,0xd2ebe1c492b632aac2899008c2b731e78bd0a40,0x30a6eb1bba79f40927b130becd89e36ee0f0c00,0xa596b7b15b7a19f8c25cf4152f5443840cb265c,0x19d27f109409b158ed655ddc72cbf76e46db961,0x5438c4f21bc0a1cdb3c18979509b7f5d9b3900,0x8534e6bcf2584ce716a6e41878d5185e1ce6c0,0x15558982bd749c482de83827d44a2aecbe37f0,0x129d57c19fe4d0cc8e2015f79e03f410a7808f00]⟩,⟨[AfU,AA,Jy,Az,An,Ax,Bn,CG,Ok,Ae,Ak,MD,AfV,AfW,P6,Ca],[3,Aix,Aiu,0x548f1dbffc19a687af20452d538ff09449980,Ayz,AyA,Ai2,Aiz,AjR,AyB,AnD,Ah8,AjF,Aiv,AjA,AkB]⟩,⟨[AfU,AA,Jy,AP,Ax,Bn,Ok,Bd,Ae,Ak,MD,AfV,AfW,FG,Cy,GX],[201,0x1a943421861865b3bb2e252e81aafa9a4b1e786,0x520e5001fcbd0c89c1f06d8a80dc794ac5a194,0x36a12529439741e9037f753e663182afb47400,0x1f850009d7e9dd3c9669e032abf0cf3c49d1d80,0x2b80fac7aee0d41b34f65e54aa91f29600799a0,0x7ea3a45e7027420b4b2fe2621e3d4116f4b5f0,0x15211a5fda8a2c9a06daa3e9c615e9ace0e1a60,0x3d4faefb5cabbacc75e6e6596a7a5aec4fd7c20,0x2d32992923be98fbd806f49c2874ee474e98400,0x2c8373fc875d273bde1b618bfa53305e748400,0xe4e7e1fa5cf5b32fd1d138d478086b810c9bb4,0x17a02e56b015afbc349acbb78fb46cfaed706b,0x2b84770e8529bcf6ceb6001aef66149bad3460,0x1641b9fe43ae939def0db0c5fd29982f3a4200,0x3c240fabb11ee592ba28ef5b51cd85bbb34a200]⟩,⟨[AfU,AA,Jy,Av,Ag,Bn,Ok,Ad,Ak,MD,AfV,AfW,P6,BZ,Cv],[1,Aiy,AiD,AyC,Aiz,AiU,AyD,Aqj,Aql,Aid,Ajq,AiE,AyE,AyF,Ai9]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Aq,Ad,Ak,MD,AfV,AfW,FG,Cu,B7,BK],[29,0x3d5b37630a3ff63cd50874664388267c60fdbe,0xbd6c2f246da520c3bd27325d05cf1a8b7e5a4,0x1bc12e5133c2d9351ebf6ab2b014dec96f7b60,0x118c52c9669ed00d6507f9def370ce823bddf80,0x646d3f181ab4389a81e73801db442d73bede20,0x124575f6b334c9d8df8b5dcbed700079c282b0,0x5b6f7d3af82dfd1fe42c63b475230b0d849b80,0x7b8c45b83c45bd388d252359fef9b176a5b280,0x66c1ebe8b4062a2bf3fcfaa7bff441ce95400,0x1aa73d7f8332aa0dfee1ca2bf739ad88551a84,0x3689f858091c6919a0eb12220323b06e8f1a7,0x317989e989ce9bb8908cbfc881edc2c61d600,0x1a97ba20ba12408000e540aef909657dafca0,0x18c93bd39ff0d495f9193ca4e6f0bb699ad60,0x915ccf694db4dda237213d556566946a0de1c0]⟩,⟨[AfU,AA,Jy,Ag,Ax,Bn,Aq,AQ,Ay,Ad,MD,AfV,AfW,FG,Cu,BK],[3,Aix,Aiu,AyG,AyH,Ai2,Aje,0xa8d0cd032646c8b5a0f0cb3344069227a0bd0,AyI,AyJ,Ah8,AyK,Aiv,AyL,AkD,AyM]⟩,⟨[AfU,AA,Jy,Az,Ag,Ax,Bn,Ok,Ak,MD,AfV,AfW,FG,P6,Cu,B5],[3505,0x1cf7a6aa960bc8a1e4704d4c8e6f476945eddd76,0x596e01b4796ba643084d6fbe31891f41a683eb4,0xd672c78d7564bc7dded937ee44fa975924f04c0,0xf62b7c2d470e4096049fc8edb05ca9bffebe380,0x37ceba2ed1409667565ccb293b034d2f997f8a00,0x2f69c8b809056e2bfaea70335bf7bd5220d60aa0,0x2b2b15925b956fad4c3dec2d06563bf13e80b980,0x567dacd42c3714eb7c9294abc1489c9a84449f80,0x30837c19d42a3887dabe28f59c857d8d26f2400,0x9df2e6d34382bc1f2cc0303d393843a20581814,0x19bfb097a1d195e53cd59a0b2946785d937e1a3,0x1aa1b2e0a7f2cf2cb419cba7eade1d55954080,0x228ac5fb81ce10cb90384c3405dbf13c2c4aae10,0x6a170968f1038fd75c912a583e095803dfa3c0,0x11a04d765b04e346779601d54a622946557ee40]⟩,⟨[AfU,AA,Jy,Az,Ag,Bn,Aq,AQ,Ay,Ad,MD,AfV,AfW,FG,Cu,BK],[3,Aix,Aiu,AyH,AyG,Ai2,Aje,0x2e80dd45e3b850f976d2c3e70b28b16c6551f0,AyI,AyJ,Ah8,AyK,Aiv,AyL,AkD,AyM]⟩,⟨[AfU,AA,Jy,Az,Ag,Bn,CG,AQ,Ok,Ad,Ak,MD,AfV,AfW,P6,Cc],[3,Aix,Aiu,Aqm,Ajd,Ai2,AjK,0x995aa1ac89391fab9ced0022f3aac39c729c0,0x6c503932d4d012433150f479a8e9070c54d40,0x2b0734f9cecb7f0c136272c2af0a5ab1c4740,Ama,Ah8,AjF,Aiv,AyN,Aja]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Ok,Ae,Ad,Ak,MD,AfV,AfW,P6,Cb,BK],[3,Aix,Aiu,0x441b2a32e91ac8755203a94f67d1ff2e04040,0xd75ce4ff94c141f2463aa038bb5d0ea1effc0,Ai2,0x86e37a9f909cb33ce796cb5e6c357057d3b40,AjK,0x1073f38d12fede125d1c9bddebbdf16645940,AnD,Ah8,AjF,Aiv,0x68a5799479a66df9409e76bd70733a971eff0,AkB,Aiz]⟩,⟨[AfU,AA,Jy,Ax,Bn,Aq,AaQ,Ad,Ak,MD,AfV,AfW,FG,Cw,B7,BK],[193215,0x63cd7bb09126169a6b7ecf86a51386958b4ae082a,0x1341dc5d41e68ea51a1bd8eaa3cf900f05cd00c0c,0x1c53a9f27123446528d39ecd27d568fe1a47ca6e80,0xa35add6dd4c3b6b7e459576e7c3e90682cfa47b60,0x17b56327407d8b6ab837cf0101cbaf026e5540390,0x402014e26fc2fe34893e701647ed7d1dd5642c0,0x963b8f66330352f986b65943c60a626bf96ea7f00,0xbfdac38a1daf93ad17e901a942dcbca1d19e61900,0xa7256bde02ac65f6938a023590d6f7c1f55c9c00,0x273d6caeb6a82c398d0a375c17acdbd7a217798ec,0x58b6a6d5d65abec226a99c05e8115b2f98428ead,0x39946155ddb78fda21c3fb931cd70b5b3ad13480,0x316a26471d19aa996781b8f08768d44e3d4553c0,0x1c258db2a9c2408cf5656da82a4463d7f1679620,0xe62e99f16b8e39b99c1aadec3907ee878f42f8f40]⟩,⟨[AfU,AA,Jy,Ax,Bn,Aq,AQ,Ay,Ad,Cn,MD,AfV,AfW,FG,Cw,BK],[43,Ayr,Ays,0x1d0833ce73d3e130cc1fa117e95a79b22445600,Ayt,Ayu,0x531f35ec90d6b90be870640c40e24d9758f7c0,0x140719fde8817110d52ab7f0e367151cee04280,0x127cc77f74146e55dac3676ad2a02b0771171c0,0xdbe6ec3058109e49c23e44d1fad0dc2e19740,Ayv,0x2ba35a9d1e10a927ad082d0d4e3647ec47a11c,Ayw,0x6a4d05b2ef3283e6d9175b930d31a52dfb800,Ayx,0x15465c846348999e1fc93ab09003846ad83c340]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Bn,Aq,AQ,Ad,Ak,MD,AfV,AfW,Cw,B5],[5,Amc,Amd,0x19bea76155ee3bf1e893a82d9d32060122e900,0x21a3672d3a95f18b60e34c78a9e5b802068980,Ajr,Ame,AnF,0x4b1158cad759c1035e04136f7c983a4586f80,AyO,0x20ae6d0383414abb55fc08f96bf4d649c3f580,Aiz,Amf,Amg,AyP,AyQ]⟩,⟨[AfU,AA,Jy,Az,An,Bn,Aq,AQ,Ay,Ad,MD,AfV,AfW,FG,Cw,BK],[1,Aiy,AiD,0xa52bc106f5f2cbfc3878a4da618a6d9412960,0x24a67cb2b9581a61a05fb622ff22cf5d043e0,AiU,Ajp,0xc4f3cc15bf09352c98a4b08c67cd9539b6c40,AyR,0x6e108be4ee9d5b4c878561bd74d753859b540,Aid,0xe88635bd2f03db6df9f55aff96be17d44214,AiE,0x19ea9e23cc98b625a9f0fc11e1828b182c60,Ai9,0x7a65dcc3da46b92af7fc306a714c6d5977fa0]⟩,⟨[AfU,AA,Jy,Az,Ag,Bn,CG,AQ,Ok,Ak,MD,AfV,AfW,FG,P6,Cc],[33,AyS,AyT,0x83a9e800f17884409d31533a71e5ecb817dd40,0x4a30c850172b6c81eb962be4e5b220235a5980,AyU,0x1776d589228200e9fc034d42fa0b294c2ae040,0x85384c07f3e55d28731284e06de6c10e5dab80,AyV,0xbde9bc60208ed60ce1b803a44e230c31e33080,AyW,0x1915c7b290edf0494d8c99dbc8409cfd894354,AyX,0xe57bc5344ee7faeb120d0eb8fae1e3b417c0,AyY,0x9be86ec22b9f6c1f6088a871468d14659300]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Ok,Ad,Ak,MD,AfV,AfW,P6,Cw,Cb,BK],[5,Amc,Amd,AyZ,0x1847754948fb3aefe94e832b21145547e39640,Ame,0x883af24a29b0677a77bd314d7eafb196b9ec0,0x740170003c52e009a56dd01713e5f150c58c0,0x1b2514b786cbfe875002d189c344eb04b43180,Aiz,Amf,Amg,Ay0,Aja,Ay1,Ajr]⟩,⟨[AfU,AA,Jy,Bn,Af,Aq,Bd,Ae,Cn,MD,AfV,AfW,FG,Cw,Bq,AE],[525,0x456c2c76211d560ec2b1d79065ca0ca61c1645e,0xd6533bf5e8328f8e06052d65f10e3158509e64,0x58839a8327fce1885d4498fa9c5749c9349aaa0,0x191d85b44142e5220aadb549b25f3b4bf6aa980,0x14ac62b694b259593f23c1da0c19c2bebb87bb0,0x44f882e057e4e58e1ff9c2618014ea8b4cdad00,0x11a0144179dc0ee6199287b5ac7a954d6d791580,0xfab304ec9fc0dbc43f1bc82833901932809a80,0x74443e3bb59f40447d718c28d66e4caa4b1400,0x2306c3dd92eab3241f3fac3ab8ea93499cbb684,0x3db57cdac81a139b57ba86b93e08eecc8abe77,0xc364bdf28a40e6b41d69561e2838534e2dc500,0x3a221f1ddacfa0223eb8c6146b372655258a00,0x146c2af7296894174f47d4c1b75dbae9e1643e80,0x28a8428d6236ea898c18ded84d31f88bf3b68180]⟩,⟨[AfU,AA,Jy,At,Bn,CG,AB,Ae,Ad,Ak,AR,MD,YC,AfV,AfW,Ahz],[625,0x52a559807090a366e7c786b817a7646439d15f6,0xff2622cf69c2495feec9360ba510e5692305b4,0x2d103ef2d8b92beed57b8342d09257505e48d00,0x8745e966897caf8de975cae39aa8860d02c02a0,0xc0740da365be9e0fe348a1a5623f566119cd80,0x20b33f1cd316d0e84ad9b2ff8afff39d94ca80,0x8c4685213e49676f3430cacf988778807e06b80,0x5a207de5b17257ddaaf70685a124aea0bc91a00,0x6c72a51399f7205091cd37b21cd9480834a3180,0x19d88f24a86d8e629c94679073a20fef10cd8c00,0x4e0d0172e9a8564f9c00f1dcdcc2d7ba52e9f0,0x3c5c9df8bdcc1ac4f955780a9c6b2204373a10,0x32633b7021928cda795a467e49fcd09920f7114,0x497688722b2b3be9b194e9873178593ca52be3,0x69b6604ed45da02c4a7cb6e7ee2e0620f55980]⟩,⟨[AfU,AA,Jy,Az,At,Bn,AB,Ae,Ad,Ak,AR,MD,YC,AfV,AfW,Ahz],[375,Aqf,Aqg,0x1e12222187e5c8b27b835941d759e57f2c081c0,0x18a1e59943f651fbe6d93322d2509ce89b72b80,Aym,0x4394dbc8afe70b3107ccf1b7480062394a680,0x86af2d0ed67ae126e4938a84c54eb5602f30600,0x3143cb3287eca3f7cdb26645a4a139d136e5700,0x2c9edb32665e6c31da8836a47eded6d7680a6c0,0x1464e1d50b23dfa4f86b2fd7c52ca540e7a30bc0,0x23bec37684b21633c404934690003530db7990,0x2f4d68fd462d60d89595ac44524e93db110270,0x27daf1250c6e42d0adc698c73e1adb13eeab50c,Aqi,AkC]⟩,⟨[AfU,AA,Jy,AP,Ag,Bn,CG,Aq,AaQ,Ad,Ak,MD,AfV,AfW,Cm,CL],[9,Amh,Ak2,0x2d9a2a571b8dab38435f4064197303b8dbf490,0x2ff5d62b224b012422e1266e95b0fe141002e0,Aqn,0x3632b580cbfe5fa4e8a1ea9f834fb4ba42f510,0xa5322ddc10b4fa1db0e6905dc32821e28f0,0x3c0de0a245e16735e4d00f8c63acfb6ad260,0x1dc8b7ec2c5073aa203e83b89ad3b03825abc0,0x825abaf08c28f1eda8bf00aac0cefb8f9b210,AjS,0x1231180f8edf8b869a32ee3026b54244276550,Ak3,0x6e06f548d26f6bd510221c9217d5a67859a0,0x3ca51de01052e6f66493ea4c12b5397b503570]⟩]
theorem ACx:WidePrice73.allOkay73 15 ACw=true:=by decide +kernel
@[reducible] def ACy:_L:=[⟨[AfU,AA,Jy,Bn,Af,CG,BR,AaQ,Ae,Ad,MD,YC,AfV,AfW,Cm,CL],[68725,0x237fbe29edca4962e18e7677503d75cd21508834e,0x6d982e3b69111798c4204436d78041e628d7d984,0x35e3fabb80eb33ba5691a0b959a316a3ac04342a0,0x436a65c4260507a6ade9b954afe5675ad347f280,0x69090082c11ce13a4de6fd7a67b67b7a650b6f200,0x76c59d015ab153ac7ccb38d0211115345d3c440,0xa8507d76aaf4245503fe9ddeb1191f8e32b9300,0x644b1481e038733a6f44a2c8d5c47401973f3bf80,0x38d8c90a2490eeecca7a09b90108eaece4a351180,0x381e88f92dddafa1cd71e31a5c74038f560694b0,0x355502ec819e3a8d6b3452fa9f50dd544451f50,0x1ee600a6963e9df2ec3272adc3359d86ff6464524,0x1f8dfe5e28b3cf7456b785bf63c4da7d72f2402f,0x6d2cd45e014e7bff932e7b66bb66e0ce3a71240,0x6fe56691448b2bd1f40381ee3cd293bbaed54c800]⟩,⟨[AfU,AA,Jy,Az,Ag,Ax,Bn,CG,Aq,Ad,Ak,MD,AfV,AfW,CY,B3],[5,Amc,Amd,0x2e443e860d8f1b0ed44a60ddedd7d947a7580,Aqe,0x9346d4420fe477dad43a0bc097de3ef86a300,Ame,Ayn,AnF,AyO,0x121e65489fbaa7ac613c127f9fdc2a6e57ca80,Aiz,Amf,Amg,0x39c462c5c6d55f12c4f7f9da7c3803c24f60,0x53f7a4d37818a62107272ae9955f8325aaa0]⟩,⟨[AfU,AA,Jy,Az,Ag,Ax,Bn,AB,Ok,Ak,MD,AfV,AfW,P6,BZ,B2],[33,AyS,AyT,0x4bcc2c9ef97ee0826191dcb10d0dd144b67300,0x1cf2ff8dc39f0b29d7c11b356ade36dbe37b00,0x53e44bb0f962d02a4472f14b3650320af7bb60,AyU,0x35fc49fe2ef40f7c86313acf284d2a1bdc40,AyV,0xd488a0c14a5506b8eba28bfc0b8d00d59e9fc0,AyW,0x163ce2b631655c0608c989984a81576395c694,AyX,AyY,0x353ad2c550f5e58ee20199fec11f566fe4ba20,0x38c74738dee4280fe001b55401327e55383e0]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Bn,CG,AQ,Ok,Ad,Ak,MD,AfV,AfW,Cc],[3,Aix,Aiu,Aqm,Ayq,Ajd,Ai2,AjK,Al9,Aje,AjA,Ama,Ah8,AjF,Aiv,Aja]⟩,⟨[AfU,AA,Jy,AP,An,Ag,Bn,CG,Aq,BR,AQ,Ai,MD,AfV,AfW,CL],[1,Aiy,AiD,0x36f926fc0130d3b88bb5363fece73e8141f80,0x504207fb8feb255c5e70ff365d6920c86bb80,AyR,AiU,0x5a6828e250ec55057ebcff70f14d203b40780,Ajp,Aid,0x5dcec0894c0f02bf0e42d851a0277a6a99b00,Akj,Aid,0x182692e3cade45719407eb82e52606e2b5834,AiE,Ay3]⟩,⟨[AfU,AA,Jy,Az,Bn,CG,Aq,AQ,Ay,Ad,Ak,MD,AfV,AfW,CY,B3],[1,Aiy,AiD,AjK,AiU,AjK,Ajp,0x188af47771f1143f7e092926e341d7e8a7540,Aqe,Ayk,Ajh,Aid,Ajq,AiE,Aja,Aja]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Ok,Ad,Ak,MD,AfV,AfW,P6,Cy,B5],[1,Aiy,AiD,0x6762d3213d2fce3d69da6e400974d9a175c0,0x3bf9f65dc1ac958c7110f257e7a7b9a2a5d40,AiU,0x1b3efd4208567b187e5909dc4c8989eaf1fc0,0x17337cccd8dd6001ede2c337d0c796a9c11c0,Amb,Aid,Ajq,AiE,0x112a523e56046401f15b98514df378000b150,Aja,Aja]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Ok,Ad,Ak,MD,AfV,AfW,P6,Cy,Cd,BK],[13,Aqp,Aqq,Aqr,0x387b60968ecd3dcaf10778ea252e9034d66840,Aqs,0x11b54d88dcced3da48475edcdda303d7a4ccc0,0x1747b5a33a2b4e2b2fa937c37a2ee6a12cb6c0,0x4225bc06c7b48c02fe7327a674c00d3b617d80,Aqt,Aqu,Aqv,0x9848295dbec2117f5b9729beec91548c93110,Ai9,Aid,0xc2e28a72b687472738aad28d9830597ef7c00]⟩,⟨[AfU,AA,Jy,Az,Ag,Ax,Bn,CG,Ok,Ad,Ak,AR,MD,AfV,AfW,Cc],[3,Aix,Aiu,Aqo,Ajd,Al9,Ai2,AjK,Aje,AjA,Ay2,AyN,Ah8,AjF,Aiv,Aja]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Ok,Ad,Ak,MD,AfV,AfW,P6,Cy,Cb,BK],[7,Ay5,Ay6,Ay7,0x1fc6b4150130cda17770a1761e094c7c3850c0,Ay8,Ay9,Aza,Azb,Azc,Azd,Aze,Azf,Ai9,Aja,Ajr]⟩,⟨[AfU,AA,Jy,AP,Bn,AB,AaQ,Ae,Ad,Ak,MD,AfV,AfW,Cm,GX,CL],[9,Amh,Ak2,0xfc1efdd8b4b683c0590915db32f1c7be3d232,Aqn,0x18c786e102818beada88fc0e10793848624,0x3c7c02162dec8a874df0a941f7846b81696a,0xbc415a7f42a79dd57c504d3d18b5407d13cb8,0x1dcb4cb4e3c0b67e08b54752dc4abcd8ad35fc,0x1a3bf727e8628fee57a33d3dcca8b81e918ae8,AjS,0xd9e9d45c1c63d2f309b48e0173b11081bbbee,Ak3,0x6d14abb03a56eaeec273fd9c38fbafe0408a,0x240ba2ef4404ac740486a601b92e1a413a19b2,0x2a6fd8fe976fc43801eb71dde084d98f5de1c8]⟩,⟨[AfU,AA,Jy,Az,An,Av,Bn,Ok,Bd,Ak,MD,AfV,AfW,Cy,GX,B7],[15,Ami,AnG,0x1267a039aa18e0640c5136160dace9d26d0238,0x164ec181e9d88ca393cc6b2197b0bc7a2ca040,0x34ea777f47775eab3b83a115532a5db552140,Aqw,Aqx,0x193aa166fd4d1a826b86f935b334e92a1f9ea0,0x6741deb2963274bf101e379602ac4f56808400,Ajd,0xa965e9de3c7548307bb22cae167d7189aabec,Ak4,0x8ec4d672a569ea7d4b82ada3cad1830dea68,0x34fe0b0be79945704758d515791d0936653ac0,0x11a6f40591760251e18dac0a869f511aa0398]⟩,⟨[AfU,AA,Jy,Ag,At,Bn,Aq,Bd,Ak,MD,AfV,AfW,BZ,Cy,GX,B5],[405,0x358df669c1c62c71c9649efa5d26d68ec535c0e,0xa55626f0e652e3c55519efd24c3e2610edbc04,0x6bc0eb6d18d403abed823cbcbe3fb72c2b5180,0x11b6fba85ff4b535d0547180dcbe0c247fc5e0,0x57a82ecba8f6af32ffbaebeb8d2db71ef57e920,0xff2b28cd91bde86ad0cf4a0e4c36a589f4b730,0x3534bcbbb184b115de27124b36eb905cd4e3500,0x9027c797ebf5f8c7c3e668953870e13a92efb00,0x59b0fccef9d29f4ac72bb5441321e35ecc3400,0x11ddbfaa70605e9d1d0bcab65c5f3af985021e4,0x2f9aa2251e057cd6ebe7a9c219e9a24604a18f,0xe2fb1bad760a5bb641b3701ec4025f3f848b40,0xf66c1f7a4cb58af30619cf44a4e042bf59880,0x385afa4a860a5f1ade17da0b61ec878306fc360,0x1d71bc6fd81df6f633343dadbf42ed83708180]⟩,⟨[AfU,AA,Jy,Az,At,Bn,Aq,Ad,Ak,Cn,MD,AfV,AfW,Cy,GX,Cd],[13,Aqp,Aqq,Aqr,0x734e0dfad96c085e0d55fddca42c096a951c0,Aqs,Azh,0x28fd032c16fa220577f096a057d1ea78d18380,0x30706e7deae5b828b62bc8c9971d0963bcb0c0,0x8daa6c46e6769ed2423af6e6ed181ebd26660,Aqt,Aqu,Aqv,Ai9,0x1c3db04b47669ee57883bc751297481a6b3420,Aid]⟩,⟨[AfU,AA,Jy,Az,At,Bn,Ok,Ad,Ak,MD,AfV,AfW,P6,Cy,GX,Cb],[7,Ay5,Ay6,Ay7,0xa5a01be84231a9cb5bf194b6654baf90c6460,Ay8,Ay9,Aza,Azb,Azc,Azd,Aze,Azf,Ai9,0xfe35a0a809866d0bbb850bb0f04a63e1c2860,Aja]⟩,⟨[AfU,AA,Jy,Az,Av,Bn,Ok,Ae,Ad,Ak,MD,AfV,AfW,P6,BZ,Cv],[1,Aiy,AiD,Aiz,AyC,AiU,AyD,Aiz,Aqj,Aql,Aid,Ajq,AiE,AyE,AyF,Ai9]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Ax,Bn,CG,Ok,Ak,MD,AfV,AfW,P6,B4],[1,Aiy,AiD,0x5dfd9654f41f90f2603338655d8e185591900,0x4d9d8d0c6555848976d5b9bbedd568b778880,Aiz,Ayp,AiU,Aiz,Aj2,Al8,Aid,Ajq,AiE,AjL,Ai9]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Bn,CG,AQ,Ok,Ad,Ak,MD,AfV,AfW,B3],[1,Aiy,AiD,Ajd,0x340c256fd3e688aa5c3b153b1e19e0dd156a0,Aiz,AiU,Aiz,Ay4,Ajp,AjL,Amb,Aid,Ajq,AiE,Ai9]⟩,⟨[AfU,AA,Jy,Az,Ag,Ax,Bn,Ok,Ad,Ak,AR,MD,AfV,AfW,Cu,B5],[11,0x1745e8def23b925db1e8b9649533a4aac3afb2,0x47d9964b9c591e1547bf6b6113dbcc469107c,0xc7865809bb18928129c2651db671a7e13b840,0x8dbc07993eee0533cc1f24c4119786e7fa000,0x1140982e6e9b2d9cc44200bbb028e787dae750,0x2617c87be6d199e254957f2cd79572580a9ae0,0x6ee35928a986fdf80ee3e0f8f072c517ebed0,0x1bc07e57b03b36c2a97adeee45209a14bc61b0,0x2b7d0198e9d987d8554fdb1ddaa6b31fde9810,0x1916b9413909553e3111e42a473d9725c70e70,0x26fa1bb08ae7db07d8222a1c51a3451964c00,0x7c39ab80d700ac67d22d53f7218f3120b069c,0x14afeb70d75165a89e24330412d8925ee6d51,AkD,0xe2c6728ecb166eb946983ad34f58d7d99000]⟩,⟨[AfU,AA,Jy,Az,Av,Bn,Aq,AQ,Ad,Ak,MD,AfV,AfW,Cu,Cd,BK],[25,Aj3,Aj4,0x856e0327443e12e5c329519c948fa600625a00,0x436d567b3230800611525a37ecfade2134f380,Ak1,Aqy,0x4c9bee98dae54e4479ecf3dc5d8864ccb7ed80,AkC,0x7edda71c0e0d1851534c25648f3f1ea9055780,Ajr,Aqz,Aj5,Ai9,AqA,0x1a93416cbbcca0f9b645d6e4c34c694b7ee000]⟩,⟨[AfU,AA,Jy,Az,Av,Ag,Bn,CG,Aq,AQ,Ad,Ak,MD,AfV,AfW,Cc],[3,Aix,Aiu,Aqm,Ayy,Ajd,Ai2,AjK,Aje,AnE,AjR,Ama,Ah8,AjF,Aiv,Aja]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Ok,Ad,Ak,AR,MD,AfV,AfW,Cu,Cb,BK],[13,Aqp,Aqq,Aqr,0x2ef6de00b2e11cb2fb4e064e36657aec0d3730,Aqs,Azh,0x20cc383916176f432562aa5f68f7fbe9f5e7d0,0x38a13970ebc86aeb08b9b50a85f6f7f2984c70,0xdf262d2a5e39141941a6bc20f55d180090110,Aqt,Aqu,Aqv,Ai9,Ai9,0xd49a0b65de6507cdb22eb7261a634a5bf7000]⟩,⟨[AfU,AA,Jy,Az,Ag,Ax,Bn,CG,Aq,Ad,Ak,AR,MD,AfV,AfW,Ca],[3,Aix,Aiu,Aqo,Ajd,AnE,Ai2,Aiz,Aje,AjR,0x9846f4156c6fdf9c9b96e71743462f8739d40,0x8fbf3b19248b93902458bdaaad4ee8c653540,Ah8,AjF,Aiv,AkB]⟩,⟨[AfU,AA,Jy,Az,Ag,Bn,CG,AQ,Ok,Ad,Ak,MD,AfV,AfW,CY,B3],[25,Aj3,Aj4,0x42c860c0d8a76c571cc7c8e868e6b2c6d5cae0,0xb6aedc8fc12724ee10b9e8bd20782143822e0,Ak1,0x2bf2852ee08287b95ab08bd0c4d7ae9e658520,0x377982a81c245b19867fbe1e7e222479d9a790,Aqy,0x3f1293817940c2460cd16f06400446e94f0c90,0x6731d02fbd8be33a16692a6bdd886a8d579540,Ajr,Aqz,Aj5,0xd03095bf4f9a22a970ec54ec7867837455a8,0x1f47b903eeb0bf7598baf62e7df8e1f138c58]⟩,⟨[AfU,AA,Jy,Az,Ag,Ax,Bn,Ok,Ad,Ak,AR,MD,AfV,AfW,Cw,B5],[5,Amc,Amd,0x43bde3e0b2da71c0241c0ba5075a65bc734c0,Ajr,0x7d78afdd52f434741ef74b26758693dc097b0,Ame,AnF,Azi,0x13032ede0daff92cb19996388690dfe228d8f0,0xdab3e257591518ea46272c0e563f6679b1c90,Aiz,Amf,Amg,AyP,AyQ]⟩,⟨[AfU,AA,Jy,Az,Av,Bn,Aq,Ay,Ad,Ak,MD,AfV,AfW,Cw,Cd,BK],[19,0x2832ef528b211416334c28f38d5933b297d262,0x7c1abdc86b25910d7bed8aed7f6460d6fa81c,0x666ce17dbe7a01c26e828191b0b6807da3aa00,0xab3bdaa9ccc23c3c11fe930899c12049689f80,0x41cbfd331a52c3fb4c480a362e8dc580cc7fe0,0xbf88b1463c17b6ac76cf6d50e523546f23250,Azj,Azj,0x6081b1916ae0d22a28dfa68581ff95f2336a80,0x4352ea02644aa8df00f53176bb8e601496c00,0xd692283ba1e9e3f9253705650b6bb1f2a513c,0x23bb7f65d100f569112740d87da49fbb319e9,Ai9,AkD,0x1509e920bf5754c5b04c9f751a9c7e066f1c00]⟩,⟨[AfU,AA,Jy,Az,Ax,Bn,Ok,Ad,Ak,AR,MD,AfV,AfW,Cw,Cb,BK],[5,Amc,Amd,AyZ,0x12ea3b95ce19dbaf4de1e391b8b83fc7e01fb0,Ame,AnF,Azi,0x15c7db040bea9f46b49631f05ae8d584b0baf0,Ay0,Aiz,Amf,Amg,Aja,Ay1,Ajr]⟩,⟨[AfU,AA,Jy,AP,Ao,Af,Ok,Bd,AaQ,MD,YC,OE,Ahc,H6,BZ,Cx],[20975,0xad598a73298b89ef8628442c5fb1aa404dc0c24a,0x2172cca4b5e7827fbc769e15c43d3708c86425cc,0x2e7c60e5d6cb0a0e122ecc8051788a71b07eb5e90,0x128f901e9f373157b64db4edeaff1a420420bc40,0x12e4bcd8469d5ae5e2c256aa632979ef310eff5a0,0xaafc635ca28e361f2e6c13efed366c2bad47e1a0,0x3f168152c7deacaf848c42debafe36de200182c0,0x136d7925f559f8ea3c52a20237884f2e63ce7e0,0xc346e5af087115e5bce3607c34eefa329576570,0x5f0b20617dd5b6023c58ea72e899c6c2d53f690,0x699ea57dfe74dc7cf57a60340a1682d4f452ccb8,0x9a16b3f496b4ec6321eae743e34897559a7273d,0x31b5e67e309ba0e813b629ed7d30c2c154a4f12e0,0x149e2731f56f4cdba68c07e3839718192fb432d20,0x7404cd4f531c7094a22232743b77e9b51fa5230]⟩,⟨[AfU,AA,Jy,AP,An,Ag,Bn,Af,AB,Ok,MD,OE,Ahc,P6,H6,BZ],[3,Aix,Aiu,Azl,0x343a17e3fc4bf4eb773e4ffeded5b7d6436100,AnH,Ak5,Ajh,Ah8,AjR,Ah8,0x6d33f9c4847d22467a1f60182588faf406190,Aiv,AjA,0x2c439d3161a7739386003479a9f213d3c1c900,AqD]⟩,⟨[AfU,AA,Jy,AP,Bn,Af,AB,BR,Ok,Ai,AaQ,MD,OE,Ahc,H6,BZ],[940,0x7c4ca760ead570a2f6323b41ee53d2617ddebc8,0x17fbe79fc8ead6c4ebf32b7af35b303048697f0,0x22980e2d0e791b4e60f6183acea7c0b89b4d616c,0x5e3804a957a7d3795fc2e11e520c1262d0f363c,0x6d3b5e780a94b9adfb444bee44a390507ef6544,0x373e7d9e40890fd04170f7d4ea5eb4f0d9ed40,0x5cfe5ff215b8c135b362db187136c5aa129c94,0x70c3d2533af8977be35a7610fae8005a2851e0,0x1735c09790e00afc2162a560e3f7f0c1b30d78f0,0x13fa6f32ea0e978a0a534e5b8a15b12dee3764,0xd02c2b29146d97a413cdbdfff9d68e24b73000,0x6f1bdd348627bae4713cd80a6ef34d7f062d703,0x6e7d068f09a147ad4c9e6d8ff04a821dc537c4,0x30c825db11e9be883f6b73bcdc8dae08b63eccc4,0x1892921d81ffbba4ba8f6b4bfa7f72673028b4ac]⟩,⟨[AfU,AA,Jy,AP,Bn,Af,AB,Bd,AaQ,Ae,MD,OE,Ahc,H6,BZ,Cu],[369,0x30cb4c993ec59ff5e500a79a275c4654918bff6,0x96a3d3d5cc29636f866cf6f2cdffbc485011b4,0xbe0d5018a379a87047cff9672cc12cb4c5551af,0x136375c024f7a31da09fac15b04b3e668020514,0x3c7a0a37fd82b83e597108bb3c6ca154fed5d8c,0x1489f5c2f290d5e045a6de5aec62b5cb8d03e8,0x32e5f85fafbe8d174ee059d83855029cd2918e8,0x9afdc558d5ae22fab7b8b1b90a43537b9e1fa,0x187d920a52183321ea0a06ff00cd36d65bdf368,0x51b802c7f4aed56643b05b32a557c3c8262400,0x19d801c4d9d491d0af34984019e48e9e0a9057e,0x2b5f608837cc1c68cb8ecdde5be03e840f98e3,0xe29d5492829fd34a52a7cd6d54dcf575b2c7478,0x2fb59813f8dff3e4c767276445796f81a9c2280,0x100f3c022d06ac7b7dcb6dc28384372ab5bd15]⟩,⟨[AfU,AA,Jy,AP,An,Ag,Bn,Af,AO,Ok,MD,OE,Ahc,H6,BZ,Cw],[3,Aix,Aiu,0x1ae65c281dd77ef9dc6f17791cb97eb9646d80,0x1257f1462673dae048721134cc3ab196019d00,0xf2110730a1393406e0863df824013e3e3e180,0x3da4ac3ff76940a4bb08bf19e38f453bb1e60,Aql,AnI,Aje,Ah8,0x9510dbe79e3013bd0b88226f4a7b98e544690,Aiv,0x3cdfa6155707582f97ebdac8a401d5a2f11500,0x12cf666b195a25aa8c375f603c8f7cc0710880,AkD]⟩]
theorem ACz:WidePrice73.allOkay73 15 ACy=true:=by decide +kernel
@[reducible] def ACA:_L:=[⟨[AfU,AA,Jy,AP,Bn,AB,Bd,AM,Ae,Am,MD,YC,OE,Ahc,Ahz,PT],[2125,0x118fefd1b18522b91140cca0b839f8887f7c7dde,0x36381a98e012e2cac9245b7c131397265771364,0x46153fc1d154886b78996e97e5dfb01967dbbc00,0x1cbedb3296d0e54e2802a18390dd69492a2f3c20,0x18950886a18973f2fbdd674886044fe8273b880,0x18270ec13a3c7466f358cc1b52ab49d1ae9c980,0x2ccbd3494e3889d71e81cce17515c65cc3c2d780,0x70b17a3b56723e94d8e838c87f31376c66613f00,0x9790df008a503ea31be1cd4e4e7b7aaefcb23900,0x1d48259f4fa56c42fb0a975d75c8eea55aaf830,0x217f745d89b89164b15f23ba5da3398911bd0,0x1de3f10b6c753f6578506d1d61ba8637a7fe9e90,0xf9c63650f92c9880f560b39874ff95ce319537,0x4d49c8d0ba5b0e163de8f38aa2241f6bc85b80,0x69429acb2873ed858e2a73ab243affb51e059800]⟩,⟨[AfU,AA,Jy,An,Bn,Af,AB,Ay,Bd,Ae,Am,YC,Ahc,Ahz,N3,Ot],[15,Ami,AnG,0x891006bfc20add79984aeca46d35e7cb1245b4,0x1d9799c4485354f4f446e3c675f3015f856630,0x165a4913383ed9f9dc27e0eb0d1e9a8ce62730,0x3020321688e81877bfac1595d7379a8856284,0x56f41d2c99bdd20c69c5dad1226c000f66e3cc,0x191f93cea975cf6a605df9026ce6184945f6c,0x7363e8c373d446516774b406dfcaf0e2564154,0x54d119c142a8d7098559ce4222cf2971c14dc0,Ajd,Ak4,0x50650c2eeb1297bacdf9833af61380ea797c,0x19d7ef3a3179c9e749a6b4ee060e081fa328c0,0x56d871ebf5851e065b4c4ec30bae1ac7a869d8]⟩,⟨[AfU,AA,Jy,AP,Bn,Ai,AM,Ae,Am,MD,YC,OE,Ahc,Ahz,AW,EI],[25,Aj3,Aj4,0x2d92075f6fcd3c400b0e538ffda889e0a9780,Ak1,0x8879dd1109ca02c85f82fda4435419c347d780,0x19c8ca66cf0e4dacdbabaeb7fc2b48a94993f80,0xcf79d81a5fe1ba86c7fdd3cbc9cccb3e3d8f00,0x2eead77ec69818a21ac28c25addf246b745b00,Azn,Azo,0xac4a3ad949d6975b405760dd7db2e0d2ea650,Aj5,Ajr,0x1bebe39075781caebc3bf32a1c14a4f39cf1400,Aqh]⟩,⟨[AfU,AA,Jy,Bn,Af,AB,BR,Ok,Bd,MD,OE,Ahc,EJ,P6,A9,Bi],[61,0x810f51316dd5fd1eda9632a2241e629bb1887e,0x18e70cd17a8d6eca48ddfb08eb3f16ccd24424,0x308344ed1eb1ad715455b56bc950f61636b20,0xd035dda616cdc6274b6c08d07a906ab5630700,0x71b9e39c160568e2dcbab7e65d1d8d6818f80,Azp,0xb6ba6332da4094053326a4d8a6c9012f1c64c0,Azp,0xd8252530199161889749181167a0adbb5d400,0x1a463336e58015cd469caf697516cc86908b90,0x72b8482befdaa81b6cf74973ae53e5dfba407,0x6bc32d3e862373e26572b3c04831734ee3ad40,0x904b9734c2679bff39a063f6bc2cdcdf8c1410,0x23e55c0e5f7e3b83628cd63094f99f9d9b70000,0x2a3071d311139a289bb83203f5fabae5d4b3940]⟩,⟨[AfU,AA,Jy,An,Bn,AB,Aq,Bd,A0,MD,Ahc,Ab,Bq,A9,G5,X0],[3,Aix,Aiu,0x149885e777f1c98e53a95357b0f4d19a825400,Ai2,Ah8,Aje,Akj,0x9a4a2795520d6df8f3d07ffddefd916593280,Ah8,Aiv,0x1eee2542eeaf5b839c1cbe675b1b1ae2ef040,Akj,0x176460667948ba419c4bb71e3485107afbb9c0,0xdbfbded2427e3620d0eaf1e56953764a28740,0x52b2fd8704b8ec7db87bdc9346934d320a1c0]⟩,⟨[Af8,AA,Jz,Bn,Af,AB,Ok,Ai,Af6,Ah,HW,Vn,MD,ME,Ahi,GI],[1305,0xac908bc68cd3e48b1727c75f9deeec3dd0c9a66,0x214c0449674606c2683fe3da5a0567aa8535dd4,0xa1791c69dd58efbe1916ec6a6cc0d554224c420,0x78fa2509edc1ef747443611acbeeea816684780,0xd065dc68d4d6f3028c386c4e30c244b7bb5d40,0xb15963b054745e56bb86d78be3ca727cedc2f0,0x2004ed6bb12d2bceed0889b0ffd32fcf3be4c020,0x1d6cc91ce0113b3cfc7a909d7c4478c7d1a0c246,0x7ded47613ee5d2119c17bf02644caa8ed140860,0x58bebc50a3cfd23d399e1aad987a7771bb2a360,0x1ade83b1e1d376885b5506e333b43c1f182240,0x12101677e7a51569b9e3780f7cbdef91503c400,0x9d777d07cff9518631f8c52233f9a30dc11927,0x99640a77999fe798149522ffa8d46036f27a5b,0x1bdcc1b49ef1bd08b47a01d704475afc71ac4820]⟩,⟨[Af8,An,Bn,Af,AB,Ok,Ai,Agb,Ah,Ac,MD,Agd,Yq,Z2,I1,Ab],[3,0x2f4f50cdb39b204babb8d473b2eae88e157b00,Ak5,Ajh,Ah8,Aje,AnI,Aix,0x177fea131f490f1d7da5d3c6b7fb7941756b80,AnP,Ah8,Azw,Aiu,Aiv,AqD,-0xa38668de8e3d4e1a831e6c83f9b56377eac60]⟩,⟨[Af8,Az,An,Bn,AB,Aq,Ok,A1,Agb,Ac,Bk,AF,MD,Agd,ZG,Ahp],[3,Azx,0xcac0fe37b1b01a3353ee0c3cdeeebf5731840,Ai2,Ah8,0x5adf31e40c732a648ec16a2d42d2e538f290,0x18900decd62f129d5e0c3dfe2795076d258c0,0x7ec7603fcd6c7eb1e6a7293e305e5a50f3bc0,Aix,-0x7e06fd1d7cbae0325b090db2662a2b3ce99f4,Ajh,0xe355894b3fcf1dea495a7a8f1f32444d1a8c0,Ah8,Azw,Aiu,Aiv]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,CG,AQ,Ad,Ak,MD,Af2,AfW,CY,B3],[25,Az6,Az7,Az8,0x7d7130c6f965429fe9b87d9be3a9f148d6560,Az9,0x4ade2db13410f983ae7f8712cc08fe2ec29a0,0x412c0b177aa09e917687f200e4e06d5429510,AAa,0xbedec488c997f6ced17003a5e985e158d27c0,AAb,AAc,AAd,0x13d511a8ed5c552f06c137ec19b0350d7d18,0x3c4aadba580629459c88638cf9642abbf348]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ad,Ak,AR,MD,Af2,AfW,Cy,B6,BK],[5,AjT,AjM,AjN,0xe39648200d3afabb4f22c0fe308405be1ec0,0x2068ed73e4d989fc0846b51e39671dff4c4f0,Akk,AAo,AqX,Ai3,Akl,AjO,AAk,AAl,AAm]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,CG,Ay,Ad,Ak,MD,Af2,AfW,CY,B3],[5,AjT,AjM,AjN,0x1004546ceccaf7a6ae3618fdb890bf4baa440,0x1254ec0d16867fe8562d2ca69c05a5a3e140,0x16e63c83e47ddf951e0be1f46739163ecfd80,Az9,0x2febfae46953dc3b0c4e6dd6a1c3591244fe0,0x16528d5a74296f9a33980c731845cca6d8400,Ai3,Akl,AjO,0xa4e9d45fca7a6386e1bbed103ded5048170,0x5b7bc34446c0cabb28c937a66587156fb70]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ad,Ak,AR,MD,Af2,AfW,Cy,Cd,BK],[65,AqZ,Aq0,Aq1,0xc6dcb1bc80946b7112f47bccee13974392a60,0x192bb455f5746022b3d618935b6b16d2abdcb0,AAq,AAr,AAs,Aq2,Aq3,Aq4,Aq5,AAt,0x823fbfd6056c2da8151793616b67f7cc24c40]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,Ax,CG,Ad,Ak,AR,MD,Af2,AfW,Cc],[3,Ai4,AiZ,Ai0,AAi,AqV,AnR,AqW,Aj6,AAj,0x76fe69f59029ff1a28874f889a213e50ee90,Aiw,Ak7,Ai1,Amj]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,CG,Ad,Ak,MD,Af2,AfW,Cy,Cb,BK],[7,AAu,AAv,AAw,0x105ca2c5e45e2294e3f61be81b5cc2cc3dacc,0x27cdb34989a85938e9097e8998f2066717de0,0x451a0e71169f2bca173840be9419cd006f30,Aq6,0x3afde01d044d15b8d0d86351c93cd40b17950,AAx,AAy,AAz,0x610019c886d584467868197356377ae97ac,AAA,0xa759136cf9cb48d3f486bf0c4099f2da4ed0]⟩,⟨[Af1,AA,Pc,WJ,An,Ag,Ad,Ak,MD,Af2,AfW,Cy,Bo,Bq,AE],[1,Ain,Aij,Aik,0x15150cfc6e68ed66f36137bf862dc5114ba60,0xda4bc6184e687267a7ef404a4c2ee593df60,AiV,0x19b0af7f50576629771b8c03814f042ad880,Ah3,AjB,Ail,Ajs,0x8a04944610739f2cb02db87250f63b3ad8d0,Akm,0x11a3db9925a24e931d6189d190ce7b4723cb0]⟩,⟨[Af1,AA,Pc,WJ,Az,At,Bd,Ad,Ak,MD,Af2,AfW,Cy,GX,Cd],[65,AqZ,Aq0,Aq1,0xc56834c5d2ee84142eff8931f8ee0edc26e38,0x4663a45e4f63dfbf179eb7ebf55dfa9584404,AAs,0x16907c0f6a0c3ec5291d77a886af60dedcb9b8,0x226b0ad43f0f30624c8e7c89b125b541144c80,Aq2,Aq3,Aq4,Aq5,0xcb8c5e21b01bdc20f4a030834b11033080894,AAt]⟩,⟨[Af1,AA,Pc,WJ,Az,At,Bd,Ad,Ak,MD,Af2,AfW,Cy,GX,Cb],[5,AjT,AjM,AjN,0xc047f46380b58fe02c6ffff84be22e5b9a58,0x54ff7d81d9fe9d424ba54f427b0a9a51add4,AqX,0x177ae057233025f4d92b9394d4f2d3f6e0618,0x2d38c9de58a74f2f51a3ee677f7ee2e5a8180,Ai3,Akl,AjO,0x345cf4c1e7d4cbebf247078c336fad6d320,0x1130b56336a0870e699d677d43b158175e4a4,0x1100b83d837332dc82052d18deab0f5b8d0]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ad,Ak,AR,MD,Af2,AfW,Cu,B7,BK],[5,AjT,AjM,AjN,0x2c17677c89a64b17f2da2eabe808a462a4d40,0xdd023f09d138a5ada110bcb05dc05332a170,Akk,0x33cb3c229ba3499cbd3801d91264115c1e230,0x200e4717d622a4d0eb73fcbfe56b024808450,Ai3,Akl,AjO,AAE,Aq8,AAF]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ad,Ak,AR,MD,Af2,AfW,Cu,B6,BK],[5,AjT,AjM,AjN,0xf1edc7776cf53a931942286cdcc7fd3c6180,0x2120809ea9a2d9fa059513e3c2041d92693f0,Akk,AAo,AqX,Ai3,Akl,AjO,AAE,Aq8,AAF]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,Ax,Ad,Ak,AR,MD,Af2,AfW,Cu,B5],[11,AAG,AAH,AAI,0x29189155054a3be4aa49aaad0f178b19071a0,0x1655cef29e65a605a28d2de282d00f6a15200,0x11c49753d220b084dbf562c3a87f46202c190,0x3dd60d640516dc7835c445130c97479bc3810,0x51889d4692fd2a8d5256976ab1ae6a133f110,0x284a20fb9b3ef67a03d26fc1e99f321ce1770,Aq9,0xf2373f4496c0adb4cff7ca68b62443de33af,AAJ,Ak8,0x19a3c25d34ec516d010d5078a9f20a2bfb00]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ay,Ad,Ak,MD,Af2,AfW,Cu,Cd,BK],[125,0x1905b62ee7fd736651f8ff3bfc297420122f07,0x4deaca7174be773246ee0019dc1f4e587c438,0x1dac23d6653dc1e803ef6d07ce510ae0475c6,0x1af2086893cc9467b8f22756e1e66beb446060,0x328ba1ded647ea9e4d07747e01d32108519c00,0x4429c63fb29fcd1f27428a321974cfdc7e0,0x2bed10a252b22eab0f28fc97aa820e8236d560,0x41d4a43fe76197d224af227b882c3c6f06db80,0x3213d79e0b5d8f08e60e012babecbbdde63c0,0xac073cef425764192528b70775b9c1a7fee39,0x1710f844fbb13a2f9e4ea5e7508aa7864b08d,Aq5,0x3dcdf5602830feca24d9b3825a19e7973080,0x12f79d4dd755afaacfccd66522f34f9ee43a00]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ad,Ak,AR,MD,Af2,AfW,Cu,Cb,BK],[65,AqZ,Aq0,Aq1,0xd30d779391f2bb4ee528c6eb008090087e960,0x19b562b6090b5c2131d0dfa781e0d6810190b0,AAq,AAr,0x281a8cf3ead7cdfc245537dc516142671bf50,Aq2,Aq3,Aq4,0x16e8ab14d56d193739ff134d5680dbdfc5e0,Aq8,0x992c10c444401d52790370b428d47c1d5bb00]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,Ax,CG,Ad,Ak,MD,Af2,AfW,Dg,Cb],[9,Ara,Arb,Arc,0x22b00594494612865b0d6b853a48155af76b0,0x4de7e1a5ea1ca9a2595a3f8055945246fa0,0x256c8d11db92927c37e806ce23b0a740ba850,Akm,0x3297dc691b6fcba82bfdace10a4d3a96b73b0,0x4bb1be7da0497b4fa90e1bb71dfed8c08d1e0,AnV,0xc62d33c3c129484e1e84eb6cf21dabe458d5,Ard,0x16e2f9fbd28f195555651316c85fcaf7dc420,0x2675a38bcf627a238193f8b4feeb0f41f88]⟩,⟨[Af1,AA,Pc,WJ,An,Ag,Ad,MD,Af2,AfW,Cm,Cu,Bq,A9,AE],[5,AjT,AjM,AjN,0x7b16c3b057da2fba27ad799b6b183a53944e0,0x54461b972ab7439a4eebfb9968a00a58fd1e0,Akk,Ai3,0x5d036d5ef744200223ee01bc1ca9497dcb61,AjO,0x36abcad6c8adf7fb7f03bf1dc47d6e3c4c0,0xae63e761e4363a48cbff8609fcb8405d5c0,0x334b276c018ec0af034ea1b060763aa7a44c0,0x33b152a8c7352496e1046ec29c20dd635e270,0x6ea9d97279e68bc8f63b58ff81e07de98b2f0]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ad,Ak,AR,MD,Af2,AfW,Cw,B7,BK],[5,AjT,AjM,AjN,0x2b6f209555431719caa7ad21802364c674f80,0xec4e829a3754a582bcedf7d115804a1fb570,Akk,0x33aca39b7ad7119d13004762d0f4916e43fb0,0x1fb27d8273bdfcd1eccccd5d211c827e79cd0,Ai3,Akl,AjO,0xc3d02d9eb499977497dc8e6f9665f24100,0xf42894ca25f194cac1075bcfaa0e0693be0,AAS]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,CG,Ad,Ak,MD,Af2,AfW,Cw,B6,BK],[1,Ain,Aij,Aik,0x2b510281938c86ae47def39556071ca66034,0x6c4d0c1e2e26ecb33c716eea8869f6de7a30,0x9df26a270f22ad3ba2c9b88f095f8b6eb50,AiV,Aq7,Ah3,AjB,Ail,0x5148256e6c6c3b6b7cfb80e720944490ec,0x2e3302638311df234a4ae8e2e1dad00ee74,AkE]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,Ax,Ad,Ak,AR,MD,Af2,AfW,Cw,B5],[5,AjT,AjM,AjN,0x1015c67ad952307016a92329b94beebe04190,AAS,0x8138a9a76c90a6aef9e159ec0f4089a42970,Akk,0x23b1eb7fd772d9e9e2a4a68a11e4c009ada90,0x166922f5fd06050bf8a1f662b270ad219c3b0,Ai3,Akl,AjO,0x4ceb47179ec4f4470327f169fdd61e83f10,0xb37a508c727639fb075d334ca59e4733dd0]⟩,⟨[Af1,AA,Pc,WJ,Az,An,Ax,Ad,Ak,MD,Af2,AfW,Cw,Cd,BK],[3,Ai4,AiZ,Ai0,0x9ed2e902ec90bf80e60bac4dcf3e17fc7124,0xbd926920eb55052017010d0499281b7168,0x14662492ccc4b7023f5824ed9a27034d25160,Aj6,0x19483b7a266a2de17e1398479f63364de5890,Aiw,Ak7,Ai1,0xf3d8704b4544b24276f282b561bccdb2c4,0x17198131c188ef91a525747170ed680773a,0x7c6cf1b0f8c71faa4963f2d9330b245182a8]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ad,Ak,AR,MD,Af2,AfW,Cw,Cb,BK],[25,Az6,Az7,Az8,0x4c7e41303172c246230ea4415a35e31628df0,0xa93862ef281cd1d80e713d4e752591bb9eeb0,AAa,0xd2af44f9eaca2901c54df4ff859019de78cb0,0xf6cac5dd07a62ead2e5b305f7ea549dcfad0,AAb,AAc,AAd,0xb74558a6ab68c9b9cff89a6ab406defe2f0,0x5b8f37cbce3a97cc0862c26ddfc54277674,0x406b56f56b17cee0b02d689a5830b35c28fc0]⟩,⟨[Af1,AA,Pc,WJ,An,Ag,Ad,MD,Af2,AfW,Cm,Cw,Bq,A9,AE],[3,Ai4,AiZ,Ai0,0x4be5a11ff3fc58eb5898e122916b188cd7760,AAR,Aj6,Aiw,0x3d41fa7409e42b6d28bb96d46118214e64e7,Ai1,0xf5d15c3e196288f9e357edda96c08813e0,0x82caed896b28abb698ffa4877d8a3046050,0x22dd08ad191552938390c48e0f6674b392bc0,0x1ed8656b6bda08658e694293419489f8545a0,0x4a9297b6dfd67833fd4d2fae9292882a1a390]⟩,⟨[Af1,AA,Pc,WJ,AP,AB,Ol,AM,Ae,Am,MD,YD,Gw,Ahc,PV],[5,AjT,AjM,AjN,0x574974bf437b04c6275dc66d764ffb95cfe40,Ai3,0xe13e71afae7b243096afb2d57223becbecf0,0x1c0f26b09a73ef8a1e0b029f5d2dc93fbfc00,0x8c7d107dbafa97aa7fccf49374124b723a7c0,0xc7b75e8c6401ace6891fb8618d347dc84aa00,0x170a338714c64fdacaa5c66554fc7ad7c750,0x9027f6d6d6115ed76aade317f7211df3270,0x29a00d9ebd8f7a1fcd6e376bc5eb2990b737b,AjO,0x8f8069a5d3be58d6583ebf6781c23caf0d420]⟩,⟨[Af1,AA,Pc,WJ,AP,At,Ao,Af,AB,BR,Ai,Ae,Am,MD,Ahc,AhI],[59,0xbcf7ef352e013a71442539b49f6e4e42128a1,0x24c6e2a00c185d1fec3b16935fb4aa1961908,0xe0160c98bf2243a4fae72f34ce6c398f6aca,0x23307860bbbb3d51cebc2b3b2a063eb5c9bec0,AAT,AAU,AAU,0xf88420f570b18e3b24f96d6ffcc8779f7100,AAT,AAV,0x1a74c3d9a40332006534202a0f551280a14220,0x305b3042416e27d1183bd2ee84ae739e04ee20,0x17a2f72decc9db107cf8462f3cab21608b640,0xae3254fa9ffaeeb77c6e9f459373472961ab,0x43d902a7f291e7cbc08ea61ffa40510da474d]⟩]
theorem ACB:WidePrice73.allOkay73 15 ACA=true:=by decide +kernel
@[reducible] def ACC:_L:=[⟨[Af1,AA,Pc,WJ,Az,Ao,Af,AB,Ol,MD,Ahc,AK,P8,I1,AhJ,AL],[3,Ai4,AiZ,Ai0,0x9f3355e4063e07f5d8f2e9795aecc483540,AnW,AnW,Aiw,Aj6,Aiw,Ai1,0xe76ac7f3a33f0c7c6c98d9a8097ca6649940,Aj6,0x332faa4a30da99caf2002378b82159604e660,0x958bf0c2d7050e634e0eab9d78b934eb4753,0x23896208cbd10cbd9f31a8aedbe15166d67c0]⟩,⟨[Af1,AA,Pc,WJ,AP,An,AB,Ol,MD,Ahc,AK,P8,I1,AhJ,BT],[1,Ain,Aij,Aik,Ak6,AnW,Ah3,AiV,Ah3,Ail,Amk,AiV,AiG,0x1a92867457cfd052a91f155b913979378b01,Ak6]⟩,⟨[Af1,AA,Pc,WJ,AP,Ao,Af,AB,BR,Ai,MD,Gw,Ahc,H6,BZ,Cx],[759,0x97ef7b2d32d1cd1745b4b5b801456f3153c995,0x1d91ce9e833762bd313097d8a96ca60d5b30a8,0xb42bc313c2e5954d98eb3bebd04633b41fe52,0x3013c107cbad9c3741ba154f4e1518c41b31938,AAX,AAX,0x42718f71ab2498971054cdb0d7c2191b94ef0,0x48b32ee4aca5aad1c7cf5f92f42585f700240,0x21556337eabe52d8ccfbcd3c44c98c99f7638a0,0x1301215095fa295a8b879e656ff7270a194b40,0xbe7cf37fbbfcfefd021010f5640bf64533c5fd,0x8c0efa052b79c18fbb18f16a1c3fab62a0b27,0x46e7d9241b28ff0fde5fdf69334925b255a9e70,0x21fbf4d0c057358fb8630115b31dca9040d5f30,0x5276ab5983ec291ff02adc8999c568c77fd08]⟩,⟨[Af1,AA,Pc,WJ,AP,An,Ag,A3,AO,MD,Gw,Ahc,H6,BZ,Cy],[1,Ain,Aij,Aik,0xfda6cb9cae038bd6757e0605e495a78e1380,0x1d86f25969b387e69fcc2295b0ccf83964280,Amk,0x79d6c85cd6cd97823b0d79c7fe9aaa4fc5c0,AiG,Ah3,0x3f5f0162f568b62da515ac348116eef0d72f,Ail,0x1c7ec383abb584b59fcc4f404c68d46c67600,AiG,Ajs]⟩,⟨[Af1,AA,Pc,WJ,AP,AH,Ao,Af,Bd,Ae,MD,Gw,Ahc,H6,BZ,Cw],[9,Ara,Arb,Arc,0x55c25db9ec7396398d04ad770100a7e6a2ea0,0x2c63a15fbff0fba836a50c25988bf2943278,AAZ,AAZ,Ak9,0x38eb74ce356e686f151235ec4f938659480e0,AnV,0x25ef6b0312daf2dd9231a9abc894ab4ce30c3,Ard,0xf1ef25f2dffcba645a0d877c0b6487c0eb9f0,0x2901492fb1463397ddc61b6a10098b50a7b48,0x1cd83aa8db89db9aa12efa87bf304b717a60]⟩,⟨[Af1,AA,Pc,WJ,Ag,Ao,Af,AB,Bd,MD,Gw,Ahc,Bq,EJ,A9,Bi],[21,0x43428d8c6b7e4487c5d081038b2ff076f994f,0xd170f9415a936d74b6778d95621ee712b678,0x4fc26c9e80c6c5a2db795639d8a8b0b0e096,0x9a9728cf1a69fe73708e0397ae93823b7ea0,AA1,AA1,Arf,AA2,Arf,0x182630ac976c56d7b559d2fe5d69554199fe3,0x3e008f0f715950a0c4275fbda54bbe35c7a5,AA2,0x338d816091148db6e4cfb85a04925e87e6650,0x161f340ae19ce8254e51253eab76cf8428d7e0,0x19d13a4ec379ba23b3fd3a60f8bc98d8b487d0]⟩,⟨[Af1,AA,Pc,WJ,An,Ag,AB,Bd,A0,MD,Ahc,Bq,A9,G5,N7],[3,Ai4,AiZ,Ai0,0x36fc8e148a595b3cf267e9ab02803209c5594,0x13732c0bbe884e7f533640fc269ee0a2eedd4,Aiw,AiG,0x10d5e4038fdf2952ded367f937e8458ca6400,Aiw,Ai1,AiG,0x24c3c8dad1bb0590ddaab7fde4d360764e80c,0x13ede4d741dbdc3dfed75004aceb1ae9a840c,0xdccae197b1956321e7c789159f30c257c914]⟩,⟨[Age,Az,An,Ao,Af,AB,A1,D2,Ah,Ac,AF,MD,Do,ON,YT,AhN],[1,Ak6,0xbdaed29de24298b9a580c558d22b52096370,AkF,AkF,Ah3,AiV,Ain,Az1,-0x64f56bb69662f070768c7b45a25233ee618,0x77df8efa141a9713a173b34b205f1cb0a630,Ah3,An0,Aij,Aik,Ail]⟩,⟨[Age,DX,EN,Az,An,AB,D2,MD,Do,Di,AhR,H0,AK,AN,HY],[1,Aij,Aik,AiG,AnW,Ah3,Ain,Ah3,An0,ABJ,Ail,AiG,Amk,AiG,Ak6]⟩,⟨[Age,DX,Az,An,Ao,Af,AB,D2,Ah,MD,Do,Dk,As,EO,EU,AN],[1,Aij,0x3bdc0e458dc42126a67de3761c1d69108800,0x2075f786957b04d61369ced7f2539f3931200,AkF,AkF,Ah3,Ain,0x149d8183a6e00096de59414853b32ec1944c0,Ah3,An0,ABP,Aik,Ail,ABQ,AiG]⟩,⟨[Age,DX,Az,An,Ao,Af,AB,Ai,D2,Ah,MD,Do,Dk,As,EO,L0],[1,Aij,AkF,0x1537c68babd3f40609a336a5f009923424da0,AkF,AkF,Ah3,AiG,Ain,0x95f5088bd38efc6d492a916516921bc88060,Ah3,An0,ABP,Aik,Ail,ABQ]⟩]
theorem ACD:WidePrice73.allOkay73 15 ACC=true:=by decide +kernel
@[reducible] def ACE:_L:=[⟨[Af0,AA,Jx,Ng,Az,Av,Ag,Bn,CG,Om,Ad,Ak,MD,AfV,AfW,D6,B4],[1,Aie,Aig,Aih,0x5ae19e211347ebf76aeefb32304465c6dcbba0,Awc,AiC,Aip,AiC,Anl,Anm,Aky,Ah4,AiT,Aii,Anl,Ajg]⟩,⟨[AfX,AA,Jy,IM,Ag,Aq,AQ,A2,BH,Ak,Da,AR,Hd,IP,CV,A5],[25,Alc,Ald,Ale,0x2aa3cacf728680,Alf,4805839581834560,0xdda1ac49033a0,41557316891968,0x248012cbbff400,0x43f02ae99d600,0x26371823688600,-0xf5760d3029023,Alg,0xd966efb85e00,8302786800772288]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,CH,Ap,Ad,Ak,Hd,IP,Es,DF],[33,5789102001820401,0x3da8b838a2d01,376992446059548,6562565999961120,0xa4f43829f5540,0x59436d70aad20,0xa3190a9066a14,0x5a49ecb435c40,0x433f1cd8047e0,6395162342343456,0x30729a069e1380,-0xfb474e03843bb,478207857988014,0xadbb55f8040,40007889064528]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,CH,A2,Ak,Hd,IP,Es,A5,DE],[99,0x3db379092938d3,0xb8fa28a9e8703,0x4049e2e7dbc54,0x26f8f8602a0ee0,0x5ff874138d2a80,0x51ccda4fa86100,8607741443784252,0x6da32e08e9220,0x4429194b16c960,0xb4fb9299196e80,-0x32364221373af1,0x518c85483350a,471711432947872,0x378d43e295f1c0,60011833596792]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Aq,CH,Ap,Ay,Ad,Ak,Hd,IP,DC,DB],[3,AiX,AiH,AiI,Amn,AjV,AiJ,An9,Ai6,435340624707392,799048707112192,0x3d75900801c00,AjW,AiK,AkG,18185404120240]⟩,⟨[AfX,AA,Jy,IM,AP,Av,Ag,Aq,CH,AB,A2,Hd,IP,Es,A5,Df],[1,AhX,AhZ,Ah0,457204706474528,6386304494982272,7688299504436992,AhY,0x8825c491e3160,Aim,Ajf,-0x3e42d2708377b,Ah1,Ajf,AjG,0x9329d30049080]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ay,Ad,Ak,Hd,IP,Es,Dd,CI],[43,7543375335705371,0x5057f7cdad5cb,491232581229108,0x697082c5fae20,0x34b84162fd7100,0xd4857a5f115dc,0x579fd04043ea0,0x4ed9d1d96805c0,0x4507cfb565fd40,8562530627256448,-6310915717441481,623119330105594,An9,312788950868128,9092702060120000]⟩,⟨[AfX,AA,Jy,IM,Az,An,Ag,Ax,Aq,CH,Ap,Ad,Ak,Hd,IP,DF],[3,AiX,AiH,AiI,582487468936864,71632542302592,Aoa,Aob,AiJ,AjV,Ai6,Amm,0x45ba9f4ec0180,AjW,AiK,AkG]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,Ap,Ad,Ak,Hd,IP,Cz,C2,CI],[65,0x2882c3d4e22d11,0x79731d48c4921,742560878602140,0x330b7d1115f4b0,0x76ff30b65ebc0,8165382382654560,5651547412585620,0x84748e259c3e0,0x2cc07aa07e2720,0x65dcaac60a0c40,-8660090257292955,941924568764270,Aoe,38383706794268,0x8ed3955a35960]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,Ap,Ad,Ak,Hd,IP,CB,C2,CI],[25,Alc,Ald,Ale,5486161300059560,805159421515200,0xb7dc2f9e21ea0,Alf,Amo,4844819956320800,0x272d7cc252a240,Aok,Alg,6108012797512,0xd51ebf75562,0x399aa25f61f00]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ag,Ax,Bn,CG,Om,Ak,MD,AfV,AfW,D6,B4],[1,Aie,Aig,Aih,0x4698263248832ee02113e2dc6dd44285e971c0,0x20b550480b07cefa2f90937aff7bc746fe4b40,AiC,Anm,Aip,AiC,AiB,Aky,Ah4,AiT,Aii,AiB,Ajg]⟩,⟨[Af0,AA,Jx,Ng,Az,Ax,Bn,Ol,Ad,Ak,MD,AfV,AfW,P8,Dd,B8],[1,Aie,Aig,Aih,0x12896da5d6d9e18afab6db0211fb800b25ddd8,0x1e264ba2bc9eef2747b6e26b1a292431abcfd0,Aip,AkY,Awk,Akz,Ah4,AiT,Aii,AkY,Ajn,Ajn]⟩,⟨[Af0,AA,Jx,Ng,Az,Bn,AQ,Ol,Ae,Ad,Ak,MD,AfV,AfW,P8,B0,CA],[1,Aie,Aig,Aih,AiC,Aip,Awv,Anp,AiC,Aww,ApG,Ah4,AiT,Aii,Anp,Awx,Ajg]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Ax,Bn,CG,Om,Ad,Ak,MD,AfV,AfW,D6,Cc],[3,AiO,Air,Ais,ApE,Aj1,0x46f96597fadfad2e895f2848d66cc47caf9060,Ajo,Akh,ApF,0x43c8f77551630b348b481c9a511e45a779c980,Awf,Ah2,AkT,Ait,ApF,Ajn]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Bn,CG,Om,Ae,Ad,Ak,MD,AfV,AfW,D6,B4],[1,Aie,Aig,Aih,ApH,Awc,Aip,AiC,Anl,AiC,Anm,Aky,Ah4,AiT,Aii,Anl,Ajg]⟩,⟨[Af0,AA,Jx,Ng,AP,Av,Ag,Bn,CG,AQ,Ad,Cn,MD,YE,AfV,AfW,Vh],[25,AkU,AkV,AkW,0x5436fec40d36a39e5415d36ba56002e0e9bc3a0,0x176d39736503c462eaee63cad3a2fbf6ab2d720,0xfb0da5397f81d176dc7736aa5acd424ace120e0,AlU,0x8564faca1b1dd91d6698ace28574b5627e03b80,AwR,AwR,0x99ae32a858903012579bbbd00283f9d12ab6be0,AkZ,AwS,0x231825160c0e14dffe5d4d29e8001f3ab5c5c02,AkX,AjJ]⟩,⟨[Af0,AA,Jx,Ng,Bn,Af,CG,AB,AaS,Ae,Ad,MD,YE,AfV,AfW,Cm,CL],[317125,0x6ea6cf0ab02fbfa51bd611a9b9bee2bc5f03e204ea,0x1763e0985f13b2bf8d0a22f04b1a9939c18bdaffe9,0x2cb0377e55254d79a7cf0e60945d771fe85d8e7b4,0x4cc16e274a74fa29a0d3faa664164de00b369cd250,0x3155a7dac80a2da8a436006401d5a4fe7ecbe76250,0x1173517acf3a35996431aef190be729c4b61b0dad20,0x5f3783c6988280df4b74e3c67fcedad980eba60,0x2bd84623a29735d6c778d1d12720e1a148a9a6c30,0x15d126b14b37a0c03cbb65b4c435fae7e7e3469b980,0xbf2c8e3a4bfac1f37d228ea8608a7a3c186d331f90,0x9ef24d16956b33c005220aa1a43cbc400cd748ee0,0x2a174d92d986ec016355444de81f90ecc0a2dd880,0x4b6070fa0f8aad811edb660fe6f99d0ff1f4e9d806,0x63992b5b3b6b7ab9b2bcec8b53e5294be2060cdd2,0x170b303e403153e9664076dd70289dcf5dfec22d0,0x12ccf94e74fd1984112f75e88a50d3db71e39e3b750]⟩,⟨[Af8,AA,Jz,Az,Au,AH,Bn,Af,AB,Aq,Bb,Be,Af6,MD,OE,Af9,Aga],[1383,0xb6e0fbb4fdffbf9786005f5abd25cf66960ec9a,0x23497f8a682650235c3ca58df31ddb53053a42c,0x323ced1b83b81dabc7c8732ae564e56742c4780,0xd096a317ddc5b1c9720d09f36102ad0fc44b4a0,0x546466391f8ab7e78b0c49bbd168f3a30676a0,0x2f737298f1b8b983d6ae28e244f8fc3cdd27fc0,0xfbe19efa7cc4db55ed9cf15ca4b6164581d04a0,0x84f02ef9089259155b000412597e67c8610f80,0x3675a7e0f8597abad3ad3065e55cbacc0569f10,0xad57563f523732f5601815608aebd5bdb52c80,0xb5b04b999714c31d29cf609a71962f578d04700,0x138f0a643b77fd8e490c29d4b36c8771fdcf833a,0x1324785385ac98c0abb181972e46a3d86163c00,0x23e9830a24621597fb2191e65e402cb23af3408,0xa28f18a0e1c6e3315aaaff6d19e8b85b300d25,0x17b71794d7fb701b745dae937c9ea1f0b75fcf20]⟩,⟨[Af8,Az,Av,Ag,Bn,Aq,Be,Agb,Agc,AS,GB,MD,Agd,K7,As,Na,Cq],[9,0x88a8037f85133f5daa31367f8e388e1a419380,0x6356393437f14d0580ca3ce947d7cd64557a80,0x6c9bea948e461174afc2222b9e204f968f5d00,Aqn,AnJ,AqF,Amh,0x2fbe71444ace74416bebec5eb4096e9268700,0x17e87f8ee86a34074039eef2d08ad3e3146cc0,0x18ec02dae0d03a98a057e336d805b6a3f06bc0,AjS,0x7324870c3d62eef2561c1e4e6b6f13f9a45754,-0x19d6c4eeeeb23b3da4f8cdcfef4348ff7a1b77,Ak2,Ak3,AjS]⟩,⟨[Af1,AA,Pc,WJ,Ag,CG,AB,AQ,Om,Ak,Cn,MD,YE,Af2,AfW,Vh],[4625,0x39dd354c787a1adc9d8fce3ab71fdc8a2a0cc03,0xb42ef4265df873a44406603bcd08652c9f5c18,0x449e12dfca1ed0688919ac220d1b6926a5059e,0xf8c29c49320b9090cc9434cb88ac7e5c9e480c0,0x7e358816f465ade5d5b586719b50a6cafa87200,0x1a0e37e27cd83a2123da52bf39cbdf63a576c0,0x9306c83038dd32585a8519a5e0ff194fc364260,0x498364181c6e992c2d428cd2f07f8ca7e1b2130,0x816ea4268d47f2b92199ad76a0dcce1f8f85000,0x9a416d716398b818e8c16b6e687f04bf3233600,0x422feab40f88513e8d91bcef56a711ab37210,0x6faae3f2394fd5b0ab2746e60829015670f8b0,0x2cc47fb23cc619805a368d951f2281225bce07d,0x35573e1f8609d68e1e15dfa6ea40a3668d8461,0x59bfaabafd7020a370260ff5c3c7930d7ef400]⟩,⟨[Af1,AA,Pc,WJ,At,CG,AB,Ai,AaS,Ae,Ad,MD,YE,Af2,AfW,CL],[4775,0x3bbda2f66379e9eab0827af8d06fc53fc5037a5,0xba06f68879ed22fb3c8b6d0a8a578b0cdbe128,0x46d7c8c311b6a559efcba11c3c94b05ddd92f2,0x17b7899c83eb6a632e4e9959852334a45e37790,0x1079e57408fb585d51f27628ccf17af5d881cfd0,0xb60bf56bea614d0afd67742d62fdc8e4e0570,0xb6a95b88437271a00f62e91dd3a116411603360,0x240f8abfcba0f6a073f074e946c2d8cac28df0,0x11f55e0dd13a0f0384d75fbe6543ae401e654760,0x1b0ba80fd8b8b8f856f457aef512229811ea740,0x54f117d3c473910dc5505b851edc11b10e1cc0,0x229e47c25d1567a446577a798b9c553d879280,0x46d21726783c2a6c14c6b568599bfde8205414b,0x37121d8b18ea5484e38ef8e5104b09909ff1d7,0xefe6cda40bca1b71f0d8c93349f47ab929e5840]⟩,⟨[Af1,AA,Pc,WJ,Az,Av,Ag,CG,Om,Ad,Ak,MD,Af2,AfW,D6,B4],[1,Ain,Aij,Aik,0xe058e4af8f13c879c934801fcf05d900d440,AAn,AkE,Ai3,AnS,AqT,AqS,Ah3,AjB,Ail,AnS,Ajs]⟩,⟨[Age,AA,DX,EN,AH,Ao,Af,AB,Ai,DM,Ah,Agf,MD,YE,Gw,Agg,Agh],[2725,0x2217c839827c86d502e34228212bae387f2cdff,0x6a2980a0fbdd1c014d7113566f1ddabef61bf8,0x286dbda0e9f0f1cc1ef637c1091b386b2e0776,0xa21db75507cc7fe75950e3e50a76075f3bef40,AA3,AA3,0x245405e990ee94befab2f5d40230fd76093a40,0x7fa6c023172928b28e2560309861d39d9bc2fe0,0x70b120541e6648b138bfd9444c55fbcc9f516c8,0x77acff5ed91f55f6780ef20c525e3c96bba51e0,0xaa2565afd626e501d733d85b2af74092ad280,0x3a05975b815b38582c89920db663b6f96095c0,0xa35719f07baa75726831c5763dba298291c00,0x1cc765b795a6dd399f1ddb26d6e51aaee4b12ab,0x1f6d857796ee45adae17f53e5dbceaa6f96f35,0x66deb725621cbfd6bc2b9a3184ca6284c4952a0]⟩,⟨[AfX,AA,Jy,IM,Az,Au,Aq,CH,A2,BH,Ae,Hd,IP,Es,A5,Df],[123,0x4ca8ada6888c6b,0xe5d1f47601c1b,0x4fdfad4e9caf4,82058853971821280,0xe0de262824ec0,0x25fe8f8d46741c,93992225454243104,0x616629a0a78ee0,596481255143872,0x238f36156a8c380,-0x8f783482662b99,0x65517ece1135a,0x70e671e562120,0x8497bda8630440,92022470704172928]⟩,⟨[AfX,AA,Jy,IM,Az,Au,Aq,CH,A2,Ae,Hd,IP,Es,A5,CC,Df],[41,7192520668928377,0x4c9b517cab409,468384554195196,0x7e06d0b025a8c0,654265116282624,0xcaa2fd9c226b4,0xa6b3086fc8a720,7945504728366112,0xd2d76cecd55800,-0x44745b9d4a4213,594137035682078,0x4b660ddc52ba0,6475700033721664,298240627571936,0x9e7de0c311a300]⟩,⟨[AfX,AA,Jy,IM,Az,Aq,Ap,AQ,Ad,Ak,Hd,IP,Es,Dd,C0,CI],[1265,0x314670a918080c1,0x93b98eb25b67d1,0x3357736e7f82dc,0x9a2d8359e1d2790,0x186c153f9f5e254,0xa11c8a70356de0,0x4b71d708b6930a0,0x366f0b4f85c0d20,0x8cbe3803a1d8680,-0x26eea84a7f9da2b,0x412038a9a8fb0e,0xc12bdb3136480,0xcfa8bed4e7270,5548635875574128,0x23e6a34bba21300]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,Ap,Ad,Ak,Hd,IP,Es,Dd,B8],[105,0x4170c630810db9,0xc4301b9ceec49,0x442f55818bffc,0x3ed891b0f82e20,6709661845960000,0x2c33ebfbecec20,9129422743407540,0xd5f75bc699ee0,0x484a9eb47d0420,0x9ea2737f0dfc80,-0x32d82ddd934e53,0x567dc3a9aac9e,0x92752842eac0,384577351263424,379209621786656]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ag,Ax,Aq,CH,A2,Ad,Ak,Hd,IP,DE],[3,AiX,AiH,AiI,620424016924800,4240553673280,Ajj,0xe5a00163d080,AiJ,AiA,Ai6,Alh,0x4dffae957e700,AjW,AiK,Aml]⟩,⟨[AfX,AA,Jy,IM,Ag,Aq,AB,Ap,Ay,Ad,Ak,Hd,IP,Es,Dd,D7],[747,0x1d19005a23709db,0x573bca7309408b,8533738097166132,0xe0513e5eeb1300,0xe6bf106679ecdc,945641014252480,0x5f2378ceb4e6a0,0x3a477f1ee0a65c0,0x3d4895ab93cc540,0x27af8df9e739f00,-0x180da10f82168c9,0x26752d6669a77a,6764970332729280,4960978244001472,0x1f8b6cc5590eac0]⟩,⟨[AfX,AA,Jy,IM,Az,AH,Aq,Ap,Ae,Ad,Ak,Hd,IP,Es,Dd,Ab],[1,AhX,AhZ,Ah0,0x242244e6284f80,0xdcb1f65d5160,AhY,Aif,9092702060120000,Ajf,0x48cc6d2327040,-327024956057339,Ah1,Ajj,AiL,-0x2627aac87f7400]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ay,Ad,Hd,IP,Es,Cz,B9,CI],[155,0x609a492307a68b,5094886036617275,0x64a765d79de74,8396685071290280,0x1747777eb815920,0x2fe10c5035669c,5556578723655840,0x1f789d47ce7e2c0,0x1667c360bef89c0,-0x57e4d731638699,0x7fad762b3911a,0x7437098340280,0x3e772eb68c158,28589363523912,86153873283798480]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ag,Ax,Aq,Ap,Ad,Ak,Hd,IP,Cz,B8],[11,0x6db0d72cbb0fb,361572557437355,0x724a76f186b4,0xae784362b3640,682988359142976,Amn,531405218200032,956415715976028,394337844904608,0x792c9ebe61660,5079779484867456,-0x534e9d1d31669,0x90f9d0805b3a,Ali,Aod]⟩]
theorem ACF:WidePrice73.allOkay73 16 ACE=true:=by decide +kernel
@[reducible] def ACG:_L:=[⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ay,Ad,Hd,IP,Es,Cz,C3,CI],[305,0xbe16d1fa9b7101,0x239e11341c1c11,0xc60f96d9d39dc,0x3b6fdba4c40ab0,0x2db3154adaaeb80,0x5e36b521f57754,0x26d855feb8e5e0,0x3ded568509f0040,0x2c1680740c6d540,-0xace8a9fd8bfeab,0xfb3c8dafe3e8e,0xe454e50633160,0x7add199b68950,9529787841304,0x25966e2c96af360]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ad,Ak,Hd,IP,Es,CB,C0,CI],[525,92099350028960925,0x3d4f08a10a9d6d,5997607096401900,0x2462613f411cc10,0x29fa1c576a6d5e0,0xa22bcede203a84,0x42dd4cae101a60,0x1697519867114a0,0x3b12e1d91731f40,-73345188530405535,7607852286172950,0x6095ed989b240,0x45383f9c4d0d0,0x93dc9164b7790,0x1853692513a1240]⟩,⟨[AfX,AA,Jy,IM,Ag,Ax,Aq,Ap,AQ,Ad,Ak,Hd,IP,Es,CB,CI],[67,0x29c1dd8caa1eb3,0x7d2fc399c6ae3,765408905636052,0x6ee56d0b899ac0,0xc0218841c3b0e0,5825441179126716,0x8887e53a75ba0,0x29cbb20af58480,0x2e20fc6e4ae560,0x3561944e352900,-0x29b4186be2d7d1,970906863187786,0x4feb87cc004c0,487368830422432,0x74356f6815b500]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,A2,Ad,Ak,Hd,IP,A5,CB,B8],[5,Aof,Aog,Aoh,0x411fd84d1af50,363708082404800,545562123607200,Aoi,304014297152640,664949694111520,0x88e3afb41c040,-666160789022535,Aoj,0x717a3cee4120,0x9ec78bb4ad0,25459565768336]⟩,⟨[AfX,AA,Jy,IM,Ag,Ax,Aq,Ap,Ad,Ak,Hd,IP,Es,CB,C3,CI],[10605,0x19d17e3122ea69fd,0x4d66fae4ea338cd,0x1ae6acbc1c3be6c,0x29f4f95e24377540,0x57f4c95caa6686a0,0xccbdb52ba249e04,0x546a97355abae60,0x1c85709d3552a0a0,0x2e4f662dd06d6500,-0x171ac7fad6a507bf,0x221f9e31f061a56,0x1bf872a182a2e40,0x94ad98239b8ee0,5882219796808256,0x2a2bda587f8d3d00]⟩,⟨[AfX,AA,Jy,IM,Ag,Aq,Ap,BH,Ae,Ad,Ak,Hd,IP,Es,CB,D7],[53,9297648669590341,0x63073762b7e95,605472716398668,0x33926d84457e04,4608184813339044,0x574de620eaba0,0xdcc69051068,8874261154452188,0x24d03a43d01410,0x2c372fea2d7dc0,-8999676280466895,768030802223174,0x393f737526fc0,362773187705540,0x56a3dad1c8a1d8]⟩,⟨[AfX,AA,Jy,IM,Az,Ao,Af,Aq,Ap,Ae,Ad,Ak,Hd,IP,Es,CB,Ab],[1,AhX,AhZ,Ah0,0x57d2657d4a6e20,970073065442528,970073065442528,AhY,Aif,0x4c3ca4d42abb40,Ajf,0xb456458a99060,-666578255816683,Ah1,An7,AiL,-0x6d50e1ef241b40]⟩,⟨[AfX,AA,Jy,IM,AP,Ag,Aq,CH,Ap,Ay,Ad,Ak,Hd,IP,D1,Df],[3,AiX,AiH,AiI,0xe78dabbcd1a0,654674548328640,AiJ,545562123607200,Ai6,Aoa,726307090631232,899348149386528,-517901600195081,AiK,Aim,763786973050080]⟩,⟨[AfX,AA,Jy,IM,Az,An,Aq,CH,A2,Ae,Ad,Hd,IP,D1,CC,Df],[3,AiX,AiH,AiI,0x67c351cb1e6a0,0x9fa67a381bc40,AiJ,0x6ed6366557ac0,Ai6,0xb6833ee037480,Alh,-847936712894513,AiK,6132477267968,0xb7b3344fda0,0x6ce3cd3938280]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,CH,Ap,Ad,Ak,Hd,IP,CC,DF],[45,7894230002482365,0x54149e1eaf78d,514080608263020,8946240282435520,0xba11d7b7babc0,0x6736e5e5659a0,0xde67f72200504,0x7f708dd2ff3c0,0x5bb327551d660,8720675921377440,0x43ea73dc362580,-5995447101202815,652101624529110,17908135575648,51571523098112]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,CH,A2,Ad,Ak,AR,Hd,IP,DE],[3,AiX,AiH,AiI,618303740088160,Ajj,0xe5a00163d080,AiJ,AiA,Ai6,Alh,0x4de0d3efee5e0,2120276836640,AjW,AiK,Aml]⟩,⟨[AfX,AA,Jy,IM,AP,An,Ag,Aq,CH,Ap,BH,Ad,Hd,IP,D1,Df],[3,AiX,AiH,AiI,0x499a7fdf09c28,0x625a9066fa348,0x99303a63c6320,AiJ,0x5590f52a6f1c8,0x9f044ff7060,4025797107576,605533177403952,-742738637541713,AiK,0x991f76f8448,0x5e89cd22fb200]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,Ap,Be,Ad,Ak,Hd,IP,Dd,B8],[5,Aof,Aog,Aoh,899552298923800,322063768606080,403966053480560,Aoi,0xa3059b41fb60,0xdbafbc646020,606642251582320,0x8685ae8b9d800,-666160789022535,Aoj,0xce0ca589d38,22211201227816]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ay,Ad,Ak,Hd,IP,Dd,C3,CI],[13,0x81a272a93a29d,427313022425965,0x87122f7a87ec,0xa77675588e760,0x52b298c36f700,0x40402af311284,466035634887264,0x687a2721ff040,0xc371cf2c2ccc0,5024670369463168,-0x62742e0b3a61f,0xab55c7dd8316,AiL,Aim,800157781290560]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,Ap,Ad,Ak,Hd,IP,Dd,C2,CI],[35,6139956668597395,0x41655e89a4ec3,399840473093460,7576789602525680,0x4013419d46b40,0xf384210836fa0,0xacfb87535593c,0x475273ecddfa0,6782747938849120,0x36d94843407cc0,-4663125523157745,507190152411530,Aoe,20198302674028,0x42c1f4e3909c0]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,CH,Ap,Ad,Ak,Hd,IP,Dd,DE],[85,0x34f9c502b19d65,0x9ed19c72d9ab5,971041148941260,0x3aaac833a5c2c0,5086367782775360,5202982667833760,7390485077996580,0xc845deaab1d40,0xad35f4f61b160,0x3a858caa7d95a0,0x81082279acb780,-0x283bc8f847dbb7,0x4604490f71e06,54833480905312,46955854931904]⟩,⟨[AfX,AA,Jy,IM,AP,An,Ag,Aq,Ap,BH,Ad,Hd,IP,D1,D7,Df],[3,AiX,AiH,AiI,0x499a7fdf09c28,0xb7eb859169510,0x99303a63c6320,AiJ,0x9f044ff7060,4025797107576,605533177403952,-742738637541713,AiK,0x991f76f8448,0x5590f52a6f1c8,0x5e89cd22fb200]⟩,⟨[AfX,AA,Jy,IM,An,Au,Aq,A2,Ak,Hd,IP,A5,Dd,AK,D7,C0],[125,0x4de7c75e507e0d,0xe98e9ac703ddd,0x512c28d72cc2c,0x3aa149e4bb8000,0x32c4ce582b2320,0x269cb759756344,0x560fb0be7c72a0,0xc18a79c4fb5d80,-0x3b2abe21d315ef,0x66f73e43e3b36,0x462424950ae640,412572184784896,0xe269a0df16bd00,0x706336f6e06ae0,496698021227104]⟩,⟨[AfX,AA,Jy,IM,Au,Aq,A2,Be,Ae,Ak,Hd,IP,Dd,AK,D7,B8],[615,0x17f4b6440aabe17,0x47d19c64e08c87,7025768312927940,0x6d6877bed8f020,0xbdf8cdc260448c,0x4e53b198b3c720,0xe6102611d1d480,0x23dd70b7b55d00,0x3a14489d8b29080,-81937777049771805,8912055535231170,0x77f9812157100,0x2d04a3c365f7f00,87981311031164640,0x8652149e06020]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Aq,Ap,Ay,Ad,Ak,Hd,IP,Dd,D7,C3],[25,Alc,Ald,Ale,5710216893755360,An9,Alf,Amo,0x99d7f44c38c40,6198042321555520,9931412063666560,Aok,Alg,AiL,0x4e90112010440,29096646592384]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Au,Aq,Ap,Ad,Ak,Hd,IP,Dd,D7,C2],[35,6139956668597395,0x41655e89a4ec3,399840473093460,7576789602525680,0x4013419d46b40,967577648541200,0xacfb87535593c,0x475273ecddfa0,6782747938849120,0x36d94843407cc0,-4663125523157745,507190152411530,Aoe,0x79c210841b7d0,20198302674028]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,Ap,A2,Ad,Ak,Hd,IP,Cz,B8],[11,0x6db0d72cbb0fb,361572557437355,0x724a76f186b4,0x9b0ede6e70f20,Amn,872899397771520,956415715976028,52843665333120,341494179571488,0x65c339ca1ef40,5079779484867456,-0x534e9d1d31669,0x90f9d0805b3a,Ali,Aod]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ay,Ad,Ak,Hd,IP,Cz,C3,CI],[25,Alc,Ald,Ale,5855700126717280,0xa5653186dee00,Alf,Amo,0xcb764ff4aed40,6634492020441280,9640445597742720,Aok,Alg,AiL,29096646592384,0x633cb750ec200]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ag,Aq,CH,Ap,Ay,Ad,Ak,Hd,IP,DF],[3,AiX,AiH,AiI,727416164809600,Ajj,Ajj,AiJ,AjV,Ai6,Aoa,726307090631232,0x45ba9f4ec0180,AjW,AiK,AkG]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,CH,Ap,Ad,Ak,Hd,IP,Cz,DE],[275,0xab645035e44883,9039313935933875,0xb29459d962794,0xc044e5477a27e0,0x432c10fcedd4c0,0x2f32c17990a6e0,0x54f2602b3573fc,0x358f5801d41840,9858446122615200,0xbd55b809782f60,0x19d19e9ae464600,-0x822ad57d9d3041,0xe28655c88e8aa,0x63bdd44d64c0,0x8f4cf10a83e8]⟩,⟨[AfX,AA,Jy,IM,An,Ag,Aq,Ap,Ad,Hd,IP,D1,Cz,A6,A9,AE],[25,Alc,Ald,Ale,0x727593c6bdfb40,0x5137434df3da40,Alf,Amo,4844819956320800,-0xb523379ed5d23,Alg,28839631777344,0x7e0d1183f980,0x25daa439210240,0x25a23a8f5c6660,0x4fffb72037e520]⟩,⟨[AfX,AA,Jy,IM,Az,Ag,Ax,Aq,AB,A2,Ad,Ak,Hd,IP,CB,B8],[55,9648503336367335,0x66c3ddb3ba057,628320743432580,0x2cbc6fda995858,0x8e4f7666c19c0,5044614722843200,4782078579880140,41589940732000,0x7013dabd5cd20,8686914679382720,0x5be5259b2bfd20,-7119818975587885,797013096646690,0x677cad004d48,0xf1783e5609a8]⟩,⟨[AfX,AA,Jy,IM,Az,Ax,Aq,Ap,Ay,Ad,Ak,Hd,IP,CB,C3,CI],[19,0xbd77451eb7783,624534417391795,0xc56959158b94,0xfa290e1bfde60,0x8450f46be5800,0x5de7a13bddffc,681129004835232,0x99f83b8b56ec0,5036394606216896,7332557983602944,-0x8fe4e0d555541,0xfa69adf4faaa,AiL,Ali,0x4e90112010440]⟩,⟨[AfX,AA,Jy,IM,Ag,Aq,CH,Ap,AQ,Ad,Ak,AR,Hd,IP,AK,DF],[3,AiX,AiH,AiI,Ajj,AiJ,AjV,Ai6,Aob,Amm,499269258741248,727416164809600,AjW,AiK,0x56c4fcc73f880,AkG]⟩,⟨[AfX,AA,Jy,IM,Az,Av,Ag,Ax,Aq,CH,Ap,Ad,Ak,Hd,IP,DE],[3,AiX,AiH,AiI,727970701898784,0xc77ba89ac980,Ajj,Aob,AiJ,AiA,Ai6,Amm,0x4dffae957e700,AjW,AiK,Aml]⟩,⟨[AfX,AA,Jy,IM,An,Ag,Aq,Ap,Ad,Hd,IP,D1,CB,A6,A9,AE],[15,Alj,Alk,All,0x46271978978340,0x30bac1fb924fc0,Alm,Aln,0xa53cd877f92e0,-0x709f2385067d5,Alo,3444319712768,0x5e89cd22fb20,7224551364968640,6321119272792640,0x35e87118b7a1e0]⟩,⟨[AfX,AA,Jy,IM,Ag,Ax,Au,Aq,AB,Bb,AQ,BH,Ad,Ak,I4,ND],[67,0x29c1dd8caa1eb3,0x7d2fc399c6ae3,765408905636052,5071476875063152,0xa3d8a90930544,320268345271332,5825441179126716,354234820021160,320268345271332,0x7def553dc1394,0x5b05437c4e7c,0x30431c0334bc48,0x61afeda24027c0,5694184611061553,970906863187786]⟩]
theorem ACH:WidePrice73.allOkay73 16 ACG=true:=by decide +kernel
@[reducible] def ACI:_L:=[⟨[AfX,AA,Jy,AP,Aq,AB,Bb,A2,Be,AM,Ae,Am,Rj,Jz,IP,PT],[15,Alj,Alk,8617113024002240,Alm,0x96bf6f5accc0,52475898301312,Aln,52475898301312,4580889402941184,0x4532a30b4a6a00,0x5537198ff4ab40,6129401421602555,All,Alo,0x414e667e11b380]⟩,⟨[AfX,AA,Jy,Az,An,A3,Aq,Ap,Bb,AO,Ae,Rj,Jz,IP,H7,B0],[1,AhX,AhZ,Aon,0x40e9c15f96940,423443464479808,AhY,Aif,Aim,Aji,AkI,0xae83cb27dee5,Ah0,Ah1,702429576530368,358488949913280]⟩,⟨[AfX,AA,Jy,AP,An,Ag,A3,Aq,AB,A2,Rj,Jz,IP,A5,H7,B0],[1,AhX,AhZ,AkH,Aoo,AkI,AiW,AhY,Aim,Ajf,0xb52170fa10c5,Ah0,Ah1,AjG,775171193011328,Aji]⟩,⟨[AfX,AA,Jy,AP,Ao,Af,Aq,Ap,Bb,Ai,BH,Ae,Rj,Jz,IP,H7,B0],[411,72100634022672267,0x2ffef82073193b,0x209b0aa61f96ac0,0xe04dd9aa459640,0xe04dd9aa459640,0x7ef4f267acfa9c,0x3cc7d225ed0a0,0xf2cb546bed540,0x24e365a106ab0c0,569359712153600,0x19db301681089c0,81267165505517367,4695269555468916,5955861504032538,0x4ede1652b2763c0,0x27e870d38f31c80]⟩,⟨[AfX,AA,Jy,AP,Ao,Af,Aq,Bb,Be,BH,Ae,Rj,Jz,IP,H7,B0,Cz],[111,0x452e1357d8e29f,0xcf660e8ff518f,0x661c6840f8a10e,0x4e17c5c4532270,0x4e17c5c4532270,9651104043030828,578292580152632,0x354df116a53af0,0x96cb96036eec,0x93c4752642a0d0,0x3c718a21ff1c91,0x4814c81b3c3a4,0x5b6f020b22432,72990518379979816,0x41b8d8222751e8,0xf52f6735ff22]⟩,⟨[AfX,AA,Jy,AP,Ao,Af,Aq,A2,Be,BH,Ae,Rj,Jz,IP,H7,B0,CB],[1743,0x43e500d252b16ff,0xcb8b830c6aebef,0x70975be79c65540,0x513923b268c4380,0x513923b268c4380,0x21a687b99c728ac,0x28d269c9621020,0x323017d1dcb1380,0x78c758f42d5c0,0x80d2838140a3400,0x470865fcc01762b,0x46bde8b667a624,0x59bc1499a13172,0x13e8149247998f00,0x3c64a122b84d340,9491721683293056]⟩,⟨[AfX,AA,Jy,AP,Aq,AB,Be,AM,Ae,Am,Rj,Jz,IP,AZ,CV,PT],[85,0x34f9c502b19d65,0x9ed19c72d9ab5,0xc3e2d5be8efe00,7390485077996580,0x3f3c0ad007b80,620868441419840,0x6a03b756773a00,0x186f8b75e511440,0x1f4b1ec90898a80,0x80ffb62f938ea9,971041148941260,0x4604490f71e06,812029685151456,0x70ef7094a340,0x1887988072b2040]⟩,⟨[AfX,AA,Jy,AP,Aq,AB,AM,Ae,Am,Rj,Jz,IP,AW,BD,BF,PT],[1,AhX,AhZ,741296601647144,AhY,5586099548360,801145333091616,AkI,0x5d88654fd6320,461535141136709,Ah0,Ah1,503181974064272,44811118739160,8962223747832,0x51b0a2272a040]⟩,⟨[AfX,AA,Jy,Ao,Af,Aq,AB,Ap,Be,Ae,Rj,Jz,IP,A6,EJ,A9,Bi],[21,Aop,Aoq,Amr,Amr,Aor,305514789220032,752826794817888,Aos,0x70adf536ed4c0,0x7a114cc107959,Aot,Aou,Aos,0x42b9afd020220,0x2986c833f6fd80,0x353379a57e8460]⟩,⟨[AfX,AA,Jy,An,Ag,Aq,AB,A2,Be,Rj,Jz,IP,A6,Dg,X0],[3,AiX,AiH,5733327013052096,0xcc12ca59df100,AiJ,AjX,Ai6,Ajl,-0xa50c27aeff51,AiI,AiK,Ajl,790235724665088,Alp]⟩,⟨[Agk,Nh,Az,An,Ao,Af,Ar,AB,A2,Ai,J7,Ah,BJ,HW,He,As,W8],[1,Ah0,283802900021511,0x3db9c50d27c40,AjH,AjH,AhY,Aim,Aif,Ajl,AhX,634891325302784,Amu,0xf377fff04fc7,Aol,AhZ,Ah1]⟩,⟨[Agk,An,AH,Ao,Af,Ar,AB,A2,A1,J7,Ah,Ac,AF,Hs,ZG,YN,Agp],[5,4720258118239040,0x9863e742d960,0x5e8177827a40,0x5e8177827a40,Aoi,AiA,0xa3059b41fb60,789719516307520,Aof,0xb9064d7183e40,-331771132398620,0x50b2f7c872aa0,0x3b07a4b56555d,Aog,Aoh,Aoj]⟩,⟨[Agk,Jz,An,Ao,Af,Ar,AB,A2,J7,Hs,Hh,At,Agm,HT,AK,AN,Kf],[1,AhZ,Alb,AjH,AjH,AhY,Aim,Aif,AhX,Amu,Aol,Ah0,Ah1,0x400716d39a080,Aom,Ajl,AkH]⟩,⟨[Agk,Jz,An,Ar,AB,A2,J7,Ah,Hs,Hh,At,Agm,AK,AN,IU,HS],[1,AhZ,Aoo,AhY,Aim,Aif,AhX,0x3b095f8d19780,Amu,Amq,Ah0,Ah1,AiW,Ajl,Aji,AiW]⟩,⟨[AfT,AA,An,Ar,AB,Aq,Ad,Ak,MD,Aa,As,At,Au,PE],[1,Ah7,0x43e9e2921315dd41dad707ecdaa0,Ah9,AhW,0x88bc0348fa651ef10e1c3fb1640,Ajb,Ah5,AhW,-0x32175a4d35bdeea369134f0c0b08,Aia,Aib,Aic,Ai7]⟩,⟨[AfT,AA,An,AB,Ay,Ad,Ak,MD,YC,Aa,As,At,Af6,W8],[25,Ajm,0x6a1d72043dd229b6e5effc62159a0,Ajt,Akp,Akp,AkK,Aj9,Aio,-0x4e447d18a3f8c4df542e2b82d13c8,Aju,Ajv,Ajw,Ajx]⟩,⟨[AfT,AA,Jz,AP,AH,Ar,AB,AM,Ae,Am,MD,YC,Rj,Aai,WZ,PT],[25,Ajm,Aju,Atm,Atn,Ajw,Ajt,Akp,Ato,Atp,Aj9,Aio,Atq,Ajv,Ajx,Atr]⟩,⟨[AfT,AA,Jz,An,Ao,Af,Ar,AB,MD,Rj,Aai,WZ,AK,N3,AN,PE,Agi],[3,AiY,AiP,Akc,Ah5,Ah5,AiF,Ah6,Ah6,Akd,AiQ,AiR,AjZ,Ats,AmN,AiN,AmO]⟩,⟨[AfT,AA,Jz,An,Ao,Af,Ar,AB,A0,MD,Aai,WZ,N3,AN,PE,AL,Agi],[1,Ah7,Aia,Atv,AlJ,AlJ,Ah9,AhW,Atw,AhW,Aib,Aic,Ake,Aj0,Aio,Atx,Aty]⟩,⟨[AfT,AA,Jz,Av,Ao,Af,Ar,AB,Ok,Ae,MD,Rj,Aai,WZ,P6,AL,Ur],[1,Ah7,Aia,Atz,AmP,AmP,Ah9,AhW,Ai7,Ake,AhW,AtA,Aib,Aic,Akb,AtB,AtC]⟩,⟨[AfT,AA,Jz,AP,An,Ar,AB,MD,Rj,Aai,WZ,AK,N3,AN,PE,BT],[1,Ah7,Aia,Ah5,AtD,Ah9,AhW,AhW,Apa,Aib,Aic,AmQ,Ajb,Aj0,Aio,Ah5]⟩,⟨[AfT,AA,Jz,AP,An,Ao,Af,Ar,AB,Ay,YC,Rj,Aai,WZ,AK,N3,Ot],[3,AiY,AiP,AmO,Akc,Ah5,Ah5,AiF,Ah6,AlK,Ah6,Akd,AiQ,AiR,AjZ,Ajz,AjD]⟩,⟨[AfT,AA,Jz,Nh,AP,AH,AB,AM,Ae,Am,MD,YC,Rj,Af6,W8,PT],[25,Ajm,Aju,Ajv,Atm,Atn,Ajt,Akp,Ato,Atp,Aj9,Aio,Atq,Ajw,Ajx,Atr]⟩,⟨[AfT,AA,Jz,Nh,An,Ao,Af,AB,MD,Rj,Af6,W8,AK,N3,AN,PE,Agi],[3,AiY,AiP,AiQ,Akc,Ah5,Ah5,Ah6,Ah6,Akd,AiF,AiR,AjZ,Ats,AmN,AiN,AmO]⟩,⟨[AfT,AA,Jz,Nh,An,Ao,Af,AB,A0,MD,Af6,W8,N3,AN,PE,AL,Agi],[1,Ah7,Aia,Aib,Atv,AlJ,AlJ,AhW,Atw,AhW,Ah9,Aic,Ake,Aj0,Aio,Atx,Aty]⟩,⟨[AfT,AA,Jz,Nh,Av,Ao,Af,AB,Ok,Ae,MD,Rj,Af6,W8,P6,AL,Ur],[1,Ah7,Aia,Aib,Atz,AmP,AmP,AhW,Ai7,Ake,AhW,AtA,Ah9,Aic,Akb,AtB,AtC]⟩,⟨[AfT,AA,Jz,Nh,AP,An,AB,MD,Rj,Af6,W8,AK,N3,AN,PE,BT],[1,Ah7,Aia,Aib,Ah5,AtD,AhW,AhW,Apa,Ah9,Aic,AmQ,Ajb,Aj0,Aio,Ah5]⟩,⟨[AfT,AA,Jz,Nh,AP,An,Ao,Af,AB,Ay,YC,Rj,Af6,W8,AK,N3,Ot],[3,AiY,AiP,AiQ,AmO,Akc,Ah5,Ah5,Ah6,AlK,Ah6,Akd,AiF,AiR,AjZ,Ajz,AjD]⟩,⟨[AfT,AA,Jz,Nh,Ao,Af,AB,Ok,Ae,MD,Rj,Af6,W8,EJ,P6,A9,Bi],[7,Apb,Apc,Ape,Api,Api,AmT,0xa042cf757e809a0531b2e66f37b0,0x81d1dee643b829cab6c7eb84e7c0,AmT,0x675e8e8c2180af54b44ad90cfcfa,Apd,Apf,0x207477b990ee0a72adb1fae139f0,AuM,0x27a4bd366ba7c19fff9eaa2035960,0x2be9478117c1b55efbbbf13a28ff0]⟩,⟨[AfT,AA,Jz,Nh,An,Ao,Af,Ar,AB,Ai,AM,Ae,Am,MD,YC,Zh,Agl],[175,AuN,AuO,AuP,0x4d5e34608c8f145949fd58ffe682a0,AuQ,AuQ,AuR,0x17f62200f52f74c633ebde26aa0a0,0x191cc8d20267b0dcc2a0dee3ecaa20,AkK,0x4a9ee66984d31a9ecb416fd24e5c20,0x2bad93ead34ff88585dd153d514ce0,0x11af19209c202efe7833757d904b0,0x64708e0590f45c7bbb868a919bf0,0xa183bebaf45911f459b4f3244b46a,AuS]⟩,⟨[Af0,AA,Jx,Ng,Az,Bn,AB,AQ,Ol,Be,Ak,AR,MD,YD,AfV,AfW,Ahb],[375,0x217f159b4d3fffe47c446f802b5015d11702e40e,0x714a61212e4901e8a27316cf78e2820d25a9203,0xd872df602911828dd211d46b58a62049d1f0bc,0x2e409b0e649580db7c4a31a558b3ae628a737964,0x262b844a7dad9b3dbc4db1344a0aae39e1bb22e0,0x1d6a2a9bd918fe165d77a271f556233a1403958,0x427c53f19a656e9912057bb4127defacbd65b200,0x1c546e70fa51063d36a4003c84f5454390df7d8c,0x9d3770fa5c3621ea4bd7b3b089365259ba6b6e8,0x87a9eab4c8a7af1637643b8cb839905e76a03edc,0x2a2e947e6f48f2384e5f236df47adfefee68f4c4,0x14167790aa9a5827512d2f6db01e82ad75f5724,0x28c5300a0dbcacb781dbfd5ac70f4a9e90239fc,0xe844823439d94c4040cb2d0102a4742bde726ae,0x1e267f26368407afc9ef877b00e05d39fc5fe06,0x1f717cfedf3e06c875918a5681d7aa11f2157c8]⟩,⟨[Af0,AA,Jx,Ng,Az,Bn,CG,Om,Bd,AaS,Ae,MD,YE,AfV,AfW,FG,CL],[75,Anh,Ani,Anj,0x1514f8888dc804e49904fb45b7618dc6b4228860,ApA,0x2302ba73d751d0e74aaf574bbbb79bd1c3ca8fc0,0x85e566f5b6fa89f814cf829ffa4988e4b92c96c,0x27cea3fd1f1e0233850ccf205be779a14eb6598,AjJ,0x35be250b9f78465231fd30521276099339a93e88,0x2ebbca8e8ca845c0f94986ae155352a267a754,0x94031a93c13afd08106d6f069b3f3e50df0f4c,0xaba54e14ff269e1164a2657a0c3a6511bbdf1ae,Ank,0x7bd8d1a8c1f18fb100cb1e8a3cf58feeb7ecb8,0x2101a905ae21e253c35f5578403619c79d9716e0]⟩]
theorem ACJ:WidePrice73.allOkay73 16 ACI=true:=by decide +kernel
@[reducible] def ACK:_L:=[⟨[Af0,AA,Jx,Ng,Az,At,Bn,CG,Om,Ae,MD,YE,AfV,AfW,FG,Cx,CL],[1025,0x5b8e9064398ccc8197ee41d5cbb8c42a7218f7e2,0x135a92b9ef5fac0f355a0fa14f515c9dfab34ad5,0x24fa0628f5f2fdc507163ef478be8361f1bb424,0x1d07ceda4b44a68d5b13ec2a47b2cf6d358b89080,0x1597bd0856daf0324ff6cb8cffdd83a0d89c6ea0,0x6854cffecefca8536918a017750c207c13aa2c20,0x2f6852814fc501454ea4d4c29c93a0f944da9d4f0,0x909452ec87d8da34728acab8d0afbd4abc22e3b0,0x36873ba04b394b5ec000431ce6bbbcecd11af9720,0x49d080913a85332797f3738b862b705176208b0,0x5c87e326bd5795e42058d3a97b51c0d3ab9b730,0xfbfab7de851bf3ca6108a411ec038072d65ed0e2,0x5269396872e05946e3b0d8b69bfedcaf8fb0baa,0x130557913613ec5acf6452aaafe3faf2ae70f650,0x532c31dbfbee6485dc26239a80be989290ddff0,0x2bff723745e1411a9c022fd06e8c9678a88f39d40]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ag,Ax,Bn,Ol,Ak,MD,AfV,AfW,P8,CC,CZ],[1,Aie,Aig,Aih,0x1ac6cc3dc3c9a63fb217852d5fb3484f2cbbdc,0x273324b81eb18467497d13232780a9f9c4eaf0,AiC,0x1ac74c5ede6e728463c797fdea7505f3b9e990,Aip,AiB,Aky,Ah4,AiT,Aii,AiB,0xf9464402f30e69f716acbf9f9a55346a97f4,Ann]⟩,⟨[Af0,AA,Jx,Ng,AP,Av,Ag,Bn,CG,Om,MD,YE,AfV,AfW,FG,Cy,CL],[25,AkU,AkV,AkW,0x6e350065ba5982d2fe4a85e563cf40a2fe27740,0x80182257197338b84146d9ebd06daae5e3484e20,0x92d67cc594969adf64b62e57d87f2b4a52cf2f80,AlU,0x2c0d92a897394d5ab2d0bf4f563a39359ebe19b0,ApD,Ano,AiB,0x12ec0ee2d525b8dcf503bd43b189c1e39b752532,AkX,ApD,0x2075263062508b21819e7e48c8186d7de11e70,0x2bc69585dc48c32706dbc110ae67bea75fd404c0]⟩,⟨[Af0,AA,Jx,Ng,AP,Av,Ag,Af,CG,AB,Om,MD,YE,AfV,AfW,FG,CL],[25,AkU,AkV,AkW,0x63fe229384fa5b81df2b2651502f0e7731727e0,0xb692c3d941c3d4d839d55d657e4031d1bab98a60,0xbf23616712db0d9991743e4c1d3dc80498b92f40,AlU,0x312595371da9c1cb0322d693e015b74daee76f20,AjJ,ApD,Ano,AiB,0x1578102a185df3151d2cc8e5f67780efa389cfea,AkX,0x4cc74f305d66b46fab5a2fe8cc2df8cb3a863c0,0x35f20a2a23802d11fdd879926cd896da628fd2e0]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Ax,Bn,Ol,Ad,Ak,MD,AfV,AfW,P8,CB,B8],[5,Anq,Anr,Ans,AwH,AjJ,0xb734a05e116b36e5e830ea604ae622763c2d80,Ant,ApI,0x300f500d6daea7148f90886fa1ac43c608bda0,AwI,AiC,ApJ,Anu,ApI,AwJ,AwK]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Bn,CG,AQ,Om,Ak,MD,AfV,AfW,D6,AK,Ca],[3,AiO,Air,Ais,AwL,Aj1,Ajo,AiC,AwM,Ai8,Awg,Ah2,AkT,Ait,Ai8,0x53a34b6a05786b00472c3bf3621575b8be9580,Ann]⟩,⟨[Af0,AA,Jx,Ng,AP,Ag,Bn,Ol,Be,Ak,MD,YD,AfV,AfW,Es,CB,D7],[825,AwN,AwO,AwP,0xd096e3c5bfb54c8e42ae9de14decda24294ad3a8,0x1393665a9d2b991afb875f93d4e45d42daa134a78,0x53f9563d7ae45587d177b90ca2e44c18f09bb320,0x184237316c25c352971d9703978ce7049c56e8b4,0x3d6820ad0f5d440a8bb5b4d97d6a82b6b80abba8,0x79f590f37ebc68a8a69719eb1f489b06ff2283a0,0x765cb3ce5a92cb25feecc46f0b99f25c9f1e40c,0xf8689b93af972c437c1047d2dcad14aa17f4d4,0x38c951de44525bb2234e65a9a53619bc3b0cb432,AwQ,0xd1f444d951891feabe222a68452ab3bb42b0a28,0x42f19ec3cac61ef51b56e4761cb261d3a04ec70,0x15529f2f81167797c376fb9b7b6a44378e1385820]⟩,⟨[Af0,AA,Jx,Ng,Bn,AaR,Ae,Ad,Ak,MD,YD,AfV,AfW,Es,CB,A6,AE],[192025,0x430066e2b5eb8c95c38016c3814db981803a840912,0xe29c4fc04db73be2768a9bb1882268895d43b20cd,0x1b0f42ccf366a06467a64dd3a2febc31e5377ff84,0x4c5994043385b985d20e5685756fa16e4fdaa78f20,0x13bdfde419f711a68f804d5314abdd0d0f78ed580,0x4ef1af82ce3724041072a119db4bfe07b46a7e1d80,0x7134f62312203298350cc133ea6b978a584f5e1d30,0x8082ddc1f5148d61e9d1983dd6f8f814889a5ae4c0,0x66c788d646c2e6b4430f0ff23d3606e0e046fd8e0,0x12f3d503eff76d1ac7337d6e7a3e96c4dba74a400,0x17b8978ef4919e9b6538cd6858208dbd6f3e9666a2,0x3c4f00dd6f943a4f05fd9665705a6302b8591c79a,0x10f869762e6f3256d2b6d9e9125fcc2a328593540,0x1f40b216f46a8f6dade0d2b3bcb8833f46c1bfe30,0x87ab848d0a6b405a6b8c2c33c881417232674e4be0,0xfe851cef3acbca4b92b3db07d0361a1f98baec62b0]⟩,⟨[Af0,AA,Jx,Ng,Az,Bn,CG,AaS,Ae,Ad,Ak,MD,YE,AfV,AfW,Cm,CL],[150,0xd6608a4854cccc1cb4e930011533bed3c678e6c,0x2d50f3a6df506729da946f86305a9a6ba8aa0ce,0x56945959aa070105873a54f7bd0f401d872d18,0x96b37dd15cbe9a58abb47894a2e451ce725f65c,0xf449b50ff123e18b1b8ad481d9ddf4a5a4adac0,0x20f4d74e129ca65f0a6c124268fc0e715257780c,0x2a43b9dc266f349b2f331d5d55144971fad9e8,0x2388bdc13cb014a63c55d0a03f484713cabcf188,0x16260664cc63ffd92a80ae036dc0c75fb4ae0490,0x1050aa0606ae1c4921a266f08acf9643b48826cc,0x15ceada67063d0b637fb7babddc44db64a6d980,0x2892efdd95897a2e93b630ab84e04681e693c0,0xc8a071086a5dd12fa23c3c1b871cf71f72a9a79,0xc0f660f49019cacb72c9c9799f3587d982659c,0x5790dee562d2f7ead746dbc5cb4d6c85899fd8,0x2616545d836702e5cd093922ffe597cd2567d5b4]⟩,⟨[Af0,AA,Jx,Ng,Az,Av,Ax,Bn,Ol,Ak,MD,AfV,AfW,P8,CC,CI],[1,Aie,Aig,Aih,0xc2bae41978bce0a37c365f305a84a3cedd490,0x13b9a767e3b4641ffbb7942aaf7201e1710be0,Awj,Aip,AiB,Aky,Ah4,AiT,Aii,AiB,Ajg,AiC]⟩,⟨[Af0,AA,Jx,Ng,Az,Ag,Ax,Bn,Ol,Ad,Ak,MD,AfV,AfW,P8,B0,CZ],[1,Aie,Aig,Aih,0x2941d52e1babdc88d57299ce9e0c997cdd0cc0,AiC,Awv,Aip,Anp,Aww,ApG,Ah4,AiT,Aii,Anp,Awx,Ajg]⟩,⟨[Af0,AA,Jx,Ng,Az,At,Bn,Om,AaS,Ak,MD,AfV,AfW,D6,Cy,GX,B7],[2285,0xcc1ad8fd6611eadd76e8ae3cc3a721f33a4ba43a,0x2b2512a4be36af052e8196faf580edb019a62b31,0x526e4eab3c0377e7ee14dec35599b83e3f19554,0x1bac721d16bf3f981c7eb4a031d981968fbd047a8,0x720a1231fa38f12e8a0203a197484992f5745810,0xe8951bda60c918560ac182dba1070db9708559a0,0x1449e280edea54b1b702b8d37719f3f64a481ee30,0x62a045077285f49fea95e4d56d3a0967353b60,0x3baef8466812cfa8ca18f99968f6a04fa4b5ca6c0,0x172d40782633e9bf868e5fc65ee1716249262260,0x52aa89c273d04254697e960dc490f2e4efca6b2a,0xb7b75f8271bab08b4cc12f49a92e2a682759462,0x14ddd2e879161da0a6e299aab73dcb046517f7f30,0x12ccf38f0507ef6e7beaf938af38a9cadfbf518,0xf7a520f20fd093e0e6f0d19fcb4fee2eeec3af30,0x9d5e09b979dacf9eba89f78645957065bc74308]⟩,⟨[Af0,AA,Jx,Ng,Az,At,Bn,Om,Ad,Ak,MD,AfV,AfW,D6,Cy,GX,Cb],[1,Aie,Aig,Aih,AwZ,0xa70205cbdfad16a483283bd707ecb992375d8,Aip,AkY,Awk,Akz,Ah4,AiT,Aii,AkY,Aw1,0x13b62b45fea41dbcff845eada9aa58988859f8,Aw2]⟩,⟨[Af0,AA,Jx,Ng,AP,Ao,Af,AB,Bd,AaS,MD,YE,OE,Ahc,H6,BZ,Cx],[108315,0x25cb1b60dd332128a2c4bc0b4a781422ac154d3ad6,0x7fd2d744ff4d7e318ea617c6ce97909312da0fb77,0xf4370c6e374bf4c817f00977ff2e51267d644bcc,0xb20a8a237fd8024bbd3690414890b80bb3b066e370,0x2332c7b6336b2fb950ab0a54f64ac1863969a25760,0x4e43cc9cf7b2f17ac52adbe87aa1c442a6b3605ec0,0x9c8a399fb3f2b61139de41eb9ea933fba76f2b60,0x27ecd292af1e9a7792d3228144de772e4447a83ce0,0x8d85f56f87390d61aa01955888563b0e1fb76a0,0x44225eb4597aed90a46e255e2b6564e429cd1e5a0,0x87dcc2a881d05ec4285370a6e9488a9ceb3f700,0x14b708140cea59023c3792f5a201a09fe0d9fbbcc2,0x2204a29483d43f3b9447bc8005bfb4b4aa11c68ee,0x92279e383e2966b44ae0f63786b7a2993d01502600,0x2c2c7ce34abf29f66487c35d9e9cda09d111793320,0x1c9c82fe5c13f3b317fd47f807658bbef0f1226b0]⟩,⟨[Af0,AA,Jx,Ng,Az,An,Bn,AB,Ol,Ae,Ak,MD,OE,Ahc,P8,H7,B0],[1,Aie,Aig,Aih,ApC,0xbe99a1fa995fc5487f6a2d83fac5e2587f2a00,Aip,Ah4,AiB,0x6e1af159a58dc8660ac264f870efb416136de0,Ajk,Ah4,0xde311d8a6e7daba9cac698c2ffbc7163d64d6,Aii,AiB,Axd,AiS]⟩,⟨[Af0,AA,Jx,Ng,AP,Ao,Af,Bd,AaS,Ae,MD,YE,OE,Ahc,H6,BZ,Cu],[19725,0x6e1e9708278f32d8beedc8288e641485c8731a87a,0x1747152837b5ccfdffc73f496dd68a524d23599d1,0x2c7933e58ed6990656f676a5419d556f2aefa9d4,0x16d04090df8e3de98beaf637abb72d8f9e86c15ac0,0x23a31d9002c43e02d51ffd0d9dd264d762a43bb80,0xa11efa11b3222c5dc9c5cd36513be80278bb71920,0x7943b4ed0f062ff058274a941c0e84bd14d8b4c20,0x1558918ba79c8d44de825b70115797bcd2828860,0x9e8b2e343cb1f6c2842373a1ece0e691c3e4cec40,0xb3942109223afc3bb35f19862a5a2a34a8ad6d60,0x147dfc5d1bc97d60d59bdce6770c68b544f83100,0x53aed4e3e819904124ff78b779a8b3c96459bcde6,0x631e8ecda0053fab8176a6fdf947ff483a7b31a2,0x297f677f5c7d07762323d205be346c7391d0fbc9a0,0x654ede90436a9d77843a0dc05ae4629db075fd5c0,0x44043461a39768e6f6b9f20e36afe5d9bb0f02a0]⟩,⟨[Af0,AA,Jx,Ng,AP,Ao,Af,Bd,AaS,Ae,MD,YE,OE,Ahc,H6,BZ,Cw],[31575,0xb04661b479ba65d59ac1bdf8e3ef0c6922b269bce,0x25431058b69f9cd3ea3b0db3d6c27ff9862fd3963,0x4730fb783a4ec2570bb176ddb4f50a3847a6943c,0x2795bfc8c3d874a91d7a1e8c6522a2d3644275b660,0x489049df99b063d5f0bc0b91bd2fea4d212786280,0x1116ee541357864cad2e1b34e82d4ebf7551054160,0xbd96ee701c408f3fb90b967c33fafd2875c66d960,0x101109c39e93086840b0b3486e8b25a8625a18e0,0xc43f7efc2616f1867891b4597d96d9f2599f609c0,0x130d76a907feffc7087d55eeb55db7395776eb820,0xf6c8440ea26c06415248326d08594ca9bdb9d00,0xb0dee5881ddb01be24667b7b718a4ba57d4a944f2,0x9eaa96b9187d354049e2ec2a8169843459b88cc6,0x4ca19026051fef50ca7e9283b0bca1a6d13c15ae60,0xdcaea4ccef28c7f4000145e13ca60109bc9bcb2c0,0x880868c3472ed1cded73e41c6d5fcbb3761e0540]⟩,⟨[Af0,AA,Jx,Ng,AP,Bn,AB,Bd,AM,Ae,Am,MD,YE,OE,Ahc,Vh,PT],[2125,0xbdd0251ab5bfff641583cd2ba01b264b8265b6fa,0x281fad1115b9db57b988c2bed0258e0f52abe611,0x4ca8af1cb93633923a665090af6580c4cfafed4,0x36638ffa2aba819c9185afe4eb0545c940431b340,0xd84beda61d826fb32b0d96d2f8e7309d5479c5a0,0x127f2d1c9d1bf4fa53cd43087824800fb85fd140,0xf49173d94e3a5119d5df0234faa9b3d5b97f9a0,0x20b0c4787da6e94173ebaf585f22c3a9f2f6097c0,0x629eaef714ddbf1ed269917bb5e25061bac30db40,0x80ea978b65b16453d888691c1e94c9d38b959bd60,0x135a4f2e65f5814b2f8ef0398cfce6f67bf7b020,0x2337c2dbb53fb1910844fa2c7e351bf1b868640,0x1af643ed9e39c181954cf5690c19551a5e1f06a76,0xaada25d88a4180e422f7ffb904f7659deb74a22,0x30e9e3f842d8769ec45fcd3dcbbb8a5df1e6520,0x5f45419f0ebc40c14ac6dac18a775c75c2e612c00]⟩,⟨[Af0,AA,Jx,Ng,AP,Bn,Af,AB,BR,Ay,Am,Cn,YE,Ahc,AK,N3,Ahf],[123,0xafca0afddf22d054fabf36b93539ca8eef8c196,0x2528c7cb65329208b85aff4a31e3e5065c39857,0x46fec425af432eeaeee3083bc91bdd88da5d4c,0x2a53f5828ffea4e80f7daccab715c6bfe54cc910,0x4b260371ee02392f9dfff477e10f2a99f9a7070,0x7d2ae810e716143d54beaf8c32df283fc5b42f0,0xddd3790689f75360eb763a8b4e15eb0b28aeb8,Axe,0x1bae303675f1f32ed8fb4b5452504a1e8c4c3420,0x1e1c9b7f7a44eea7e5dc26cbf366c2f8f5505458,Axe,0x13f620723c76a77c4950d55847dbd2b2892b0a0,0x9e3aaba9d25296ee81f762a64a3b415113e2ae,0x3ced2bdde6a0e2f8e8836e596ce5ff8c47c42a60,0xba5eb13e0b26488b43de5566ba6895a2c9135e8,0x1f3092b27e7965b2328e4d59f0477936f6533fa0]⟩,⟨[Af0,AA,Jx,Ng,AP,Bn,AB,AM,Ae,Am,MD,YD,OE,Ahc,Ahb,BD,PT],[875,0x4e2887bfb43fffbfcc9faed5ba65883d35b16976,0x1085837f816aa59c97b0c8a8ec4bb2f74028aa07,0x1f90c0935b528db4aea299a4fced8f60194870c,0x15a304037b9dbbc3d494bcfaa01cff622cf943fd0,0x591034adcfea6a3ab75ff2cf576e4131b95f5160,0x758b95178cb4256334e581df858d19d7bff2010,0xe78eae8833d3461c38ecaea7d630440a0b13fb80,0x290065d1ad5d66b59d8388ac51a648dbb3f70d020,0x34770d75f79df484a2cbe64662c83fa68201cf7c0,0x7c64a5a5d38087ea12f2eb682c50510ddcb0f80,0x119be16dda9fd8c884227d163f1a8df8dc34320,0xb0820558f4a8018ce668d1fcc61696347fb5f012,0x4659d35929debc9a2c843c1f020b8431f78a60e,Axa,0x7a48b9eca71d288ceaef811a7d54d9eadcbfcd0,0x26f2b4014daefa73f912fa5e1a5fe519b70a0f5e0]⟩,⟨[Af0,AA,Jx,Ng,AP,Bn,Ai,AM,Ae,MD,YD,OE,Ahc,Ahb,AW,BD,N3],[25,AkU,AkV,AkW,0x720c41123b7592ec03d677eca25fed5f313f00,AlU,0xb63cfc784dd22a18c116bcf8abbf795ea85fc00,0x1335c6550b1206024af3777a00507f3a2556d7c0,0x75a8aa6f6463f85975de89c7d5588ce8500e560,AkZ,AwS,0x18ba00b2cdf4e3ecadbdc1a1816b6b5e46b1e6,AkX,AjJ,0x1a15426a7673a74df2ae1c0b7b6d9ad0e2843c20,Axf,0x1fb2cb651cd3677463665605ffcf37157c236e0]⟩,⟨[Ahg,AA,Jy,IM,AP,Au,Ao,Af,AB,Bb,Be,IC,Ah,MD,OE,Af9,Ahh],[885,0x4f0d32fddf451e7762b5fce6cc9e47f7b12fc84a,0x10b5d9d8bbf272d76f0055ecaea168f14c984e59,0x1fed1a8c437f61fa09dd82882750d2d7b03f074,0xd4013eefca7ab77eb1a0a93920703fe020da660,0x64b47cd4fc8f789705bb1553ca85c41e863009a0,0x27c95b236b84bc4087d8af0bb6453e943e3fe0c0,0x81de22b47fa391056d33e09b98357d97b95feb60,0x323176f0777c1bf5e6e549c03c3a58de873c580,0x5d6e853f3b8eb217f6ab3ea83931bed4e350be0,0x5338a79d60ed366b9d17b1e103fc427fef6a3fa0,0x95ee42d67f7404cefe97c21b3ce5072748352f24,0x3cd4820adacf7e81c7b111d41f32ee9e30bcd6c0,0x8f9ffc2fb30ace0ddd908868756c17b36a8d160,0x14f3d0ffda6c98bdb49b0b5b7397451d853d65a6,0x4727a6f3c8564f949f20cf180c4ef07e9b48ab2,0xb2163c1e69c3c3e12368134a4aeeeab127653d60]⟩,⟨[Ahg,AA,Jy,IM,AP,Av,Bn,Af,Bb,Ai,Be,IC,Ah,MD,OE,Af9,Agh],[3,AiO,Air,Ais,0xeaf6d4f3ed7f18bbea56c5d6f638a26cd78c00,0xc08bed87872b6d54a4c68b7f8aea53eddaafe0,Al5,Al6,Ah2,Axg,Ah2,0x1502abb26cdc9f0f11d0b28a2d2b4b809f7f5bc,0x116f9e34ef4fad3fe116870acee5af7a01ed320,Ah2,0x52934e6ef4915ad9af07021405e991b4cac3c2,Ait,Axh]⟩,⟨[Ahg,AA,Jy,IM,An,Au,Bn,Af,AB,Bb,Be,Ah,Bp,HW,MD,Ahi,BV],[51,Axj,Axk,Axl,0x7faa933d795eb34a3c4e51b2ce836433d30d088,0x19e29bbe84a99272ea2fac23d33519a441a0194,0x173e0a7b6a2a4e3b10a3512cb004ba3538f550,0xa7c7ab294ff772294e3b9f9a869e88d1d3d406,0xbd7ad70413a5765edb1249cc51b1d6660734e,0x7895a6b14fe550e5565aa13004e22672404652,0x4cbb9d265e938f081ad306f072c0ac649acbd60,0xd0a2dd4ff17c557f45e9845bcb811948d884980,0x471e76b03eaca66b955ade52e60519deeb0810a,0x5b7ea235feefdd93c5e6f2cf5a2936b9d7c82a4,ApT,Axm,0x5f14de79ce3ecc6caf9d090145a7a3a1b8678a2]⟩,⟨[Ahg,AA,Ag,Af,AB,AO,Ai,IC,Ac,MD,J9,PF,Km,Z2,Co,PV,Ahl],[1,Aie,0x290e56f7f638c04155582da77d8f5fd9927ce0,Aip,Ah4,0x1992109234679be6e31da06b57498c6a68dc60,0x2ea60add33aacc993621752bab4dac6cbf6b00,0xa10acbed77a336f05b3b88feb92217c685f654,-0x116e55ff3f6dd790fb4234b8d68b18c9a0f110,Ah4,Aig,Aih,0x31c3ad70d50b5c90eb4168c47ee37e8caba007,Aii,0x372cdfeb561acfaf052dca9031ae1d1a0ebb00,0xc12f413a54bc2a624c96c4853c5392ffb8280,Ak0]⟩,⟨[Ahg,An,Ag,Bn,Af,AB,Be,J7,Ah,Ac,MD,Hs,I6,Aho,Z2,I1,A6],[3,0x26e53152f639a4756f004c3434f9d23888cf660,0x2e21a2f9605639e925f05923c318c9c7b939e0,Ak0,Ajk,Ah2,AiS,AiO,0x125cb476e27f44c1c931b4b0d790b92877df2e0,Aki,Ah2,Ap6,Air,Ais,Ait,Axh,AiS]⟩,⟨[Ahg,An,Bn,Af,Bb,Be,J7,Ah,Ac,AF,MD,Hs,Jl,Oq,Ahp,A6,AE],[3,AxB,Al5,Al6,Ah2,AiS,AiO,AnA,Aki,AxC,Ah2,Ap6,Air,Ais,Ait,Anw,AxD]⟩,⟨[Ahg,An,Bn,Af,AB,A1,Ah,Ac,AF,MD,PF,Ahs,Hu,Bj,ZP,Aht,AK],[3,Axy,Ak0,Ajk,Ah2,Ai8,Al7,Aki,Axz,Ah2,Ais,Ait,AxH,Aie,Air,AxI,AxA]⟩,⟨[Ahg,AA,Az,Au,Ao,Af,AB,Bb,Be,IC,Aj,BN,MD,Agt,Ar,Jz,Ahj],[93,AlV,Ap7,Ap8,AlY,AlZ,Al0,Al1,Al2,Ap9,Aqa,Aqb,Al3,AnB,AlW,AlX,Al4]⟩,⟨[Ahg,AA,Jy,Az,Au,Ao,Af,AB,Bb,Be,IC,Aj,BN,MD,Agu,As,Nl],[93,AlV,AlW,Ap7,Ap8,AlY,AlZ,Al0,Al1,Al2,Ap9,Aqa,Aqb,Al3,AnB,AlX,Al4]⟩,⟨[Ahg,AA,IM,AP,An,A3,Ao,AB,Be,IC,Ah,CX,BN,MD,He,Ar,NM],[3,AiO,Ais,0x6a43e8938f725e3a307b09230bb98653c59560,0x13db4b0cd672d287b2f49b633c65ca38397c6e0,0x32862f3f977af77d71c63ab75f4b7c7f0f7860,0x424425e3f39e7458cd84f16ade2f1927638a60,Ah2,AiS,0x6de6527dfdf18a9d38897295e199cd77823c7c,0xd6b4e03de7680eacb816639309a06abae06440,AiS,AxJ,Ah2,AxK,Air,Ait]⟩,⟨[Ahg,AA,Jy,IM,Av,Au,Ao,Af,AB,Be,IC,BN,MD,Hf,Ahu,Kg,Ag2],[3,AiO,Air,Ais,0x5648996ac25b3e634adfcb011f337d6e5e7440,0xf770076e4fe9eacea9b17dcec1eaaa7707f160,0x454b68deb5fcdf1cb5036778e5ccda5a8af920,0x937779d992833bc419fca13c0ccc32e177fd80,Ah2,AiS,0x1cc562a7bcda08f3a596e43056040b0b741907c,-0x13fa822ddb7fc534ec2f09365c481e34e3038c0,Ah2,0x31846e0050ed7b5fc709a37096c4efa5b09b1c,Ait,Al7,0xeef79d58b55ae966b1cafff179223da57d1660]⟩]
theorem ACL:WidePrice73.allOkay73 16 ACK=true:=by decide +kernel
@[reducible] def ACM:_L:=[⟨[Ahg,AA,Jy,IM,An,Ao,AB,Be,IC,CX,BN,MD,Hf,Ahu,Kg,LX,AK],[3,AiO,Air,Ais,0x3479a14fe84a2251056d17e95d70bc49a7ea40,0x74ca55238b196bd63f4b2c223d7a95a67302c0,Ah2,AiS,0xa06c81bd956c821aaa4fad4d40e549f691b4dc,0x617b330f33cfe43ed22232f2b23cf716b00390,-0xa9b34e7e9be24cbeeb614889b4d42fedd84af0,Ah2,AxK,Ait,0x85b40f4a23b32c31407e77cbad8ca2a6a28b10,0x6c70f7aa57f5b072879b5a6ffde6e4671acee0,0x71a881beb8721fb1d489ee244b0971bcc17380]⟩,⟨[Ahg,Jy,IM,An,Bn,Af,AB,Ai,Be,J7,Ah,BN,MD,Hs,Hf,Ahu,IV],[7,AxL,AxM,AxN,AxO,AxP,AkZ,AxQ,AxR,AxS,AxT,AxU,AkZ,AxV,AxW,AxX,AxY]⟩,⟨[Ahg,AA,Az,Au,Ao,Af,AB,Bb,Be,IC,Aj,BN,MD,Hg,Ar,Jz,Nh],[93,AlV,Ap7,Ap8,AlY,AlZ,Al0,Al1,Al2,Ap9,Aqa,Aqb,Al3,AnB,AlW,AlX,Al4]⟩,⟨[Ahg,AA,Jy,Ag,Au,Ao,Af,AB,Be,IC,CX,BN,MD,Hh,As,Nl,Ke],[9,Aw5,Aw6,0x42666a8330a46ca01c0b69ef3abb42c8c02de0,0xbc0959a28b88181ce608df11268423fe8e5650,0x1b4e8c0810e761ddb396b05d3384caf624ede90,0x32bfcc460f2f1ee2353faed253539ac7cc4000,ApR,0xd8a8524e383739804bbd40c507c5aa8578d620,0x37d222d4e35507200114a98a43c417987fb6184,0x136569395ca6d0a77998b82252cfb8f17a4d5d8,-0x2cb083f868e2c5c14cb51a1fb5b455d9bac0248,ApR,0x6be5432883d1ad26158790f37144178e966000,Aw7,Aw9,0x1a30128469a16e24ee4a050b01eea91c77c6c58]⟩,⟨[Ahg,Jy,Av,Ao,Af,AB,Be,J7,Ah,BN,Bl,MD,Hh,As,Nl,Ahv,ES],[6,0x1d009befeb14bce796218f0e336d2fa10fc8fe,0x789dc6bf80b7bce615a919196024156ea8281be,0x179775284e52e187e3873d78d92c7288689bfef,0x215cf747a9e3ad1cd02664b13e0c5d99463c8af,AxZ,Axd,0x89338bb36978d48d40953d71553fd64a189f4c,0x321c93604a1f3e8878b1dd924a7248cc7f66282,AxJ,0x1107f0bc714491f1d32af3104385a3771efeb1,AxZ,-0x69b134d3f1fccba742566a01799ddf39667441,0x37692ef1b47f5cd0568bbb7fd5287af42d8d8,0x7b7ef65f148b63119124fbd2f540fac8a55fc,0x510a944e141c7be24de80d4c22af9e1b6064542,0x2b7479c15dfa434bf080f69522979eeb9d35620]⟩,⟨[Ahg,Jy,An,Bn,Af,AB,J7,CX,BN,MD,Hs,As,Nl,Kf,AK,HT,AN],[1,Aig,0x591f0af5533b998945b8a713c04adda5c47730,0x2654c175dd0e2db95730ae203f2ea81988d00,Axw,Ah4,Aie,0x78484f3f0ce7a5ab2e794eb694c1724043208,-0x78484f3f0ce7a5ab2e794eb694c1724043208,Ah4,0x15c1bd3a18419a541e3e4283021e354d5321ba,Aih,Aii,0x13977907961a3d00d7b10133bd115053ffb488,0x7f5ba602646101b3ace42208ddd912dcc4e400,0x5ceb69d76cc7c7cd0f1960678cd1216a7c84f0,AiS]⟩,⟨[Ahg,AA,Jy,AP,Ao,Af,AB,Bb,Be,IC,BN,MD,Hh,As,Nl,Kf,BD],[93,AlV,AlW,0xa9187648395957b4c16f0468086af430b09f600,AlY,AlZ,Al0,Al1,Al2,0x2201247d97ee74200c76f777de4b5c4be22434e4,-0x1bd6b6e5264b8f7a876c70866e9d7df95070ba30,Al3,AnB,AlX,Al4,0xf352082b6b3dfa071ec447507ccbba78c2f35b0,0x1358a205b8c31941ced5f4c1662494b55556ecc0]⟩,⟨[Ahg,Jy,An,Bn,Af,AB,Ai,Be,J7,Ah,BN,MD,Hs,Hh,As,Nl,IU],[7,AxL,AxN,AxO,AxP,AkZ,AxQ,AxR,AxS,AxT,AxU,AkZ,AxV,AxW,AxM,AxX,AxY]⟩,⟨[Ahg,IM,AP,Ag,Au,Bn,Be,J7,BP,MD,K7,Ar,Na,BC,Cr,Ke,AeL],[36,0x14c7719aa3afc2ce2074664fefef2e1b911510,0x6f42353b1335e23ce58a88e4f55968ef90a825da,0x179affa7ca5c54481d5ce0b734efdfa91a121500,0x320e604d9ddff76bfb04bd0194b43b330e1e1aa8,0x3aa10cbc2564c57d8bbaeb525d3f826531c3480,0x362a14938e0dce6012ef503141f16aa15e35880,0x33735463478d4fb4f837f70a7ff7f05bc93bbc8,0x14b210031c8d30755a478cf287a69804037b41a,Axx,-0x9e58851185316f6ed07e0153b64a554c97b5742,0xae03a79f827c6d6d84c95a55348f1dc65eb5f4,0x2e4f9c63a7b44526966dde6f1bf85e0b3e03e8,0x28ccadf83eb735e32985dfa0153afdfd1e67ab48,0xe04b430044b6ef482cd7324f6a825653b1ddf5,0x49735295c98626c06ed5754e3460907d71d688ac,0x1631c2c7f6e4876d3b12d9cc2fb24b8ff6ac06a]⟩,⟨[Ahg,AA,IM,Bn,Ay,Be,IC,BP,BN,AS,MD,K7,Ar,Na,C9,Ke,Uj],[1,Aie,Aih,Aip,0xa943f67373638e2744b8440b9aeb51f01aed00,Awa,0x100909c334ac773623203dab283a6a81d01c14,0xf21fe183f851cbca6d0a035ed88a0411c0080,-0x794e2910bb00607a0acaf0abfd7230f8a87e0,0x14fb27aee1f7300c9a253b9b346835120fea60,Ah4,-0x8126fa4281c0b80c1fc39b9cfe06343ae768c,Aig,Aii,0x1b83d3c72992a0a4df8938df01652a6f8d32c0,0x523c99ba37f620ac8aac7e3c44182e5031e880,Ah4]⟩,⟨[Ahg,IM,An,Bn,Be,J7,Ah,BN,AS,MD,Hs,K7,Ar,Na,Ab,A6,Cr],[3,Ais,0x1ee22b70d6517fd095d0f3520ec239f5f75420,Ajo,AiS,AiO,Al7,Aqd,0xcdfaf0ba0513a93c9aa69db72eaac751826f60,Ah2,Aqc,AnC,Air,Ait,-0x1648f51277c803c37bbe401c6a1fd7abe7ac340,0x69d46545c47ae0ecdc3ec2010627176dd4d220,AkA]⟩,⟨[Ahg,IM,AP,An,Bn,Be,J7,BN,AS,MD,Hs,K7,Ar,Na,Ab,A6,Cs],[3,Ais,0x77930e46e805ba47ffcfb2eac5259532ac7100,Aqd,Ajo,AiS,AiO,Aqd,0x11be0e5faf1082a59d1bc99990ee567b2d1eba0,Ah2,Aqc,AnC,Air,Ait,-0x22a0854af507a779cf2c9b093475db05276b080,0xb7ba5a86b06f620a1354bde2e661b7cf244e60,AkA]⟩,⟨[Ahg,IM,Az,Bn,Be,J7,Ah,BP,AS,Bl,MD,Hs,K7,Ar,Na,Cq,Cr],[225,0x81de86067f0a81884ad77f739b96e02c4ac3a4,0x16450a77e11214dce4188532ff38a522fe210e60,0x16e6e8f97e9b5d250a9503ec2c6cceef87704820,0x15287009a37d649d87657b533dc24da708cce920,0x14190cf6c7f33322b0f5dc8019fcd9e3da9b55a2,0x483bf6b01ce652c7a7941d76b2cc1e9d15f3d780,0x33fc03435a45be69546964f37cde7b8428d6740,0x12d331ca24f6aefec3fc17c09603c5d0f33f4af0,0x147d209a8699ec34cbba0d3884f2a5266cbbc890,0x2483caf66e9a9c85b1d24e11e11b7b2d9d423e0,0x654bba9e2072dcf036dda7e02887433eee2a1bca,-0x1776ae7378ac0aadfd240459a1e2f50bb6fb2bcc,0x43f96d7a4ef89abec7dea7494887e7a17cff135,0x12171916ed826b0312c2eae366ed04bc643986a,0xfddbc7d62bd0bb356a52a4bf2ad4a96519a7e0,0xa53073c85eec8692d9691e2f737184ba5d3e00]⟩,⟨[Ahg,IM,Az,Bn,Be,J7,Ah,BP,AS,Bl,MD,Hs,K7,Ar,Na,Cq,Cs],[1395,0x32530722846dabcb3699e7c9991743aac35f02c,0x7c4e6a746b870fbc3857cca72904ac40e418d920,0x8dfe0ad7aa900e4c0e68b1eb79d5cfcd1484f260,0x832de9d55c096fd0addb96374bb4ae3ed029a560,0x7c9b5060714a3d0a49278a4d6dec7a1e4b5cac86,0x2316b7c440e09d0f46adb61d3c0b5fc4141cf3e80,0x2559e6ecd677ee33d86c52cbd3e0f85ae43439c0,0x653a76a41c4676c0fab91ed595ab26046b6433d0,0xa32a63784a7e0f8441dd509266546e9099be9eb0,0xe26450c4adbe973ce817e40873aa621acf011a0,0x2bfbeed4bf4b04ab280591c87cbebb97db7e39f7e,-0x9fab96bf2452fc2dc027f05d66047d7d727efd24,0x1a570d9f6500559053d97a6c65b4a9c1c6d60aaf,0x7028cec15a289779745216b517bd83c33a3175e,0x8fcc16e07e4853f37b6354f0b9f19fbda0621a0,0x294c1cf217bb21a4b65a478bdcdc612e974f800]⟩,⟨[Ahg,Jy,IM,Ao,Af,AB,Bb,Be,Ah,CX,BN,AS,Bl,MD,Hu,Bj,ND],[63,0x1308665572459bf7fa8605e151bfa741b25be6b,0x245d06ce9e7394e8b8cbb30be3e290b03de4dc,0x536e2115048f25c43f03b0f0a7c85bba4a7a800,0x61a46d6716bde2534052effec21f99580914f0,0x21965ceb701e24d7b64a809c63312e38270b40,0x81ffbfb67f6350b27096dd245a16bc2dccace0,0x5ec9a402389829282122cc5633667a9a64ddae0,0xc469fe061a1550dfe858ad20eccd3491dfd7ed0,0x59f6d843ea49d09d5fc2cee06f6ac32af07f778,-0xb0a0804abaebc4ba59dc2d645d2fd2027892578,0x14115efaa64b4afe3fabfbd9dbcf13bacd77d14,0x1964445cb67d7e649859ab08b6f43a3b921de7c,0xa3961ca1ef81758a26e15dc0bd47ea65f3b820,-0x4cce387d94f2ce2df43c2e935e5a9c1a5aeb6c0,0x1e03468f3f126e7ee620a570caa5f6e03562d8a,0x510b51ae657b79038740454270f2a493ac86d6]⟩,⟨[AfU,AA,Jy,At,Bn,Aq,Abf,VT,Ad,Ak,Cn,MD,AfV,AfW,Cy,GX,B6],[25,Aj3,Aj4,0x4ec2d7a670782001d917f0316c142f8069b40,Ak1,Aqy,Azg,Azg,AkC,0x5d26fbde74f4d84e4aa2f84898c1af986addc0,0x7ac2511014687da507747a7725e6779e015e0,Ajr,Aqz,Aj5,0xae40d6eddca6d0d74fea00a212409d1572c0,0x35e41cd1ebd58f2f5e2523e57dfc4f10e27c20,0x2166b4f105dff492bacb1b73245b505726f40]⟩,⟨[AfU,AA,Jy,AP,An,Bn,AB,Ok,Kl,MD,Ahc,AK,P6,Ahe,CL,J8,Ur],[1,Aiy,AiD,0x9853014f886c30327f126f7cda4c1c4b41e80,AqB,AiU,Aid,Aj2,Ajh,Aid,AiE,AqC,AjL,0x2c0c03d513376c2c3a0ba97d6df1376c713b0,Ajh,Ajh,0xcbc10e814e70aa3025ad44d179f5f76d1da00]⟩,⟨[Af8,AA,Jz,AP,Bn,Af,AB,Bb,Ok,Be,Af6,Ah,MD,YC,Af9,GI,AaB],[75,0x9eae1c7bb967a021bd0435dc56601ce964c532,0x1e9e2d23212bcb5d6e93067c4702070c9dcd7c,0x1b2652c8b9aebc40014f32767b4b77725a382a0,0x7d9fd223921d39518e4440ffb1f92580cbb9a0,0x86199c11f0bdb15883e59677dd5ee61d4e0940,0x32c9f06ea8a37ed0606bc06111661e1159d90,Azq,0xd8517d5a2f6290054980f1e0ebf638d3e0fad8,Azq,0x2cfaa2077cfa9110f760756d69750f8a122cd12,0x1e205455d6f36c5dc5b073027c8edb6a13e6010,0x9d8cf762a08c84c3f2d0d7152472a9364cab8,0x6c3396dcb571c4fd2be98dda7c8973bca8148,AqE,0x155426c861e070b1c3da20c4b754c103a930e20,0xd40ac06326a61997cd6083a55705e79c634260]⟩,⟨[Af8,AA,Jz,AP,Av,Bn,Af,Aq,Bb,Be,Af6,Ah,MD,OE,Af9,AhA,AaB],[9,Amh,Ak2,0x31ad7d29e7ce7821a83261544889c99614dd00,0x2be5ba3029c5035b1e4e69877832363aba4680,0x7e8e461ce9e8407c15df2e2d0eec37027a820,0x1741d6ec4b52cb54554ae987b0e89a1db27980,AnJ,AjS,AqF,0x3fcb2eb087e5dce9c66f1587d996dfc12d13a6,0x37c60e1af4776a95f90264764d039f827bf600,AjS,0x93149fcf6bb214cb1c0d317bcac6c2c5ab6b0,Ak3,Azr,0x263047ae5d34588bfc23a9668501f68a229a80]⟩,⟨[Af8,AA,Jz,Au,Bn,AB,Aq,Bb,Be,Af6,Ah,Bp,HW,AT,MD,Ahi,AhA],[177,AnK,AnL,0x144bc92b0eb7cd2d5ddd807092988e79a3984fd,0xe60812cd99181d1a7f59e57975103e41420c5a,0x18f4716d77c5a67422ce4cdf5c50ed44edbd6,0x6f84a3d8e4ac1f6977b3b811a05c26369a5b70,0x25a38636571e463c4446eb5d10b20c7b0c482a,0x1740c442dbcde6fe2de39087458365048a8d100,0x1951df0ffa4900d986bc2780830e5e6d03631bc,0x21375e4dc78b47ae2b45c8f36a44e0111645868,0x17eeafb87ba71a64de8f45eb52f25f1a47fde46,0x1e370de6f219e40c82ef825d12e659c29d14f8,0x94151f0c1b73339e0a5c89a0a31502c0f89a33,AnM,AnN,0x2932550a8513cfc7c77ca2420710d2b67d60dd3]⟩,⟨[Af8,AA,AP,Bn,Af,AB,Ok,Af6,Ah,Ac,MD,AhC,Km,Z2,AaM,PV,P6],[3,Aix,0x3924defa44fcc98b42c3cb8a0ac0871e714700,Ak5,Ajh,Ah8,AjR,0x58f9f00c05a54dfc58ba274f387f285a1848e2,AnH,AnP,Ah8,Aiu,0x18e38505114d2fc3ea66134224e5a86fbf37a4,Aiv,0x1a1d0bf1fe25fa75bb9f27ff6f6adbeb21b080,Azk,AjA]⟩,⟨[Af8,AA,Av,Ag,Af,AB,Ok,Af6,Ac,MD,YC,AhC,Km,Z2,AaM,PV,Ahl],[25,Aj3,0xb31ff34032f6566b9b0117292f4222ad6c0f60,0xb0c7157998d38582aa4a1ea47d42f83179c760,Ak1,Ajr,AkC,0x17e4225daf47e8681ccb1cd59332d560f835b46,-0x47dad3f36c834f0bebd0bc4b362f3eaa3049bc,Aqk,AjL,Aj4,0x759a7f3296dfcd335ba5ec98753c3d161263fc,Aj5,0x7fcf38e8f743bba7d5d6eec1e23cea1a46fdd0,Azu,0xb35d7997bd73ec0dbdd7ea2355dea539327360]⟩,⟨[Af8,Av,Ao,Af,AB,Ok,Agb,Ah,Ac,MD,YC,AhC,Km,Z2,AaM,I1,Adu],[25,0x361dbb62332f536c96a1749d168bfdd1830ac94,0x812fe2454cbc1b2fdb5f35a9beafde6b404026,0xd7c30701cdafbebde16d2826ee77e24a9e2bc6,Ajr,AkC,Aj3,0x15ac34f4765e1f9210be37aa5bc0138ef3d63fc,-0xc90ab638b93f6a3bc72ff1f4f4df1d157089e2,Aqk,AjL,Aj4,AqE,Aj5,Azv,0x14f5dbfa078103211f87e707e02ecee6abcfefc,0x236ed2067a3a83d9d4ff58b2091ee407af333d2]⟩,⟨[Af8,AA,Az,An,Bn,AB,Ok,Ac,MD,AhC,Km,Z2,AaM,I1,L1,AK,P6],[2,0x43b419ce639606e2058dbe3be0963c1f508ac,0x85d46415b9fa6603ae746bc1cf1cfeec04cf6,0xf0005ac8d10e1ab10036a0032df04afc2dbf6,0x6ed0d2dcce04a863deca2c255be14ca307940,AqA,Akj,0x12d771a538e1b3d9bb2fa187a5e2441b1bb08,AqA,0xd1049df33b31cbe0d0b87e31ae225241a5e8,Ak4,0x3c2e4fd3e6be3f01cc0c3751ab3035712b26,0x2945ff4a87dc4a46e4b141d16320be3126985,0x773de9a67516d7dbe78cb0adaf0305f07f2f6,Azm,0x1b8422f93ba756d321e1586f5d35d4e166d500,AqR]⟩,⟨[Af8,An,Bn,Af,AB,Ok,A1,Ah,Ac,AF,MD,Ahs,AaM,AgW,Oj,OT,ZQ],[3,0x1091fe73ceb5f3ececfb6ade096ac1535b1740,Ak5,Ajh,Ah8,Aje,AjA,Azx,AnP,0xd864ad77cc24734c742cae40071ec99076540,Ah8,Aiv,0x84f6778da38eea20f0cf178f620548819b08,-0xb48aef7bb43abd056424a5f50190a0538172,Aiy,Aiu,0x13e64df279f03ee6c898c875521e4484f2895]⟩,⟨[Af8,AA,Az,Ao,Af,AB,Aq,Be,Af6,CX,Vn,AhF,AS,MD,Agt,As,Ahj],[645,0x554a628280747fabbbff10266e6d42bd72f6cae,0x509778dbbc79a6c9256c2b49c3000ef6008d800,0x20e3a3a49309caab440dbdc12211ef7a06c89e0,0x300fe60a9c30b0650184f224613294eb1e65b00,0x616df6bbdcade4b9d8913c1357284576c43ce0,0x2b14e6a05e9d5e9a3a77b961226e2e554e8730,0x5885146e0aaa4466beba4b0ca41fce19aff6e80,0x5d7d3faba51a72ec53c1dca9fbdb4b69fce12ce,0x3e36e79e9030fc3409593e1ce88f56cd24b7700,AnI,-0x96bbfc0c9adb409ac81389298caf24e6d4ae580,0x63fc577378cfdd12e2cc49cb8e763792112780,0x8ed77fa8716be13e33b7630d99bab5f5c9f400,0x133772a90643afc90a7f540c4cb9c3d84ba5e45,0x1075050faea123b56b6f06af995de3c9fb380c4,0x4bd05790722eaa5fc38d63b062283b5310db5f]⟩,⟨[Af8,AA,Jz,Az,Ao,AB,Bb,Ok,Be,Af6,CX,AhF,AS,MD,YC,Agu,Nl],[375,Aqf,Aqg,0x4a3ae9a60450b3a6778463b30d303ae0bda8fb0,0x29fc4a4a3a3f9c9724312a15de8ea1f90d96e70,0x3382e2b30e3f15e953318807c24ca59744f5b8,0x1f8949c0bca061230668b78320022374a78648,0x13b1517184606d546fa96271f11b3d001312de0,0x2422ea3c2fac5b14d896cf4f03e4667bd4d8dc0,0x468fd60ee0e14e55e83f76456eb8c0ef8b5281a,0x3d931e5d799202f624ef1eb59dad12cd3ad1e68,-0x5fbd73fd9d7457f8cd1f628c6f915711c5325e0,0xa014589a74726a3322d5e8ce46d89402b3be88,0x4fe51b36ed53d4cd5f46f724e8981f9aa81bb0,0x327113cdd8ba23efa534865f9b6a971446050,0xb760b90cbbb25788c0d9d7e63dd9f30d8f379b,Aqi]⟩,⟨[Af8,AA,Az,An,Ag,AH,AB,Ok,Be,Af6,CX,Vn,AhF,MD,He,As,NM],[15,Ami,0x20cf7acfe893c21a0d74020a3094faac1c69b0,0x5b086df4e680d9af9e966afb1a68a117557d04,0x483c3743bf5264813ebc9351656d5212f32dd0,0x6ed971f5cd1f931b3323afbfe81f2caa3e680,0x291befc4407806048bcfaa8d42a9bbbf27574,0x36e16c8db9c57adb3cf98d42cb525604d4430,0x1e3f095a7ef048d09e7ffa8ecf8332aeb8f4f0,0x230cb6e0bfb5b54b20a25e66883a9cadb519aa,0x19f8f16bc049177768376258c188cdf635c6b0,0x403865c67b5bea4f594011416a5079d47784,-0x3837fac63f39604806b75ce7910c00a4eebba0,Ajd,0x78f50152e6654425eb4b669e123e9a2afde3f,AnG,Ak4]⟩,⟨[Af8,AA,Jz,An,Av,Au,Ao,AB,Aq,Be,Af6,CX,AhF,MD,Hf,Ahu,Kg],[3,Aix,Aiu,0x10e6df2d3389afa7e131909e5a13c241a2760,0x49a68feafd5ee635c6bab6ca1b9f27c863880,0x3d6355e254de85b84169996335649b5157500,0x9659354a344cad503f82715145327aebc54a0,Ah8,Aje,Akj,0x1897f09d668b66416e54c8fb7dc4db1aee4162,0x9e4938cab4a9d4f306d8d9c4a78236f028540,-0x1409182cacbf010e020ba0d501789136ae5d40,Ah8,0x2fa2dd1dfb26326cecaa2975ba3690a8d9c23,Aiv,0xb42af0719bff2a2eb1347262d7a92c6970c40]⟩,⟨[Af8,AA,Jz,AP,An,Bn,Af,AB,Ok,Be,Agb,Ah,AhF,MD,Hf,Ahu,IV],[9,0x2e243569653b162b7b7381c1eb1b5f0dc606c,Ak2,0x4a8e1800e5a0cde6ac0dbbf3c11aa2e16a5c0,0x6f44bebf6025e23e0a94c90259eeb703c46be0,0x107a5ef35ef43ffc0b8408f9801022a2476900,0xeb05c5abafd0f600b24d37101c73aeb92b8a0,AjS,AnJ,AnI,0x102863eb75ae808cd9d8a564b8788af7f2469a,0x31edfe526ee81fb4782b5dddb0cf2cc85749a0,-0xf232da43194a98173b762536b86257fac9260,AjS,0x16fda4ffba5c52da94dfd142419a36eee68d9,Ak3,0x292aca63152e12dadd795580cbb63493830ee0]⟩,⟨[Af8,AA,Az,AH,Af,AB,Aq,Bb,Be,Af6,CX,AhF,AS,MD,Hg,As,Nh],[165,0x15d18a510317d937d6ca2dce4be06a601774b6e,0x15b4408f48e14a79a3f3ff9ce058fe61b4a7288,0x26bb0d9a5649d542a92be3161e86bf92eccccc,0x43f5fed55832878c3601b939c65098843cd604,0x1035b8854664c915945b477fba37a3cf9e2106,0x67f523961eee8e188df5a2e9616b98c66d2e30,0x1454c1703bd49441c644bffad2516cf83052fa,0x15ad307264c448255a81b21ea498dbffe4f4500,0x131279a781cd5dce855a590c72d666dfae41bb6,0xfbb76036970abe5b5f605d336db88d52311e8e,-0x24235a5eca77aac6f4136bf22e4f4e058501094,0xa123307eec0cf8459b5ee1111c09b0d2e7234e,0x248a79f582395d575aa0077a8c8910c7ce7400,0x319a38ba7f0eb707a117a691c41c3b656a5c46,0x435bfce6e2938c33f34374ab029e0f8227f744,0x1364ecb9c9dc4f4e1441efd3d1ab0938f867bf]⟩,⟨[Af8,AA,Jz,AP,Au,Ao,AB,Aq,Be,Af6,Agc,CX,AhF,MD,Hh,Nl,Ke],[9,Amh,Ak2,0xe7cf7bb7fc6e3ab2f36d40abf9a11ad8f35e0,0x15958770f1546f97111e99033d7d7d465829e0,0x15491c7fe20d7aea0146f41c4a628b516ba920,AjS,AnJ,AqF,0x4bb455242899a77c9514e963bef688a2f04566,0x5a8d6f1830e895dda7ec476875b2ea0a05fe0,0x1a39ebe6fdff65230bf7e843661cf46fa2e560,-0x31bfdc48fa9baaca7630a0ca9887520bdd18a0,AjS,0x734a2161d26f00f29b7877d56448030f67f39,Ak3,0x327a0d034c34d227459ead62561982c4901020]⟩]
theorem ACN:WidePrice73.allOkay73 16 ACM=true:=by decide +kernel
@[reducible] def ACO:_L:=[⟨[Af8,Jz,An,Bn,Af,AB,Ok,Agb,CX,AhF,MD,Hh,Nl,HT,AK,AN,Kf],[1,AiD,AzC,0x5cd193f3bb7caca3374614894be73b9cc9a8,0xe95e814d5cf84af5551045433bd44512444,Aid,Ajp,Aiy,AzD,AzE,Aid,AzF,AiE,0x6d198fd6b2367593b14087f78deb11ec3b444,AzG,AqR,0x1fa4360e91688fa246c1afcc7b082ba71545a]⟩,⟨[Af8,Jz,Az,An,Au,Bn,Af,AB,Aq,Agb,AhF,MD,Hh,Nl,AK,AN,IU],[1,AiD,0x54c096ffc33fad054df2b5b522efe2c2e8cea,AzC,AzD,0x1e2612162aae935896c2338affb9a2e31f102,0x194257583c53c0d958a2e287ae37036e64b9e,Aid,Ajp,Aiy,AzE,Aid,AzF,AiE,AzG,Akj,0x4d7559c820cde5f16a7ed82b12e2e64525fea]⟩,⟨[Af8,AA,Jz,Az,An,Bn,Af,AB,Ok,Ai,Af6,AhF,MD,YC,Hh,Nl,BD],[25,Aj3,Aj4,Azu,0x7ca4fcc08694ce8af5f358d6ba8d291d9d8780,0x16e6d03418706e5efa47ccfbb9ab268d44a9a0,0x3fac54886883352f0bc62581761cdd52194200,Ajr,0x2231ad325c11920fcce952ba53780b0bc7a640,0x59426309c79ee892f8683b6a34ad6fb9205e80,0x5c57542dffb4d9c4135718b1fbf410c9305106,-0x6ea908fb7422a0f0cf00833028dd3191647680,0x4cc7d565ce167cdc2bfb94db16b8963459230,0xbcdaf59f93e46643397e21f74461e1ca31d0,0xf6d414f0803f010f75de4f82b16465d1e3599,Aj5,0x6ea908fb7422a0f0cf00833028dd3191647680]⟩,⟨[Af8,Jz,An,Bn,Af,AB,Aq,Be,Agb,Ah,AhF,MD,Agd,Nl,A6,EJ,IU],[6,0x2730dd9d9b19563a272297a950a66f6c4f1b8,0x55260f7fd1d880a10af8909273609f11c3ecda,0xd3bd04270cd3d4078df08eb621bec3c12478f,0x78b5746f5d3a25240e6df5b9f1e52227f2431,AzH,0x3c7c02162dec8a874df0a941f7846b81696a0,0xc9c9e83b84cf6c69b0ef345075448252cc600,0xcb1c4d6b2ac214a610a93ab3a1c2b45df1a04,0x27c26d4c235a8469c6f9989a93d3edf50b283c,-0x4580a82dd215c4a5297a291b74835eeb968dc,AzH,0x992a59b78f65dd6254b188e61abf7818b0680,0xb48aef7bb43abd056424a5f50190a0538172,0x8449400db2b9a7c487750b3500c1236735d24,0x55188ae1f80bb0e4c9b17f874450914f75c3,0x25063657466fd9c251ae2586cdcf0f45e21a3c]⟩,⟨[Af8,Az,Au,Bn,Be,Agb,Ah,Agc,AS,GB,MD,YC,Agd,K7,As,Na,Vi],[425,0x6c410410a5a66b8a45a19ace80894f9e20e80,0x2e1608fda0c09a5317a597222e8cd0231717b80,0x5bfc57084902ddc6e66ed1a502c4841d53ca5a0,0x24399a5f59caa146fea235f8cdae137aa661100,0x3832ff6bd1aa08b69d9c2868b3ecb4e7fe5b2c6,0xdf7deeeea03a52c8ae9ad2ba49c0d2fecf7ec80,0x11a1ff6dc47407973cd94788995c1b3f9de7d80,0x1a6ed9cc099061451b2ef574fda1033609f7440,0x52615167f146f4a44bd7edc08d0c900191c5a40,0x25108584059113e5fdc17979bcf8061f1dd170,0x390e5787be38fb8e67cb34f076b69976ee3290,0x153d4b22258bb1a1d01b2fd0055f7d59f0341bd4,-0x4c42c1abd95fced7b6e56da77944ce8e74d49d7,0xad80551c66a2d5bc1d4124c03d0b7d477e3714,0x31f471436508eb4cfde023eb4a99845c70510b,0x5e1edd0bc3ca0f74658cae6a33ae9f960c0400]⟩,⟨[Af8,AA,AP,Av,Au,Bn,Ok,Be,Af6,AhF,AS,MD,K7,As,Na,Ke,Uj],[3,Aix,0x33252aefba0d6c0ce6fcdb9582cd7256887e80,0x54ba26eec0abb7fb54af342853994d468d60a0,0xf8ccc061215910dd7c187e68d1d6fc548cde0,Ai2,Aje,AqR,0x19b6cc12fcf0f74211902e00dcbd5be2962ee2,-0x149885e777f1c98e53a95357b0f4d19a825400,0x1e3d2860cd12a06de2e65b578ee4aab0db8680,Ah8,-0x1f81bf475f2eb80c96c2436c998a8acf3a67d,Aiu,Aiv,0x3483466a2882c160a1a2951f65cfe1ae1d0580,Ah8]⟩,⟨[Af8,Az,Bn,Ok,Agb,Ah,Agc,AhF,AS,MD,Agd,K7,As,Na,P6,Cr,ES],[3,0x434804a8500177fe6bbf01f60b0a38bb23d00,Ai2,AjR,Aix,Ajd,0x35fa2a5590467e746dc4cb658c63c02d4b9e0,0xd71501da286cbd50b5da0ffa2bc4131ee09a0,0x97cf31210805b875f0252729cd9cc8a2a98e0,Ah8,0x168572f67a98834260873dfeca7dc4080817dc,AzI,Aiu,Aiv,AjA,AkD,0x2c92a5854ffee641c02a4bbbd51855ab8d820]⟩,⟨[Af8,AP,Bn,Ok,Be,Agb,Agc,AhF,MD,Agd,K7,As,Na,P6,AX,Cs,AK],[3,0x938ba8bb4a86114359a49b50dc4a7b95cccc0,Ai2,0x53c7d17614fdfd32a34955be67d0c6e5ec9c0,AnE,Aix,0xbe760c006e8d1858726a196347f9b0078b100,0x1d93138ae1fa4f9ad7f1692b7069280ef85a80,Ah8,0x14aa016641ede454f8857ad6f6f215cb8cdd1c,AzI,Aiu,Aiv,0x3589d06afe07b7eefc51011d6c0e912537e70,0x311875a9960127adec13dcb968ad47938dc40,AkD,0x302be5a40687ac1f786af7713e82925530f740]⟩,⟨[Af8,AP,Bn,Aq,Bb,Be,Agb,AhF,AS,MD,Agd,K7,As,Na,Cs,Ab,A6],[15,0x1d52eb72d35f5ddabfd4320f9246a3bd31f460,Aqw,Aqx,0x1711482b50a2b23f269097fc1da7c8381be20,Azy,Ami,0x114cf6207c7a05af5cec71fd163dd62a14e980,0x689efa6532b27fcfcf67f0e07a7330e1a57cc0,Ajd,0x5040bed3f902c369b40ace36b512a4c1a46f8c,-0x1621572223fffcb429cd3ee1a47b97a56c5211,AnG,Ak4,0xf0a9d57137b47da22fd8ae6b478852f70ef0,-0xe0d72ae3ffc9432f976e1ecadf7514cdb579c0,0x38ca103d805d506444073f7a1781614129afc0]⟩,⟨[Af8,Jz,Az,Bn,AB,Aq,Bb,Ok,Be,Agb,Agc,AS,GB,MD,Agd,Ju,Xn],[1077,AzJ,AzK,AzL,AzM,AzN,AzO,AzP,AzQ,AzR,AzS,AzT,AzU,AzV,AzW,AzX,AzY]⟩,⟨[Af8,Jz,Az,Bn,AB,Aq,Bb,Ok,Be,Agb,Agc,AS,GB,MD,Agd,Ahi,Jv],[1077,AzJ,AzK,AzL,AzM,AzN,AzO,AzP,AzQ,AzR,AzS,AzT,AzU,AzV,AzW,AzY,AzX]⟩,⟨[Af8,Jz,Az,AH,AB,Ok,Be,CX,Vn,AhF,AS,GB,MD,YC,Ag9,LC,ND],[27250,0x2b747eba86697d4bf044ab34621ce0abe7f6f8a8,0xf1a7cc5c5ab762f1f28228003e3e9e28fe8bad0e,0x81c09a24e95cdac75a677b004a0d0c03dfad936,0xe747ed8d11374e5d6f3f039ed8a3ef1fd6f45dc,0xede949798219cba392507c44f9ed54a699e42166,0x4d4b6e02c7b6d857f2a37ab84e01b9df3250f3ec,0xb84f41354e86af315ae3b13c82b8d03e86f29fa0,0x30a1908e7f2a88538d3b9efd4e642ee053b160c,-0x1059aaf38163d87894d872bf4d0ba8a1db943938c,0xa27ccda2b586e9bb6a000f052fc0450dcaf8bea5,0x4690ec125ccc119338520c34cbeb451267581b7,0xdd25a82155aa9ba587f2f726b2d362c902a816a,0x9c06f717390c4bb28efee97010fd18f7cf60696,-0xb59b4e71c034eca53c2b9df8328596b347438c14,-0xe135c7179923bd4537994f1c0d41be5dea5a8a4c,0xc82fcd6a4f3c36766a4f62c39a018cc54217976]⟩,⟨[Af8,Jz,Az,AH,AB,Bb,Ok,Be,CX,AhF,AS,GB,MD,YC,AgW,Oj,ND],[15700,0x19095793647524f5bbc0394d9f65a86e51095c10,0xac77bc203bcc7b68e8422eed9faa4ff2b45f510c,0x25b9b1e5d2f259e180ac848635e6720626d65c8,0x5fbae04237119a290960b26558fe5d25d9918e2,0x7993e9643dea54d0e1150d7943fa7530d13b71e,0x2886b748788283032c38e73fdcd640464eee0662,0x65e4620b6021005fe76ce060fdb0a3e7c5b12514,0x6a307b0f362ad69c336d1b6d8c9b54bff9330240,-0xc87b9e84526d31af0cc8aaf6f60c5154b1d07036,0x4f46e289919b3c655df1acebec05aeb8043090fb,0xf5c6f0aa12e31975597f2df8664c689519069d7,0xd819abb576bd9f9b3480fae28d49c2eab6b7d0e,0x1351df0fe3e4f5eb5f4c4fc0faf0f6bf4152f2,-0x6d9f189b62b1a238e84bde83d3a2f9d1557dde98,0x2b4058a70e8922504ea19791d5c3f9a8813ea368,0x735641bd7c185b80d1aee984e4b5446c0351b3c]⟩,⟨[Af8,Jz,Az,AH,AB,Bb,Ok,Be,CX,Vn,AhF,AS,GB,MD,YC,Jm,ND],[21625,0x227c27813bb1a8b790df984df94f489b35bbc554,0xd79d43bbee0c98e7194fa80f19bb5532adbf0e77,0x4c6812c4799f13c13527b957995580df3c8a891,0x9ca01920745c7f75719aa43c79ed7389308b3db,0x5734f14bb1dda13ff6db6247b5784f55462dfc7,0x778cbc26579f79fc4cba8f0c2dd0fe728fa58dae,0x667b87d9e1ab83902f163672ead47e7399e425b4,0x9243979077db9dd1713a902c7f396a8ade2c93d0,0x127eb90a9e1917ad08d3bf8020159ecd0f33aca,-0xf34bd0559e69474da0e3107aeeb6640923add9bd,0x76a92442fbbcd3f4a01e7321ad287f4ac44a3863,0xcb21959d8c0a7b3dc0f7d36f3666af462ad2af0,0xef1cae220a5b6d30718398849359a9b7efffb22,0x3c348769f629fa8c116dac7ffc4cf58db4548de,0xb2b8c4bf59d2615b553913547ff395e589d4c4a6,0x9edd20aa16f3e4c2f66b9f678e2dda93252ee7b]⟩,⟨[Af1,AA,Pc,WJ,Av,Ag,AB,Ol,Be,Ae,AR,MD,YD,Af2,AfW,Es],[1,Ain,Aij,Aik,0x53baa178c2fa2ff5834efedf635742dc44e20,0x5ef8d273aca140c58d15971165a14fe151280,Ah3,0x167c61f5d34e21a0138d306404941a0a188c,Az2,0xe0b4612b487afb7a6f0bf78945a4b9d55f48,Az3,0x582af3b8c7564ee72ae522ea52ee7e6c054,0xe6415bc0c5af6ccd9501ef854d9aa43e6c,0x4fe9daa335dcd36b659d8c771fe5276e55dd,Ail,Az2]⟩,⟨[Af1,AA,Pc,WJ,Ao,Af,CG,AaS,Ae,Ad,MD,YE,Af2,AfW,Cm,Cx,CL],[4435,0x377caa642cad8c0f0e18269f41baa4b5328ff69,0xacc80232a0f5b7ad91c43ef1aa0a8a880e6f48,0x41cc70bfe6e706f27e7c86e5264e977a4c529a,Az4,Az4,0xa60163d1c21947f68778b4cb89dcd0065e4b790,0x117a50a222275d2ed211e61e4356c0ecf9ad20,0xb479996bb0722a6b0752ae756f34363fc89b5a0,0x67f113823bbb67139b7475a08814f8201771450,0x5e44a8674b9d845d2f5bf3c32632a24415e540,0x10c757a5e358fd4baaf2768373d86749e57300,0x2a5eb51b970bda94fc4df5ebd4cca2d5deaea6b,0x33264541ee20ae77ac7c7b694299ddb9cb8243,0xa1b89e15cd0f895dfc8b3a82831708421c200,0xe2538415906c02d625f4e79abb93a9d548570,0xa6a3f1ec3178f8e6abc94c2d243764dfe91df30]⟩,⟨[Af1,AA,Pc,WJ,Az,Av,Ax,Ol,Ae,Ak,MD,Af2,AfW,P8,CC,CI],[1,Ain,Aij,Aik,0x259d3daa24063bae834101617b3a89af9f00,0x3bb0b5bba5c544a4c52e93826848c37810c0,0x73c9a9c59622417019c839f27bc3b6e2d0e0,AiV,Az5,AqS,Ah3,AjB,Ail,AiV,Ajs,Ai3]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,Ax,CG,Om,Ak,AR,MD,Af2,AfW,D6,B4],[1,Ain,Aij,Aik,0x7ec9ec7ae949fd63aecdf34e5dc3937471a0,AkE,AqT,Ai3,AiV,0xec3792cb4d9c3f34fe6114ad8667c1cb2140,0x2ddeb45813f65536833f9c0c9e5ba8178540,Ah3,AjB,Ail,AiV,Ajs]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,Ax,Ol,Ad,Ak,MD,Af2,AfW,P8,B0,CZ],[1,Ain,Aij,Aik,0x5ebd39866722979b6d7d4eb7895506bd77e0,AkE,AAe,AnQ,AAf,AqU,Ah3,AjB,Ail,AnQ,AAg,Ajs]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Ol,Ak,AR,MD,Af2,AfW,P8,Dd,C0,CI],[5,AjT,AjM,AjN,0x2a1e92c6ec7caf1d7a42aa0cb058e58e15400,0x29eb9e63e5353462f28188480b9525bfc8c60,Akk,0x4f8aed0081604ba5d7014ef353ceb21f2e5a0,0x2df6fe466d302cbd70df21a92c6625ebe2e0,Ai3,Akl,AjO,Akk,AAk,AAl,AAm]⟩,⟨[Af1,AA,Pc,WJ,Az,Ag,Ax,Ol,Ad,Ak,MD,Af2,AfW,P8,Dd,B8],[1,Ain,Aij,Aik,0x26a7005a835da57cfb302eaf9593907d42d0,Az5,0x51889eba64b61831f9be3a86070aff30e5c0,AAp,0x424dbdffb3938f06615aa40349274468e4e0,AqY,Ah3,AjB,Ail,AAp,Amj,Amj]⟩,⟨[Af1,AA,Pc,WJ,Az,At,Abf,VT,Ad,Ak,MD,Af2,AfW,Cy,GX,B6],[1,Ain,Aij,Aik,0x2758fcadaf413dc78844abca0cefdf4d4cae,0xcbfb7d764561f8955062afa47575b063f84,AnT,AnT,AiV,Aq7,Ah3,AjB,Ail,0x79ec3825a2a259213b79415ab0de66d962,0x3652df2ed73234482efc48ac319747c634ec,0x2ba8c1380fae7d47ee630cdba8d62dea5fe]⟩,⟨[Af1,AA,Pc,WJ,Az,At,Abf,VT,Ad,Ak,MD,Af2,AfW,Cy,GX,B5],[1,Ain,Aij,Aik,0x20869e7ceccdfa344b0531c7ba8e6820adb3,0x1a647438e93ca6afcf851efeec1a495f7d7a,AnT,AnT,AiV,Aq7,Ah3,AjB,Ail,0x1d73241e620164360ae91a837f78fd62c61,0x28ae22cd524bad21b47d54a78cd4596cf6f6,AAA]⟩,⟨[Af1,AA,Pc,WJ,Ag,AQ,Ol,Ad,Ak,MD,Af2,AfW,P8,B0,CA],[1,Ain,Aij,Aik,AkE,AAe,AnQ,AAf,AqU,Ah3,AjB,Ail,AnQ,AAg,Ajs]⟩,⟨[Af1,AA,Pc,WJ,Az,Av,CG,Om,Ae,Ad,Ak,MD,Af2,AfW,D6,B4],[1,Ain,Aij,Aik,0x1099359c781b2615b81a37b63de812d12da00,AAn,Ai3,AnS,AkE,AqT,AqS,Ah3,AjB,Ail,AnS,Ajs]⟩,⟨[Af1,AA,Pc,WJ,Ao,Af,CG,AB,AaS,Ae,Ad,MD,YE,Af2,AfW,Cm,CL],[65975,0x3396c69c4eb2be858e345c9f127caa6aebe3c1d5,0xa0a4ac2e507e495975097d688407be86d4ff2a8,0x3d2d1aafd2bb206159b6a0fd7e5de305ffed0d2,AAK,AAK,0x82f66f5f028639ef10c1df4f050da9eb7bd46e80,0x161a27e61b1a8c46e9b4ea9e1c516b95d4107f0,0x1aaa678c45bea35df59883a1d943f6454786bc0,0xaad1596b074df471c8f9644b6b888902663d6860,0x648babdbd9956fb230540f64b1d94c64fa42e6d0,0x4da58f938aa332fc2f7f051624ce3c304e4b140,0x1999592a806517b65c6974207ea7a4bd6362a00,0x1d8e0434f644c4aa601c81216fb85b5b31a3e9d7,0x2f8e630fd2eb315cf9c8f33f1b0dddc9dfe65e7,0x61d8bbb4e5f17095ce013ba91d862d57adab0,0x83522a8efc1dcc489d330076f39957b5fe073ed0]⟩,⟨[Af1,AA,Pc,WJ,Az,CG,AB,Abf,VT,Ad,Ak,MD,Af2,AfW,Dg,B7],[2,0x667dcb80a3cc99306a624ab0110c1916d1a6,0x13f260e1a71a3b2fafda9fc5158909d10530,0x7989ca1619906a1cbc269bc5dc6ec419b7c,0x11ba7d5e0361ad4b550de829bbec0b7d8857c,0x3e3da736c1cad667e1c48ea226d22392e2ea,0x5f2623a6e73108202c254f1a02312bd01e,AAL,AAL,AiG,0x14beacc4db0e2152277eae6f3759f117c734a,0xcd1e12e9a7628b68086a83c54f90515fd80,0x2a2e4cce9313703e1096247041fba21eca44,0x5e7ac19da0881956803bff9ae37f9bbfaa2,0xdd1b49cb832b54c0c62a1b3bc7a5ff267632,0x6395d8579c77bd7302d41769d7b69f516b1]⟩,⟨[Af1,AA,Pc,WJ,Az,An,CG,Abf,Ay,VT,Ad,MD,Af2,AfW,Dg,B6],[1,Ain,Aij,Aik,0x33410e295c23187bc713832be83597588740,0x43c3fb853c034b8bc710b8822e77d42853c0,Ai3,AAM,AnU,AAM,AAN,Ah3,AjB,Ail,AqY,Ajs]⟩,⟨[Af1,AA,Pc,WJ,AP,At,Abf,AQ,Bd,VT,MD,Af2,AfW,AK,Dg,B5],[3,Ai4,AiZ,Ai0,0x91aee0f12616ca88c3e98dc750125c9452c0,0x6c8f3ae9f8f18709af6c462d5342221e0360,AAO,0xb69a120006dffaeb2acfd65629da2e6fbc20,AiG,AAO,Aiw,Ak7,Ai1,AAP,0x34e42d56a24b7bd4284e2122e6e4a3da7f380,Ak8]⟩,⟨[Af1,AA,Pc,WJ,Az,An,CG,Abf,Ay,VT,Ad,MD,Af2,AfW,Dg,Cd],[3,Ai4,AiZ,Ai0,0xb9cfdd709690af3b968b2e1a8d0f52c08f80,0xcb4bf28fb409e2a3553229868b677c78fb40,AqW,AAQ,AAR,AAQ,0x2a2584f284e4c7198cbd7c92a2d249d577f20,Aiw,Ak7,Ai1,AAh,Amj]⟩,⟨[Af1,AA,Pc,WJ,AB,BR,Ai,AaS,Ae,Cn,MD,YE,Gw,Ahc,H6,BZ],[23075,0x120b1e5f06162969fb828cd90e084abcb9e982d9,0x382f81949cc88b26dabf38790c20f97e9b34ac8,0x15658771330122064e09a6056dc60a0aed0ecfa,0x24a2043859c76e47c0a24230e41d0d9cd502e0,0x1b0e8bb1796d70addda4203ee892cb0e162a780,0x410754499ec1b311dbecbc8a28ceb7e9c17740a0,0x241364eca1e740e7d2302afe8b6e6412c838a0,0x5d42d4fb0a9a05304e71c046ba48a4f7c24dd5a0,0x3aabddd9147370e20bdda803571f117dd9c65c00,0x21f22f39911f11c4633320e789e352e7b92ad40,0x22a1fa7cc4631f96de42b8a2715fbc3afda700,0x11f1b74153335c80e1d35b4c2dad58051055160d,0x10a2096cf17e65c1eff450083313fb99d681c13,0x9ffb11ffc0f28f4d0838bed4d1a089926527bdc0,0x33800e70e20afabaed1aac6ab4855262b66204a0]⟩,⟨[Af1,AA,Pc,WJ,AP,Ao,Af,Bd,AaS,Ae,MD,YE,Gw,Ahc,H6,BZ,Cu],[19725,0xf6c854c83666dbbabba7bba6008c094919bc9b7,0x3007539655c30112ca85814323e27f4af1659b8,0x124a4ee3f467de2004069568362cc14dd8c98a6,0x305919ff68f9aa7e2fd9937c081371659d3918a0,AAY,AAY,0x124a3d299eb28a9b3337bccede71b10869511fa0,0xf861a76507b439021a0b805f93cb087bb6080,0x1c73607d85add93a245d811e38c774c59ad8b8a0,0x1defc8e15218cb5a8eab63ae1efb33ee323c3c0,0xee723a4c82469d20bcd7d765fe8578c8aec00,0x1250f8f2014e9df8257283f457bc87a2fd3b1b0b,0xe37dc3c1f250b4426fb4776c8a577a9c773a1d,0x7d5e6f8e943a07df41ae3a5fd591baabe46d4ea0,0x1297bd83af5ecc0233da9f82fbc21670d3d2fa80,0xdfa8b12b7c1faa6548d0c82331f2c26c3e4720]⟩]
theorem ACP:WidePrice73.allOkay73 16 ACO=true:=by decide +kernel
@[reducible] def ACQ:_L:=[⟨[Af1,AA,Pc,WJ,AP,AB,Bd,AM,Ae,Am,MD,YE,Gw,Ahc,Vh,PV],[425,0x55136b6c47f75528b04e96ff26268ad371064b,0x108eb16b4f3546211578f99f186040a600ce58,0x64e2e03f58386014da2e0c4dbd79f1c75906e,0x18086484053263ea39c2869467a6857782f1ee0,0x8e1ba87cfda1e831c82674069a46d3b2912e0,0x8cc7070dcd0cf69e5e2dcfc56756573f74160,0xfea5c2d48e51a184863cd9c2ac83fe9241bc80,0x2e18bf72b1482764fe10df653022bcb5adf7160,0x3b29c708e9cae5e280bf34ab5da30b5547e2020,0x95fdd7fcbd56db618ffbf671e9caa355dd500,0x14459eb6361a71564b0073ef5ec0a836317c0,0xc9564b5d5e34661aae1b1534c8e9288be104bf,0x4e6ce5b757c0f9084d71cdac11d76cc898b79,0x1c27ce35f5cf648612d5f65aae4477d97d9e0,0x2ab2a3d49318bed399fd393f6d737514e452240]⟩,⟨[Af1,AA,Pc,WJ,An,Ao,Af,AB,Ay,Bd,Ae,Am,YE,Ahc,Vh,I1,Ahf],[20,0x400e9f30665fdfbe427d6eae0aa78fae4307c,0xc777c8d087064fdcde8a3db2d75a622a33e0,0x4bf61e4dcffa4251f598215ba9c53a9012d8,0xafe1516cd84e7d9d88f015fea45c1f6414a11,AA0,AA0,0x5ec1d191da16f186b36bd7e1deb1f87353d1,0x98c53d49f9e2962c54a88541b28732625737b,0xa734e340e8a13c039931a45f3f29240adfeb,0xeaa5ecd41254bc058c345b0156e3f0d408065,0xaa4629312fa9a65575aa18f3a7b1bfc00c050,0x8032cbd2089d97210542925b51ba32dbe700,0x3b0cb90284550fd610257fc0ce2fc157ca54,0x2170fa402e86a59a51d6ba7973083a68932f,0x5bff335489fe3ea375e8791e57a9a64f3e730,0xa2b044eff91ec1d5fc2672e60e49adc1f35b2]⟩,⟨[Af1,AA,Pc,WJ,AB,Ai,AM,Ae,Am,MD,YD,Gw,Ahc,Ahb,AW,BD],[1125,0xe13367a627e90e98e1c0f91bdd751520a3a73f,0x2bd411dfd1ab230c47e5e00e8bd19c11c5e5f8,0x10b0d42898f2bd128236ad54640d961e2823f6,0xe434cd214e2ef7151a92a65bbc2b0e008a80,0x39ee79a55262305994cde334749d3ac8d03ce20,0x7ef365d15ad40f209a8991d6578af8b49726f00,0x418b71d92ef40ef345853fc12466d986952a1a0,0xf4f9ba3ee6f1f04d395195101d82cf0a9ba8e0,0x8876f0444028c2ed225fa698949911182bb40,0x13a3ba44a26214462f41e63f076b989b4ec680,0x50db4c1d4d48750daaa15273ab0c1b2ba5e313,0xcf98ba6cd93b0bac90c3d521d4dfe3b8a34f5,0x1b46f47bc516717dec4d4e0234f8fe9ed0f740,0x9885eb0563991986a8120af8693467697b0ebc0,0x8862c66ad97037759d82860b08dcf91a14d440]⟩,⟨[Age,AA,DX,EN,AP,An,Au,A3,Bb,Ai,DM,Ah,MD,Agg,Bm,Ahh],[1,Ain,Aij,Aik,0x536124d1076b1d5eb9798112ffaf9b0dcd40,0x45a7fa448f7fd3b5523b600d68b52f3ee282,0x2ebc1c5162648c4a11fad698f7f66fe41742,0xcf08883a08949defce9c4915f57c2975d582,Ah3,AiG,0x57fb80f5799cef3669b842936d65998f3ea4,AnU,Ah3,Ail,0x4998f5dd3b31cbb5f7ed2db1dfbaeb72985c,0x28532bba152977eed1b7827acd79ed591882]⟩,⟨[Age,AA,DX,EN,Az,An,Ag,Au,AH,AB,AO,DM,MD,Gw,Agg,Ahh],[11,AAG,AAH,AAI,AA4,0x16e4e6f3010021acc20359d8aafe137f400fc0,0x135132447ce8db410b2c2e6ddff5b72c81a440,AA5,0x167773a7f43bd70748fe32d8278f90b825c60,Aq9,AA4,0x31fbc8e8b387f76a87f2f8862dcb4f6a14a78,Aq9,0x7086d58091d9941745d372488903c49a8be5,AAJ,AA5]⟩,⟨[Age,AA,DX,EN,Az,Ao,Af,AB,Bb,Ai,Be,DM,Ah,BJ,MD,ME,AhL],[3,Ai4,AiZ,Ai0,0x165cdfc4c993672063d9494f56e0354615a20,AA6,AA6,0x15cb15049857d0cab3311b3d0450c828c60,AA7,0x1e60ecdaaf4cfe6f29477c96c6050ff96fd80,AA7,0xd1dcfdc8aeac90825246053fd1024672afd8,0xc7b95334d4487500ad3edf11af0f97af62e0,Az3,Aiw,0x4bb810c8f0ca345458e95c7439bda6f2c92,Ai1]⟩,⟨[Age,An,AH,Ao,Af,AB,AM,A1,Ah,AF,MD,Abl,AhQ,ZP,Aht,Dq,Bj],[5,0x5a4af929ca90a54f6d3c5de7a91cbb682aae4,0x236e089b0c39d25271c13f0a0dde59ee0cdc,ABz,ABz,Ai3,0x5ea614fb2cfcc1696f23b391482d10af7b68,0x192649cb6eb9c3fcccf75ee07b77b80722d3c,An2,0x243b61b1bdfca96a1480734b0755a0da27150,Ai3,AjN,AjO,AjM,0x5ccd6ed69968e4601194e807ec2d0051c19f,-0x2a2f618e3a2992f8b101701a58b8bfc3e84e,0x5568d440887fd4fdadfc9392b8df6a3daeb5]⟩,⟨[Age,AA,Az,Ao,Af,AB,Be,DM,Ah,CX,Aj,BN,MD,QY,Ar,E5,AhM],[15,Aru,ABA,ABB,ABC,Akm,An2,ABD,ABE,ABF,ABG,ABH,Akm,ABI,Arv,Arw,Arx]⟩,⟨[Age,AA,DX,Az,Ao,Af,AB,Be,DM,Ah,CX,Aj,BN,MD,QZ,As,EO],[15,Aru,Arv,ABA,ABB,ABC,Akm,An2,ABD,ABE,ABF,ABG,ABH,Akm,ABI,Arw,Arx]⟩,⟨[Age,AA,EN,Az,Ao,Af,AB,Bb,Be,DM,Ah,CX,BN,MD,Dh,Ar,ER],[15,Aru,Arw,0xa2d9f2f79351df4bd68292216352f6182afe0,0x88ffccbe96d3bb155bba519566bc460edcc30,0xa449289f534915d85245ff49e9c7b7e26090,0x4736c62be133acca6e1eecd24d54ebacacf0,0x18ef52b1a542848e55d300f22ff6ba784050,An2,0x68ec4395f8d582b476a5778d0ad19eec88858,0x46b77e01889bda098cc881ac46131e236c7e0,0x3f5d9d1a50cf94dbeb4af8d0640fe5485b5d0,-0x76059cd5c6bec0a336cec1bb4c82baba14b60,Akm,0x123101cfb46bd7c038bb3c26479fc0319adb6,Arv,Arx]⟩,⟨[Age,AA,DX,EN,Av,Au,Ao,Af,AB,Be,DM,Ah,BN,MD,Di,AhR,KC],[3,Ai4,AiZ,Ai0,An3,An4,Aj7,Aj7,Aiw,AiG,Ary,Ak9,Arz,Aiw,ArA,Ai1,ArB]⟩,⟨[Age,AA,DX,EN,Av,Ao,Af,AB,Be,D2,Ah,BN,MD,Di,AhR,H0,KA],[3,0x5dec89f2b54837905bb31cf69bc77e2b59f1,AiZ,Ai0,An3,Aj7,Aj7,Aiw,AiG,0x3bd0274e406aae3843e053117dcaa776e088,Ak9,-0xb3e30fae9a710d009c69832024a0d050c460,Aiw,-0x341d59184978b44219d0cc05be1d9c4d9fe2,Ai1,0x27f1794f473388fae8398b46b5d74c5b42200,An4]⟩,⟨[Age,AA,DX,EN,Az,An,Ao,Af,AB,Be,DM,Ah,BN,MD,Di,AhR,BD],[3,Ai4,AiZ,Ai0,0xe9936001a2f1f84f0017b432275c8899bdc0,ABK,ABL,ABL,Aiw,AiG,0x14fc0d8464f7808a7e2117e90229ec95b4e78,0x13215cf0a2c612eb2d524d52e4685e8588f60,-0x179ab8f78e2626870af626bf0f4d588b9dbe0,Aiw,0x3a366c32415918cd825726e0e532670522be,Ai1,ABM]⟩,⟨[Age,AA,DX,EN,AP,An,AB,Ay,Be,DM,Ah,BN,MD,Di,AhR,EJ],[1,Ain,Aij,Aik,0x8fc94a994e4bc695065adf00fd306b00f1c0,0x25afdcfdf27134942ed8a104c360460644f60,Ah3,ABM,0x7de3da7da0cb78258fcb7950519c82e89ea0,0x6feaf2c21a7d5837f605d4dab634edc91a28,0x143ac5a47e8bcd395a2c4622121d13b51b620,-0x7de3da7da0cb78258fcb7950519c82e89ea0,Ah3,0x1367796615c85d99d61d0cf5a1bb77ac60ea,Ail,0x47e4a54ca725e34a832d6f807e98358078e0]⟩,⟨[Age,AA,Az,Au,Ao,Af,AB,Bb,Be,DM,Ah,BN,MD,Dj,Ar,E5,DO],[177,0x236e7cd9f8a03af53cc6fad1dde4aeac6379e3,0x56d5fd825f05ccee12ac22be6b1e70523c8a80,0x2f8635d3bc9bafa4f0783a9c4b0bebf64485c0,ABN,ABN,0x27d8df87e5ec980fb55b034b05050cc0e0780,ABK,AAV,0x4d6171d83450a9feb11a082b37fa98680b15a8,0x277b00b577c96ca17591addef944852ba75720,-0x570a8a10dc2cae11f86baee0886d3682d5aca0,0x46e8e589c65d913176e8d28db6016421a22c0,0xd6a8aef950f88b75d0a15f5d4d29dbe2f01ca,0x6e54a7e02449175fc4b143ba1f1dfe4c24b18,0x2a04225ca3d66caeef0b58d9e6b44acae405e,0x20a96feefdff0cc26754bddd0ba59d57c2501]⟩,⟨[Age,AA,DX,Av,Au,Ao,Af,AB,Be,DM,Ah,BN,MD,Dk,As,EO,AhS],[3,Ai4,AiZ,An3,An4,Aj7,Aj7,Aiw,AiG,Ary,Ak9,Arz,Aiw,ArA,Ai0,Ai1,ArB]⟩,⟨[Age,AA,DX,An,Ao,AB,D2,CX,BN,MD,Dk,As,EO,GR,FM,AK,AN],[1,0x12c38ef7f72e63f055cdcc345ae121c11bb,Aij,0x63bd4ac6950a1239574c03c8bfdae9e10140,Ak6,Ah3,0x3212acd0d27366592fd44894c2d7fa6f5718,Az0,-0x2ce50ab42a5318dcfcde6a9895160ecc6600,Ah3,ABJ,Aik,Ail,AAN,0x167c61f5d34e21a0138d306404941a0a188c0,0x10dfc09f4e03be8473f16310f1f158308bcc0,AiG]⟩,⟨[Age,AA,DX,Ao,Af,AB,Be,DM,Ah,BP,BN,MD,Dk,As,EO,GR,BD],[3,Ai4,AiZ,ABO,ABO,Aiw,AiG,0x32c8f345f38204cf7664c6d42cbbc23f52fe8,0x530cd6f80512307ee5a3a0262b6d31caa580,0x239039ff6b6c71c0673e47c9a01e123140a8,-0x220f249867fdda717a30353b7092811a44b48,Aiw,0x56178b348642f89400474d81e8957dd6dffa,Ai0,Ai1,0x1ec2c921335ad684356d73103e2935158e848,0x1d7bfe7d627b1ef583c54a7f3c4e177e748e0]⟩,⟨[Age,AA,DX,Av,Ao,Af,AB,Be,DM,Ah,BN,MD,Dk,As,EO,BD,AdS],[3,Ai4,AiZ,An3,Aj7,Aj7,Aiw,AiG,Ary,Ak9,Arz,Aiw,ArA,Ai0,Ai1,An4,ArB]⟩,⟨[Age,AA,EN,AP,An,Ay,Be,DM,BN,MD,Dl,Ar,IK,Cr,GQ,FN],[1,Ain,Aik,0x25b73b016e27d4905aeedf9d04676f5411440,0x90b5b92de87dca31053fc7b197fc6fabb380,AAP,Amk,0x2b72a4168e7a833d2b8ed4fef50fa4afe92e8,-0x1a18381d10760e5f2f13f36da9eff31835b00,Ah3,0x6e488c8e193731dfcf45583854ba30b32e3a,Aij,Ail,Ajs,0x30f56bfc57cee56064b577cf06b17c591d8a0,0x27b80630b64a4aecdf03e9e671ae581f80e00]⟩,⟨[Age,AA,EN,AP,Ag,Be,BN,AS,MD,Dl,Ar,IK,Cr,GQ,Ab,A6],[3,Ai4,Ai0,0x24c9e130ec2f0fe469d59e0f137af1431d1ac,0x1ada09b7b18f8601aab988c398f43c6673324,AiG,-0xd1cb2355baa6641cbe59aca8e386240c34a4,0x35fc1c704d271beadbb57e34e5739156a4da4,Aiw,An5,AiZ,Ai1,Ak8,0x46847421a9244254872966a51a59185241ecc,-0xa9bda28ec609784a09db20a3eb67fb1b22fd4,-0x7e0e2c84a6ab8874e5e2174d3c30f9e05d84]⟩,⟨[Age,EN,An,Be,D2,Ah,BN,MD,Do,Dl,Ar,IK,Cr,ET,Ab,A6],[3,Ai0,0x984c86d896ddd9c55a46d200e95f17b1031c0,AiG,Ai4,0x7d2a741ffb4643dc294adc8f9cdfc2c0d1740,0x28df6a3af17cb5a90fcfe36a573b2f15e1900,Aiw,0x625c6dcc8af309792d71c569494e0053260cf,An5,AiZ,Ai1,Ak8,0x5b6fe12f3e51116c0bf713f996019bb1aca20,-0x341d9b35db23c67919967b9c59853c1aedd60,0x2e1b39a802bc63638d575cc011b081b89f020]⟩,⟨[Age,EN,An,Be,D2,BN,AS,MD,Do,Dl,Ar,IK,GD,Cs,Ab,A6],[3,Ai0,0xd84bbcbe54c7ea7e6537dbe73433491dfdb0,AiG,Ai4,ABV,0x2f57e9dd734049b167fc4048e01a476d769f0,Aiw,ABW,An5,AiZ,Ai1,AnR,Ak8,-0x637585134e64102a8192bbe5399f838864750,0x207de2bb4c714c2242aee50d3874615a4d350]⟩,⟨[Age,EN,Az,Be,D2,Ah,BP,AS,Bl,MD,Do,Dl,Ar,IK,Cq,Cr],[225,0x35690d4eb63bf6a1a0aef774735ead2d4d3fe,0xa9fed5cca2913a06d8a31cb895ef9cffdfd6c0,0x34b38598273f1ecf2dd2e96a6abb1d07a98820,0x2d0a47ee07fb6951c6c031d25f7dd106872173,0xaba9fdd822107184b5aa97c5e8fa4305493de0,0x82d741a6af37f736423ad95f357511e480220,0x2ab08ebc55244e8ee8fcbbab98af8509146db0,0x2e535bb5faae70a9bdf993924f5ebb5b0de910,0x5a23b74fae0ece4337b2cee83576ebc29e6c0,0xe67a5d34724dda30781ff14a05f0710bb75265,-0x350c75251a862a5def7594353ac5c1247e8786,0x8c4039329ef070274c793361bf6b8d05ac798,0x2984f215c50bcf22835a5dd390f993f1ba431,0x21173c88c5d4c5bc7518db01dea7e6d71d100,0x1c863d63741d0443614cf9f32b678275c0ae0]⟩,⟨[Age,EN,Az,An,Ag,AH,Be,D2,BP,BN,MD,Do,Dl,Ar,IK,Cq],[9,Arc,0x14eefb7709b9a1d4314e8b0e3d0a5d4b27fac0,0x1201f0a3e147c5b4f4200846be8a9460feec0,0xdb268abe606778292f1d22d9ca0f93f1aada0,0x253b662557720112c26f093a81e373eb4260,Ak9,Ara,0x5986d9521b093bed9702727b0019e64dad560,0xfce11daf1d5caa994c70eb6fd0edbb00cfac0,AnV,0xc57fa219c6813ff1664e08b171fac34112c6d,-0x2b08ad24dfb725b689c838a7ff7f82ca504d6,Arb,Ard,AnV]⟩,⟨[Age,DX,EN,Az,Au,Ao,Af,AB,Bb,Be,BN,AS,Bl,MD,Dp,Ba,DP],[411,ABX,ABY,ABZ,AB0,An6,An6,AB1,AB2,AB3,AB4,AB5,AB6,AB7,-0x5fce2f1f49805824fc0884b83f60ff31b07559,-0x5245fadbc37cbcf85d65e6f455af3623d14ac1,AB8]⟩,⟨[Age,DX,EN,Az,Au,Ao,Af,AB,Bb,Be,BN,AS,Bl,MD,Dq,Bj,DP],[411,ABX,ABY,ABZ,AB0,An6,An6,AB1,AB2,AB3,AB4,AB5,AB6,AB7,-0x4461862b5dac1927879137bc22d1427b155c6e,0x1b6ca8f3ebd43efd74774cfc1c8fbcb69b18eb,AB8]⟩,⟨[Age,DX,EN,Az,Au,AH,Ao,Bb,Be,Ah,CX,BN,Bl,MD,E2,DS,DP],[57,0x2387bc91f1a6b96cf13d6c970e5c197c513d8,0xd87d6ff75d893d032f24c57870a54d4dcf4e,0x68e586f0cb1481554d445adca33dd1cd2da54,0x461fbab36040cee0b98949d074928c0fecc48,0x243e0fcfb1c0ecc256b7a5d61302ecff58bac,0x11171216cc296cec2082607cab41de856f1aa8,AB9,0xd59da29f57663f70b9bd4bb62b7ef75fe9320,0x34911d686dd61b0d61a172278977c2da201650,0x88b890b6614b6761041303e55a0ef42b78d54,-0x18da014ee15cffd2d6269bdc082c4e68c233fc,0x48c805e41eeac9f990905d50f3694a0a67898,AB9,0x5dd9e6014a9a4b03e7d0c2c1b860f51ab540,0xb690127d23c470de3d7f15099e5d8cb0a56fb,0xa84aa8e0c5f26d22146adf4be53b4d6d6709]⟩]
theorem ACR:WidePrice73.allOkay73 16 ACQ=true:=by decide +kernel
@[reducible] def ACS:_L:=[⟨[AfT,AA,Jz,Nh,Az,Av,Ag,Ar,GY,Ok,Ad,Ak,MD,Hd,WZ,P6,Mw],[1,Ah7,Aia,Aib,ArW,Aka,Aiq,Ah9,Aiq,ArX,AoH,Aly,AhW,AiM,Aic,ArY,Ajc]⟩,⟨[AfT,AA,Jz,Nh,Az,Ar,GY,Ay,Ad,Ak,MD,Hd,WZ,P6,AK,Mv,Mu],[1,Ah7,Aia,Aib,AoJ,Ah9,AoJ,0x17e1988718169cab5b1252284fe0,0x22d5c55454f91b31d93500dae6c0,Ah5,AhW,AiM,Aic,Aio,AoJ,Asg,Asg]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ar,AB,AQ,Ad,Ak,JG,AR,MD,YC,Hd,WZ,Mh],[375,As2,As3,As4,0x4312d1af2ca8ae2d07f17228430560,As5,0x6ee52ebe0f75e9cb3a8533958c10,As6,As6,0x6ab52b33026be011dacd43a4a67390,0xde133b6ede279c60aa033e5af45d0,0x7cead16e5cf647f65fa1d313297450,0x5ea58e1114ec461c807fcbbcc610,0x2d6e3920fc16ecb4a73a962956d90,-0x2e1a74bfa23341b06cfb39fe0795ce,As7,0x2c6a3f162c6e5279bb9a3fabca790]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ar,GY,Ay,Ad,Ak,MD,Hd,WZ,P6,Mv,Mu],[1,Ah7,Aia,Aib,0x1d35cccdf7b15166a5b1d1dc3d00,AkM,Ah9,0xe9ae666fbd8a8b352d8e8ee1e80,0x946b2201c3df3f80839693a3160,0x1b885220d70cc6d82fc88c63d780,0x4df9c4998e4daaf35de3dfe1cec0,AhW,AiM,Aic,Aio,Amx,0xe9ae666fbd8a8b352d8e8ee1e8]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ar,Ay,Ad,Ak,MD,Hd,WZ,P6,Il,CJ],[1,Ah7,Aia,Aib,Ajt,Ase,Ah9,Ajb,Ajb,AkL,AhW,AiM,Aic,Aio,Ajc,Aiq]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,JX,CJ],[1,Ah7,Aia,Aib,0x304e2a2542d2698e083597c215e0,AoG,Ajy,Ah9,Ai7,Aly,AhW,AiM,Aic,Aio,Ajc,Aiq]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,GY,Ok,Ak,MD,Hd,WZ,P6,Af5,MA],[33,0x17061fc658c11431bb8336f203503,0x94b7dde274c4f593f8e82f68f5ff,0xbe44dac93d2b3e649445a8af5df3,0x322253272124480fe1e104f5af310,0x33bc03956258dcbb50ed68f73acc0,0x2fde08b9023781ff9d8338a826180,0x1086e854ffc502f66d216056663b5,0x6d63dde4a20266b8f8e8fb548670,0x2f3841b29e6a76861a126d09e98d0,0xc7462be2d9b9d352a274c2eed1380,0x484b8e175ea3a977a6e4e7677d60,-0x31cee8d4bcc0352374a80ddd8b842,0x2514d5435f9278811ee82e5b82e1,0x4cd046f8d48de40f215335ddf5360,Ar5,0x30325eba3f17c64fc4989a44fe4]⟩,⟨[AfT,AA,Jz,Nh,Az,Ax,Bh,Ar,AB,Ad,Ak,MD,Hd,WZ,P6,JY,Ik],[105,Ash,Asi,Asj,Ask,0x3f2c36426cba13c18d4eea0ea97cc,0x72b7697972485dd5464912ce1f84,Asl,Asm,Asn,Aso,Asp,Asq,Asr,Ass,Ast,AoK]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,GY,Ok,Ad,Ak,MD,Hd,WZ,P6,MC],[1,Ah7,Aia,Aib,Amy,Aiq,0x57a16669e713f433f1157594b70,Ah9,AkM,AsI,0x1267822079a55d681c00facf0470,AkL,AhW,AiM,Aic,0x12d6afcc888fea612a74f0c362f0,Amx]⟩,⟨[AfT,AA,Jz,Nh,AP,Av,Ag,Ar,GY,AB,Ok,MD,YC,Hd,WZ,Af5,KB],[25,Ajm,Aju,Ajv,0x86ca00593eca639c157da3034d890,0x41f355be252a792d19888eb9ce51c0,0x57454e6e944237a39cbfd33f094780,Ajw,0x1ec83b3ff824e048c3fdaae84b2fb0,Ajt,AkN,Ar6,Akb,-0xdf2f07e50bf5b690ee8a591897e12,Ajx,AkN,0x210497929bc4194a444172fab3d200]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ax,Ar,AQ,Ad,Ak,MD,Hd,WZ,P6,Af5,JU,CJ],[67,AlA,AlB,AlC,AsL,AsM,AlD,AsN,AlE,AsO,AlF,AsP,AlG,AmA,AsQ,AlH,AsR]⟩,⟨[AfT,AA,Jz,Nh,Az,Ax,Ar,Ay,Ad,Ak,MD,Hd,WZ,P6,JU,Iq,CJ],[25,Ajm,Aju,Ajv,0x371c81689a538c94aa9e7ef287170,AsS,Ajw,0xe099f1ef44207edf242ed237c320,0x2aca94b9b414940efd5df7b8483e0,0x7fc530c9c4a95fa51c5c2c718f700,Ajt,-0x24aea546d82016e9fa21bbd7c00d2,Ajx,0x166b68d8197fb01279dbbeee37610,Ajc,Ar4,0x106e4333db53bdc9bd34060be2500]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,GY,Ad,Ak,AR,MD,Hd,WZ,P6,MC],[1,Ah7,Aia,Aib,Amy,Aiq,Ajy,Ah9,AkM,Ai7,AsT,AsI,AhW,AiM,Aic,Aio,Amx]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,JU,Ip,CJ],[195,0x880cea4e3b008e9a3cc18a7ecdc29,0x36eca1f22e08bd9b0332d753dad9d,0x464510cd3af4559699ab2e4c670f9,0x19e83c4d240664fc72a8cbcf39c8a8,0x8048fa1432b98736120a258baa20,0xf44d53370cbed83cde5c2efcd55d0,0x61a8d13c15e9400d3f0b0ab8b92ff,0x117069b7c90d230bb543e55c635870,0x4175887b4482e6fee2a43a653cc420,0x1ab32d3444681467d37489d34fc20,-0x11e1f092895c71921056d85f940666,0xdb1e0376d7a753b52afee3629103,0xaedf64fbfa172a29b67ed142165b0,0xef3540264968612f61a4e7988b8,0x108dd722a538d7c3a320d5581472,0x74233de293feb9c7e6559dbbdeb50]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,GY,Ad,Ak,AR,MD,Hd,WZ,P6,MA],[1,Ah7,Aia,Aib,Amy,Aiq,Ajy,Ah9,Alz,Ai7,AsT,AsU,AhW,AiM,Aic,Aio,Amz]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,JW,Ip,CJ],[75,Akq,AjY,AjP,0x9c5fbb2687e89836443bd4f2670ac,AlI,0x65266adb3f1b9d7924750691d3cb0,AjI,AoT,0x192d347e2e0af66208668c9d175f20,AjC,As1,AjQ,AoU,0x779aa01324b43097b0d273cc45c,0x639232ad731f42899e9e9ea8def,0x30431fb0560627aefb2254743de80]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ag,Ax,Ar,GY,Ad,Ak,MD,Hd,WZ,P6,MA],[1,Ah7,Aia,Aib,AsJ,0x1795d4479a69879b722ea2dd9340,Aiq,Ajy,Ah9,Alz,Ai7,AoL,AhW,AiM,Aic,Aio,Amz]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,Io,CJ],[1,Ah7,Aia,Aib,0x6198f3c0d4cda2eb3fd1a9e5bcd0,AoG,Ajy,Ah9,Ai7,Aly,AhW,AiM,Aic,Aio,Ajc,Aiq]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,GY,Ok,Ad,Ak,MD,Hd,WZ,P6,MA],[1,Ah7,Aia,Aib,Amy,Aiq,0xcc7899a1c5d939ce87dcbd05ab0,Ah9,Alz,AsU,Ar5,AoL,AhW,AiM,Aic,0x1a242300067c3ebad3e1653a7230,Amz]⟩,⟨[AfT,AA,Jz,Nh,Bh,Ao,Af,GY,AB,Ad,Ak,JG,MD,YC,Hd,Af6,W8,Mh],[250,0xae6c7498ceed0597ca9c3b677df2e,0x466a73b9c4dd41da6d205c441f246,0x5a16e79786a8d6c113c7c53400d8e,0xa24840027818f9f3814106515f58f,Atk,Atk,0x109499d0a9a8d68493ed7f6f536010,0x14f75dc0d689862d6d6e6261d4c8c,0x123674c639ce046dddaa70dc417f1c,0x543e4037c73e7e418d6e85e21075a0,0xa953c44ac917c8680d4cee6124285,0xfb6649b2fc80b72d6a7d8717f638,0x1284a7662e7bbff17384897c98188,-0x137bb6d723d8bc9ce5df1e8d252b7b,0x7d3454746adc44fd4a42ab48b8e82,0x118eb66e7219b71e1b3d730a5c07a,Ao9]⟩,⟨[AfX,AA,Jy,IM,Aq,CH,AB,Bb,PG,AQ,Be,Iu,Ak,Da,Hd,IP,BF],[3,AiX,AiH,AiI,AiJ,493423052217304,0x9c0753bcd2c,6036093420844,0x7e2328a98bd2,8512229875348,297963359027344,0x7e2328a98bd2,0x668bd00f8ab78,335929142828284,-462410523247289,AiK,26886671243496]⟩,⟨[AfX,AA,Jy,IM,Az,Aq,CH,AB,Bb,PG,A1,Iu,Ak,Da,Hd,IP,BF],[23,0xe55a7c17b5ac7,756015347369015,0xeef8ca278e04,0x3b04cae894fe4,0x71ac9ac1bbe4c,734107252032404,0x6dedb437f77c,7612591368828,0x60f4dcf2da8c0,0xc2c7481f72678,0x60f4dcf2da8c0,0x3531cfdd6f84c0,0x64bf758855378,-0xc51f68d504535,333296385870434,0xbb79a5bf1448]⟩,⟨[AfX,AA,Jy,IM,Ao,Af,Aq,CH,AB,PG,A1,Iu,Ak,Da,Hd,IP,D1,BF],[557,97713024697392829,0x410baef20cb98d,6363175528944492,0x2c7afbbcdf1290,0x2c7afbbcdf1290,0xac0e4ba10f2d04,0x2680cb92d5e568,0xae1f42d162410,0xa8ca3263ed8c24,82982795489115304,0xa8ca3263ed8c24,0x4af45ea1fce8b20,0x80091898c85cd8,-77513653615062199,8071568996949206,0xea2279ed508,4991958627542424]⟩,⟨[AfX,AA,Jy,IM,Ag,Au,AB,Bb,PG,AQ,Iu,BH,Ad,Ak,Hd,IC,ND],[38,6666238668762886,0x4700580328166,434112513644328,0xc0d9060c919f0,0x91a42479f212,0xca4a28d49406,0x91a42479f212,720603776860497,0x575240bea9ae6,720603776860497,56760750402936,7704690836025232,0x367cd611f102f8,-0xb521eab42ccd6,0xbbcf4277bbff8,550663594046804]⟩,⟨[AfX,AA,Jy,An,Aq,AB,A2,D5,Ae,Rj,Jz,IP,AK,A5,Df,D3,Ur],[1,AhX,AhZ,0x4d9d4b1250880,AhY,Aim,Ajf,AiW,AkH,-0x72e8a4885bdb,Ah0,Ah1,AkH,AjG,AiW,AiW,914409412949056]⟩,⟨[Agk,AA,Jz,Nh,Az,An,Ag,A3,AH,Ar,BS,AO,A2,Bf,IC,Agl,Bm],[1,AhX,AhZ,Ah0,Aon,743652985227190,0x492ed0a654ec0,0xb50be44bc744,39821518056138,AhY,Aim,0xf79a7991fb40,Aif,Aim,355307464049610,Ah1,369213821377034]⟩,⟨[Agk,AA,Jz,Nh,Az,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,IC,Ah,AG,Agl,CT],[885,Alq,Alr,Als,Aov,Aow,AkJ,AkJ,Alt,Aox,Alu,Ams,Aoy,Alv,Aoz,Amt,Alw,0x380d170537949c0]⟩,⟨[Agk,AA,Jz,Nh,AH,Ao,Af,Ar,Ap,BS,Ai,Bf,IC,Ah,EB,ME,W8,Bm],[345,0xd704d4563a51a9,0x2849e1195ebf39,0xe0093d851523c,0x37e0147019f880,0x4f6f8c0a6b2100,0x4f6f8c0a6b2100,0x6a91d115a02674,0x7388f000512e0,0xd3dea7571f800,0x1c5b128e4f85340,0xd3dea7571f800,0x1cda03c1b0181c6,0x32b29186efabf40,430639879300928,5723052033876195,4999445788056510,0x1d19b035fc06ac0]⟩,⟨[Agk,AA,Jz,Nh,Az,Bh,Ao,Af,Ar,AB,BS,A2,Bf,IC,Ah,Zc,W8,CT],[885,Alq,Alr,Als,0x483db3341d54cc0,0x2575fefa7ec5cc0,0x2c5801bde06a240,0x2c5801bde06a240,Alt,0xc1e7e94546640,9464037393330304,Alu,93186902924287360,Alv,0x39c9a0360e62e00,Amt,Alw,0x380d170537949c0]⟩,⟨[Agk,Jz,Nh,AP,An,Ar,Ap,BS,Ai,Bf,J7,Ah,BJ,HW,AT,Jd,W8],[1,AhZ,Ah0,0x8e1e4be5c6f9,0x449af7cbdd6c0,AhY,Aif,Aim,343940626617088,Aim,AhX,943506059541440,Amu,0x6eaf5cf6b7c7,437991787776000,89587187915931,Ah1]⟩,⟨[Agk,AA,Az,An,Ao,Af,Ar,AB,Ap,Ai,IC,Ah,Ac,Abt,Kq,Yq,Xu,BG],[1,AhX,AjH,538801991589184,AjH,AjH,AhY,Aim,Aif,Aji,567658953121334,563193535320128,-66354226479724,Ah0,0xcdcac4d5e304,AhZ,Ah1,0xd82ea11a63a0]⟩,⟨[Agk,Az,An,Ao,Af,Ar,AB,A2,A1,Ah,Ac,AF,Abt,Ags,Hu,Bj,C6,GA],[3,0x392576b911840,0x67d7d0576f680,AiW,AiW,AiJ,AjX,Ai6,Alh,947663419569024,-0xb50be44bc744,952336987954176,AiI,AiK,-80812615880944,AhX,AiH,0x6e3f7ae4f968]⟩]
theorem ACT:WidePrice73.allOkay73 17 ACS=true:=by decide +kernel
@[reducible] def ACU:_L:=[⟨[Agk,AA,Bh,AH,Ao,Af,Ar,AB,A2,Bf,IC,Ah,Aj,BO,Agt,As,Aai,W8],[3,AiX,709161491246932,478065629108120,409276176914768,409276176914768,AiJ,AjX,Ai6,Ajl,900738059426506,Alp,0x81a80188172ac,-0x3a446e34555d4,501232093594863,AiH,AiI,AiK]⟩,⟨[Agk,AA,Jz,Az,Ao,Af,Ar,AB,A2,Bf,IC,Ah,B1,Aj,BO,Agu,At,W8],[15,Alj,Alk,9545438677331904,6795289365994048,495159200428096,Alm,Ajj,Aln,0x59c7dce7bc080,0xd303b352796aa,0xbf89f91f9a000,0xb30f7ae475500,0x802e6cc886540,-4729504115398016,915254021752331,All,Alo]⟩,⟨[Agk,AA,Nh,Az,Bh,Ao,Af,Ar,AB,Ap,Bf,IC,Ah,Aj,BO,He,As,W8],[21,Aop,Aot,0x2986c833f6fd80,0xee062b3a50d60,Amr,Amr,Aor,305514789220032,752826794817888,Aos,5755402996894766,0x70adf536ed4c0,4552774221708512,-6900463374844192,0x58b474d8f7849,Aoq,Aou]⟩,⟨[Agk,AA,Jz,Nh,Az,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,IC,Ah,BO,Hf,Xu],[885,Alq,Alr,Als,Aov,Aow,AkJ,AkJ,Alt,Aox,Alu,Ams,Aoy,Alv,Aoz,-0x380d170537949c0,Amt,Alw]⟩,⟨[Agk,AA,Az,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,IC,Ah,BO,Hg,As,Aai,Agv],[885,Alq,Aov,Aow,AkJ,AkJ,Alt,Aox,Alu,Ams,Aoy,Alv,Aoz,-0x380d170537949c0,Amt,Alr,Als,Alw]⟩,⟨[Agk,Jz,Av,Bh,Ao,Af,Ar,AB,A2,J7,Ah,BO,Hh,At,Agm,AN,IU,Ky],[4,0x7794ca204384,0x30348de0d2cee2,415385690631922,0xafae2795a9e8e,0xafae2795a9e8e,347787533082192,Aod,0x826ae29b2f80,701709333553988,6414161396309674,-415385690631922,-647353927574867,45696054067824,57964588847032,0x47d3171fc9a00,0xd8954a77bb9aa,7802767794405560]⟩,⟨[Agk,AA,Jz,Ag,Ao,Af,Ar,AB,Bf,IC,BO,Hh,At,Agm,AW,AZ,Ky,BU],[15,Alj,Alk,0xc7a7e3b24b00,0xcf34fea870540,0xcf34fea870540,Alm,Ajj,4729504115398016,0xd303b352796aa,-4729504115398016,351506494024891,All,Alo,8374728398609088,Aln,0x802e6cc886540,9764962570910400]⟩,⟨[Agk,AA,Jz,Az,An,Ar,AB,Ai,J7,BO,Hh,At,Agm,AK,DJ,HS,C8],[1,648276233063,AhZ,695808623466520,0x411012df1bdc0,AhY,5586099548360,297963359027344,0x9ef5eb9dad6a,-0x5ebe19456170,76216194664665,Ah0,Ah1,0x3912955ddf1f0,0x877f8015e048,905315893866128,8962223747832]⟩,⟨[Agk,Jz,An,Ar,AB,A2,Ai,J7,Ah,BO,Hs,Hh,At,Agm,Ab,Br,IU],[1,AhZ,0x8197b3961fcc0,AhY,Aim,Aif,Ajl,AhX,0x58fbab341cd80,AiW,734516661759353,-60490541323547,Ah0,Ah1,-579299714744704,AiW,914409412949056]⟩,⟨[Agk,Nh,AP,An,Ar,BS,Ay,Bf,J7,Ah,BQ,BO,Hs,K7,As,W8,C8],[3,AiI,410437230073856,0xc753061638678,AiJ,0xf3dd8701258,396670142605776,430186739895936,AiX,0xc59385a4b8900,961176889349728,0x940cfb23b0380,0x70f916f0a13eb,-483854933695761,AiH,AiK,26886671243496]⟩,⟨[Agk,Nh,Bh,Ar,AB,Ap,Bf,J7,BQ,AS,Bl,K7,As,W8,Ce,Dc,Ke],[864,9870347678649984,0x2cbe03930edb1aa,75122107145753472,0xdee7ca07494c0,0x6e0a2f32f01400,0x18c920786560800,0x21a7b662167c160,0xb49322b1aa1a07,0x383fd86b6991a00,5965618438556655,-95505615680150368,0x64e58a8b38f760,0x2c7b316d334340,0x1a118ab4e790b55,0xf5cd1552e09a0,0x70c21ee2358de90]⟩,⟨[Agk,Nh,Az,Ar,A2,J7,BO,Hs,K7,As,W8,A5,Ce,Dc,ES,AK,AeN],[21,Aot,0x341ac82bef9500,Aor,0xe7552f0e5cda0,Aop,0x298d675f5f6a20,0x62999d2e5ca12d,-4842351019812727,Aoq,Aou,0xbc8a1cb371440,8123899514355168,357204965201824,9119097736937632,0x61234f0ecba480,Akn]⟩,⟨[Agk,Nh,An,Ar,A2,J7,Ah,BO,Hs,K7,As,W8,A5,Ce,ES,AK,Uq],[1,Ah0,Aoo,AhY,Ajf,AhX,0x3b095f8d19780,0x77c92e9c0d80,471104753537657,-60490541323547,AhZ,Ah1,AjG,0x77c92e9c0d80,519291550616512,AiW,Aim]⟩,⟨[Agk,Nh,An,Ar,A2,Bf,J7,Ah,BO,AS,Hs,K7,As,W8,Dc,Ab,Br],[3,AiI,0x7039e04e5ce00,AiJ,Ai6,Ajl,AiX,Alp,457759243563712,0x448487114bf40,0x5775889034beb,AjW,AiH,AiK,Ali,-0xb50319fc397c0,555422200643840]⟩,⟨[Agk,Nh,An,Bh,Ar,A2,J7,BQ,BO,Hs,K7,As,W8,A5,AX,Ct,AK],[9,AoA,0x9a30d0932f5e0,434786087618208,AoB,0x632481e195820,0x59bf3bb03bf59,0x8bfd8f584a7a0,6298754463967104,4615791069225921,-0x44290c2f286b3,AoC,AoD,0x50cd7a03c2d40,0x6c0f46db362a0,65467454832864,0x3509380bd5baa0]⟩,⟨[Agk,Nh,An,Ar,A2,Bf,J7,BO,AS,Hs,K7,As,W8,E7,Ct,Ab,Br],[3,AiI,997805801768992,AiJ,Ai6,Ajl,AiX,457759243563712,0x7c066b19c0520,0x5775889034beb,AjW,AiH,AiK,540046558205280,Ali,-0xec84fe04adda0,0x571458f7f86e0]⟩,⟨[Agk,Nh,Az,An,Ag,Ar,A2,J7,BQ,BO,Hs,K7,As,W8,A5,C7,Db],[1,Ah0,0x712c3f0d90640,0x945a57627840,AkI,AhY,Ajf,AhX,515924805533248,0x4e5a8f12054c0,900820962256889,-0xbb5501a63a9b,AhZ,Ah1,AjG,Ako,Aim]⟩,⟨[Agk,Nh,Az,An,Ag,Bh,Ar,A2,Bf,J7,BQ,BO,Hs,K7,As,W8,Db],[3,AiI,4883412181009248,0x47c9e7bdc11a0,0xcc12ca59df100,47265738792608,AiJ,Ai6,Ajl,AiX,0x435680a39f5a0,0xc1c68473e7400,0x999e02c6277eb,-617921322856401,AiH,AiK,AjX]⟩,⟨[Agk,Jz,Nh,Az,Ar,BS,A2,Ai,Bf,J7,Ah,BQ,AS,Bl,Hs,Ju,W8],[69,0x80ec69eac8ca5,788256932669964,0x813a5bf2df8940,5999334945667812,0x390fb634ee2c0,0x8c9b3c4f4f360,0xe0ab9f31f9b40,5947938403992000,0x2b00f744721055,0x3c5c6b981b0000,0x5dae0facd7500,0x37e886d46acfe0,0xa4abdca47d1a0,0x44a93e1a5da61d,6181515966199239,999889157611302]⟩,⟨[Agk,Jz,Nh,Az,Ar,AB,BS,A2,Ai,Bf,J7,BO,AS,Bl,Hs,W8,Jv],[505,0x3af920ae694bd9,5769126826062780,0x50bee0e57a66440,0x9bfe40e44ae2f4,0x9709fb84fd300,4689797179830976,0x40513641082ce0,0xeea804dfea9640,0x6d5c89dcf81ec0,88590803361190985,-0x5cb3315dff2c00,0x1f0fac0bf0f9a60,0x35a6767e0e7120,0x191d3b6f54b1a31,7318029341937790,0x8dd9af1603c7c3]⟩,⟨[Agk,Jz,Nh,Az,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,Aj,BO,AS,Ht,Ba,WZ],[9,AoC,AoA,5900342422343452,474902991027042,Amv,Amv,AoB,89570029868516,322640054921952,41364879797212,0x4218569663ac0,683997467610630,-0x5abd25e840a46,0x4eb346d44979a,-0x4b395689fe14b,-0x59bf3bb03bf59,AoD]⟩,⟨[Agk,Jz,Nh,Az,Bh,Ao,Af,Ar,AB,BS,A2,Bf,Aj,BO,AS,Hu,Bj,WZ],[117,0xda9c0182fb6d5,0x4bfa3ab4ec74c,76686527042969212,8566652624022690,0x39accb40461b9e,0x39accb40461b9e,0x24241828b9a6a4,0x43353c7e48284,519818989868092,0xee6b6643b2d60,0x2bc4a2175edd80,0x23b2b02e1b6546,-0x485b2f8bb375e6,0x42aea80e7dd222,-9591187272985000,6841666002151383,0x6060406c99bc6]⟩,⟨[Agk,Jz,Nh,Az,Bh,Ao,Af,Ar,AB,Ap,BS,Bf,J7,Aj,BO,AS,Jm,WZ],[9,AoC,AoA,5900342422343452,474902991027042,Amv,Amv,AoB,89570029868516,322640054921952,41364879797212,0x4218569663ac0,0xe85e5263de0e,683997467610630,-0x5abd25e840a46,0x4eb346d44979a,0x4b395689fe14b,AoD]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ag,Ax,Ar,AO,Ak,JG,MD,YC,Hd,WZ,Mh],[25,Ajm,Aju,Ajv,0x74b937b3128dbe778f7b18506ce00,0x12a7c3968be9c4c2dabe41de539920,AoE,Amw,Ajw,Amw,0x10e2b7735dc29cc79841f0b8338d00,Alx,Ajy,AoF,-0x35cc2b478741fc9c1f37eccecbcb2,Ajx,Ajt]⟩,⟨[AfT,AA,Jz,Nh,Az,Ar,GY,AB,Ok,Bf,AaQ,Ae,YC,Hd,WZ,Af5,KB],[369,ArG,ArH,ArI,ArJ,ArK,ArL,ArM,ArN,ArO,ArP,ArQ,ArR,ArS,ArT,ArU,ArV]⟩,⟨[AfT,AA,Jz,Nh,Az,Ar,GY,AB,Ok,Ae,MD,YC,Hd,WZ,Af5,JX,KB],[4925,0xd6c255f5bec7087c7e438f8a9fdfd7,0x56b311afed96d2ae898fd800acbe63,0x6eec338c2a997b9db9f45e01a10b07,0xa3eed66a8569ebe3990d785d5f65c20,0x9a286e6289f8ce8b103bafb18a1101,0xe06f088df82a7d7e394b39c8a22b8d0,0x92bd5829cae3c3cee8f2ad03f5b00,0x1b8730b97e986de27b428f62a84e790,0x11b1d50c7c3719ef147932842766b580,0xd7ca3f64c907895981ab3e57cf700,0x1ca8dc6b62b3003de338be47a98ce0,-0x5e7608986ea64f7cada46f4e2f1870a,0x159e1d6b2fafa976ab23a8d7f482fd,0x6eb25ee12fb28046347e2c897d4ed0,0x107cd56f894a9e4b466223ae739470,0xdd0c2916555702939095c64431c3b40]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ag,Ax,Ar,GY,Ad,Ak,MD,Hd,WZ,P6,Mu],[1,Ah7,Aia,Aib,ArZ,Ar0,Aiq,Ajy,Ah9,Aiq,Ai7,AkL,AhW,AiM,Aic,Aio,Ajc]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,Ok,Ak,MD,Hd,WZ,P6,Af5,Ie,Mt],[4,0x2ca70752207e36ae06cfee70828c,0x1206c58fd017dfb4d85a344ac87c,0x17101a84ffa82697d3e969c7ae4c,0xb28ad11e3005b840d3c48a4789d8,0x52ee3329f2890c3a7559ca5f9ab4,0x1b794aa2f00e95dff623b8a8d403,0x200d657e0f117a1bfa6f46790454,Ar1,0x18b2c27bb97fde9c44eddb4d4ea26,Ar2,-0x5fc4e2d6f878a075c9159cdd81ec,0x47ea57c87b4a9c21342ee58ab04,0x94f8c7b408d51f2519d7ae499d80,0xee6aaa67985bdc33bbc9838db2,Ar3,Ar4]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ag,Ax,Ar,GY,Ad,Ak,MD,Hd,WZ,P6,MC],[1,Ah7,Aia,Aib,0x2386a08b2674d5f11fb7cbf1bb30,Ar0,Aiq,Ajy,Ah9,AkM,Ai7,AkL,AhW,AiM,Aic,Aio,Amx]⟩,⟨[AfT,AA,Jz,Nh,AP,Av,Ag,Ar,GY,Ok,MD,YC,Hd,WZ,Af5,JY,KB],[25,Ajm,Aju,Ajv,0x7e3b3d58e73970c302f28a87c7aa0,0x4783547e5e157d6d65962b707eef80,0x5cd54d2ecd2d3be3e8cd6ff5b9e540,Ajw,0x1fda13a00316fea3e64f0df7bbeb90,AkN,Ar6,Akb,-0xe7bdcae56386a96a011571941dc02,Ajx,AkN,0x1b62700118363c503b56b4be7930,0x1ee0e6d285dfdc93ff9eacdbd25a40]⟩,⟨[AfT,AA,Jz,Nh,Az,Ar,AQ,Ad,Ak,MD,Hd,WZ,P6,Af5,JY,Io,CJ],[55,0x265f8a4a93ec76fd8ddab0e8b0305,0xf7dd1c796d4843f69ed84f0444a9,0x13d1d6ca4bb4812a7a1c96e799c95,0x10eac6acdd2ab9327983dfa1c139d8,0x1b8b833854f304f00b37a08fffb83,0x91712c22dbf23190e5610023b7bf0,0x4eb31829b2b17034d61eb5bb2feb0,0x13b9138702e44eb6393ef93107df00,AoI,-0x542a5dc13a3416554d9ba3132f74e,0x3dcd637049f41e2c88d84d432f77,0x3152b37504e5b68f0c16a40c136f0,0x1bb7912af5d252946dbe94f77ac0,0x1dcbbc0e2ea87f2c5c601356d728,0x1e733a5aa03538b7595ead7f66a8,0x492a8c008c400cbc7e336762fbe80]⟩,⟨[AfT,AA,Jz,Nh,Az,Ax,Ar,Ay,Ad,Ak,MD,Hd,WZ,P6,Af5,JY,CJ],[43,Ar7,Ar8,Ar9,0x117527671908f9a65907466ca0750,0x8ba93b38c847cd32c83a336503a80,Asa,0xaf168f891932061e41e0659c8e460,0x9512a521a898199ed64e06b467f20,0x904b0ac07900898cb21b18c6c3580,Asb,-0x4491ff7a122d8fa27ca785f558536,Asc,Asd,Ase,Asf,0x55939e036ba97c7ab96ef4d33ab60]⟩]
theorem ACV:WidePrice73.allOkay73 17 ACU=true:=by decide +kernel
@[reducible] def ACW:_L:=[⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,JY,Iq,CJ],[185,Asu,Asv,Asw,Asx,Asy,0xbec43a88bf45635f62eede79d8510,Asz,AsA,AsB,AsC,AsD,AsE,AsF,AsG,AsH,0x581b005e17647e6458e44a97fe5c0]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ag,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,Ip,CJ],[1,Ah7,Aia,Aib,AsJ,0x13ef1aaddb735d6e9d7868a20ba0,AkM,0x84a12a9cd152428d8d2eed8a050,Ah9,Ai7,AoL,AhW,AiM,Aic,Aio,Amz,Alz]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ar,AB,Ay,Ad,Ak,MD,Hd,WZ,P6,Af5,JY,Qk],[249,0xadb9d87b866b0cbd1280fbadbbe8b,0x462258a3859ce25b99bef372f4027,0x59baa72d72aa3626b4781f8ce21fb,0xc614d4d4b7aa7000139dd71d7da80,0x7cb41ede729fff14da58ee2ed4d6d,0x2f776cceb2802446cd40f505e320,0x273b26cf3d60e33b27db7d221e1c20,0x29e249a8f21fbddfba67e3715ea660,0x3a19c2523f755654dcad21c95b0b40,0x2217fea533e75d029bcbf2f242660,-0x188f7b0291cc16473d86cf6a858932,0x117cbbd87ffae47712f06750f95b9,0xdf4c84e33b686909f0e8d4116f410,AsK,0xf9043ec245fad5f177bf1d0f21a0,0x1bdaedede9d3f7c002c2324025aba0]⟩,⟨[AfT,AA,Jz,Nh,Az,Ar,Bf,Ae,JG,MD,YC,Hd,WZ,Af5,JY,Br,AE],[3225,0x8ca10ace66d57fb594f45cb1d7256b,0x38c5d3b42d1f304b4e62173085e887,0x48a277855e2b538bab25dd6520aedb,0x52c327ed0516131f74317e4ea442510,0x64f230e442f4cad29d78f3b2a1e18d,0xc04703c2f77d268116c5362f2686e0,0x9fe074d250379d337081450f38f4ee0,0x2b71f09bb3fcdfaa4f824f293178200,0x145e3f3a2189a3d7614d8e2e5631d0,0x73af5a6f8dd04f17a7fd3f99ff090,-0x1b866c0644147240aba8dbec3cd4012,0xe27dcaf7264bba379298b26c09959,0x485355ec896235a624eee224286b20,0xdcc9a708d3354646de6b113fb1130,0x4cd0cd0c239eccf44cb0406f581a160,0x9c9b9f96e589259be62ef7fd1d8f360]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ar,Ok,Ad,Ak,MD,Hd,WZ,P6,Ie,JV],[1,Ah7,Aia,Aib,Aiq,Ah9,AoM,AoN,AoO,AhW,AiM,Aic,AoP,AoQ,Ajc]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,Ok,Ak,MD,Hd,WZ,P6,Af5,JU,Ik],[3505,0x98d6b6cedbb802a92ad137e49ad7b3,0x3db3adb98005b776c18ac17cf8ba6f,0x4ef0dec5bc134e192f17b051ba57a3,0x196deba2a8ab5cf7ce98c8fbeb06470,0x143ef0aac81f5078ed80fef17d8c5c0,0x13cb6c43df12e7f00ede29c06b66760,0x6db5daa4bb13923643f360f7b91085,0x13974f60eceffd1d271ebc5481a7dd0,0x5349446f9c43923ac4f00b222b8b500,0x1dfe9eadffb834764764f85f072360,-0x14bae7d50756b7a6765646bff53a582,0xf627def7f80220e8a6dd852ff5c71,0x1fde8898dfb3b7bdabdb47e4f795960,0x5207a89d7cf8c0296019d699b9940,0x42304224a11b25150eadfcf150190,0xadc4b34b5ca67e9d2c79c606e9020]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ar,AB,Ae,Ad,Ak,MD,Hd,WZ,P6,Af5,JU,Qk],[101,0x4677978d9b472e4aa2c024498e04f,0x1c72afc6f465ad09656e5a860463b,0x246569d9e3755ce79a6c5aef1f0ff,0xf2c903935b8e4bc7b308417ad0709,0x3295242aefc794b427379b36fad49,0x39f3a50bbded92a75f89146f32e2,0x954cd6954c2caf768dbb97c8d46ef,0x90856439f45d1d2dd3acc21694810,0x15c8151c4dd023dc2f9000c570aa54,0xdd4455cb6778c89cc0bc95b11ae0,-0xac89077fe83158eb071f2270fd6a4,0x717dd2886291be64665a023ede25,0x5a9336ee299337f8b91b9cf5980d0,0x15397ae115330dba3b7648a6b1c12,0x51a8585fd4c59afab099c0a0f3ff,0x183103efe12a8f92b378a7a7e1239e]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ax,Ar,AQ,Ad,Ak,MD,Hd,WZ,P6,Af5,JU,Br],[67,AlA,AlB,AlC,AsL,AsM,AlD,AsN,AlE,AsO,AlF,AsP,AlG,AmA,AsQ,AlH,AsR]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ax,Ar,AQ,Ok,Ak,MD,Hd,WZ,P6,Af5,JW,CJ],[67,AlA,AlB,AlC,0x17f09a579e90b87cffe28d750e12c0,0x20fa92bdf32ac78d59d363f623bad0,AlD,0x9946af777589e911adb27f1490f90,AlE,0x1099615a3638bc9381ce8ad947f840,AlF,-0x80ecb913d23a8b7fb4c40fe85ac66,AlG,0x9bf47110793f1c9ad70dca7510e20,0xf4ee577c781a1ecb9494ecdf3b80,AlH,0x131c67bc8412d7ad9980f5204f2ce0]⟩,⟨[AfT,AA,Jz,Nh,Az,Ax,Ar,Ay,Ad,Ak,MD,Hd,WZ,P6,Af5,JW,CJ],[43,Ar7,Ar8,Ar9,AsV,0x10c5e49a453ad1bdf1251b81770700,Asa,AoR,0xbf84d2bcf485c3e7ff146ba870960,0x65d8dd252d12df438954b3d2bab40,Asb,-0x474f0aad61662f441c3031a1fe0b6,Asc,Asd,0x41b90ccf6d4ef726f4d0182f8940,Asf,0xc9f5fa08128ffccfb59f74fcbdc20]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,Ok,Ak,MD,Hd,WZ,P6,Af5,JW,Ik],[200,0x8b89f6e0a58a6adfd549c91f97f58,0x385529616a4a9b152419e369b2838,0x481252df9eed789a76396a9000ad8,0x173ca137750f5877f5c7cd8b8dd7cb,0x103285fe315ec4636aeb8986ac3728,0x124b1d7efa5a2683daf0f5781b0d78,0x6429dd29ef169d976e9bbc3a2d868,0x11e2e2951cf9c80c021e4093451280,0x4d2e9fc2a3af97a857674d5195bb6c,AsS,-0x12b4744dfc878f57014638a3436018,0xe0bc5252814927e7c3128d5166c8,0x1d18970129b9a0153f0c200a60c300,0x2e90d5483bc1f1021aad5bb1acc4,Ar3,0x98e33de42096bd6ccc07a9027967]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ax,Ar,AQ,Ad,Ak,MD,Hd,WZ,P6,Af5,JW,CJ],[67,AlA,AlB,AlC,AoR,AsW,AlD,AsX,AlE,AsY,AlF,AsZ,AlG,AmA,AoS,AlH,As0]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ar,AB,Ae,Ad,Ak,MD,Hd,WZ,P6,Af5,JW,Qk],[17,0xbdc5df1d0a1868639cf3b55e2ad3,0x4c9cc7a3346576c0977f5e3dd40f,0x620470b53e8aa40544a00190a4c3,0x225d6073732b12942358768484b76,0x8838ef57c00a46f6e858eb825265,0x78c9d6d11ed6c856355486f25ec,0x1351963998c4dd6f6bec143c5e6ea,0x185348a1d57ca9a9ee6695432abd0,0x40d099610b21040c327ff645a46e0,Akb,-0x1c59fe365caca8881f5583475936e,0x131a3f5140bfd178d1dc74f8d6d1,0xf3ecc69fcdbf29bec76b50863190,0x2e225e8efa7e04fc03917a690ea4,0xed8ca3ff823eda1f1905191a0ba,0x3e124eeeedf54f54c09e4d368e438]⟩,⟨[AfT,AA,Jz,Nh,Ag,Ax,Ar,AQ,Ad,Ak,MD,Hd,WZ,P6,Af5,JW,Br],[67,AlA,AlB,AlC,AoR,AsW,AlD,AsX,AlE,AsY,AlF,AsZ,AlG,AmA,AoS,AlH,As0]⟩,⟨[AfT,AA,Jz,Nh,Az,An,Ar,GY,Ay,Ae,Ad,MD,YC,Hd,WZ,JD,KB],[25,Ajm,Aju,Ajv,As8,0xd725fc5eb8cf8cba479874b092860,Ajw,0x965ccd31123c849a8083b4c1e69e0,AlI,0x10a7e8e60c6353dd0b6db0795b5c00,Amw,Aj9,Aio,As9,Ajx,Ata,Atb]⟩,⟨[AfT,AA,Jz,Nh,Az,An,Ar,GY,AaQ,Ae,Ad,MD,YC,Hd,WZ,JD,KB],[225,AmB,AmC,AmD,0x4ec3517f4e65fd4a4f100f827a1ba4,0x789c84c66d9a0ee90ad9795853f67c,AmE,0x54f0b6d12dbf3cb107e5dcfe4c987c,0x62ae4a36ebf12cee8407ce1caa4,0x97593dacbd72bb2de54a518921ba70,0x1444404395317b7e5bd38b92f874a8,0x165dd238fd5580c731e9724f231f0,0x870ebc83de7831310d8190725370,-0x28f9e78ab7ecf8c4fd0874c90be8b2,AmF,0x9e23bb63228657127bc7bf950c7c,0x5e34cecbfcc51bcb1d2691380853c0]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ar,Ok,Ad,Ak,MD,Hd,WZ,P6,Ie,Mt],[1,Ah7,Aia,Aib,0x314ac99b91fb395d379c1223a6f0,Aiq,Ah9,AoM,AoN,AoO,AhW,AiM,Aic,AoP,AoQ,Ajc]⟩,⟨[AfT,AA,Jz,Nh,AP,Ar,GY,BS,AaQ,Ae,Ad,MD,YC,Hd,WZ,AK,KB],[375,As2,As3,As4,0x2e4607a5d236d71bcff009f44b3d00,As5,0x8c54e93b30a45878e8323628aae52c,0x1da6b32296793053773573ebf2574,0x73b4a4a7cf98040fd59b4fdbaf64,0x4b86b19fc061c328edc0c3c0e831a4,0x243fa4b38531e72ee2fa5cf3479f08,0x1ef3af9f48aead99c249e339aaad0,0x1464e262c4b7037cacf8afab788d0,-0x3e1dc73ffddc5f36ece2f52896b1a6,As7,0xabc7974fb79e976afc878626fcf68c,0x8e2f546d5a0beb7e1fa58d676a0aa0]⟩,⟨[AfT,AA,Jz,Nh,Az,Ax,Ar,Ay,Ad,Ak,MD,Hd,WZ,P6,JY,Iq,CJ],[13,0x911ed7cae99a31b59623c6eda847,0x3a960213644d970bbf2529f30b93,0x4af456303ee27d6d70b697c8f677,0x1bba1167821d50446f47ca340de70,0xdb138008c1b1e281dab5a5f3c980,0x682b89d9b0f8ccdaede9a5094e11,0x7149986df1390f3ec17de37d72a0,0x1624572112cafeecd9878e6d669e0,0x428cd2234ab67fccf66898db8ea80,0x1c7adae26b19af5dae5a2c9d21e0,-0x131322be70629b4677d419ff8cd3a,0xe9b99d4b90b27b6be9986a02bcd,0xba87e32ee8a13e0a5c4301578f50,Ajc,AhW,AoI]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,GY,Ad,Ak,MD,Hd,WZ,P6,JY,MC],[75,Akq,AjY,AjP,0x89c34e98c85ba0dac04ef46a1b7a0,0x2aed52ff78bde01cd1e23494a5c60,0xd0b6a7d27b71f14cb90bbf9d56f0,AjI,0x2c0d802f0bb23f322c72254bff2e0,AoT,0x17ee7578c00003ac5d787cebf95b80,AjC,As1,AjQ,AoU,0x6bc326876eca72e17804b739790,0xc91da447849024b19c0a3214e00]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,JY,Ip,CJ],[15,AoV,AoW,AoX,0x1e23e11c8d9addddfc573a1e923b8,0x9de3a9f17981e17da00c7cfaaa0,0x118f6e9922e3545a5407bc7185250,AoY,0x1576a97fbc5ef00e68f11a4a52e30,0x5090a7fa2cefe139b47b5b904aca0,Aka,-0x1602632a81acda8c62e10a4e4007e,AoZ,Ao0,0x222c2dbc53a132747ba9d7f1388,0x130f55cac82238d89ca1e0bbbe6,0x6fb92c3c1123ccb7ef7326b9a5e0]⟩,⟨[AfT,AA,Jz,Nh,Az,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,AK,Qk,Il],[1,Ah7,Aia,Aib,ArZ,Ajy,Ah9,Ai7,AkL,AhW,AiM,Aic,Aio,AoH,Aiq,Ajc]⟩,⟨[AfT,AA,Jz,Nh,Az,Bh,Ar,AB,Ad,Ak,MD,Hd,WZ,P6,JY,Qk,Ik],[105,Ash,Asi,Asj,Ask,0x26c191b8cd818fbe1b0c063436b6a,Asl,Asm,Asn,Aso,Asp,Asq,Asr,Ass,Ast,0x1f961b21365d09e0c6a7750754be6,AoK]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Bh,Ar,Ad,Ak,MD,Hd,WZ,P6,JY,Qk,Iq],[185,Asu,Asv,Asw,Asx,Asy,0x7471ce6483e334b589324a4edcc8,Asz,AsA,AsB,AsC,AsD,AsE,AsF,AsG,0x5f621d445fa2b1afb1776f3cec288,AsH]⟩,⟨[AfT,AA,Jz,Nh,Az,Bh,Ar,AB,Ad,Ak,MD,Hd,WZ,P6,JY,Qk,Ip],[735,0x200ce38132d297bf6963bf6541b3fd,0xcf05c4df99d22d20e4abf08ad6701,0x108dcf08f680f1b37a5ac9ad135b0d,0x5caa64cd05277991f466e94edab5d4,0x59763e6e419553ed1814fe5de60b0,0x17019d993b50cb6595015ed55cdb4b,0x2289cd2cd29469537b02bb56d530,0x41bb671730e2bf2c216260839dd730,0xf7acc70a6360b0a20116db8944def0,0x64a35b9d9f60ea73a6dea508ca2a0,-0x42ba9eb04d04773f4d6a21e6f1ee2e,0x339e7482267ecd90d534a9424c01f,0x29322a40487439eebfea2ed5b8f570,0x599acc4488ef496d27dd5b02d8d4,0x192ef7b87d980df6b13d36042ea280,AoK]⟩,⟨[AfT,AA,Jz,Nh,An,Ag,Ar,Ad,Ak,MD,Hd,WZ,P6,JY,Br,A9,AE],[1,Ah7,Aia,Aib,Ate,0x599aa556856593d24fe26a57d920,Ah9,Ai7,0x2976849818b005330ec5998e8280,AhW,AiM,Aic,Aio,Ajc,Aka,0x27533c44a4418aa5e8dfddd2a120,0x589e05e0363cc403207beff64810]⟩,⟨[AfT,AA,Jz,Nh,Az,Ar,Ok,Ae,Ad,Ak,MD,Hd,WZ,P6,Ie,JV],[1,Ah7,Aia,Aib,Aiq,Ah9,AoM,Aiq,AoN,AoO,AhW,AiM,Aic,AoP,AoQ,Ajc]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ar,GY,Ok,Ae,Ad,Ak,MD,Hd,WZ,P6,Mw],[1,Ah7,Aia,Aib,Atf,Aka,Ah9,Aiq,ArX,Aiq,AoH,Aly,AhW,AiM,Aic,ArY,Ajc]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ag,Ax,Ar,Ad,Ak,MD,Hd,WZ,P6,JU,Ik],[11,Ao1,Ao2,Ao3,0x2135bcf99df0a891a5a4d8556f0a0,0xf12e7f12e7ba00cdc071dc5bada0,Atf,0xadada1566c0ede7096742313bb0,Ao4,0xfbd6b3b8a237cd75e062458a32f0,0x401b0cc396d91ec83418915664100,Ao5,-0x1023e2525f185c008cc729b0d99f6,Ao6,Ao7,AmG,Ar2]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,GY,Ad,Ak,MD,Hd,WZ,P6,JU,MC],[255,0xb1e9812b3976e1dd63247a084825d,0x47d2fb29011f1f548e076859f6ce1,0x5be429a9eaa1f9c4f05601779a76d,0x1dafd1eb86a76b9cd6b4299f49d8f0,0xa6284b0465b1ef85dce861edc71e0,0xfba2d6d8d9a6ff603713e72f7ef0,0x7fb560624409a28779d35cca2d3eb,0xb21f7f6ce90a7cd0d39dde77c5b40,0x16ce1417b824df0f4f802beef81130,0x50bc5113f4d9dcd0eb98d4dc466800,0x22ea4ece3211f34cb20e8cd940ea0,-0x1762895d29c7a835290f1af324085e,0x11e89b5c2cb3d46144beada94963f,0xe4adfa35d0e33722daf49b7dce770,0xd7864d0edd94e5c2f0096e72f20,0x2c4f02f01b1e6201903df7fb2408]⟩,⟨[AfT,AA,Jz,Nh,An,Ag,Ar,Ad,MD,Hd,WZ,P6,JD,JU,Br,A9,AE],[75,Akq,AjY,AjP,0x4b6454bf594e1dcc918118e4c46660,0x328bc021778be55a880f1d213d1360,AjI,AoT,AjC,-0x6dadd88c062e3679d9de6655e63f6,AjQ,AoU,0x12d174e6d6cfa7374e2909dec80,0x5063ad0da47f3d4382b0454e88d0,0x190d81b6aafe607854fdcf2f49e580,0x17ae0c3aef6c5596b131b063003f20,0x32650624ff2db5d25cdea439294ab0]⟩,⟨[AfT,AA,Jz,Nh,Az,Av,Ar,AQ,Ad,Ak,MD,Hd,WZ,P6,Io,CJ],[1,Ah7,Aia,Aib,Atg,AoG,Ah9,Ajy,Ai7,Aly,AhW,AiM,Aic,Aio,Ajc,Aiq]⟩]
theorem ACX:WidePrice73.allOkay73 17 ACW=true:=by decide +kernel
@[reducible] def ACY:_L:=[⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,Ok,Ad,Ak,MD,Hd,WZ,P6,JW,Ik],[5,AmH,AmI,AmJ,0xac85c1a07eef48c642a23f7cc848,Ajt,0x5227500348a2b4f0b2041e3b6b90,AmK,0x4d3832b3bcd6a5e4c503ba539640,0x2540aaa02fce5a6815577c8e23d0,0x1e128f7036d8e75219b3f0f394860,Aiq,-0x756210e2b399e2ecba058c4c002a,AmL,0x94f64f00db3c0c864af61d4de110,0x1a4a051fc552c942c8533cdfd08,0x3d57614a21c12af128c238b4e68]⟩,⟨[AfT,AA,Jz,Nh,Az,Ax,Ar,Ay,Ad,Ak,MD,Hd,WZ,P6,JW,Iq,CJ],[19,0xd41962c61a5783baa05bac966c19,0x55a02a6b1c71669b03ac7863384d,0x6d8c7df7be5eb7512e94b6747be9,0x296b49680e386e6c8cf324934a7f0,0x15e8599a79c4fd0cfc455d652dc00,0x983fa216c7930404e5908ebed48f,0xa8f1c52e9aacc70ef2d65ada9ae0,0x207775ed636fc97deb72c312d76e0,0x6129017687afefb9096262a68f0c0,0x299fdd724dc313ff1283cb0d0a20,-0x1be0e402a441591838faeaeba6706,0x1559920f849a2659db7dec252c53,0x1109f3858404e1f98fcff781d82b0,Ajc,AmG,0xd01f533b84cf63fb5c92f74132a0]⟩,⟨[AfT,AA,Jz,Nh,Az,Ag,Ax,Ar,GY,Ad,Ak,MD,Hd,WZ,P6,JW,MC],[45,0x1f657125bed8be725cca33a71bca7,0xcacc2e91e50c94b281f6cc494f73,0x103752a583c23b22c1001e60668d7,0x5153230c53e0ac39985572a61ec18,Ath,0x2c6807cbea2c876b550383267fd0,0x16896b5ca29849dbac163d8d170b1,0x21de4d1a3d87b81cbb04478e4c310,0x4063fc7f351cd02b3ad34edef8a90,0xe3376e6cd367649238815fc134320,Atg,-0x4207297f85068fa528a31eeac017a,0x3290c5b8f6b075c758b0f96583ed,0x285aefeb611909badb5857acca150,0x35e19343b7653970bc025b9cbc8,0x7a772bbe3c0d0f65ca4a766f9dc]⟩,⟨[AfT,AA,Jz,Nh,An,Ag,Ar,Ad,Ak,MD,Hd,WZ,P6,JW,Br,A9,AE],[1,Ah7,Aia,Aib,AoS,Ate,Ah9,Ai7,0x138e2afd9eeb082612803c2954c0,AhW,AiM,Aic,Aio,Ajc,ArW,0x3d3b95df1e0687b2e5253b37cee0,0x9a5712afa38bbb2a154c0825d150]⟩,⟨[AfT,AA,Jz,Nh,Bh,GY,AB,Bf,Al,Ak,JG,MD,YC,Hd,Af6,W8,Mh],[26875,0x493e8af62ae487d93d949af1f5637d1,0x1d91b398822ae92738d316be9b13c65,0x25d49e40210be62e13ce634f565b121,0x272c564cf7c2badbf025e488d670ca0,0x75feb3fa5fb1f8ab9b71062524037c0,0x9214663009bc7e0fca37556b7d6ba0,0x4e58ac99ef8575b7e04bc911ace1940,0xcf3bc871b624ab5cd9aff9d0753920,0x2a50d641a1c42eb8157e2c152de3ee00,0x1ab24ad954ca383ded8a3d766fce560,0x6d5239e95a89b12943b849ba376970,0x78aa7ebfd6cdcd608ea1e83d765fb0,-0x869b99df56e448f9b8b542053362b36,0x34937976e2df7ef85caefeed09a5797,0x75f6d9b60e9cc6524704dced9a533b,0x53e85279279b007a0822dc8c305d80]⟩,⟨[AfT,AA,Jz,Nh,Az,GY,AB,Ok,Bf,AaQ,Ae,YC,Hd,Af6,W8,Af5,KB],[369,ArG,ArH,ArI,ArJ,ArL,ArM,ArN,ArO,ArP,ArQ,ArR,ArS,ArK,ArT,ArU,ArV]⟩,⟨[AfT,AA,Jz,Nh,Az,GY,AB,Ok,Bf,Ak,JG,MD,YC,Hd,Af6,W8,JX],[90,0x3ecae24b7db17ce4b994674e3794e,0x195985d23ca19296503ed98929ee6,0x206ea54b0784764582003cc0cd1ae,0x39130468e60dc6f1e345c43f972bf,0x50c7fe9c72390aee0fda157bb5dce,0x29b18bab95cadc59d6a21b9ab072,0x515e049751e3185e1c7dfb45b3f02,0x1f9bf844bae45aa590c5c1a57e414,0x286cd9813c67de2dad37875d01c73c,0x9605fadfaa0d700ca3e5c9fe134,0x5d7056cbabb66301c7ec0451a0ce,0x67bacfa29c3682731684443cfaf2,-0x7706d7596b3dba6e3e339535290ba,0x2d12d6b9453093b7582c7b1a2e162,0x65218b71ed60eb8eb161f2cb07da,0x4dbccd615911048d83e71679f5a7]⟩,⟨[AfT,AA,Jz,Nh,AB,Ok,Bf,Ae,Ak,MD,YC,Hd,Af6,W8,Af5,Ie,JV],[5625,0xf54883f6e2fd4fdd74ebb389891d8b,0x6305b2bd3cd7249b297581bfcbcb27,0x7eb035ad155d6dff83d0ed512130fb,0xf329496f828b4c0f608bcbbc25860,0x51705dc5f33794659f86d3abf8357c,0x119132f3d3d26594812b2adabfef738,0x6defaa599fd4ac1a07de05d12a63c8,0x89b045cbd6371b0639c8142cdd45160,0x2044aea3029172cd9d6140ba94bef4,0xfde5a3ee9fde3376aed28fc3c476c,-0x1be4c4cae3dc8414f2ec6f8d2bc2c22,0xb01196c3b645c104306dc0de44066d,0x18b0b08b50742982564e69c6916ab9,0x3389fb66ba8436cd7bc2379c596b8,0x6c1e206ec042ae90eb8f4c41d168c0,0x10783a257a3350a20922d67d875700]⟩,⟨[AfT,AA,Jz,Nh,AP,Ag,GY,AB,Ad,Ak,MD,YC,Hd,Af6,W8,Af5,JU],[8975,0x1875cf26a104a37bfc834f2169c328d,0x9dfeda0f381d3ef54b409bd272acd1,0xca23646f2fbe0841379508dfe1e69d,0x56713d11c3d02d9130b1d7d1ff14ec0,0xcb76a67b43038cc61741967c9eab560,0x9732589b3f4a0154e1b217d93f1e9b8,0xe20bf41857d5895ec96f479ad9690,0x322a577e37448f11adf0d91d0bb9e30,0x5749f33f858c0b4cd682645b5265740,0x38aef7663d94dfc685dbcd2b9e82b0,0x141f1ebcd4533d62809161c29961f0,-0x3a04af331edfa8a901a11699bd5c73e,0x118ed6a4b9c916dfeb838c9eb2baf3b,0x276502ee3669b2dec051e085a4e44f,0x57f00989fc0ea1adee57a4a1aa48c8,0x1f56ab70c63562498ceb1d3a452708]⟩,⟨[AfT,AA,Jz,Nh,AP,Ag,Ao,Af,GY,Ad,Ak,MD,YC,Hd,Af6,W8,Af5,JW],[775,0x21cb69ca681785e235a7deb5a6cd75,0xda4a00597be118f1ebe4513993bd9,0x11747012287d833568a1e7cee02a05,0x873a0407518e8cc540f89afb6490a0,0x11843724b33cb11451f4b61cd604740,Atj,Atj,0xe23e43590b08144ada3d5741a33790,0x454f2e01d047e72e88353a3aaba7b0,0x67769cc4b23d16bf57fdb096c23f70,0x4e5093d98ed7ab8b820876077f030,0x1bccde2aaefa7e2b63e7865a96970,-0x4e72e9a913c419e8ada09b059f3676,0x1842239027e77a2aacc9b796170693,0x366d9beffb4fb7aa213e7e39b6e47,0x5e226103c33a6f53cbfa0d4ec0950,Ao8]⟩,⟨[AfT,AA,Jz,Nh,Bh,Ao,Af,GY,AB,Bf,Ad,Ak,MD,Hd,Af6,W8,P6,JD],[1033,0x2d0b7f22994752a90e5f4248ffb1bb,0x122f54cc53ac156c2f40ff4070bf17,0x1743fec0aae760eea98636f5af942b,0x1121f1a2a70dd33ab8bc2a270cd4e0,Atl,Atl,0x3245f118e669385691b30a3d62140,0x3873ec9c4e27a26bfc8d7c59d8440,0xc917c46399a4e15a46cc28f588500,0x4987b69b64601a83f59545d9f32dd0,0x166179fc05c1350eafe10e2a9c9dc30,0x8d70e8e6eef96828a31fd62ed5c60,-0x43985c5ec55061201baaab2ffa127a,0x205583a26ab3616eb962c0d7949dbd,0x488c270dfe6004007ee44f0f284c9,0x39e60670a3216f06c11969e0cb2d10,0x1c545418e045ec9437861df1a9d60]⟩,⟨[AfT,AA,Jz,Nh,Bh,Ao,Af,Ar,GY,AB,AaQ,Ae,Ad,Ak,MD,YC,I4,W8],[10325,0x1c23b2690d6209cd6363012eff04e1f,0xb5c2c78450f4b862367b87c309fc4b,0xe88b1f6586ca3722617541d4a22fcf,AmM,AmM,AmM,0x1432f13994d6ef87a9ae27d53b6e3f9,AmM,0x3056d91afbee95bb11f6bb36814330,0xd56ec182ebacd9fef2a57fd5b4090,0xabe04c57aed7d0c111bc59851cd7c0,0x3eb6a79e3103fc92b8857d5a2f15e70,0xc9b545416dd8f88ac3e009650010530,0x3467595dd569beee427143d0e9eb10,0x23f44405b2b53fac9d047f5da919d0,0x268fb26a9df92649860a9d57d1b2512,0x2d51fa19e35260ac1cb69dbf8a5a15]⟩,⟨[AfT,AA,Jz,AP,Ao,Af,Ar,AB,Ai,MD,YC,Rj,Aai,WZ,PE,Mi,Ie,JX],[225,AmB,AmC,AtE,AmR,AmR,AmE,AtF,AtG,AtH,AtI,AtJ,AmD,AmF,AtK,AtL,AtM,Ao9]⟩,⟨[AfT,AA,Jz,AP,An,Ag,Ar,AB,BS,AM,MD,Rj,Aai,WZ,PE,Mi,Ie],[11,Ao1,Ao2,AtN,AtO,AtP,Ao4,AtQ,AtR,AtS,Ao5,AtT,Ao3,Ao6,Ao7,AtU,AtV]⟩,⟨[AfT,AA,Jz,AP,Ao,Af,Ar,AB,Aq,BS,Ai,MD,Rj,Aai,WZ,PE,Mi,Ie],[7,Apb,Apc,AtW,AmS,AmS,Apd,AtX,AtY,AtZ,At0,AmT,At1,Ape,Apf,At2,At3,At4]⟩,⟨[AfT,AA,Jz,AP,Ao,Af,Ar,Bf,AaQ,Ae,MD,YC,Rj,Aai,WZ,Mi,Ie,JU],[3945,At5,At6,At7,AmU,AmU,At8,At9,Aua,Aub,Auc,Aud,Aue,Auf,Aug,Auh,Aui,Auj]⟩,⟨[AfT,AA,Jz,AP,Ao,Af,Ar,Bf,AaQ,Ae,MD,YC,Rj,Aai,WZ,Mi,Ie,JW],[6315,Auk,Aul,Aum,AmV,AmV,Aun,Auo,Aup,Auq,Aur,Aus,Aut,Auu,Auv,Auw,Aux,Auy]⟩,⟨[AfT,AA,Jz,AP,Ar,Bf,AM,Ae,MD,YC,Rj,Aai,WZ,AK,N3,AW,Mh],[25,Ajm,Aju,Auz,Ajw,Alx,AuA,AoE,Ajy,AoF,AuB,Ajv,Ajx,AuC,AlI,AuD,Ajt]⟩,⟨[AfT,AA,Jz,Ao,Af,Ar,AB,Bf,Ae,MD,Rj,Aai,WZ,Br,EJ,P6,A9,Bi],[21,0xea6ce66f2a969f11a3c3a3cead5f,0x5ea38d33047d56756fd992889c8b,Apg,Apg,0xa84654d5cf1bc112e2c831fb56b9,AuE,AuF,0xfc17c64e1595b0371e50b3e63e60,AuE,0x1361baba464820dfe1ce08b26f6ee,0x79148b3a3e32ca9d18896b58530f,0x1798e4cdc8747b3ae51f635181d5,AuF,0x8f27594e44a5b910606da0312b70,Aks,0x7f8415098e5071b28f3c6f4b28500,0x83bbd6834745201cf333d3ae7afd0]⟩,⟨[AfT,AA,Jz,Az,An,Ar,BS,Bf,Ae,MD,Rj,Aai,WZ,Br,P6,Dg,X0],[3,AiY,AiP,AuG,AuH,AiF,Ah6,Ajb,Aph,Ah6,AuI,AiQ,AiR,AuJ,AiN,AuK,AuL]⟩,⟨[AfT,AA,Jz,Nh,AP,Ao,Af,AB,Ai,MD,YC,Rj,Af6,W8,PE,Mi,Ie,JX],[225,AmB,AmC,AmD,AtE,AmR,AmR,AtF,AtG,AtH,AtI,AtJ,AmE,AmF,AtK,AtL,AtM,Ao9]⟩,⟨[AfT,AA,Jz,Nh,AP,An,Ag,AB,BS,AM,MD,Rj,Af6,W8,PE,Mi,Ie],[11,Ao1,Ao2,Ao3,AtN,AtO,AtP,AtQ,AtR,AtS,Ao5,AtT,Ao4,Ao6,Ao7,AtU,AtV]⟩,⟨[AfT,AA,Jz,Nh,AP,Ao,Af,AB,Aq,BS,Ai,MD,Rj,Af6,W8,PE,Mi,Ie],[7,Apb,Apc,Ape,AtW,AmS,AmS,AtX,AtY,AtZ,At0,AmT,At1,Apd,Apf,At2,At3,At4]⟩,⟨[AfT,AA,Jz,Nh,AP,Ao,Af,Bf,AaQ,Ae,MD,YC,Rj,Af6,W8,Mi,Ie,JU],[3945,At5,At6,Auf,At7,AmU,AmU,At9,Aua,Aub,Auc,Aud,Aue,At8,Aug,Auh,Aui,Auj]⟩,⟨[AfT,AA,Jz,Nh,AP,Ao,Af,Bf,AaQ,Ae,MD,YC,Rj,Af6,W8,Mi,Ie,JW],[6315,Auk,Aul,Auu,Aum,AmV,AmV,Auo,Aup,Auq,Aur,Aus,Aut,Aun,Auv,Auw,Aux,Auy]⟩,⟨[AfT,AA,Jz,Nh,AP,Bf,AM,Ae,MD,YC,Rj,Af6,W8,AK,N3,AW,Mh],[25,Ajm,Aju,Ajv,Auz,Alx,AuA,AoE,Ajy,AoF,AuB,Ajw,Ajx,AuC,AlI,AuD,Ajt]⟩,⟨[AfT,AA,Jz,Nh,Az,An,BS,Bf,Ae,MD,Rj,Af6,W8,Br,P6,Dg,X0],[3,AiY,AiP,AiQ,AuG,AuH,Ah6,Ajb,Aph,Ah6,AuI,AiF,AiR,AuJ,AiN,AuK,AuL]⟩,⟨[AgE,An,Ao,Af,As,AB,A1,Agb,Ah,Ac,AF,MD,Agd,AgP,Agv,AgQ,AK,PE],[3,Avx,Ah5,Ah5,AiF,Ah6,Apw,AiY,Akf,AkO,Apx,Ah6,Akt,AiP,AiQ,AiR,Avy,AiN]⟩,⟨[AgE,AP,An,Ao,Af,As,AB,AQ,Ay,Agb,Ah,Ac,YC,Agd,AgP,Agv,AgQ,Ot],[3,0x6572034872c855a7b0b6479a64e0,0x25d3710e4c9513697b2a922fee220,Ah5,Ah5,AiF,Ah6,Ajz,AlK,AiY,AjZ,AkO,Ah6,Akt,AiP,AiQ,AiR,AjD]⟩,⟨[AgE,Aai,Agm,Az,An,Ao,Af,As,AB,Agb,MD,Agd,Hf,AgM,AK,PE,IV,AN],[3,AiP,AiQ,AvQ,Akc,Ah5,Ah5,AiF,Ah6,AiY,Ah6,Akt,Akd,AiR,AjZ,AiN,Ajz,AmN]⟩,⟨[AgE,Aai,Agm,Az,An,Ao,Af,As,AB,Ai,Agb,MD,Agd,Hf,AgM,PE,MT,T3],[3,AiP,AiQ,Akf,Akc,Ah5,Ah5,AiF,Ah6,AjZ,AiY,Ah6,Akt,Akd,AiR,0x840dc964ed3e68d48e0e7e47ecb0,Apx,Ajz]⟩,⟨[AgE,Aai,Az,An,Ao,Af,As,AB,Agb,MD,Agd,Hh,Au,AgJ,AK,PE,AN,IU],[3,AiP,AvQ,Akc,Ah5,Ah5,AiF,Ah6,AiY,Ah6,Akt,Akd,AiQ,AiR,AjZ,AiN,AmN,Ajz]⟩]
theorem ACZ:WidePrice73.allOkay73 17 ACY=true:=by decide +kernel
@[reducible] def AC0:_L:=[⟨[AgE,Aai,Az,An,Ao,Af,As,AB,Ay,Agb,YC,Agd,Hh,Au,AgJ,AK,Ot,HT],[3,AiP,Akf,Akc,Ah5,Ah5,AiF,Ah6,AlK,AiY,Ah6,Akt,Akd,AiQ,AiR,AjZ,AjD,Ajz]⟩,⟨[Af0,AA,Jx,Ng,Az,Bn,Abf,Kl,AaT,Ae,Ad,MD,YF,AfV,AfW,Cm,GX,CL],[75,Anh,Ani,Anj,0xcddf0f18e3d02f7562ed73cea7eedb04dd70e94,ApA,Aw3,Aw3,0x1521dcee13379a4d97998eaeaa8a24b8fd6cf4,0x221508e6a506269c3fcd4f40aa73b9cd99e69f90,0xb1303326631ffec95405701b6e063afda570248,0xae756d33831e85b1bfdbdd5eee226db2536cc0,Anm,0x84f18c90428b212a1462ebeed92da8172265216,Ank,0x2bc86f72b1697bf56ba36de2e5a6b642c4cfec,0x4290b5202fba2857a326ad4778b1e0b6773d450,0x1b337f31c50a8f977755d009c55a97086cf7fe40]⟩,⟨[Af0,AA,Jx,Ng,AP,An,Bn,AB,Ol,D5,MD,Ahc,AK,P8,Ahe,Df,D3,Ur],[1,Aie,Aig,Aih,0x7122345467ec3329f240db06788d75493adca0,Axc,Aip,Ah4,AiB,Ajk,Ah4,Aii,ApS,AiB,0x207382184d17cc2fe633929b2ecd6471db642a,Ajk,Ajk,0x9a0c4d3967c5fdd3cb42a075ee83b1bb4d71e0]⟩,⟨[Ahg,AA,Jy,IM,Az,Av,Ag,Af,Bb,Ai,Be,IC,Vo,MD,YF,ME,Ahi,Bm],[75,Anh,Ani,Anj,0x4132048ca3b1854fa5f1c3ce3a880c42b603244,0x195ab84fd2dd8f0613c6c35a4d647a72d0d928c0,0x1e1296054e41ad7740a7a7fa4c8afb3341161c58,ApA,Axi,0x1470682cef13a5848c63a4902ab488d50d110444,Axi,0x1adf93ceccc3b4655aab05c26747a7329ef3031c,0x130eb4b32aa9a6d3d089d0ab30f32f47873ff4,0xb0735661d302f48d0e5160957757305cb064c0,0x124b8ec07ae04e3bfb65951f393b60969651e0,0x5df87de94214f96dbc4ec57ea4372142347164,Ank,0x162d003c01cf275705011f0060a15a2aff7b7e40]⟩,⟨[Ahg,AA,AP,Au,Bn,Af,AB,Bb,Be,IC,Ah,Bk,MD,PH,PJ,Kn,Ahj,Cj],[825,AwN,0xf7f10c0f79168ba1da28cb194a3e7428089bc58,0x5db14eb3a074c618dfbdbf5c176e14a3069d6328,0xae9ae5c47e940b6aa767ac71c5e60fc4e0c3728,0x490fa7e132fb14d127013e458685eb1ca28f7bf8,0x31bfec42f3b2f33523d78014969e165da03fe78,0x54235144a1d94ab512d648d7a2c6ad49a05da68,0x4d944578accbc6419b1ec43137c8720f2044ac20,0x8bc412eaaae14e3eca9ed351cc4aa735f98cb274,0x3baa5a68916023aedb5d0f3424c6e762bc172540,0x2f431a35f55dda759fb6455c64e6a1c37e725308,0x85e33d87958c3dea36adc8ec3964c3a7409d8e0,AwO,AwP,0x1810d41936ddf3efc8e1009682138e01bed520c7,AwQ,0x2980d7c600c8bdebca6bc7bff54286f763370d38]⟩,⟨[Ahg,AA,Az,An,Ag,Au,A3,AH,Bn,Bb,AO,IC,Jz,MD,PH,Kn,Ahj,BG],[1,Aie,0xeabaf73ad293e6b625b38f1fd60c71117c260,0x596f88c9bed35131d34c6c5b9ef711a64974b8,ApS,Ah4,0xf0909e7e19cf4b565cf29d6d2982e48086410,0x981a3ea3f6fc5dde3ac08976e717373e4dd48,Aip,Ah4,AiS,0x5304eff32f5076c653cc35cd879e8ceb8354a4,Aih,Ah4,Aig,0x1ed5f99a1cd8002894f70896dcbb07c8761bbf,Aii,0x23ab68ecc4061fa48351f5c3e54d3a634e1294]⟩,⟨[Ahg,AA,Az,Au,Bn,Af,AB,Bb,Be,IC,Bk,AF,MD,PJ,Kq,I6,Nh,Cj],[141,ApU,ApV,ApW,ApX,ApY,ApZ,Ap0,Ap1,Axn,Ap2,Ap3,Anx,Any,0x548a380ff415c0244d4d1e8a6fd2d120f736c3c,Ap4,Anz,Ap5]⟩,⟨[Ahg,AA,Az,Au,Bn,Af,AB,Bb,Be,IC,Bk,AF,MD,PH,PJ,Ks,Z2,Cj],[141,ApU,ApV,ApW,ApX,ApY,ApZ,Ap0,Ap1,Axn,Ap2,Ap3,Anx,Ap4,Any,0x29f1530792cf4ab028cbd46d944a732c68078eb,Anz,Ap5]⟩,⟨[Ahg,AA,AP,Ag,Bn,Af,AB,Om,IC,Ac,MD,PH,PJ,Ks,Z2,BG,PV,D6],[3,AiO,0x190bfe930a3b863ba76288dccd928c9d8374ae0,Axb,Ak0,Ajk,Ah2,Ai8,0x4ba1c45fdf501484ae614cdee7ba5a2da4b9a7c,Aki,Ah2,Air,Ais,0x14b0a00dfe2a7fe9136dcc70a10ba5287b14df5,Ait,0x15b45984f65d657eb84a1ec6d291a2e2fda9ee0,0x1b4f8c56b939babace484d2a5d478756829d260,Ai8]⟩,⟨[Ahg,Av,Ao,Af,AB,Om,J7,Ah,Ac,MD,YE,PH,PJ,Ks,Z2,BG,I1,Adu],[50,0x4695208ef3fe47900ad9a52d4b8307a8965fa084,0xdf35387653032620ecaf716325f33485882c966,0x130a31f7ba364714f4b330d8e6e92861214667a6,Axp,0x70d7aade129cc348277291bbf40c48d02eef860,Axq,0x1fe90d8d016bef8a7eeb8aa1c00166ecf053c4ac,-0x115ae0533f93a67c5fdde5624c465e1fb9f1de86,0x399c7d52212fc405ed3ae38c1dca7d205c3260,AiS,Axr,Axs,Axt,Axu,Axv,0x1d8d59e12b2323860bbc337b9fa4e1c1913447ac,0x3120dd0a74aa4ba9b1b739faefb161551c321072]⟩,⟨[Ahg,AA,Az,An,Bn,AB,Om,Bk,MD,PH,PJ,Ks,Z2,BG,I1,L1,AK,D6],[3,AiO,0xac047b3db6581267f4f0f24325287a8634a82e,0xf8dc3ff4eb9a74fedf909c7547a5a700e1526e,Ajo,Ah2,Ai8,Axw,Ah2,Air,Ais,0x1c82ef606567ac7e7d57938e71d0e9d11e6756,Ait,0x2cbe86cfe89605d8cb1cb8f18a30c57947b841,0x87cb9f02c674ca758694ad6a29d8cef64220ae,0x60dd3bb1e1508a0917d2b4b5be84a72c2d8e90,0x21d4c0019721da691f20e55653cc1c96146dce0,Ai8]⟩,⟨[Ahg,AA,Az,An,AH,Bn,Af,CH,AB,Be,J7,Bk,AF,MD,PH,PJ,Ahp,Cj],[3,0x137c66162bd71db5e200e60b44dbb28137f5fa,Al7,0xd674ef2683d87dbee51b5f02622fc3387cb050,0x19ed292f019aab675c31fb20bfef126da81fc,0x20fb1847cc116d0fc4961ecc5fbae73e8b4110,0x2d30f8b31074ef97a0631af6c744714861c350,0x749bdb15b590316e22a800aa117ca368303b4,Ah2,AiS,0x311d5fc388e54c90be49b8ad65c438a3d459ac,0xe2044f6136f521db4c9f24361de63118839dc,0x85282bab7c1054ebe42f428337b8fe57ecc688,Ah2,Air,Ais,Ait,0x103b976f832e595a4dc52563185fdba82950eb]⟩,⟨[Ahg,Az,Au,Bn,Af,AB,Bb,Be,J7,Bk,Ar,AF,MD,PH,PJ,I5,Ahq,Cj],[141,ApV,ApW,ApX,ApY,ApZ,Ap0,Ap1,ApU,Ap2,0xebd730d111eaf486752a527bf46dfeeafdfe3f,Ap3,Anx,0x1bdb71fb5027c62bbd2ea4f51c417e05df4f512,Any,0x188c8041db7423cc78e41472dbc98f5bed49f03e,Anz,Ap5]⟩,⟨[Ahg,Az,Av,Ag,Bn,Af,Bb,Ai,Be,Ac,AF,MD,PH,PJ,I5,Ahq,BG,Ba],[3,AnA,0x17b0f7cde02742fd4b09fb83beb4235365fcb7e,0x5c7653f879b2117e058f43f08e03165799b782,Al5,Al6,Ah2,Axg,Ah2,Aki,0xba838f567b48c2800bd92cbc6057e148851b9e,Ah2,Air,Ais,AxE,Ait,AxF,-0x4499c5d9b4bc6a46a04a9eb8aa9feb250c4fa6]⟩,⟨[Ahg,Az,Au,Bn,Af,AB,Bb,Ai,Ac,AF,MD,PH,PJ,Ahq,BG,Hu,Bj,Ahr],[141,0x72102882b0a0bcd2c1871793554d854ffc48dc0,AxG,0x4ecd4269f86686ee55c6b05e0bbccd18b23b1e0,0x96d42f76ef64293d62d5694f36d146f3a601bc0,0xf38d1a8b55ab93f913cce41339754f6a518120,AxG,0x27c6e71c5c52238e8de7bee42c6d4a4e812f4fe0,-0x2c2a8d1926bd0ed4db108ae70a9f07f398a5ef0,0xe1d61b044ece960b32df5f0d201d45d333e1700,Anx,Ap4,Any,Anz,0x10963fff112f1b3184c88e196889d5851fad4fd0,-0x1a1069c594d16288f99c575fe312683bc7d0e7c,0x432be70fd64dd2ba7cf3bb6a2711eb9446b8a7e,0xa1062d04ddab92a677f74a2e1d726ff8e98fd81]⟩,⟨[Ahg,An,Bn,Af,Bb,Be,Ah,Ac,AF,MD,PJ,Ahq,Hu,Bj,ZP,GA,A6,AE],[3,AxB,Al5,Al6,Ah2,AiS,AnA,Aki,AxC,Ah2,Ais,Ait,AxH,Aie,Air,AxI,Anw,AxD]⟩,⟨[Ahg,Az,Av,Ag,Bn,Af,CH,Bb,Be,J7,Ac,AF,MD,PH,PJ,Ahq,BG,Jm],[3,AnA,0x38e9ee51701265e2cdef4a39ce6b69333e24be,0x9ce43d47ca2c06ae6618f38a93c7a58b6d3f42,Al5,Al6,Anw,Ah2,AiS,0x24dc638628c7940efaa730d5edfb0a87124180,Aki,0x39a7bcb7da54d81f4ac5cd8854cec2e0de0c1e,Ah2,Air,Ais,Ait,AxF,AxE]⟩,⟨[Ahg,IM,Az,Au,Bn,Be,J7,Ah,BP,AS,Bl,MD,YF,Hs,K7,Ar,Na,Vj],[1275,0x2dfecf77a253b88aefd6fd239c701a0fafcff4c,0x2aa65bf979afe83c6249ca67e559f523e7ce9360,0x499c63af2bcdb0d452f2be0b84dc708c35b7f920,0x81c72830781b0fd1e6a1c0e4fbbde9f7ff7c4360,0x4cc98ed3b13396b429c33b1f098c9bf202e211a0,0x71e349766d0ccc6f401be18093437d6081703a96,0x1ccc62fb1892379f8e43190c287d2a381f14d19c0,0x1c943024d30c461e942968872fed761f260a77e0,0x6897115f536d5f47c04e41690287552390ebeeb0,0xaf0649e9f9d52a3c3c70826102b39a49f979cf50,0x39efd4ceaf7dd9a0edc52689985ecdaec651360,0x94fafea5c3439d54ac8d3e86633cec53b4d0d40,0x3010654dad29b02db05cb420ab180f2a42c90b2ce,-0xa986962f5b7c97a3c696b2aa6b93e2a3a2ddb184,0x18130170a6a2b6ce3c1edb3f49b02209319a56d7,0x6682e381ec8db3bc14fb33089c94702b8d45fae,0xceead37472c176f59a52650ffb9bba027b220a0]⟩,⟨[Ahg,IM,Az,Bn,Om,J7,Ah,BQ,BO,MD,Hs,K7,Ar,Na,AK,D6,Dc,ES],[3,Ais,0xd7e5522d3bffcaff5c054f2b98d0f2262e76a0,Ajo,Ai8,AiO,Aj1,ApG,0x1168a3530d7766237f93148122257f618d6b840,Ah2,0x15c0071b1c53844aaac57c7b02a84e466d6b45e,AnC,Air,Ait,0x218da6eca79c9d89e9ac6d195267736be020b00,Ai8,AkA,AwM]⟩,⟨[Ahg,IM,AP,Bn,Om,Bf,J7,BQ,BO,MD,Hs,K7,Ar,Na,AK,D6,AX,Ct],[3,Ais,0x51b4611368b3af65666ed9c89b5b28f4627e98,Ajo,Ax0,AlT,AiO,0x8df072fd7884152ce8de4ccc8772b3d968f5d0,0x164702a71c36ae355304743f40292967a263480,Ah2,Aqc,AnC,Air,Ait,0x291f5c208fea22cc043c8f8201d09b4f796ad08,Ax0,0x22b097435310ae18c529d138c9e2c2890a5678,AkA]⟩,⟨[Ahg,IM,Az,Au,Bn,YA,J7,Ah,BP,AS,Bl,MD,Hs,K7,Ar,Na,Fi,Cq],[51,Axl,0x8f2b699931fba40c57e27cb1d8016b748764120,0x76413e999ab4484bb3e4e79e9e14d34fb7a8740,0x530ed20a8a4ec271db48cd5f596f4e0f5bd4a60,Ax1,Axj,0x1eab4bb3802dd519f634603ee962d2220fbb2860,Ax2,0x1e45613266f8c248299c3a23f8742b4f262ccb0,0x77595b877b5a6ef64b74502fda9a1728298e350,ApT,0x1ec2d031b68114981ef3a67b4ec7b7c92080aafe,-0x6c7f18703a8d2dd974db53a044d986cf208de24,Axk,Axm,Ax1,ApT]⟩,⟨[Ahg,IM,Az,Av,Au,Bn,YA,J7,Ah,AS,Bl,MD,Hs,K7,Ar,Na,Fi,Cq],[3,Ais,0x86bf727210ecd6a23498edd48f106522614f20,Ax2,Aj1,Ajo,Ai8,AiO,0x1857dca449bc68592136deb69612521e68d6d40,0x9512ad8866cd3f2c5c3a9b70014e16bcb8ff90,0x583645bc067f07e67ea9526eb9fdacf9df21f0,Ah2,0x1cf396c560797ccb686cd8ec86619dea78f191e,-0x661d442d6448a39f7d0aa90f4fdbca2c5adfe4,Air,Ait,Ai8,Ah2]⟩,⟨[Ahg,Jy,IM,Az,Bn,AB,Bb,YA,Be,J7,BP,AS,Bl,MD,YF,Hs,Ju,Xn],[1077,Ax3,Ax4,Ax5,Ax6,Ax7,Ax8,Ax9,Aya,Ayb,Ayc,Ayd,Aye,Ayf,Ayg,Ayh,Ayi,Ayj]⟩,⟨[Ahg,Jy,IM,Az,Bn,AB,Bb,YA,Be,J7,BP,AS,Bl,MD,YF,Hs,Ahi,Jv],[1077,Ax3,Ax4,Ax5,Ax6,Ax7,Ax8,Ax9,Aya,Ayb,Ayc,Ayd,Aye,Ayf,Ayg,Ayh,Ayj,Ayi]⟩,⟨[Ahg,Jy,IM,Az,Af,AB,Bb,Be,CX,Vo,BN,AS,Bl,MD,YF,Ht,Ba,ND],[747825,0x37284010645f451119641b9e3c6ac76479d2ba9bc5,0x6961a0a0facb7666529027db69c5c7f1f0c00aee4,0xb5f7b5e0d8c77c1aa2deb85ddeefd8b9031d3de2f0,0xe705a7700b555813860cf2e710d5b3ec7430d1ab50,0x11789284fd3f5bdbc2d1e115a88afb95dda13f1198,0x692e9bb5bbb114ad94be105000d1d43a607046c8,0x1225bec0a53ca798e455ae3767fb9bbcd1879190520,0x212877a4ea0a361d318087d86df82609049bf8b368,0x3ea7ab1f6b6df3b43f4eb54b164851333cdd94080,-0x1431b35138818fe96c946ad3e9db11001e2b4a171c0,0xd2c3fb165248316785fab443aff4f7ed2bfecc8298,0x54fbe85ac18c0b7641f11b111a4bf4baa96d53720,0x19decfe7e7b7ca176bac2d4d9fddfb9b81afdb2de0,0x3c2614eaf67e08ad09933d66cdb610831bb5fec00,-0xcd22ab1d9641b8a30d81a3da3b8855a8da2ddb9156,-0x104ee914ff9f7259010d2b3c5d166738c93dab81c42,0xeadde212ac44e4ad913f4b9260a08fd1e68edcd8a]⟩,⟨[Ahg,Jy,IM,Az,AH,Af,AB,Bb,Be,CX,Vo,BN,AS,Bl,MD,YF,Jm,ND],[1216725,0x59bde803df0d41ccaa95243b4591ecfe63ab822f39,0xab751851c8ee8ecdeaa44c73fbaf4b8079ca151f4,0x16b6e3c868b30e03307c5a7a555eda45476b366353a,0x1be5f31931dab67681a887f5caef0ef1dcd66e4576,0xf6b691aec4694c5d05f4215d9f8b95248d83d56e28,0x166b1ef89d8645ef4d3e1a4e55fa8538e9c2eb8fa2,0x12fb2265d76a1c56662811fc873b6148fbfadb1d3a,0x1c8032e764a745c5dab33478267f8ff0bbb7bae6c50,0x7687e2cd12d49d19369f7a94737017b7ed397c643c,0x244ff4956a7262a84dd7c5b42c3e5d9eba578282c,-0x22b8feedd85dedd207baab01a542db57aacba4fb352,0x19b9a6b761032763d0788a35ce17fe4e6201325c480,0xe0ac70f025a8c735f34abf580bc15825f6318fa2,0x2e077d5a77a1872bccaf1fbd5b2bee9a9d7ff93c40,0x22dc1e001444d99754f819f4a55a9750b2e35e920,0x1a88a7ed8edaef1d679642ac8a4f4d14f73733d370a,0x17e21ea5151be93d295fa0bb592820a5f867328c72]⟩,⟨[Af8,AA,Az,Au,Bn,Af,AB,Aq,Bb,Be,AaQ,Af6,Bk,MD,Abp,Kn,Ahj,AhB],[177,AnK,AqG,AqH,AqI,AqJ,AqK,AqL,AqM,AqN,AqO,AqP,AqQ,AnM,AnL,Azs,AnN,AnO]⟩,⟨[Af8,AA,Az,Av,Ag,Au,A3,AH,Bn,Aq,Bb,Ai,Af6,MD,Abp,Kn,Ahj,AaN],[1,Aiy,0xad65701dd9e20cec88e3e755d4a5fdd29100,0x15cdaec14588a41403b8226879744e085b242,0x8d09d26d605ba4783a4b4bbb2880b3ea2b9c2,Aid,0x172ae2b9f0b1ec370dd3630926d674f9322f4,0xbcc0ffdc491206c3900aa3883f357c5936c2,AiU,Ajp,Aid,Akj,0x727d3b5024d64add30bafdc44cfe9a807407a,Aid,AiD,0x2aba2989b34a297bb8019c68375ef326a31ed,AiE,0x31424e794d23b7dabe876059c4d005b8b04e1]⟩,⟨[Af8,AA,Az,Au,Bn,Af,AB,Aq,Bb,Be,AaQ,Af6,Bk,MD,Kq,Yq,Nh,AhB],[177,AnK,AqG,AqH,AqI,AqJ,AqK,AqL,AqM,AqN,AqO,AqP,AqQ,AnM,AnO,AnL,AnN,AnO]⟩,⟨[Af8,AA,AP,Av,Bn,Af,Aq,Bb,AO,Be,Af6,Ah,Ac,MD,Kq,Yq,Nh,AaN],[3,Aix,0x1633642493a8529b7aa352927d5c8f4d64d600,0x71c458021d97308b156c3e4a127e57d4f2380,0x4845f99ea8ee4dd56a57e1dbcb476f59e4a60,Ay3,Aje,Ah8,Azr,Ah8,0x1cc95d756eb4d7b8f03dbbcb24c5cc81534fe2,0x183b9474ed35f8c2403dfe487eda8146dc8900,AnP,Ah8,Azt,Aiu,Aiv,Azt]⟩,⟨[Af8,AA,Az,Au,Bn,Af,AB,Aq,Bb,Be,AaQ,Af6,Bk,MD,Abp,Ks,Z2,AhB],[177,AnK,AqG,AqH,AqI,AqJ,AqK,AqL,AqM,AqN,AqO,AqP,AqQ,AnM,AnL,Azs,AnN,AnO]⟩,⟨[Af8,AA,AP,Ag,Bn,AB,AO,Be,Af6,Ac,MD,Abp,Ks,Z2,AaN,PV,Aau,T8],[1,Aiy,0x1a362c2d9026adfb6b446cbfb049850e15f358,0xcf8742053e5419bcdecdf58d2b7310a596074,AiU,0x105ef094e97d3f541db04888d97dee4ac864,0x25e3c746a7e6a5e7e74794838378512d430c4,0xc99d5c49ee69cdc303ccdedbe3b9665a0a0c,0x380fee72c05687847f595302562e81a4cff75e,0x3bd30fe5180b4d5d9e8b087acbdf7ba4105b4,Aid,AiD,0xee5a9480ab6eb4d6693829007cd95319c5fa6,AiE,0xf4e2b970454843356fbdecf20a4a65abd329a,0x1b747d5d543c343a6c7f77772d2e0e3c4c2a64,0x2852ac0ec9485c5a33f5c62bfa5847ab9b9c,0xcaa4126938d3d44fe9747c798a74e7e563410]⟩]
theorem AC1:WidePrice73.allOkay73 17 AC0=true:=by decide +kernel
@[reducible] def AC2:_L:=[⟨[Af8,An,Bn,Af,Ai,Be,Agb,Ah,Ac,MD,YC,Abp,Ks,Z2,AaN,I1,L1,Vi],[25,0xd415c94124cc35d02404e1014d3ded774579aa,0x24c2312a5633767cc6e0b538b22cf9acb1755e,0x31d0f3922ac02d113f2d3d447d9b0a32ac7642,0x133c1e02d84d9b9dfce476f7626f8c12258700,Aqh,Aj3,0x61c50f63f812f0681009503868d597cb5f3278,0x4ba24326a2da1b8152884da6a9bc1c67bc7ba2,Azn,Azo,Aj4,AqE,Aj5,Azv,0x3ab0c6411bf6ac54dec630e26451b4ed8ff978,0x10719cbb670a45399fd3333b249e36bfc93dcba,Ajr]⟩,⟨[Af8,Jz,Az,Av,Ag,Au,A3,Bn,Aq,Bb,Be,Agb,Bk,MD,Abp,I6,Ahq,AhB],[15,0x1a355fff20d9583669726ae520277be51817a,0xa28f191bfc43ec1dc055a8e0775b9df567f00,0x12a85718f6f564b500a8c740b0f989bff9dd6c,0x5d11376bfb9fea385d10eed1899f03ebf9038c,0x18ff312d2ca623f07ecb872a6ac33ec73aa08c,0x41f57085f2c7070972b8ab2c833996ce87e1c4,Aqw,Aqx,Ajd,Azy,Ami,0x191ba66c3b7f072ee78323e17406e384650a18,Ajd,0x47c4ca0ae2e5ff5af864104229789aa9adad2,0x3cc1d7fec3cb39789d1e6eb840c1d387faca8c,Ak4,0xd4d1552387b3e3072ea0b1e992b197eaeace3]⟩,⟨[Af8,Az,Bn,Af,CH,AB,Bb,Ok,Be,Ac,AF,MD,YC,Abp,I6,Ahq,AaN,LC],[5025,0xb5ed5b766ee1526a0c23269154f8a0c72c3d4af,0x2541171d5dc3d7586e900c87ab7ed71450621364,0x1eb870baa37b74121430e6dc9f0533f6105bed3c,Azz,0x1ecbe665303b8f90e28cf16c673842ecf6c5c51,0x26c17ed56345fdbca87dd6fe4fe9b8a69f487af,0x18ebb24d771cbb6784571b913c5ef02ef536bad0,0x18a53f0af15ca1b8640b567980904490fa7fef20,-0x9795997699dc248c377618fce11d2f5a7b5b27c,0x3d43aba4cb56b2d1389a99427ed4dfb27ae6eb38,0x3d849e07388618da1400e81f6ab4921653eeea0,0x808c7335afb74737709e04b4c6d697d421f560,0x80365d031ae763973f07ab2869587d84d4cc774,0x12752433b990f14b0918ef276844f524097fd398,0x24ea48677321e2961231de4ed089ea4812ffa73,0x138c9c7085a90d0859a0102b27c0a10ed33cabb3,-0x2987917461861ee8d4781a18aa9b2791155f9c16]⟩,⟨[Af8,Az,Bn,Af,AB,Bb,Ok,Be,Ac,AF,MD,YC,Abp,Ahq,AaN,AgW,Oj,AhD],[7125,0xfca63f080589eeae1a6680f1fb733d83d39cc80,0x36266410a8f5b35cb53770df822f2bc5509362a0,0x2a3b6bd5329989b867861615dc02808a5afbee80,0x30f9448ee788186d19786f668203c092843d880,AzA,0x5319456c83bc659ac0cf648ab33dc3a8925aa640,AzA,-0xd6eedd6b0802a672c1441bc9e74f9733e0945ac,0x6971272c7053fb4833e99288b3f3fff345a50380,0x38a8926c4a1f23e2edce5a31fa03193a8ba8670,0x29f5e25d36ca397bbc98d142f2ba75839d2ad90,0xb5cb2c0094f4077ac088f681e59c09dae8f4104,0x3457a79e2528677ce8207ffd200c25fb35af44f,0x31f13e3f101422ab4e163070d3ef3582bfe16e00,-0x68af4f3c4a50cef9d040fffa40184bf66b5e89e,Ayl,Azz]⟩,⟨[Af1,AA,Pc,WJ,Ao,Af,Abf,Kl,AaT,Ae,Ad,MD,YF,Af2,AfW,Cm,GX,CL],[2325,0x1d16a3c9ba7d095a25b17582885696fee1f044f,0x5a9424f0b1509dc40c0e4684764acb13aa0e78,0x227e8342d5b1649db7c65525dfd7cfd7ec8e96,AAB,AAB,AAC,AAC,0xbf40e683d27dcaea1923ac573efe54da292d0,0x5f35c6af875ee9d597017c11ee94c5977e7d2e0,0x37896ed27cf4189a30fb282922df3a1c8932ed0,0x2ebd699fd1390df16b35d1e67e52a9c8b55640,0xb79a76e4f3081ef536da90f798a23cfa64f80,0x16165f4bcbb66846334b0f9df3953ed2d88ed6d,0x1ad087036497a070f4d507434da12f8c1da0a5,0x773a1f1cda5fdf19df998e1deaf09e526a470,0x33169ad9f9edf52894cc53ee483ffe7766978f8,0x570f75a0898cfc1cc3fdbc9234f2aa9fcd58c90]⟩,⟨[Af1,AA,Pc,WJ,Az,Ax,Abf,YA,VT,Ak,MD,Af2,AfW,Fi,Cy,GX,B7],[7,AAu,AAv,AAw,0x37ce9f34d9f9a5490b6796f488a23b91e6270,0x1aa122a00100a9ecf63e4f41e61a7c1af61a0,AAD,Aq6,AAD,0x6ec902396d5c9c8c35323e1c24c67f4be7a80,AAx,AAy,AAz,Aq6,0x2868c2e02aa4dad5d80cfd7757633017370,0x112dbd847c461da051744bcf4fc41d51dd900,0x13e8bde38ba47992036ad6921f3d95e50830]⟩,⟨[Af1,AA,Pc,WJ,An,Ao,Af,AB,Ol,D5,MD,Ahc,AK,P8,I1,AhJ,Df,D3],[1,Ain,Aij,Aik,0xe171cf2571f2be3db4edfb0d947f13508540,AAW,AAW,Ah3,AiV,Are,Ah3,Ail,0x179bb56d8790357266ac5974a1e7da68ce4c0,AiV,AnU,0x31050bce6cf95cc1278e4aa7dbc4809dbe01,Are,Are]⟩,⟨[Age,AA,Az,An,Ag,Au,A3,AH,Bb,Ai,DM,E5,MD,PI,D8,AhM,BG],[1,Ain,0xba4c0045e7ac215bdcacd73e4f1d52dbc320,0x4b3952831224249da122052ec4d742b1d8c,AnU,Ah3,0x12ee04323c328d15163a571d0e6f69bcb248,0x18a139624934197ca671bd3faeedcdbaac74,Ah3,AiG,0xd9e44b2e3658120d5a0ac20866350fb6c890,Aik,Ah3,Aij,0x4f7712e903cf4cf048f9a8110a09c5073852,Ail,0x59704359d75c6a8820e6f7f394ce49efbaea]⟩,⟨[Age,AA,Az,Au,Ao,Af,AB,Bb,Ai,DM,Ac,AF,MD,Abv,D9,I8,DO,BG],[17,AA8,AA9,AnY,AnZ,AnZ,ABa,AnY,ABb,0x9c2858421fdf0d43e55b1d2483703e1685cc8,ABc,ABd,ABe,ABf,0x4827a671fa8144301c220b05a1ff7864f02ba,ABg,ABh,ABi]⟩,⟨[Age,AA,Az,Ao,Af,AB,Bb,Ai,Be,DM,Ah,Ac,MD,PI,Abv,Fj,OX,BG],[19,0x3cdab0d461417af4bf2a5c588a1f2ee58c7a9,0x4c10321238e63e8ee8262bc7510a77e2b6640,ABj,ABj,0x4e90bfecf213cc818c2641bbe29a7b832680,ABk,0xcd82ed80c1a77d43ef149c5deea05d7954de0,ABk,0x14c3a6f8d68b701a897d3c22d8eebfef9ca378,0x8c410241fb14ec461524afb6eebeb2ca0eea0,-0x77e36fe8d2957d858cc6d262b0c19dab13c8,0x79c9db3abb6282c5c4ff3e3d273db050e840,0xbd7e985fb3793245069cedd04c95dd41b148,0x4829cffd1f2dbf010fb6ec7d7ae1c46f451a,0x6c399f06849eea7b74e6c7bd49a0bcc5cd92e,0x3818e2f59750cf0b5c239fc3f713c479cd03,0x7c94258c51c9598fd64c0562261836e0dcf90]⟩,⟨[Age,Az,Au,Ao,Af,AB,Bb,Ai,D2,Ac,AF,MD,PI,Abv,DR,AhP,BG,G0],[17,AA9,AnY,AnZ,AnZ,ABa,AnY,ABb,AA8,ABc,ABd,ABe,ABg,ABf,0x1b1d2508bc90cc7df42f93fb2d56bc20567d7,ABh,ABi,0x2ddf81d56e94bc89ea6bf035b7c9fbd293abd]⟩,⟨[Age,Az,Ag,Ao,Af,CH,AB,Bb,Be,Ac,AF,MD,Abv,DR,AhP,ZP,GA,Ba],[93,ABl,ABm,An1,An1,ABn,ABo,ABp,ABq,ABr,ABs,ABt,ABu,ABv,ABw,ABx,ABy,-0x129dd976ddc0a9d34b52da90fb18b28ea514a7]⟩,⟨[Age,Az,Ag,Ao,Af,CH,AB,Bb,Be,D2,Ac,AF,MD,Abv,AhP,ZP,GA,DS],[93,ABl,ABm,An1,An1,ABn,ABo,ABp,ABq,0x9589727a4cf27abfe6bff7fce6b0ab487823c,ABr,ABs,ABt,ABu,ABw,ABx,ABy,ABv]⟩,⟨[Age,EN,Az,Au,Be,D2,Ah,BP,AS,Bl,MD,YF,Do,Dl,Ar,IK,Vj],[1275,0x12ea8a0be08a9203e8e8a24e9386dd5560b14a,0x311c33d0ee9ea4095e02aeecf37ce31b26954c0,0xcf07d84e1c6219c8d9a9f56610661d2a28a540,0xc039cad9063edea31acd68338f77ea9e8cc3e0,0xff3a4244d7e5ff7a10ebc4fd7273a07a5312e1,0x4bb281f32eb407d27222b56002b6980a16cc320,0x4fe0cbf51f77957fdd0e3df4ce9e7afc77d8a0,0xd0e9d331f89e9d58c5f66eee93c089cb22a450,0x1aebfb8f52b23f2475e7cf1872514d980e72af0,0x8f05782feb36363409de44e113fa20bd541c0,0x16fc4ebe8ef1daff38716fa42c5a7c1e6d8480,0x734d5ed0dfc87ec0b64d4c894aad93d47f0fee7,-0x191a206927c345f2d9ae03d1586c489da8212e2,0x31ac1441ed9fd263406aecdd4920c1f2026b08,0xeb46b1260742eb18e855690435864659ca26b,0x1feca6418da53e62790f53f23d9a1e2a42c640]⟩,⟨[Age,EN,Om,D2,BO,MD,Do,Dl,Ar,IK,D6,Cl,GQ,FL,AK,Eu,G8],[1,Aik,AiV,Ain,ABR,Ah3,0x16fef52101389c1283f25a698f8b1308f5385,-0x3fecb14bf836a5083fbbe109181264f24ed6,Aij,Ail,AiV,ABR,Aj7,0x30ac04fc01263ca8528fb8b80e78e583d6ea0,0x135e779f9ea5d10e48d2d045be9542bb10820,Ah3,AzZ]⟩,⟨[Age,EN,An,Au,Be,D2,BN,AS,Bl,MD,YF,Do,Dl,Ar,IK,BC,Vj],[75,0x11cdaf1a3cbea78b358fa7d17bca39b9c46aa,0x2e38a93d1cd18b541c3ec2c0e52a3f289cc8c0,0x174d517cfc206c31b74712b3d94e6b98127f40,0xb4eb1944ba95863f2848da8ae161cdc2665e0,0xf036d4f57fe7870979565f0ca7f45acd7b5d1,0x27132d47a92297bded3bd6d6cca358b84afa10,0x1e19a37864e86572f952e5e863aec277bc1b98,0x11a1cf2c2b513f08977a6ac4469fed8d20048,Arf,0x15a22bfea4a764b3f8e33be5cf6438951bc80,0x6c850df1c38f865b05ee6626dcdf9a31688777,-0x17a01e81165d6f02aec1e579bca2263a07a6c2,0x2ec01310dfa57ab7c4286675ea792f01e4288,0xdd6fb5c9703efb62bc8c9f130533150936bb,0x404b77eb4ecad181ebe4d6fb23cb7df2e8b3f0,0x1e0be7c53a04ef6bbd3b9a4d6727a3eb8a240]⟩,⟨[Age,EN,Az,An,Om,D2,Ah,BO,MD,Do,Dl,Ar,IK,D6,Dc,ET,CJ],[1,Aik,ABS,0x25245edf3720615ec37cfa3230b6a2de60840,AiV,Ain,Amk,ABS,Ah3,0x20c979eed8fbadd30f25ec786dc4aac662045,ABT,Aij,Ail,AiV,Ajs,ABU,AqU]⟩,⟨[Age,EN,Az,An,Om,D2,BO,MD,Do,Dl,Ar,IK,D6,Ce,AK,DI,JO],[3,Ai0,0x33ff28ba82f81f6c4016c982a32f329409c0,0x1b2212b89b9795e930fbf5714c7f54f031a80,Aj6,Ai4,ABV,Aiw,ABW,An5,AiZ,Ai1,Aj6,ABU,0x544b09e509c98e33197af92545a493aaefe40,0x1a18381d10760e5f2f13f36da9eff31835b00,Ak8]⟩,⟨[Age,EN,An,Om,D2,BO,MD,Do,Dl,Ar,IK,D6,Ce,ET,AK,E7,JP],[1,Aik,0x155d38a2608dffe7c2960f068ad94c9ce1700,AiV,Ain,0x7d04ca176fb59751a0280611a82a6e95d660,Ah3,0x152a770a7b49e7a1e34b0049134d2e8a86705,ABT,Aij,Ail,AiV,0xbf86ff9efdbf4baef0e7f5d65e880ef00e60,0xd0c1c0e883b072f9789f9b6d4f7f98c1ad80,0x2241f1d4199b965e0c4a06fccfe39eb4b8680,0x227582930be24e950f6f4b2de1ef13a33e40,Ajs]⟩,⟨[Age,AA,EN,AP,An,Om,BO,AS,MD,Dl,Ar,IK,D6,E7,Ct,AK,FN],[1,Ain,Aik,0x1813187390f756a30fc8e3d3714061255238,0x14edd4b9b93781e366dc3282c7d0a82fa0484,AiV,-0x45ee611c938ccc0994c88ee2f6820c04118c,0xdce95b4806e0f9e43af0678b0d31e27c594,Ah3,0x2d6e63f82193b3f25cc2397ab12245f82d4b,Aij,Ail,AiV,0x25e1ae28116566415377ea4c22137f4d17cc,Ajs,0x1f050f2049d843f13f9ecf5087b11de5649bc,0x17817c0b38616b718263223708c85d70c0a44]⟩,⟨[Age,DX,EN,Az,AB,Bb,YA,Be,D2,BN,AS,Bl,MD,YF,Do,DT,IS],[1975,0x4cf174b67015af4e72d7d34cbc921d5dc782a8,0x1d4d303083f9c9151d7c6ede1bbcd4571344d2,0x65bb116baf00c894a4e8f852f33cbc178f895f0,0x166f6d23ce4aa161f1c7a806cf3299ef59ff58,0x1b042afb768828aa0affc5edea93f92ef95be8,0xcaa5d8514cf2cd295709d3f324fa4e1be56948,0x1478059c87a8830545834c8e7903558f7c564b0,0x18b5a3e7eb7d7b8ea425e271a29c22ac785b3d5,-0x12c7c2ecd040007aa4d3502f9a5a15fc8cc08c8,0x31133cb55df6093fb36b7c3442c5393670f9c24,0x6a7016e1b8031aa8466ede5227519095721cb4,0x29587afd4bfc46f5da93d61e332d33d5879eb8,0x81b1d21f8d68316223397d686995f48cbbc88,0x1fc71ddd50cdb169e12a1d8ed1fcbed63716b93,0xb5a7880589c62d783027307cfabecc7c254e9a,0x16c7285db88bcfdbd2ba77079f88ebd49d4be7]⟩,⟨[Age,DX,EN,Az,AB,Bb,YA,Be,D2,BP,AS,Bl,MD,YF,Do,AhL,DU],[26925,0x418f5abca9a10f17b414a7af5bcff0eba6f4cb8,0x18f7708dcb2f5cf4381c7456c49896f38271866,0x550bc7cdd3ccb7d3933b67bf4b8a7df25998bf40,0x126727361f8f63020992e77708409b0908c1720,0x17bb8acf74cd88be0ccbadeb8367fbd645f70a0,0xd998fde52497cbe7a0090267bdf1a82aa772b70,0xf918ade937cd8e7dc6b37026bfa103acdefda00,0x150dce4a4465dae5e49281f4abf87ab5627ff817,0x4b1f0bb3410001ea934d40be696857f23302320,0x2a486847ee294ec74ece6b522bd3cf4563c4f2f0,0x27b2f06a4b32d7a3ffb89c03888898009a5a350,0x216e7ee7ef0f2b462eb024a6136bb91b0a952d0,0x8b4331da54dc079e7ae70bc783cddc444234f0,0x1b8d4c5b133c39680df3289505d0ece1c7290be1,0x13687a7ed7c68528776693313ac4aa27febc03d,0x9c34cdd783ca46c76b0412d90ab04ca98466dce]⟩]
theorem AC3:WidePrice73.allOkay73 17 AC2=true:=by decide +kernel
@[reducible] def AC4:_L:=[⟨[Agk,AA,Az,An,Ag,Bh,Ao,Af,Ar,AB,Ap,Bf,IC,Bk,As,Aai,Ac2,Agm,Ck],[15,Alj,9764962570910400,Ams,6619084203903808,0x850be4edb4a00,0x672798cd5f92a,0x672798cd5f92a,Alm,Ajj,Aln,0x6e28904ffb740,0x9fbdee3576e2a,928511999140758,Alk,All,0x3ccd1d4f6c050,Alo,0x3ccd1d4f6c050]⟩,⟨[Agk,AA,Az,An,Ag,A3,AH,Ar,BS,AO,A2,Bf,IC,Aai,Abx,Ac2,Agm,Cp],[1,AhX,Aon,743652985227190,0x492ed0a654ec0,0xb50be44bc744,39821518056138,AhY,Aim,0xf79a7991fb40,Aif,Aim,355307464049610,Ah0,AhZ,0x8a00f2cd9c24,Ah1,0xa7e62555ad05]⟩,⟨[Agk,AA,Az,Bh,Ao,Af,Ar,AB,BS,A2,Bf,IC,Ah,Bk,Agn,Ac4,Yq,Xu,Ck],[885,Alq,0x483db3341d54cc0,0x2575fefa7ec5cc0,0x202dffb21322eae,0x202dffb21322eae,Alt,0xc1e7e94546640,9464037393330304,Alu,93186902924287360,Alv,0x39c9a0360e62e00,0xc2a020bcd47392,Als,0xbc49239c0db724,Alr,Alw,0xe0345c14de5270]⟩,⟨[Agk,AA,AP,An,Bh,A3,Ar,AB,Ap,Bf,IC,Ah,Bk,Abx,Agn,Ac6,Ago,Ck],[3,AiX,532242720010784,0xb1ca1a83679d4,322938322961036,725886495882564,AiJ,AjX,Ai6,Aji,0xf719212cb0ba,0x8d44eeb513de0,0xeaea123fc6d8,AiH,AiI,44748241832892,AiK,0xa18def74c033]⟩,⟨[Agk,AA,Az,Ao,Af,Ar,AB,BS,A2,Ai,Bf,IC,Ah,Ac,Abx,Agn,Ac6,Ago,Cp],[57,9999358003144329,0x23cba88c20d240,7446825382499584,7446825382499584,4955972346421236,0xc6f4c8fc80c0,610499781571840,0x742731d2364e0,0x3976436c767380,610499781571840,0x72f41ec47fba06,0x62341416914200,-0xd6fe1f19fca0c,0x6a808404bc219,651168770466492,0x272a1d9353c9cb,825995391070206,0x302261dee02ea0]⟩,⟨[Agk,AA,Az,An,Ag,Bh,AH,Ar,AB,Ap,Bf,Bk,As,Abx,Agn,I5,Agq,Ck],[60,0x256503896e50fc,0x8ac4ba1522eb00,0xfa9ab7f655667c,0xcf8871d328b4b0,7184652955103284,0xce4f319abf254,5216812996232880,872899397771520,0x7a4434717c880,7751711930113280,0xa9db790c79114,662501204782479,0x4a72d42ea872d,685440811017360,6885519048165648,869468832705480,0xd4422dcce034d]⟩,⟨[Agk,Az,An,Ag,A3,AH,Ao,Af,Ar,GY,AB,Ap,Bf,Abx,Agn,I5,Agq,Cp,Ba],[3,Alp,0xdcd58e685ffea,0xbef2e5e94d980,597188038317516,0xb2a21beb9e6,39798063423472,39798063423472,AiJ,Aji,AjX,Ai6,Aji,AiH,AiI,0xe90c832749c1,AiK,0xc7ef127d2c0b,-526282000165491]⟩,⟨[Agk,Az,An,Ag,AH,Ar,BS,AO,A2,Bf,Ac,Abx,Agn,Agq,Cp,Hu,Bj,Agr],[3,0x717ee63fbb700,0x79285a9e9f380,0xdb8c71f2fec40,0xc72cf4766400,AiJ,AjX,816728509903296,Ai6,AjX,-0xb50be44bc744,AiH,AiI,AiK,603586401925344,-80812615880944,AhX,383756780621013]⟩,⟨[Agk,Az,An,Ag,A3,Ao,Af,Ar,GY,Ap,BS,Bf,J7,BH,Abx,Agn,Agq,Cp,Jm],[81,0xbefe4fb026b467,0x6199e8d655f06b,0xef742e47c9f344,0x3948c33bfa0c84,6849348014921068,6849348014921068,7042697544914388,9634876247259749,0x6124d9199bd18,0x3a7ee139df727,0x25e2cc83ca318c,7291135374193350,49782761228339,0x97584fd0d5731,925345094873436,0x42b8ca23cce4e,5935399775216937,6918478630274907]⟩,⟨[AfT,AA,Ao,Af,Ar,AB,BS,Kc,Ay,Bf,F0,Ad,Ak,YC,Aa,As,At,Au,Ot],[103,ArC,ArD,ArD,0x33958f56e0402085070b156ac2f73,0x59d23c2c8cdada4ed71c65520860,ArE,ArF,0x278a97dd855a72d56f531841ce37e0,ArE,ArF,0xbec5e3c86dbc32c5db2b35fc29f10,0x1f7739d02f9a7fda0e2d4f8e5d20d0,0xe1a60150b30694d28cca752bbda0,-0x1822199b9fbdb2fa9b195e44b93f98,0x1d02e5f372e66c070c312c285aa79,0x251deaae0b729e1c590ba63d5c825,0x73bd2546a66c13456ffb796b33a7,0x10435040466fe21329f8777a54b2b0]⟩,⟨[AfT,AA,Jz,Nh,Ar,Kc,Ay,Fh,Ae,Ad,MD,YC,Hd,WZ,JD,AK,Qk,KB],[25,Ajm,Aju,Ajv,Ajw,Atc,AlI,Atc,0x7f8ac53028b9fd024f10c8cdd6f60,Amw,Aj9,Aio,As9,Ajx,Ata,As8,0x25154d017b741c57505abf6c99710,Atb]⟩,⟨[AfT,AA,Jz,Nh,Ar,Kc,Ok,Bf,F0,Ak,MD,Hd,WZ,P6,JY,AK,Qk,Io],[125,0x57363a4c677682cbe54e1db3bef97,0x233539dce26ea0ed36902e220f923,0x2d0b73cbc3546b6089e3e29a006c7,0x3e9a2a3a356e227ea52155a45c741,Atd,0xa74c6d20b21b8d3421b59b9956c58,0x7b59dcc4a6ed782a2509c1a3d4d0,Atd,0x27b06f68f62cbde294a224ba83b380,Alx,-0xb7693a6238a07291e2a8ab36c041a,0x8c75b37390cdb8f0d9eb9852e03d,0x1176579593199fd90830056406baa8,0x4ab3fab00bdfd60f1425d21efe00,0x1f9a06ee26fe01e96645ed93770fb0,0xbaaa352bc4f01f9034eed79435830,0x3e3835556d2f5782148bb5995ff0]⟩,⟨[AfT,AA,Jz,Nh,Ag,GY,Kc,AQ,F0,Ad,Ak,MD,YC,Hd,Af6,W8,Af5,JY],[1925,0x53f0fe832395444aa64e62fd0169af,0x21e33ae499f0e14ab7b792cd95631b,0x2b5b05da859ada8ceb1e8a1aa0685f,0x18f96b33e3fafa0bb7c63a8ca42c220,0xebad879452152ce897d7cee58b7d50,Ati,0x932f9817ec0a0855b55bda897f1610,Ati,0xac27c4db36e4257394632d8978d210,0x1c0e0c80e5e562f01693acc1ac3c240,0xc2861466b56204ef2a360c6533390,0x450d61a3d3a7ff9510ec7f441b350,-0xc761e9900ce2dcecc2f38010a852ca,0x3c412f0b39d39acd1889af3aff62e9,0x87314985a1c602016b592902f7d45,0xb6cb7158e6437535f9894092e09d0,0x83c9bb05448502421d9145d4a7370]⟩,⟨[AfT,AA,Jz,An,Ar,AB,Fh,Ae,MD,Rj,Aai,WZ,AK,AN,PE,KB,Fd,Ur],[1,Ah7,Aia,Att,Ah9,AhW,Ah5,Ake,AhW,Atu,Aib,Aic,Ake,Aj0,Aio,Ah5,Ah5,Akr]⟩,⟨[AfT,AA,Jz,Nh,An,AB,Fh,Ae,MD,Rj,Af6,W8,AK,AN,PE,KB,Fd,Ur],[1,Ah7,Aia,Aib,Att,AhW,Ah5,Ake,AhW,Atu,Ah9,Aic,Ake,Aj0,Aio,Ah5,Ah5,Akr]⟩,⟨[AgE,AA,Aai,Agm,AP,An,A3,AH,As,HM,AO,FR,Af6,Ah,MD,YC,AgF,GI],[25,Ajm,Aju,Ajv,0x11a900802f1b29e3f6d197d8325840,0xdd8cc7a5cbdb2cf77ada9253bb5c4,0x24c500ebe23ca795da083eceeced8,0x11387b0b767c96666d5f285c975fc,Ajw,Ajt,AuT,Ajt,0x449e155480ac436b091afa5a7a954,0x151b33d06ce751fde2c0971bbe0360,Aj9,Aio,Ajx,0x4b12cd5f5e48986e582cd04a6f11c]⟩,⟨[AgE,AA,Aai,Agm,AP,EH,Ao,Af,As,AB,HM,FR,Af6,Ah,MD,YC,AG,AgF,U4],[4425,AlL,AmW,AlM,AmX,AmY,AmZ,AmZ,AlN,Am0,AlO,Am1,Apj,Am2,AlP,AlQ,AuU,AlR,0x2b5f45c4efc03000638034d64da2ba0]⟩,⟨[AgE,AA,Aai,Agm,AP,EH,Ao,Af,As,AB,HM,Ai,Af6,Ah,MD,YC,ME,AgG,GI],[4425,AlL,AmW,AlM,Apk,Apl,AuV,AuV,AlN,Apm,Apl,0x31777aa46422cd4135dbaa974b072a0,0x58343552011757d5b70909dbf94911c,0x4505a4d85478fdb5899e9ec2dcd4220,AlP,AlQ,0x21e59cd9748fea7e24ff99e6c26af2,AlR,0x484974483a405000a5d5ad652c0f360]⟩,⟨[AgE,AA,Aai,Agm,Az,An,EH,Ao,Af,As,AB,FR,Af6,MD,Zc,AgG,U4,AK,PE],[5,AmH,AmI,AmJ,0xa57c7cd8b8bf20424b439202f1c0,0x8ad4b843176582e0352122041c00,0x4c980e2beb563574d0de49b425e0,Akr,Akr,AmK,Aiq,0x7c24a66b5cb199f44033bbe80340,Apn,Aiq,Am3,AmL,Ajz,0x11554c2c3335e04dde1f04f504f00,0x47be1c4d1e6566a185f262fa4ad0]⟩,⟨[AgE,AA,Aai,Agm,Az,Ao,Af,As,AB,HM,Ay,FR,Af6,Ah,YC,Zc,AgG,U4,Ot],[5,AmH,AmI,AmJ,0x429e9c1c8d581cbc0274184a1090,AuW,AuW,AmK,0x54b59ebbb4b56c1013b6e0984a8,0x5a8d2e1819727c57ce740a91238,0x31a73633e2b04cdf38c16bdf92008,0xce658778c99ef72e8df946453b58,Apn,0x6886b39dacfe2b4bc5b6ba61f368,Aiq,Am3,AmL,Ajz,0xca1a43bdd3b8f480cb70ac767110]⟩,⟨[AgE,AA,Aai,Agm,AP,An,Ao,Af,As,AB,FR,Af6,Ah,MD,Zc,AgG,U4,Hw,P6],[15,AoV,AoW,AoX,0x1df050a59aca77b15cfeafddcad60,0x56ff8a9ad1d15647d511919f1d6a0,Am4,Am4,AoY,Aka,AuX,AuY,0x3cf7a80e3d6e4dbdcb1b5b3e582a0,Aka,AuZ,AoZ,Au0,Au1,Ao0]⟩,⟨[AgE,AA,Agm,AP,Av,EH,Ao,Af,As,HM,Ai,Af6,Ah,MD,YC,He,At,AgG,GI],[75,Akq,AjP,Au2,Apm,AjC,Am5,Am5,AjI,AjC,Am6,Au3,Au4,AjD,AiN,Au5,AjY,AjQ,0x139a6da2c608c34142aac28c400420]⟩,⟨[AgE,AA,Agm,AP,An,Ao,Af,As,AB,Aq,FR,Af6,Ah,MD,He,At,AgG,U4,PE],[5,AmH,AmJ,0x234037be8f48af26c5ce73993760,AsK,Akr,Akr,AmK,Aiq,0x72e41541e101502f394d6e8e38d0,Ajz,Apn,Ajz,Aiq,Am3,AmI,AmL,Ajz,0xbaa2318eff66b6d0bf3fd18883a0]⟩,⟨[AgE,AA,Agm,An,Ag,Ao,Af,As,AB,Ay,FR,Af6,Ah,Bp,YC,At,AgG,U4,Ot],[1,Ah7,Aib,0x73372f57c380a6e1c1945fc39d2c,0x19f89041fcd2da1483db6d748c18,0x190bad269adef751b489a7860584,0x16506c3c2a99281c12afb9aa43e,Ah9,AhW,0x8d4dcb169f863b3d7240fe725ab6,Au6,0x12a7d9419fff17cb8c5d15a676a0,0x38bf8c27c9f5381068d295ebf806,Am3,AhW,Aia,Aic,Au6,Aj9]⟩,⟨[AgE,AA,Agm,AP,AH,Ao,Af,As,HM,FR,Af6,Ah,MD,YC,He,At,AgG,Hw,GI],[75,Akq,AjP,0x10a6bf23c6e2841959b03003029040,0x50c40e949107d0b5ddf7942c8800,Au7,Au7,AjI,AjC,Akp,0x1749ea2477b48a5bca3dd6c5344d94,0x1afd59148046fc671d7d2dcda591a0,AjD,AiN,Au5,AjY,AjQ,AuT,0x1349a9943177bb708ccccaf8137c20]⟩,⟨[AgE,AA,Agm,AP,An,As,AB,FR,Af6,Ah,MD,He,At,AgG,Hw,EJ,P6,U4],[15,AoV,AoX,0x9f56138aa3deae5baf10e5f5716e0,0x139719faba1b4b5f1e4b1704880f40,AoY,Aka,AuX,AuY,0xbe5d6af3468284681d2d9155fec20,Aka,AuZ,AoW,AoZ,Au1,Am4,Ao0,Au0]⟩,⟨[AgE,Aai,Agm,AP,An,As,AB,HM,Ai,FR,Agb,Ah,GW,AT,MD,YC,Jd,AgG],[100,0x1c2a94b0b5254d8a920cf1b4d941c,0x2409296fcf76bc4d3b1cb5480056c,0x36ee9aa815c17b4a829bc36cd61d27,0x6928e0a2050a18ed01fe9a9e544215,0x3214ee94f78b4ecbb74dde1d16c34,0x63bf43a3f679e0dc1c7c52898dd9,Au8,0x107ce5dfee98200710e39499065f8b,Au8,0x45c4fb7052c5356feaa4e48fcbfac,0x4453a8a568fba1d1563b44287b3bce,0x100591a389cce8056b255b459c23e4,0x1e5901a07abc54f4c93af8602ba4d4,0xa1ae9c97dc93f6cd6f8d56c52740,0x3964e370e51debb46b284f2ea240,0x5d2f04a53d5fc5140bf555f018b16,0x705e292940a493f3e18946a8b364]⟩,⟨[AgE,AP,An,As,AB,FR,Agb,Ah,Ac,MD,Agd,AgP,Agv,AgQ,Hw,EJ,P6,AE],[3,0x1fde03e8872c89458969c7977d160,Apg,AiF,Ah6,Ajb,AiY,Aph,AkO,Ah6,Akt,AiP,AiQ,AiR,Ajb,Ah5,AiN,Ajz]⟩,⟨[AgE,An,Ao,Af,As,AB,Ai,A1,Ah,Ac,AF,MD,YC,AgT,I6,AgU,LC,Jp,Jq],[75,0x17d0b3615c46f87af4860b61683918,AkK,AkK,AjI,AjC,0x1dbef4f917411928f96dd7023d1d0,0x5c71d502223a23b38ffe97f27fe08,Avz,App,0xdd35052a3e5210609aad90d180618,AjD,AiN,AjP,0x2a7bb6269076f4c1d65028327e605,AjQ,-0x3453bc943e13e813effbab6bd8fc1,AjY,AjI]⟩,⟨[AgE,AP,An,Ao,Af,As,AB,Ai,Ah,Ac,MD,YC,AgV,AgT,AgU,JH,AgW,Oj,AgX],[75,0x101866050382fd95a155df1be01020,Apl,AkK,AkK,AjI,AjC,Am6,0x19cab155b656307983bed4aa0c3a60,App,AjD,AiN,AjY,AjP,AjQ,Au9,-0x190a774a7bc5a765dba6ef0e8b61a,Ajm,0x6223caa1eec1a4c95e51f8848c1d4]⟩,⟨[AgE,An,Ao,Af,As,AB,A1,Ah,Ac,AF,MD,AgT,AgU,AgW,Oj,Jp,Jq,AK,PE],[3,Avx,Ah5,Ah5,AiF,Ah6,Apw,Akf,AkO,Apx,Ah6,AiQ,AiR,AvA,Ah7,AiP,AiF,Avy,AiN]⟩,⟨[AgE,AA,Az,EH,Ao,Af,As,AB,FR,Af6,Ah,Aj,S0,MD,YC,Agt,At,Ag1,AgG],[525,Akg,Apy,Ana,AjE,AjE,Aku,AkP,AkQ,Anb,AkR,Anc,Ane,AkS,Aks,AlS,Akv,Akw,Akx]⟩]
theorem AC5:WidePrice73.allOkay73 18 AC4=true:=by decide +kernel
@[reducible] def AC6:_L:=[⟨[AgE,AA,Aai,Az,EH,Ao,Af,As,AB,FR,Af6,Ah,Aj,S0,MD,YC,Agu,Au,AgG],[525,Akg,Akv,Apy,Ana,AjE,AjE,Aku,AkP,AkQ,Anb,AkR,Anc,Ane,AkS,Aks,AlS,Akw,Akx]⟩,⟨[AgE,AA,Agm,Az,EH,Ao,Af,As,AB,FR,Af6,Ah,Aj,S0,MD,YC,He,At,AgG],[525,Akg,Akw,Apy,Ana,AjE,AjE,Aku,AkP,AkQ,Anb,AkR,Anc,Ane,AkS,Aks,AlS,Akv,Akx]⟩,⟨[AgE,AA,Aai,Agm,Av,EH,Ao,Af,As,AB,FR,Af6,Ah,S0,MD,Hf,AgM,PE,Ag2],[3,AiY,AiP,AiQ,0xb058cd565cf12c8b0c4f51a40640,0xe48bf52b0a1681f463f4fea38560,Anf,Anf,AiF,Ah6,Aj0,AvI,Akf,AvJ,Ah6,AvK,AiR,AiN,AvL]⟩,⟨[AgE,AA,Aai,Agm,An,Ao,As,AB,Af6,Ih,S0,MD,Hf,AgM,AK,PE,Kg,LX,AN],[1,Ah7,Aia,Aib,0x48b045f80a0db01cfcc10f92a60,Ah5,Ah9,AhW,0xb31182c05b989018b86b586a3bc,0x1faf6f19493a812005857b79d820,-0x1faf6f19493a812005857b79d820,AhW,Apa,Aic,Ar1,Aio,0x40c854de3afa54607af9657a6ee0,0x4ee2d7e6839b6cf8cccb998e1460,Aj0]⟩,⟨[AgE,AA,Aai,Agm,AP,Ag,Ao,Af,As,AB,FR,Af6,S0,MD,YC,Hf,AgM,Kg,Iy],[525,Akg,Akv,Akw,0x440f395d0410b2950c0cbca568cde0,AkR,AjE,AjE,Aku,AkP,AkQ,AvM,AvN,AkS,Aks,AlS,Akx,AvO,AvP]⟩,⟨[AgE,AA,Aai,Agm,Az,Ag,Ao,Af,As,AB,FR,Af6,S0,MD,YC,Hf,AgM,Iy,Ag3],[525,Akg,Akv,Akw,AvR,AkR,AjE,AjE,Aku,AkP,AkQ,AvM,AvN,AkS,Aks,AlS,Akx,AvP,AvO]⟩,⟨[AgE,AA,Aai,Agm,EH,Ao,Af,As,AB,Ay,FR,Af6,Ih,S0,YC,Hf,AgM,Ot,Kg],[1,Ah7,Aia,Aib,0x82a6ab4e0f34b86c5422514e8d0,0x2f0e6b809206cb4333b11d4b0af0,0x252be9c3817d48fb7e7fc44a7500,Ah9,AhW,0xb8a43e8ac13990088199995b29a0,0x31dcf62021990f73606389d75be0,0x49c37d6088e6befd80f8756c12cc,0x4f140de8844c123da98ac804af8,-0x3ef8a1b38ad11c1e003e5b6c8fa8,AhW,0x888bebdb7718966d24764a25d3a,Aic,Aj9,0x260a26a37a049464500c9680e1b8]⟩,⟨[AgE,Aai,Agm,AP,An,Ao,Af,As,AB,Ay,FR,Agb,Ah,S0,YC,Hf,AgM,Ot,IV],[12,0x361450af70479f1e890e9ce05974,0x45304f8efef873c77bbc3d570ae4,0xf1b7fc59b8b1a852cb980725e3fc,0x6408befaac91672e2f65f17a91aec,AvS,AvS,0x6028307a2d346e53ef4dd36b0cfc,AvT,0x486e89d80a82324825dd8b6ad9dd2,0xf618192c1ba78571f2e1a2e58746,0x85f515f6617aa40a146fcb5187a4,0x407ad69fdffb7993ea72c5b7462b2,-0xf618192c1ba78571f2e1a2e58746,AvT,AvU,0xd7bf075971dfd4639c8cb0a010c,0x1e50bd5c795bbe4684ea8044f75c0,0x188caa868f20809e65a255c476db6]⟩,⟨[AgE,AA,Aai,Agm,AP,An,As,AB,Ok,Ah,S0,MD,Agd,Hf,AgM,Hw,P6,IV],[1,Ah7,Aia,Aib,0xcb10c5ca01bc677e1e3c58ce6e0,Api,Ah9,AhW,Ai7,AmQ,Ah5,AhW,0xb2eb826bb1a57dbe959a2f546d04,-0xc85d6934d6f7ba8da44d3c302c2,Aic,Ah5,Akb,Akr]⟩,⟨[AgE,AA,AP,EH,Ao,Af,As,AB,HM,FR,Af6,Ah,S0,MD,YC,Hg,At,Ag1,Ag4],[4425,AlL,AmX,AmY,AmZ,AmZ,AlN,Am0,AlO,Am1,Apj,Am2,-0x2b5f45c4efc03000638034d64da2ba0,AlP,AlQ,AuU,AmW,AlM,AlR]⟩,⟨[AgE,Aai,An,Ao,Af,As,AB,Agb,Ih,S0,MD,Agd,Au,AgJ,AK,PE,HT,AN,Kf],[1,Aia,0x2c61900f96c615d7b5b308b01a08,0x24cfd667d906db06c71ba72465d0,AlJ,Ah9,AhW,Ah7,0xbc429413e27e3b51291ff9e604c,-0xbc429413e27e3b51291ff9e604c,AhW,AvU,Aib,Aic,0x7622ec0ddd255aa9f29eaeea45b0,Aio,0x5c2a5bcbe05280956ec34175b998,Aj0,0x2cdd0f062fe7b6f58805e99ef70c]⟩,⟨[AgE,AA,Aai,Ag,Ao,Af,As,AB,FR,Af6,S0,MD,YC,Hh,Au,AgJ,Iy,Ky,BU],[525,Akg,Akv,AkR,AjE,AjE,Aku,AkP,AkQ,Anb,Ane,AkS,Aks,0x64d5ed47e7bb8fa7c7f24d353bf92,Akw,Akx,Ana,Anc,AvR]⟩,⟨[AgE,AA,Aai,Az,An,As,AB,FR,Agb,S0,MD,YC,Hh,Au,AgJ,AK,Iy,HS],[75,0x165fcb52e61a804f13aabfa3eb2f5,AjY,Avz,0x267650799c7faf7b0e5935abc8afa0,AjI,AjC,Akp,0x1df3f14157f967c4dc50ebc7edccc,-0x6b514f7eaddab0480cb583739e6f0,AjD,AiN,0x2a642270741d370d90fb99a05d396,AjP,AjQ,0x3b7d316c0608c960891e3d6adf9ca0,AkN,0x1945e010bbc5f2ad44078e909e89b0]⟩,⟨[AgE,AA,Aai,Av,EH,Ao,Af,As,AB,Ay,Af6,Ah,S0,YC,Hh,Au,AgJ,Ot,Qz],[3,AiY,AiP,0x65dc697c58869cf87f637a7f3780,AvF,Anf,Anf,AiF,Ah6,AlK,AvI,Akf,AvJ,Ah6,AvK,AiQ,AiR,AjD,AvL]⟩,⟨[AgE,Aai,An,As,AB,FR,Agb,Ah,S0,MD,Agd,Hh,Au,AgJ,Ab,Hw,P6,IU],[3,AiP,0x3f2bbff30ea30f2f05a4a9301ff40,AiF,Ah6,Ajb,AiY,0x268e1bce2f990546aa8a496605ea0,0xbe1c9a97b75f06c02120e4db10c0,Ah6,0x1f74541c57c91d0393bb29b28e523,AvV,AiQ,AiR,-0x7b6cd0bb1884650b1ac5ee6c900,0xebe68cb9493aa078787894688e60,AiN,Am4]⟩,⟨[AgE,Agm,Az,Av,As,Ok,FR,Agb,Ah,S0,AS,GB,YC,Agd,K7,At,AgG,Vk],[1,Aib,0x2cccc3d1ac055bb56c17811b80a0,0x73a75e3babeb4c3a4c767d22fc0,Ah9,Ajy,AkM,Ah7,0x3be17d730891e6df3a12ee36b040,Alz,0x279749795f386c5ee1835489b300,0x1e50975942fa7866d949eb4f81a0,AhW,0xa993d4ca8e7221880c64678601a1,-0x226e302dc73478b5d68a31283082,Aia,Aic,AhW]⟩,⟨[AgE,AA,Agm,AP,Av,EH,As,FR,Af6,S0,AS,MD,K7,At,AgG,P6,Ke,Uj],[3,AiY,AiQ,0x234ad0a06d85187266c4d5f848340,0x3c63e19607a7a6bfccf9fbb0cece0,0x9df3b594a765fe0d392d68391240,AiF,Ajb,0xfaf1fd58cc50c3cfa27d6b45fa34,-0xcbbda7b6394197c5908517c68fe0,0x189da424df0a09e85b1a5fca1a0a0,Ah6,AvV,AiP,AiR,AiN,0x297f7bb55ad9100e7cca91d864780,Ah6]⟩,⟨[AgE,Agm,Az,An,As,Ok,Agb,S0,MD,Agd,K7,At,AgG,AK,P6,Is,JQ,ES],[1,Aib,0x38fa7e4c09d66febd0863c28e6a0,AkL,Ah9,Ai7,Ah7,0x3b11df1a6170bd7040dc30385150,AhW,0x9f27c266c77d66737f88a6418e81,AiM,Aia,Aic,AmQ,Akb,0x301db24d248e3ee9c2b98185ba70,Ajc,0x47ff4ad43ca4db951dcbd3ae0a50]⟩,⟨[AgE,AA,Agm,AP,EH,As,FR,Tg,S0,AS,MD,K7,At,AgG,P6,AX,JR,Ke],[51,0x239519d571e49392ad6db201a8079,0x1260d521fbb9fec0fcde004b1ee49,0x32f820364fc288b795ca044f4a2e20,0x8f1d7e6b08959f9e725d689578290,0x198aace07401ed4e4b90ac286f72f,0x30a69143aaf95353dccd2a86557a0,0x8f856ae275561d0365fe57af429aa,0xcbe1e22a7a6170cb30c1e718b942e,0xcf9a5aebe4df3a2d1ec859278e052,Apw,-0x4ad4eac3b8e54d76e9c9efd6d9b46,0xe5d656e99d306441c67e1ab97c2d,0x394ebdf3c23f746a75955eea8473,0x2dbc653df693d7d3c5641f19294b0,0x71572f3e72d0731f809c8ffa87468,0x37dd4ae3834febade9b0e15b9b10,0x248d801b71358f348eef033312c852]⟩,⟨[AgE,Agm,An,As,Ok,Agb,Tg,S0,MD,Agd,K7,At,AgG,AK,P6,AX,JR,ES],[9,0x33e43bab3f3a56d59ccd2e01482b,0x810b4553008351bdb3082f3c8320,0x481e245ba1e752bef37a5e9049bd,0xce0cc197105c33bd890a95fcb550,0x6477d078c91bfb078f53d87d25bb,0x1a424476db5f367c879f939817120,0x489d74311fde3c49efeb3883d0580,0x13b783d7d3fe16f2163e6da7dc60,0x3f4418e2f4d75324701d49ecc9169,-0xd34a1e64dce1cbaa1ba3962266b2,0x288f3c839435b756e6caf5a84317,0xa1cf45831567df4ab56984780c9,0x8e3da389de7d4bf27da802765be00,0x14f2fc15513df86137a254825a260,0x71d06c45123ce23c112029c1e880,0x9dbc1ebe9ff0b790b1f36d3ee30,0x11c3365190de9c9155349adc3320]⟩,⟨[AgE,Agm,Az,As,Ok,Agb,Ah,S0,AS,GB,MD,Agd,K7,At,AgG,P6,JJ,JQ],[25,Ajv,0x5c28a6549f7b00da23e90eb7650c0,Ajw,AkN,Ajm,0x4cbf0717712c3b4a174d82bcb1a80,Alx,0x421820fbe013eb078709b165bf6d0,0x1cc7a2a8ca70963bc8bd1106c29f0,Ajt,0xd56fdd32af39c46919b6131f92879,-0x2c22d569b061619cf868a61074ca6,Aju,Ajx,0x3a312e025373402a7e184014c1860,0x17da33a2b404223cc74953e8a8c4,0xf75562fbe342b31d7b20aca24ce]⟩,⟨[AgE,Agm,Az,As,Ok,Agb,Ah,S0,AS,GB,MD,Agd,K7,At,AgG,P6,JJ,JR],[145,0x34407c155338f76ffc1cd3a866e43,0x1f79ab1f1ba2de1c0ba7d3fc69a100,0x489e59f19a2398a763641baa2dce5,0xcf7b11281ceb108b4bc55379213d0,0x652a6c96119df3e2476f1836e7c53,0x24840ca68d9d60fd4b603f0fb51a60,0x15fa271540bfc2a9a0a0193fbf480,0x16fe3691ebbd8f4c69dec93b731770,0xe4c1a1c52890e0eeeb10c11c959f0,0x13da9133fe5a8553c49edca3b1760,0x532af3b446d880ff309b2afa72eb31,-0x111613d2781c919f34d074282db972,0x28d75799d37616d5ba2c5e796e38f,0xa2eeeee2375509bb3a3a400e3751,0x15183a473e402da900e8ca6dec8d60,0xc1fe61c1f406fbad8c5d73e9f0f0,0x3dd558bef8d0acc75ec82b289338]⟩,⟨[AgE,Agm,An,As,FR,Agb,Ah,S0,AS,MD,Agd,K7,At,AgG,Ab,Hw,P6,JQ],[3,AiQ,0x8ac7f6fa4f9ddf56105462cd24a0,AiF,Ajb,AiY,Akf,Apz,0xd85861bbaa4f985265f8583f39a0,Ah6,AvW,AvX,AiP,AiR,-0x1638148663675ccf10144e7851520,0x7623be34c2e17ae081b86070a2a0,AiN,AmG]⟩,⟨[AgE,Agm,AP,An,As,FR,Agb,S0,AS,MD,Agd,K7,At,AgG,Ab,Hw,P6,JR],[3,AiQ,0x20276850055e748c8944725d4e40,Apz,AiF,Ajb,AiY,Apz,0x11a116e8b179e8f795ac8706ec2e0,Ah6,AvW,AvX,AiP,AiR,-0x1c561bd85a92338a47f597211eca0,0xb7dccb0430307207768878a02be0,AiN,AmG]⟩,⟨[AgE,Agm,Az,Ao,Af,As,Ok,Agb,Ah,AS,MD,Agd,K7,At,AgG,Ab,P6,JB,JJ],[1,Aib,0xb308c2a77fad633792e8c9b6900,AvY,AvY,Ah9,Ai7,Ah7,AoI,0x3d2359f30ee47260c2673019a128,AhW,0x29040432049beb92fdd045d0ebe1,-0xa5339112d5c4e97e3ce6ad63c6e,Aia,Aic,-0x153916cda5f6d5249463327a04520,Akb,Aiq,AhW]⟩,⟨[AgE,Aai,Agm,Az,As,AB,HM,Ok,Ai,Agb,S0,AS,GB,MD,YC,Agd,Ju,AgG],[525,Akv,Akw,0x61946f9538279ef91b08eec26ab220,Aku,AsV,Ao8,0x1804f138388d75fa90457885e1a8c0,0x2ddd431e67046e49ea93e1f9674fa0,Akg,Ao8,0x647708d6ad7b8c5bb63d2f3d1bb648,0xd31ba68193954b8197d5bfe126ec8,0x25adf8ae7cfbc6987ce8cba820750,0x22346d54629297ba1edacecbdda90,0x8f85fd5b3c36379846d88eebded12d,0x2050502c59aac334b5fe260d0e017a,Akx]⟩,⟨[AgE,Aai,Agm,Az,Ao,Af,As,AB,HM,Ok,Agb,S0,AS,GB,MD,YC,Agd,AgG,Jv],[175,AuO,AuP,0x1cb45f99df7781223576a76c059f68,AvZ,AvZ,AuR,0x6468f004037187d0d993416511b0,Av0,0xfa68642795a8f0a81da7880dc7030,AuN,Av0,0x22719f02dbf9466ac6f779c990b916,0x27cb0ac1972ecfa49639fea4c819c,0x7aaec294438255e251847169cd00,AuM,0x283273eead91557bc5da34a50e631f,AuS,0x95685f5d5561d9f42aac2f48ec601]⟩,⟨[AgE,Aai,Agm,EH,Ao,Af,As,AB,HM,FR,Ah,S0,AS,GB,MD,YC,Ag9,LC,Aha],[1575,Apt,Apu,Av1,Ang,Ang,Apq,Av2,Av3,Av4,Av5,Av6,Av7,Av8,Apr,Aps,-0x56730ab3e6098c828b58b40d43a419,-0x44ade782917a209a2afa50fd8ccad5,Apv]⟩,⟨[AgE,Aai,Agm,EH,Ao,Af,As,AB,HM,FR,Ah,S0,AS,GB,MD,YC,AgW,Oj,Aha],[1575,Apt,Apu,Av1,Ang,Ang,Apq,Av2,Av3,Av4,Av5,Av6,Av7,Av8,Apr,Aps,-0x3f8e68330ae0d6f9d25a990e14b5d2,Akg,Apv]⟩,⟨[AgE,Aai,Agm,Az,An,Ag,EH,Ao,Af,As,AB,FR,S0,GB,MD,YC,Jl,Jm,Aha],[225,AmC,AmD,0x2653faf0b4ee740ce24bdbd2767e18,0x74aaf0ebdda382880500ffb68ff748,0x5a6a878859a27ea65ca6c74d7371d0,0x1405fccf0909dd8c3766151f9bd348,Av9,Av9,AmE,Ath,Am6,-0x217026bedec5339538fcc58e0fa128,0x49e8c7f4e3a6db09d887d93f8ffac,0x16bc8e055b04ceb4e3afe033b9850,0x8122ffbe03835255f11ab228ed10,0x289e074c2efead80dc4574b63439c,AmB,AmF]⟩,⟨[Ahg,AA,Az,An,Ag,Bn,Af,Bb,YA,Be,IC,Ac,MD,YF,Ahk,Ac4,I6,Nh,Cp],[75,Anh,0x44c4c66e3bb154975d0b9aee53b5a5201f5f220,0x12892800607d27e830f2d2ab1fb3c1f49d9860,0x1b50f05ab64cfbdbb7e425d38e6695f097a03680,0x9875a599554d369e844e855987997a3c39ffa0,0x709d802e633d1d5ba58081eb547562af0eb6dc0,Axo,0x97019ad1e49dd6a96242b390fd84afa177c62a0,Axo,0x20d42c46ca18b8878bd616f7e693a5f8f936ff5c,-0x177e1f7a50853e5b6f13b15fa90dc8508d1c590,0x621a072b552c530078e86e4da7ebba25896b00,0x60a4ddf6f8b6efc890ce876708a6d6cdbd4ba0,Anj,0xc685c0f5367d1338c07b6a314452527078b27a4,Ani,Ank,0xc93a63c003cd4b40ecb53cd9023acc7164ebe30]⟩,⟨[Ahg,AA,AP,Ao,Af,Om,Bf,IC,Bk,MD,YE,Ahm,Ahk,Ac6,Z2,Cp,PV,Ahn,T8],[25,AkU,0x4ab383dac18066213e7b5bab00c639bc24a54c0,0x10d3ffd27e29966b959dbb241889ee07df91038,0x398af355265a3c02c4df8939bcd996ce25adf58,0x5b4c9c36fb0883fb931a38c415ff95367b8340,Axf,0x151b0e7a2874262eca9e6e3914ddb2d66080cfb4,0xc5c286d36d6b6dc8c9d04bb042899a7ed40ce8,0x32e0775953727e0f81f4bd68308f74899e3820,0xe09d507712e983381483f295fa166722404c0,AkV,AkW,0x6345c1402bf697e7b66cab13d968efcbc1d910f,AkX,0x6bba201f959ebbc6beee03e220c58788acb3360,0x71da5917b1391d39c8f923c980b9a785ca543a0,AjJ,0x61a71209998d8786bac1cdc1c20162401ca1300]⟩]
theorem AC7:WidePrice73.allOkay73 18 AC6=true:=by decide +kernel
@[reducible] def AC8:_L:=[⟨[Ahg,AP,An,Af,Ai,Be,J7,Ah,Ac,MD,YF,Ahm,Ahk,Ac6,Z2,Cp,I1,L1,Vj],[50,0x2d09c9cb96328078d118919ff44cb87f56d02fa,0x171bceb82cb8ac2fd04651ad551d786f25af7386,0x516de70550614b2e5e839c2b489f518c8c39e40,0x16d3270dbec220fee4c68e31057fe54d9ee0d00,0x28926fbc7ae4ade9e2061ddafa1e88dd59660c0,Axq,0xd2ae1aefe94049422d0f70c7e0145830c7adc00,0x6bd0f234455b760276e992aa4a0775ff4ea6de0,0x245a3f406e1cc4c95df931474681c24f8b7e40,Axx,Axr,Axs,Axt,Axu,Axv,0x5756a6aa739c5a9846fb4eeaebe0c41e257fb46,0x1726f1591711cdebe42e41abe3031f29f062d4c0,Axp]⟩,⟨[Af8,Az,Bn,Af,AB,PG,Ok,Iu,Agb,AaQ,Ac,AF,MD,YC,Abx,AhE,JH,Jm],[2925,0x5356aa74ab0dff9e3dd2da42796460e8eae2900,0x151e977ecab08057e5ce0d2994bdb166421cdca0,0x1272a84b5c3ed96802f652a9a218b85ed3cfd380,0x199794007816288d8d006028fb1b775beb82bc0,AzB,0x25e2f7ff25f24a7caa403509ddfcdd35d31d6400,AzB,0xd6e11be78b11a8d85aa05e450a4cd1d163205e6,0x4f6eb390f5686e4f4e4ac67d778fb045d422c0,-0x583c55822bb5a2a5ada8162fdaeac7811621f4c,0x29b3e04fb3280bf2909a4a88d6ce9397315c4540,0x10145bc710de532d80c7b0416d83571692a7730,0x1867f9e4953b6a0eeae6b51f1403115270a1cd0,0x4aa18e05a0dabfb3bd865fceed14f12ec0a4de4,0x157ce930c11b5daf3c433ca08107ae94f050097,0xb6121bf96663941fead68ef1723b5a1772350d7,0xabe7498608daed79e219e504083d74a782804b8]⟩,⟨[Age,AA,Az,Au,Ao,Af,AB,Be,AaT,DM,Ah,Bk,Ar,E5,MD,YF,Fk,AhM,OO],[18225,Arg,Arh,Ari,Ala,Ala,Arj,Ark,Arl,Arm,Arn,Aro,Arp,Arq,Arr,Ars,AnX,Art,AnX]⟩,⟨[Age,AA,Az,Au,Ao,Af,AB,Be,AaT,DM,Ah,Bk,MD,YF,AbB,Fl,I8,DO,OO],[18225,Arg,Arh,Ari,Ala,Ala,Arj,Ark,Arl,Arm,Arn,Aro,Arr,Ars,Arq,0x68ef881ba565aa0ebd075ea10fd34d10432244a,Arp,Art,AnX]⟩,⟨[Age,AA,Az,Au,Ao,Af,AB,Be,AaT,DM,Ah,Bk,MD,YF,PN,AbB,Fm,OX,OO],[18225,Arg,Arh,Ari,Ala,Ala,Arj,Ark,Arl,Arm,Arn,Aro,Arr,Ars,Arp,Arq,0x3c8f3602a11b96924dd5055f22424571778fd32,Art,AnX]⟩,⟨[Age,Az,An,Ag,Au,AH,AB,Be,D2,AaT,Bk,MD,YF,PN,AbB,DR,AhO,OO],[1875,0x525880bdbd52a023b7998cb646c45d5bf8e4b20,0x8edc0232e25306a85dacbdebfff9d267de5da11,0x7258fdf50525d7812d3bd7e288cf2cae4d8f1fc,0x18afd8f0ef10605cf26e351bb53132e38422ca0,0x7da01fd82a10c8bc22cc52987e0b9093fc0adc,0x2d9ba6f22c35182afe7d114afe93f979f7aeed,0x1b8f69d8befa6d3504a1dae341239e5729a5024,0x17755acbf97d9c2fecd96f483c66dcde110c169,0x725110aa2634a473100544a63352375ab871,0xff8b2d69a3133dd23d5e1df8d45005fb71de08,0x2e84dbadc4c0795182d0f3147a9645099c45e8,0x6dbe7665e73cc6d4dc2e047697ab166b9258,0x490c1dca5d728fbf227f20183e5d5972f47f48,0x1bd16198fee9e5c983b07637516bfa3242e69a,0x3fedc236cbfd3006956271751ea12f93330b229,0x159fe8c0abf6268ca469bb88db81fd0de65843,0xd0fd0b26b82b3647dc403ffbd95344eab71f31]⟩]
theorem AC9:WidePrice73.allOkay73 18 AC8=true:=by decide +kernel
@[reducible] def ADa:_L:=[⟨[AgE,AA,AP,An,EH,Ao,Af,As,AB,FR,Af6,Ah,Bk,At,MD,YC,AgH,AgI,AgJ,ZK],[75,Akq,0x95b1933c05f45676d0f96f54f62e0,AlO,0x74a55ef95fa032427787e2f552440,Apo,Apo,AjI,AjC,Akp,0x83cb425cf35fdc900a45d7d5a2714,0x130d64847332784b4f788c837b8d20,0x2c5877f955641d05e851825956634,0x11a9444ee9332c539df03ed098ee,AjD,AiN,0x14055b3f9948c762b3aab15a99627,AjP,AjQ,0x2f0c3a5374e1d49ca000395099a38]⟩,⟨[AgE,AA,AP,Av,EH,Ao,Af,As,HM,Ai,Af6,Ah,Ac,MD,YC,AgH,AgI,AgK,AgJ,Pt],[75,Akq,Au2,Apm,AjC,Am5,Am5,AjI,AjC,Am6,Au3,Au4,App,AjD,AiN,AjY,AjP,0x6cac9e7dccd112a83b76d7245ceea,AjQ,Au9]⟩,⟨[AgE,AA,AP,EH,Ao,Af,As,AB,HM,FR,Af6,Ah,Bk,MD,YC,AgI,AgL,Yr,AgM,ZK],[4425,AlL,AmX,AmY,Am7,Am7,AlN,Am0,AlO,Am1,Apj,Am2,Ava,AlP,AlQ,AlM,0x49d3c07a853c5f3bf6856dfe159afd,AmW,AlR,Avb]⟩,⟨[AgE,AA,EH,Ao,Af,As,AB,HM,Ai,Af6,Ah,Ac,AF,MD,YC,AgI,AgL,Yr,AgM,Pt],[7575,0x14a509667c7dda8fddae4aa18c9b725,Am8,Am9,Am9,Avc,Avd,Am8,Ave,0x57b89c233caae29548c7a90c5e766e4,Avf,Avg,Apk,Avh,Avi,Avj,0x23644ac028c053afd930f54ed07947b,Avk,Avl,Avm]⟩,⟨[AgE,AA,Az,An,Ag,EH,AH,As,AB,FR,Af6,Bk,MD,YC,AgH,AgI,Yr,AgN,ZK],[150,Avn,0x136496a165a665c7c4d1eb1c585480,0x7b58de7813a2dd04e75a115b8792c4,0x66ace3706dabc6354463fcec7d5290,0xa2d9e6f62bad4cef234c9ec1b504c,Apo,Avo,Avp,Avq,0x7ab4d6c0bf9989f47d05615965dc0,0x4135fd9e7997322f3761f7a5079ac,Avr,Avs,0x166e80c00dacc8dff46498eaf6e41,Avt,0x13d15e49020b2b6fe6aed1a44efe9,Avu,0x4c7c3ee7c4dee353cd0fa8d6f7663]⟩,⟨[AgE,AA,Ao,Af,As,AB,HM,Ai,FR,Af6,Ah,Ac,MD,YC,AgH,AgI,AgO,AgN,Pt,AK],[1575,0x44ade782917a209a2afa50fd8ccad5,Avv,Avv,Apq,0x87bc1992db9c5f507c713cb978c20,Avw,0x10ab95c1673cb4b8dc113ad910796e0,Avw,0x1f6505f62319aa1c56d7d3c7c98ad24,0xd09edf260784186c0809bdd3c790c0,-0x3042913598ef9bf4ae2ad26f96f7b8,Apr,Aps,Apt,Apu,0x8ea290051cd2687cce0bfa5fb9f932,Apv,0xcdd57f2d1f5c022d3c00fac0a02b50,0x10713f77ae2e0fd595a9f53d107d420]⟩,⟨[AgE,AA,AP,An,Ao,Af,As,AB,FR,Af6,Ah,Ac,MD,AgH,AgI,AgO,AgN,Pt,Hw,P6],[3,AiY,0x10064c5be28f48b586a709da91060,0x166b06a2bef6dcd764a3f6dd53b60,Ah5,Ah5,AiF,Ah6,Ajb,0xf4f0171ae9dd3316a39746f12cb4,0x163af770cfe340519cacc5baad4a0,AkO,Ah6,AiP,AiQ,0x458d323c0833e2fb07564c403b7a,AiR,0x645e5a4ba403e7b4888902ce1490,Ajb,AiN]⟩,⟨[AgE,AA,AP,An,EH,A3,As,HM,FR,Ah,Bk,AF,MD,YC,AgH,AgI,AgP,AgQ,ZK],[150,Avn,0x3ba78aae502a98109531031919b6b8,0x31a3f68b3a1a1a39ac0e79d848e3cc,0x7a094f969e093531114af5a3dcfac,0x279e98e9a691a071d5d1d4187be8b0,Avo,Avp,Avq,0x5054be8fc2f388ac1ccafeae5fb978,0x9669719815d7470b5cbb47acc10d4,0x85a3f121d41c290f21551e179e3c,Avr,Avs,0x717e5e7f5b997a164c3ecbfca289,Avt,0x2327f92119fe5cae764f7dcf7bba1,Avu,0x3d25a40facebb2153d6efcabcaaab]⟩,⟨[AgE,AP,EH,Ao,Af,As,AB,HM,FR,Agb,Ah,Bk,At,MD,YC,AgH,AgI,I6,AgR,ZK],[4425,AmX,AmY,Am7,Am7,AlN,Am0,AlO,Am1,AlL,Am2,Ava,0x2aea8ff8f297b05d14de53676542ec,AlP,AlQ,0x22fb333fc2637a16270d7910c396eb,AlM,0x2a6f24c19665ae51caad19401772317,AlR,Avb]⟩,⟨[AgE,EH,Ao,Af,As,AB,HM,Ai,Ah,Ac,AF,MD,YC,AgH,AgI,I6,AgR,Pt,LC,AgS],[7575,Am8,Am9,Am9,Avc,Avd,Am8,Ave,Avf,Avg,Apk,Avh,Avi,Avk,Avj,0x10c2cedd36feee90798d9fdbebdbff9,Avl,Avm,-0x14a509667c7dda8fddae4aa18c9b725,0x16e6b5ab208a73a52b3a14f47fcd784]⟩,⟨[AgE,An,Ao,Af,As,AB,FR,Ah,Ac,AF,MD,AgI,AgR,AgW,Oj,Jp,ZR,Hw,P6,AE],[3,AvF,Ah5,Ah5,AiF,Ah6,Ajb,Akf,AkO,0x803262df147a45ac35384ed48830,Ah6,AiQ,AiR,AvA,Ah7,AiP,AiF,Ajb,AiN,0x488a51b8338d89bcdbd9b6c7a0f0]⟩,⟨[AgE,Az,Ao,Af,As,AB,HM,Ai,FR,Agb,AaQ,Ac,AF,MD,YC,AgH,AgI,AgR,Pt,Jm],[93525,0x2f773b09679ef8fb71afa08efecd7488,AvG,AvG,0xb6f6f89db95baf9dbd6b39b3c568cf9,0x22de6765530c1ec536b9c53f3131718,AvH,0x437fc134b979983bcbe71d881da17dc8,AvH,0x2ff3475040af853ceb0a7434605cac4,0x3ce773f36ae3b3ad38191e5f610d00,-0xb31b9f7d03057452f10e29f1f418e28,0x323d60e3508c94230b8a3c72cda64758,0x214355e1cc2235dc9f8e4314a99ac90,0x10c259f633b7dc0f6ed5fed3c483850,0x66e68fb691c887887e11ca07f2b574b,0x83a678a1baae876d2634a1474b3cecf,0x19a83ffdff5694184b9b4c363d15f15,0x11ddd88544b2437263b7d03bbb81e444,0xcef09c45d9b3723c32f073cdf59725b]⟩]
theorem ADb:WidePrice73.allOkay73 19 ADa=true:=by decide +kernel
@[reducible] def ADc:_L:=[⟨[AgE,Az,Ao,Af,As,AB,HM,AbC,Ay,FR,MG,Ac,AF,YC,AgY,AgZ,AgW,Oj,Jp,Ag0,Ot],[309,0x298a88a6243f0d2c58e5f3a2431580,AvB,AvB,AvC,0x10d76b485a6908eec85552ff61920,AvD,AvE,0x2f15922d66e8c5761bc91486daed40,AvD,AvE,-0x977d9328004193bb4f17bb1717d28,0x433c5485c42dc95f274569ada4fe00,0x2a4f203f21913be77a65f5f8338e0,0x6f59c00a2257da550b22f2b81586f,0x15b376fd3f34439d04ff26c419af5,-0x672b1eadc080410a0e162ad585ee6,ArC,0x5708b1da58b34415249384790ff6b,AvC,0x30c9f0c0d34fa6397de9666efe1810]⟩]
theorem ADd:WidePrice73.allOkay73 20 ADc=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.Pay73J0
open ProximityPrize.SubmissionBinaryLower.Pay73J0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10 → q10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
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
theorem A32Case73x300cAllb4m0u0:Rules53 .a 32 ⟨714409930403648,714409930403648,-1301995009454720,241962165294188,409035339433172,-650997504727360,-21449742927508,0,175427333388497,1301995009454720,14548323296192,35848894991328,-383120178704458,86946883270548,32870232494305,11424013516956,14491147211758⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have d:=h.q.hX
  have u0:=h.q.he.1
  have u1:=h.pay.pole.1
  have u3:=h.q.hv.2
  have u4:=h.q.hr
  have u5:=h.limit
  have u7:=h.pay.pos
  have u8:=h.q.hi
  have u9:=h.q.hv.1
  have v2:=h.q.he.2
  have v4:=h.pay.floor
  have v7:=h.q.ha
  have v9:=hz.hv
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,m0,j1⟩|⟨m,n,m0,j1,m1⟩|⟨m,n⟩|⟨m,n,m0⟩|⟨m,n⟩|⟨m,n,m0⟩|⟨m,n,m0⟩|⟨m,n⟩
  ·exact q15 ACn 0 J t u8 h.cz u7 u1 un ezr erz m n m0 j1
  ·exact q15 ACn 1 J t u8 u7 u1 un ezr erz m n m0 j1 m1
  ·rcases h.noGPay with o|⟨o,p0⟩|o
   ·rcases h.zeros60 with ⟨l,g0⟩|⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩
    ·rcases h.cash67 with j|⟨j,h0⟩;exact w16 ACF 1 J t x d u3 h.cz re ut rb erz az hz.hw m n g0 j;exact w17 ACT 20 J t x d h.cz u5 u7 v4 h.oddLimit re av yn erz az m n h0
    ·exact w16 ACF 23 J t x d u0 v7 h.cz u5 ut rb ez m n o l g0
    ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 l j;exact w16 ACF 24 J t x d u0 v7 h.cz u5 ut ez m n o l f0 j;exact q16 ACp 5 J t x d u0 u9 u4 h.cz u1 ezr erz m n f0 j;exact q16 ACp 0 J t x d u0 u9 u3 h.cz u5 ut ezr erz m n l j;exact q16 ACp 6 J t x d u0 u4 h.cz u5 u1 un ez ezr erz m n h0;exact q16 ACp 7 J t x d u0 u9 u3 u4 h.cz ut erz m n l f0 j;exact w16 ACF 2 J t x d u0 u3 u4 h.cz u5 u1 ezr erz m n o j;exact w16 ACF 3 J t x d u0 u3 u4 h.cz u5 ut erz m n o l j
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.zero66 with s|s|s|s;exact q1 Afw 1 l s;exact w16 ACF 5 J t x d v2 u9 u3 h.cz u5 u7 ut m n o l s;rcases h.alignedZero73 l g0 with ⟨y,alignedPay⟩|⟨⟨y,i0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with e0|e0;exact w16 ACF 25 J t x d u0 h.cz u1 re ezr erz m n o f0 y e0;exact q16 ACp 8 J t x d u0 u9 u3 h.cz u5 re ut erz m n l e0;rcases alignedPay with e0|⟨e0,a1⟩;exact w16 ACF 6 J t x d u0 u4 h.cz u1 un ezr erz m n o f0 e0;exact q16 ACp 1 J t x d u0 h.cz u5 u1 un ezr erz m n j e0 a1;exact w16 ACF 26 J t x d u0 u3 u4 h.cz u1 ezr erz m n o f0 y;rcases alignedPay with e0|e0;exact w16 ACF 6 J t x d u0 u4 h.cz u1 un ezr erz m n o f0 e0;exact w16 ACF 7 J t x d u0 u8 u3 u4 h.cz u5 u1 ezr erz m n e0;rcases alignedPay with e0|e0;exact q16 ACp 9 J t x d u0 u4 h.cz u1 un ezr erz m n f0 y e0;exact w16 ACF 27 J t x d u0 u9 u3 u4 h.cz u5 ut ezr erz m n e0;exact w16 ACF 28 J t x d u3 h.cz u7 u1 un ezr erz m n o f0 s
     ·obtain ⟨ve,vr,vw,_⟩:=v9 j
      exact w16 ACF 29 J t x d u0 h.q.hs h.cz u1 ez ezr erz m n o f0 j
    ·exact q16 ACp 2 J t x d u3 h.cz ut ezr erz m n l n0 f0
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.alignedZero73 l g0 with ⟨s,alignedPay⟩|⟨⟨s,o0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with y|y;exact q16 ACp 10 J t x d u0 u3 u4 h.cz u1 un ezr m n o f0 y;exact q16 ACp 0 J t x d u0 u9 u3 h.cz u5 ut ezr erz m n l y;rcases alignedPay with y|⟨y,i0⟩;exact w16 ACF 30 J t x d u0 u4 h.cz u1 un ezr m n o f0 o0 y;exact q16 ACp 1 J t x d u0 h.cz u5 u1 un ezr erz m n j y i0;exact w16 ACF 31 J t x d u0 u9 u3 u4 h.cz u1 ezr erz m n f0 s;rcases alignedPay with y|y;exact w16 ACH 0 J t x d u0 u4 h.cz u1 un ezr m n o f0 s y;exact w16 ACF 2 J t x d u0 u3 u4 h.cz u5 u1 ezr erz m n o y;rcases alignedPay with y|y;exact w16 ACF 8 J t x d u0 u3 u4 h.cz u1 ezr erz m n f0 s y;exact w16 ACF 3 J t x d u0 u3 u4 h.cz u5 ut erz m n o l y
     ·obtain ⟨ve,vr,vw,_⟩:=v9 j
      exact q16 ACp 11 J t x d u0 u3 u4 h.cz u1 un ezr m n o f0 h0
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.zero66 with s|s|s|s;exact q1 Afw 1 l s;exact w16 ACF 5 J t x d v2 u9 u3 h.cz u5 u7 ut m n o l s;rcases h.alignedZero73 l g0 with ⟨y,alignedPay⟩|⟨⟨y,i0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with e0|e0;exact w16 ACH 1 J t x d u0 u4 h.cz u1 ezr erz m n o f0 y e0;exact q16 ACp 0 J t x d u0 u9 u3 h.cz u5 ut ezr erz m n l e0;rcases alignedPay with e0|⟨e0,a1⟩;exact w16 ACH 2 J t x d u3 u4 h.cz u1 re ezr erz m n o f0 e0;exact q16 ACp 1 J t x d u0 h.cz u5 u1 un ezr erz m n j e0 a1;exact w16 ACH 3 J t x d u0 u3 u4 h.cz ut ezr erz m n l f0 y;rcases alignedPay with e0|e0;exact w16 ACH 4 J t x d u3 u4 h.cz u1 ezr erz m n o f0 y e0;exact w16 ACF 2 J t x d u0 u3 u4 h.cz u5 u1 ezr erz m n o e0;rcases alignedPay with e0|e0;exact w16 ACF 9 J t x d u0 u3 u4 h.cz u1 ezr erz m n f0 y e0;exact w16 ACF 3 J t x d u0 u3 u4 h.cz u5 ut erz m n o l e0;exact w16 ACH 5 J t x d u3 h.cz u1 rb ez ezr erz m n o f0 s
     ·obtain ⟨ve,vr,vw,_⟩:=v9 j
      exact w16 ACH 6 J t x d u0 h.b0 h.so h.cz u1 ez ezr erz m n o f0 j
   ·rcases h.cash67 with l|⟨l,g0⟩;exact w16 ACF 1 J t x d u3 h.cz re ut rb erz az hz.hw m n p0 l;exact w17 ACT 21 J t x d u0 h.cz u5 u7 v4 h.oddLimit ur yn erz az m n g0
   ·rcases h.zeros60 with ⟨l,g0⟩|⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩
    ·rcases h.cash67 with j|⟨j,h0⟩;exact w16 ACF 1 J t x d u3 h.cz re ut rb erz az hz.hw m n g0 j;exact w17 ACT 22 J t x d h.b0 h.so h.cz u5 u7 h.oddLimit ur yn erz az m n o h0
    ·exact w16 ACH 7 J t x d v2 u3 h.cz u5 u1 un ezr erz m n o g0
    ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 l j;exact w16 ACH 8 J t x d u0 u8 h.cz u5 ut ez ezr m n o f0 j;exact q16 ACp 12 J t x d u0 u9 u4 h.cz ut ezr erz m n f0 j;exact q16 ACp 0 J t x d u0 u9 u3 h.cz u5 ut ezr erz m n l j;exact w16 ACF 4 J t x d u0 u3 h.cz u5 u1 un ezr erz m n j h0;exact q16 ACp 13 J t x d u0 u3 h.cz ut ezr erz m n l n0 j;exact w16 ACH 9 J t x d u0 u3 u4 h.cz u5 u1 ezr erz m n f0 j;exact w16 ACH 10 J t x d u0 u3 u4 h.cz u5 ut ezr erz hz.hw m n j
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.zero66 with s|s|s|s;exact q1 Afw 1 l s;exact w16 ACH 11 J t x d v2 u8 u3 h.cz u5 u1 rb ezr m n o s;rcases h.alignedZero73 l g0 with ⟨y,alignedPay⟩|⟨⟨y,i0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with e0|e0;exact q16 ACp 3 J t x d u0 u9 h.cz u1 un ezr erz m n y e0;exact q16 ACp 0 J t x d u0 u9 u3 h.cz u5 ut ezr erz m n l e0;rcases alignedPay with e0|⟨e0,a1⟩;exact q16 ACp 4 J t x d u0 h.cz u1 re un ezr erz m n i0 e0;exact w16 ACF 4 J t x d u0 u3 h.cz u5 u1 un ezr erz m n e0 a1;exact w16 ACH 12 J t x d u0 u3 u4 h.cz u1 av ezr erz m n f0 y;rcases alignedPay with e0|e0;exact w16 ACH 13 J t x d u0 u4 h.cz u1 un ezr erz m n f0 y e0;exact w16 ACF 7 J t x d u0 u8 u3 u4 h.cz u5 u1 ezr erz m n e0;rcases alignedPay with e0|e0;exact w16 ACH 14 J t x d u0 u3 u4 h.cz u1 ezr erz m n f0 y e0;exact w16 ACH 15 J t x d u0 u3 u4 h.cz u5 u1 ezr erz m n f0 e0;rcases h.zero67 with y|y|y|⟨y,i0⟩|y|y|y;exact q1 Afw 1 l y;exact w16 ACH 16 J t x d v2 u8 u3 h.cz u1 rb ezr m n o s y;exact w16 ACH 17 J t x d u8 v7 h.cz ut erz m n l f0 j s y;exact q16 ACp 14 J t x d u0 h.cz u1 un ezr erz m n s i0;exact w16 ACH 18 J t x d v7 h.cz ut av ez erz m n f0 j s y;exact w16 ACH 19 J t x d u0 u3 h.cz u1 un ezr erz m n f0 s y;exact w16 ACH 20 J t x d u0 u3 v7 h.cz u1 ezr erz m n f0 s y
     ·obtain ⟨ve,vr,vw,_⟩:=v9 j
      exact q16 ACp 15 J t x d u8 u3 h.cz u1 ezr erz m n f0 h0 ve vr
    ·exact q16 ACp 2 J t x d u3 h.cz ut ezr erz m n l n0 f0
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.alignedZero73 l g0 with ⟨s,alignedPay⟩|⟨⟨s,o0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with y|y;exact q16 ACp 3 J t x d u0 u9 h.cz u1 un ezr erz m n s y;exact q16 ACp 0 J t x d u0 u9 u3 h.cz u5 ut ezr erz m n l y;rcases alignedPay with y|⟨y,i0⟩;exact q16 ACp 4 J t x d u0 h.cz u1 re un ezr erz m n o0 y;exact w16 ACF 4 J t x d u0 u3 h.cz u5 u1 un ezr erz m n y i0;exact w16 ACH 21 J t x d u0 u3 u4 h.cz u1 ut ezr erz m n f0 s;rcases alignedPay with y|y;exact w16 ACH 22 J t x d u0 u4 h.cz u1 un ezr erz m n f0 s y;exact w16 ACH 23 J t x d u0 u9 u3 h.cz u5 u1 un ezr erz m n y;rcases alignedPay with y|y;exact w16 ACF 8 J t x d u0 u3 u4 h.cz u1 ezr erz m n f0 s y;exact w16 ACH 24 J t x d u0 u3 u4 h.cz u5 u1 ezr erz m n f0 y
     ·obtain ⟨ve,vr,vw,_⟩:=v9 j
      exact w16 ACH 25 J t x d u8 u3 h.cz u1 ezr m n o f0 h0 ve vr
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.alignedZero73 l g0 with ⟨s,alignedPay⟩|⟨⟨s,o0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with y|y;exact q16 ACp 16 J t x d u0 u9 u4 h.cz u1 ezr erz m n s y;exact q16 ACp 17 J t x d u0 u9 h.cz u5 ut ez ezr erz m n l y;rcases alignedPay with y|⟨y,i0⟩;exact q16 ACp 18 J t x d u0 u4 h.cz u1 un ezr erz m n o0 y;exact q16 ACp 19 J t x d u0 u3 u4 h.cz u5 u1 un ezr erz m n i0;exact w16 ACH 26 J t x d u0 u3 u4 h.cz u7 ut ezr erz m n f0 s;rcases alignedPay with y|y;exact w16 ACH 27 J t x d u0 u4 h.cz u1 un ezr erz m n f0 s y;exact w16 ACH 28 J t x d u3 h.cz u5 u1 re ezr erz hz.hw m n j y;rcases alignedPay with y|y;exact w16 ACF 9 J t x d u0 u3 u4 h.cz u1 ezr erz m n f0 s y;exact w16 ACH 29 J t x d u0 u9 u3 u4 h.cz u5 u1 ezr erz m n y
     ·obtain ⟨ve,vr,vw,_⟩:=v9 j
      exact w16 ACH 30 J t x d u8 u3 h.cz u1 ezr m n o f0 h0 ve vr
  ·exact w17 ACT 23 J t x d u3 v7 u7 v4 h.oddLimit re yn rb ezr erz m n m0
  ·exact w16 ACH 31 J t x d u3 u4 v7 h.cz u7 v4 re rb ezr erz m n
  ·rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩
   ·rcases h.fix with l|⟨l,g0,n0⟩;rcases splitGap53 h.q.hp (by decide) (3) with j|j;exact w16 ACJ 0 J t x v2 h.cz u7 v4 ut av uk ez kwz m n m0 j;rcases h.zeros60 with ⟨s,o0⟩|⟨s,o0⟩|⟨s,o0,v0,b1⟩|⟨s,o0,v0,b1⟩|⟨s,o0,v0,b1⟩|⟨s,o0,v0,b1⟩|⟨s,o0,v0,b1⟩;exact q1 Afw 1 l s;rcases splitGap53 (remAeps73 a) (by decide) (0) with y|y;rcases step53 r (8) with e0|e0;exact q15 ACn 2 J t x u8 h.b0 h.so h.cz u7 ut m n m0 o l j e0;exact w17 ACT 24 J t x u8 h.cz u7 ut ay ez m n m0 o l o0 y e0;rcases step53 k (0) with e0|e0;rcases step53 r (8) with j0|j0;exact w15 ACt 20 J t x h.b0 h.so h.cz u7 ut m n m0 o l j e0 j0;exact w15 ACt 21 J t x u9 h.b0 h.so h.cz u7 ut ez m n m0 l e0 j0;exact q15 ACn 3 J t x v2 u8 h.cz u7 ut m n m0 o l j e0;exact w16 ACJ 1 J t x u0 u8 h.q.hK h.cz u1 v4 um ez m n m0 o0 v0;exact w16 ACJ 2 J t x v2 u8 u3 h.q.hK h.cz u7 ut m n m0 l o0 v0;exact w16 ACJ 3 J t x v2 h.b0 h.so h.cz u1 v4 uv rb ez m n m0 o0 v0;exact w16 ACJ 4 J t x v2 h.b0 h.so h.cz v4 av rb ez m n m0 o0 v0 b1;exact w16 ACJ 5 J t x v2 h.b0 h.so h.cz ut av rb ez m n m0 o0 v0 b1;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases splitGap53 h.q.hp (by decide) (3) with s|s;exact w16 ACJ 6 J t x v2 h.cz u7 av uk ez kwz m n m0 l n0 s;rcases splitGap53 h.modT (by decide) (0) with y|y;exact q2 Afy 2 l j y;rcases step53 k (0) with e0|e0;exact q15 ACn 4 J t x h.b0 h.so h.cz u7 ez m n m0 o j s y e0;exact q15 ACn 5 J t x v2 u8 h.cz u7 m n m0 o j s y e0;rcases h.cash67 with s|⟨s,o0⟩;exact q1 Afw 0 l s;rcases splitGap53 h.q.hp (by decide) (3) with y|y;exact w16 ACJ 7 J t x v2 h.cz u7 uk ez kwz m n m0 j r0 o0 y;rcases step53 T (10) with e0|e0;exact q16 ACp 20 J t x u8 h.cz uk ez m n m0 o j r0 o0 y e0;exact q15 ACn 6 J t x v2 u8 h.cz u7 uv uk m n m0 o y e0
   ·obtain ⟨ve,vr,vw,_⟩:=v9 o
    rcases h.neg hz with l|⟨l,g0⟩;exact w16 ACJ 8 J t x h.b0 h.so h.cz u7 u1 av ez m n m0 p0 s0 ve l;rcases splitGap53 h.q.hp (by decide) (4) with j|j;exact q5 ACd 0 m o ve g0 j;exact w16 ACJ 9 J t x u8 u3 h.cz u7 ut av m n m0 p0 l j
  ·exact q15 ACn 7 J t x d u0 u8 h.b0 h.so u7 um ut ez kwz m n m0
  ·exact q15 ACn 8 J t x d u0 u8 h.q.hK h.cz u7 ut uv ez kwz m n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hX
  have n:=h.pay.floor
  have s:=h.q.he.1
  have t:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨l,j⟩|⟨l,j,m0⟩|⟨l,j,m0⟩|⟨l,j⟩;rcases hf with o|o;exact w17 ACT 25 J h.q.hc h.q.hL m s h.q.hi h.q.hv.2 h.q.hK h.q.hs h.cz n um ut av hg j o;exact w17 ACT 26 J h.q.hc h.q.hL m s h.q.ha h.b0 h.so h.cz h.pay.pos t n av hg ie l j o;rcases hf with o|o;exact w17 ACT 27 J h.q.hc h.q.hL m h.q.hs h.b0 h.so h.cz t n uv av hg ie lf l m0 o;exact w17 ACT 28 J h.q.hc h.q.hL m s h.q.ha h.b0 h.so h.cz h.pay.pos n ut av hg ie j m0 o;exact w16 ACJ 10 J m s h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie gr her l j m0;exact w17 ACT 29 J h.q.hL m h.q.he.2 h.q.hi h.cz t n uv av cm ie gr her hw l j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.1
  have n:=h.q.hi
  have s:=h.pay.pos
  have d:=h.q.hc
  have u0:=h.q.hv.2
  have u1:=h.pay.pole.1
  have u2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with o|o;exact w18 AC5 0 J d m n u0 h.q.ha h.b0 h.so h.cz s u1 av hg hs hL hX wax0 wax1 o;exact w18 AC5 1 J d m n u0 h.q.hK h.q.hs h.cz u2 um ut av hg hX lmu wax0 wax1 o;rcases nu with o|o;exact w18 AC5 2 J d m h.q.ha h.b0 h.so h.cz s u2 ut av hg ie hs xmu wax0 wax1 wax3 o;exact w17 ACT 30 J d m n h.b0 h.so h.cz s u1 uv hg ie hk xmu wax0 wax1 wax3 o;rcases nu with o|o;exact w18 AC5 3 J d h.q.he.2 n h.q.ha h.q.hK h.cz s u1 av hg ie hs lmu xmu wax0 wax3 o;exact w18 AC5 4 J d m h.b0 h.so h.cz s u2 ut uv av hg ie hk lmu xmu wax0 wax3 o;exact w16 ACJ 11 J n h.q.hs h.b0 h.so h.cz s ut ur cm ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o;exact w18 AC5 5 J d m n u0 h.q.ha h.q.hs h.cz s u1 av hs hL lmu xmu g0x0 y o;rcases h.bucket hg with l|⟨l,x⟩|⟨l,x⟩|⟨l,x⟩;exact q1 ACb 0 g0x0 l;exact w18 AC5 6 J m n u0 h.q.hK h.q.hs h.b0 h.so h.cz h.limit s u1 av lmu xmu g0x0 y o x;rcases nearDiv53 nuq with j|⟨j,h0⟩;exact w18 AC5 7 J m n u0 h.q.hs h.cz u2 um ut av hk lmu xmu y o l x j;exact w17 ACT 31 J m n h.b0 h.so h.cz s ut ur ie hk rv xmu y l x j h0;exact w18 AC5 8 J m n u0 h.q.hK h.b0 h.so h.cz h.limit u1 u2 av cm rb lmu xmu y o x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.pay.pos
  have t:=h.q.hX
  have x:=h.q.ha
  have d:=h.q.hL
  have u0:=h.q.he.1
  have u2:=h.q.hi
  have u3:=h.pay.floor
  have u5:=high.w2
  have u6:=h.q.hc
  have u8:=h.pay.pole.1
  have u9:=h.q.hv.1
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
   ·exact w17 ACV 0 J u6 x h.q.hs h.b0 h.so h.cz n ut av hg ie hw m wax0 wax1 wax2 wax3
   ·exact w17 ACV 1 J u6 d u0 h.b0 h.so h.cz n ut av hg ie la hw m wax0 wax1 wax2
   ·exact w17 ACV 2 J u6 t u0 x h.b0 h.so h.cz n u8 av hg ie hw m wax0 wax1 wax2
   ·exact w17 ACV 3 J u6 d t u0 x h.b0 h.so h.cz n u8 u3 av hg ie m wax0 wax1
   ·exact w17 ACV 4 J u6 u0 x h.b0 h.so h.cz n u8 u3 av hg ie m wax0 wax1 wax2 wax3
   ·rcases step53 r (22) with o|o;rcases splitGap53 h.q.hp (by decide) (10) with l|l;exact q9 ACj 0 h.q.he.2 u9 x h.b0 hg ie la m wax0 l;exact q9 AfO 0 u9 x h.b0 h.so hg ie m wax0 o l;rcases h.vCases with l|⟨l,g0,n0,f0,c1,i1⟩;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases splitGap53 h.q.hp (by decide) (11) with s|s;exact w16 ACJ 12 J d u2 h.b0 h.so h.cz n ut cm g0x0 wax0 wax1 wax2 o l j s;rcases step53 k (21) with a0|a0;exact w17 ACV 5 J d u9 x h.b0 h.so h.cz n ut cm ie m wax0 wax1 wax2 j s a0;exact w16 ACJ 13 J d u2 h.cz n ut cm ie g0x0 wax0 wax1 wax2 l j s a0;rcases step53 k (21) with s|s;rcases step53 e (0) with a0|a0;exact q10 ACl 0 u9 h.b0 h.so av hg ie m wax0 j s a0;exact w17 ACV 6 J u6 d h.q.hv.2 h.b0 h.so h.cz n av hg m wax0 wax1 wax2 j h0 s a0;rcases h.fix with a0|⟨a0,i0,q0⟩;exact q1 Afw 0 h0 a0;rcases h.cash67 with e0|⟨e0,a1⟩;exact q1 Afw 0 h0 e0;exact w17 ACV 7 J u6 d u0 u2 h.cz n uv cm m wax0 wax1 wax2 l r0 s a1;rcases splitGap53 h.q.hp (by decide) (11) with j|j;exact q6 AfG 8 h.q.he.2 hg m wax0 g0 f0 j;exact w17 ACV 8 J d u2 h.cz n ut uv cm ie m g0x0 wax0 wax1 wax2 l g0 j
   ·rcases h.mains60 high with ⟨o,p0⟩|⟨o,p0,w0,s0⟩|⟨o,p0,w0,s0⟩|⟨o,p0,w0,s0,z0⟩|⟨o,p0,w0,s0,z0⟩;rcases h.cash67 with l|⟨l,g0⟩;exact q1 Afw 0 o l;exact w17 ACV 9 J t h.q.he.2 u2 h.cz u3 un av cm ie lm m g0x0 wax0 wax1 wax2 g0;rcases splitGap53 h.q.hp (by decide) (10) with l|l;exact w17 ACV 10 J t x h.cz n u8 av cm lm u5 high.w5 wax0 wax1 wax2 p0 s0 l;rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩;rcases step53 p (79) with s|s;exact w17 ACV 11 J t u0 h.cz ut cm m g0x0 wax0 wax1 wax2 o p0 s0 l j s;exact w17 ACV 12 J t u2 h.cz ut cm ie m g0x0 wax0 wax1 wax2 o p0 l j s;exact w17 ACV 13 J t u2 h.cz ut av cm ie m u5 g0x0 wax0 wax1 wax2 s0 j h0;rcases h.vCases with l|⟨l,g0,n0,f0,c1,i1⟩;exact w17 ACV 14 J t u2 x h.cz ut cm lm m g0x0 wax0 wax1 wax2 o p0 s0 l;exact w17 ACV 15 J t u2 h.cz ut av cm m u5 g0x0 wax0 wax1 wax2 w0 s0 l g0;exact w17 ACV 16 J t u0 u2 h.q.hv.2 h.cz ut cm lm m g0x0 wax0 wax1 wax2 o p0 s0;exact w17 ACV 17 J t u0 u2 h.q.hv.2 x h.cz ut av cm lm m g0x0 wax0 wax1 wax2 s0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w17 ACV 18 J d t u0 h.cz u3 ut uv av cm ie lm u5 high.w5 g0x0 wax0 wax1
    ·exact w17 ACV 19 J d t u0 h.cz n u3 ut uv av cm m u5 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 ACV 20 J d t u0 x h.b0 h.so h.cz n u8 u3 av hw m u5 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 ACV 21 J d t u0 x h.b0 h.so h.cz n u3 ut av hw m u5 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 ACV 22 J d t u0 x h.b0 h.so h.cz n u8 u3 av cm hw m u5 g0x1 y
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
theorem A32Case73x307cAllb8m1u1:RulesB72 .a 32 ⟨2662759744632494426326503121783520,2662759744632494426326503121783520,-4428032495803813017734775025327040,1015970674912372686270001941580552,1198045572989533822597385571082968,-2214016247901906508867387512663520,-269337344204118655206504182293816,0,226414847845246389536551117529251,2885308350881092582233492317914272,44433926629548486608064419287392,-291022638309616688641654433491088,-1058311852653117886552416271010948,162524620952835502011048974500117,91404971061708821706138069414431,116942819719996370078889625643923,22790900616419565966079674428097⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have u2:=h.q.he.1
  have u4:=h.q.hv.2
  have u5:=h.limit
  have u6:=h.pay.pos
  have u7:=h.q.hr
  have v1:=h.q.hv.1
  have v2:=h.q.he.2
  have v3:=h.q.hi
  have v5:=h.q.ha
  have v7:=h.pay.floor
  have v8:=hz.hv
  have y2:=hz.hw
  have y4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,m0,j1⟩|⟨m,n,m0,j1,m1⟩|⟨m,n⟩|⟨m,n,m0⟩|⟨m,n⟩|⟨m,n,m0⟩|⟨m,n,m0⟩|⟨m,n⟩
  ·rcases splitGap53 h.modT (by decide) (0) with o|o;exact w16 ACJ 14 J t v3 h.cz u6 y4 ezr erz boost0 m n m0 j1 o;exact w18 AC5 9 J t h.b0 h.so h.cz u6 v7 h.oddLimit un av yn ezr erz boost1 m n m0 j1 o
  ·exact w16 ACJ 15 J t v3 u6 un ezr erz boost0 boost1 m n m0 j1 m1
  ·rcases h.fix with o|⟨o,p0,w0⟩
   ·rcases h.noGPay with l|⟨l,g0⟩|l
    ·rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩
     ·exact w17 ACV 23 J t x y u2 v1 u4 u7 h.cz um erz az boost0 boost1 m n h0
     ·exact w17 ACV 24 J t x y u2 h.cz u5 u6 ut av rb ez boost1 m n l h0
     ·rcases h.zero67plus with s|s|s|s|⟨s,o0⟩|s|s|s;exact q1 Afw 1 o s;exact w17 ACV 25 J t x y u2 h.cz u5 u6 ut ez boost0 boost1 m n l k0 s;exact w17 ACT 5 J t x y u2 v1 u7 h.cz ezr erz boost0 m n o k0 s;exact w17 ACT 0 J t x y u2 v1 u4 h.cz u5 ut ezr erz boost0 m n o s;exact w17 ACV 26 J t x y u2 v1 u4 u7 h.cz u5 ezr erz boost0 m n o o0;exact w17 ACV 27 J t x y u2 u4 u7 h.cz ut erz boost0 m n o l r0 s;exact w17 ACV 28 J t x y u2 v1 u4 u7 h.cz u5 ezr erz boost0 m n o s;exact w17 ACT 6 J t x y u2 u4 u7 h.cz u5 ut erz boost0 m n o l s
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.zero66 with a0|a0|a0|a0;exact q1 Afw 1 o a0;exact w17 ACV 29 J t x y v2 v1 u4 h.cz u5 ut boost0 boost1 m n l k0 a0;rcases h.alignedZero73 j h0 with ⟨d,alignedPay⟩|⟨⟨d,a1⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with j0|j0;exact w17 ACV 30 J t x y u2 h.cz re ezr erz boost0 m n o l k0 d j0;exact w17 ACT 0 J t x y u2 v1 u4 h.cz u5 ut ezr erz boost0 m n o j0;rcases alignedPay with j0|⟨j0,k1⟩;exact w17 ACV 31 J t x y u2 u7 h.cz un ezr erz boost0 m n o l k0 j0;exact w17 ACT 1 J t x y u2 h.cz u5 un ezr erz boost0 m n o s j0 k1;exact w17 ACT 7 J t x y u2 u7 v5 h.cz u6 ezr erz boost0 m n o k0 d;rcases alignedPay with j0|j0;exact w17 ACX 0 J t x y u2 u4 u7 h.cz ezr erz boost0 m n o k0 d j0;exact w17 ACT 8 J t x y u2 u4 u7 h.cz u5 ut ezr erz boost0 m n o j0;rcases alignedPay with j0|j0;exact w17 ACX 1 J t x y u2 v1 u4 u7 h.cz ezr erz boost0 m n o d j0;exact w17 ACT 6 J t x y u2 u4 u7 h.cz u5 ut erz boost0 m n o l j0;exact w17 ACX 2 J t x y u4 h.cz u6 un ezr erz boost0 m n o l k0 a0
      ·obtain ⟨ve,vr,vw,_⟩:=v8 s
       exact w17 ACX 3 J t x y u2 h.cz av ez az boost0 boost1 m n l k0 o0 vr
     ·exact w17 ACX 4 J t x y u4 h.cz ut ezr erz boost0 m n o r0 k0
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.zero66 with a0|a0|a0|a0;exact q1 Afw 1 o a0;exact w17 ACT 9 J t x y v2 v1 u4 h.cz u5 u6 ut boost0 boost1 m n l a0;rcases h.alignedZero73 j h0 with ⟨d,alignedPay⟩|⟨⟨d,a1⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with j0|j0;exact w17 ACT 10 J t x y u4 u7 h.cz re ezr erz boost0 m n o l k0 j0;exact w17 ACT 0 J t x y u2 v1 u4 h.cz u5 ut ezr erz boost0 m n o j0;rcases alignedPay with j0|⟨j0,k1⟩;exact w17 ACT 10 J t x y u4 u7 h.cz re ezr erz boost0 m n o l k0 j0;exact w17 ACT 1 J t x y u2 h.cz u5 un ezr erz boost0 m n o s j0 k1;exact w17 ACX 5 J t x y u2 u4 u7 h.cz ut erz boost0 m n o l k0 d;rcases alignedPay with j0|j0;exact w17 ACT 11 J t x y u2 u7 h.cz un ezr erz boost0 m n o k0 d j0;exact w17 ACT 12 J t x y u2 u4 u7 h.cz u5 ezr erz y2 boost0 m n o j0;rcases alignedPay with j0|j0;exact w17 ACT 13 J t x y u2 u4 u7 h.cz ezr erz boost0 m n o k0 d j0;exact w17 ACT 14 J t x y u2 u4 u7 h.cz u5 ezr erz y2 boost0 m n o j0;exact w17 ACX 6 J t x y u4 h.cz u6 ez ezr erz boost0 m n o l k0 a0
      ·obtain ⟨ve,vr,vw,_⟩:=v8 s
       exact w17 ACX 7 J t x y u4 u7 h.cz re ezr erz boost0 m n o l k0 o0
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.zero66 with a0|a0|a0|a0;exact q1 Afw 1 o a0;exact w17 ACT 9 J t x y v2 v1 u4 h.cz u5 u6 ut boost0 boost1 m n l a0;rcases h.alignedZero73 j h0 with ⟨d,alignedPay⟩|⟨⟨d,a1⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with j0|j0;exact w17 ACX 8 J t x y u4 u7 h.cz re ut erz boost0 m n o l k0 j0;exact w17 ACT 0 J t x y u2 v1 u4 h.cz u5 ut ezr erz boost0 m n o j0;rcases alignedPay with j0|⟨j0,k1⟩;exact w17 ACX 9 J t x y u2 u7 h.cz un ezr erz boost0 m n o l k0 j0;exact w17 ACT 1 J t x y u2 h.cz u5 un ezr erz boost0 m n o s j0 k1;exact w17 ACX 10 J t x y u2 u4 u7 h.cz ut erz boost0 m n o l k0 d;rcases alignedPay with j0|j0;exact w17 ACX 11 J t x y u4 u7 h.cz re ezr erz boost0 m n o l k0 j0;exact w17 ACT 12 J t x y u2 u4 u7 h.cz u5 ezr erz y2 boost0 m n o j0;rcases alignedPay with j0|j0;exact w17 ACT 15 J t x y u2 u4 u7 h.cz ezr erz boost0 m n o k0 d j0;exact w17 ACT 14 J t x y u2 u4 u7 h.cz u5 ezr erz y2 boost0 m n o j0;exact w17 ACX 12 J t x y u4 h.cz u6 ez ezr erz boost0 m n o l k0 a0
      ·obtain ⟨ve,vr,vw,_⟩:=v8 s
       exact w17 ACX 13 J t x y u4 u7 h.cz re ezr erz boost0 m n o l k0 o0
    ·exact w17 ACT 2 J t x y u4 h.cz u6 re ezr erz az y2 boost0 boost1 m n g0
    ·rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩
     ·exact w17 ACT 2 J t x y u4 h.cz u6 re ezr erz az y2 boost0 boost1 m n h0
     ·exact w17 ACX 14 J t x y u2 v3 h.cz u5 un ez ezr boost0 boost1 m n l h0
     ·rcases h.zero67plus with s|s|s|s|⟨s,o0⟩|s|s|s;exact q1 Afw 1 o s;exact w17 ACX 15 J t x y u2 v3 h.cz u5 rb ez ezr boost0 boost1 m n l s;exact w17 ACT 5 J t x y u2 v1 u7 h.cz ezr erz boost0 m n o k0 s;exact w17 ACT 0 J t x y u2 v1 u4 h.cz u5 ut ezr erz boost0 m n o s;exact w17 ACT 3 J t x y u2 u4 h.cz u5 un ezr erz boost0 m n o s o0;exact w17 ACX 16 J t x y u2 u4 h.cz ut ezr erz boost0 m n o r0 s;exact w17 ACT 8 J t x y u2 u4 u7 h.cz u5 ut ezr erz boost0 m n o s;exact w17 ACT 16 J t x y u2 v1 u4 u7 h.cz u5 ezr erz boost0 m n o s
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.zero66 with a0|a0|a0|a0;exact q1 Afw 1 o a0;exact w17 ACX 17 J t x y v2 h.cz u5 v7 rb ez ezr boost0 boost1 m n s a0;rcases h.alignedZero73 j h0 with ⟨d,alignedPay⟩|⟨⟨d,a1⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with j0|j0;exact w17 ACT 17 J t x y u2 v1 u7 h.cz ezr erz boost0 m n o d j0;exact w17 ACT 0 J t x y u2 v1 u4 h.cz u5 ut ezr erz boost0 m n o j0;rcases alignedPay with j0|⟨j0,k1⟩;exact w17 ACT 4 J t x y u2 v1 h.cz un ezr erz boost0 m n o a1 j0;exact w17 ACT 1 J t x y u2 h.cz u5 un ezr erz boost0 m n o s j0 k1;exact w17 ACT 7 J t x y u2 u7 v5 h.cz u6 ezr erz boost0 m n o k0 d;rcases alignedPay with j0|j0;exact w17 ACX 18 J t x y u2 u7 h.cz un ezr erz boost0 m n o k0 d j0;exact w17 ACX 19 J t x y u2 u4 u7 h.cz u5 ezr erz boost0 m n o k0 j0;rcases alignedPay with j0|j0;exact w17 ACX 20 J t x y u2 u4 u7 h.cz ezr erz boost0 m n o k0 d j0;exact w17 ACT 18 J t x y u2 u4 u7 h.cz u5 ut ezr erz boost0 m n o j0;rcases h.zero67 with d|d|d|⟨d,a1⟩|d|d|d;exact q1 Afw 1 o d;exact w18 AC5 10 J t x y h.cz h.oddLimit un ay ez ezr boost0 boost1 m n l s a0 d;exact w18 AC5 11 J t x y h.cz h.oddLimit ut av yn erz boost0 m n o k0 s a0 d;exact w17 ACX 21 J t x y u2 u7 h.cz ezr erz boost0 m n o s a0 a1;exact w17 ACX 22 J t x y u2 v5 h.cz u6 ezr erz boost0 m n o k0 a0 d;exact w17 ACX 23 J t x y u2 u4 v5 h.cz ezr erz boost0 m n o k0 a0 d;exact w17 ACX 24 J t x y u2 v5 h.cz u6 ezr erz boost0 m n o k0 a0 d
      ·obtain ⟨ve,vr,vw,_⟩:=v8 s
       exact w17 ACX 25 J t x y v3 u4 h.cz ezr erz boost0 m n o k0 o0 ve vr
     ·exact w17 ACX 26 J t x y u2 h.cz ut ez ezr erz boost0 m n o r0 k0
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.alignedZero73 j h0 with ⟨a0,alignedPay⟩|⟨⟨a0,i0⟩,alignedPay⟩|⟨a0,alignedPay⟩|⟨a0,alignedPay⟩|⟨a0,alignedPay⟩;rcases alignedPay with d|d;exact w17 ACT 17 J t x y u2 v1 u7 h.cz ezr erz boost0 m n o a0 d;exact w17 ACX 27 J t x y u2 v1 h.cz u5 ut ez ezr erz boost0 m n o d;rcases alignedPay with d|⟨d,a1⟩;exact w17 ACT 4 J t x y u2 v1 h.cz un ezr erz boost0 m n o i0 d;exact w17 ACT 3 J t x y u2 u4 h.cz u5 un ezr erz boost0 m n o d a1;exact w17 ACX 28 J t x y u2 v1 u4 u7 h.cz ezr erz boost0 m n o k0 a0;rcases alignedPay with d|d;exact w17 ACT 11 J t x y u2 u7 h.cz un ezr erz boost0 m n o k0 a0 d;exact w17 ACX 29 J t x y u2 u4 u7 h.cz u5 ezr erz boost0 m n o k0 d;rcases alignedPay with d|d;exact w17 ACT 13 J t x y u2 u4 u7 h.cz ezr erz boost0 m n o k0 a0 d;exact w17 ACT 16 J t x y u2 v1 u4 u7 h.cz u5 ezr erz boost0 m n o d
      ·obtain ⟨ve,vr,vw,_⟩:=v8 s
       exact w17 ACX 30 J t x y v3 u4 h.cz ezr boost0 m n o l k0 o0 ve vr
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.alignedZero73 j h0 with ⟨a0,alignedPay⟩|⟨⟨a0,i0⟩,alignedPay⟩|⟨a0,alignedPay⟩|⟨a0,alignedPay⟩|⟨a0,alignedPay⟩;rcases alignedPay with d|d;exact w17 ACX 31 J t x y u2 v1 h.cz re ezr erz boost0 m n o a0 d;exact w17 ACT 0 J t x y u2 v1 u4 h.cz u5 ut ezr erz boost0 m n o d;rcases alignedPay with d|⟨d,a1⟩;exact w17 ACT 4 J t x y u2 v1 h.cz un ezr erz boost0 m n o i0 d;exact w17 ACT 3 J t x y u2 u4 h.cz u5 un ezr erz boost0 m n o d a1;exact w17 ACZ 0 J t x y u2 u4 u7 h.cz ut ezr erz boost0 m n o k0 a0;rcases alignedPay with d|d;exact w17 ACZ 1 J t x y u2 u7 h.cz un ezr erz boost0 m n o k0 a0 d;exact w17 ACZ 2 J t x y u2 u4 u7 h.cz u5 ezr erz boost0 m n o k0 d;rcases alignedPay with d|d;exact w17 ACT 15 J t x y u2 u4 u7 h.cz ezr erz boost0 m n o k0 a0 d;exact w17 ACT 18 J t x y u2 u4 u7 h.cz u5 ut ezr erz boost0 m n o d
      ·obtain ⟨ve,vr,vw,_⟩:=v8 s
       exact w17 ACZ 3 J t x y v3 u4 h.cz ezr erz boost0 m n o k0 o0 ve vr
   ·exact w17 ACT 2 J t x y u4 h.cz u6 re ezr erz az y2 boost0 boost1 m n w0
  ·rcases h.fix with o|⟨o,p0,w0⟩;rcases h.noGPay with l|⟨l,g0⟩|l;rcases h.zeros60 with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩|⟨j,h0,r0,k0⟩;exact w17 ACZ 4 J t x y v5 u5 u6 av ue erz az boost0 boost1 m n m0 h0;exact w17 ACZ 5 J t x y u2 u5 u6 ut av rb ez boost1 m n m0 l h0;exact w17 ACZ 6 J t x y u2 u5 u6 ut av erz az boost0 boost1 m n m0 k0;exact w18 AC5 12 J t x y u4 u5 h.oddLimit re yn ezr erz boost0 boost1 m n m0 l k0;exact w17 ACZ 7 J t x y u6 ut av ez erz boost0 boost1 m n m0 l r0 k0;exact w17 ACZ 8 J t x y v2 u4 u5 u6 ezr erz boost0 boost1 m n m0 l k0;exact w17 ACZ 9 J t x y v2 u4 h.b0 h.so u5 ezr erz boost0 boost1 m n m0 l k0;exact w17 ACT 19 J t x y v5 h.b0 h.so u5 u6 ezr erz az boost0 boost1 m n m0 g0;exact w17 ACZ 10 J t x y v5 h.b0 h.so u5 u6 av ezr erz boost0 m n m0 o l;exact w17 ACT 19 J t x y v5 h.b0 h.so u5 u6 ezr erz az boost0 boost1 m n m0 w0
  ·exact w17 ACZ 11 J t x y v5 h.b0 h.so h.cz u5 u6 rb ez ezr erz boost0 boost1 m n
  ·rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with l|l;exact w16 ACJ 16 J t x v2 h.q.hs h.cz u6 uk ez kwz boost0 boost1 m n m0 l;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases splitGap53 h.modT (by decide) (0) with s|s;rcases h.zeros60 with ⟨a0,i0⟩|⟨a0,i0⟩|⟨a0,i0,q0,u0⟩|⟨a0,i0,q0,u0⟩|⟨a0,i0,q0,u0⟩|⟨a0,i0,q0,u0⟩|⟨a0,i0,q0,u0⟩;exact q2 Afy 4 j s a0;rcases splitGap53 (remAeps73 a) (by decide) (0) with d|d;rcases step53 r (8) with j0|j0;exact w16 ACJ 17 J t x v3 h.b0 h.so h.cz u6 boost0 m n m0 o l j s j0;exact w18 AC5 13 J t x v3 h.cz u6 ay ez boost0 m n m0 o j s i0 d j0;rcases step53 k (0) with j0|j0;rcases step53 r (8) with l1|l1;exact w16 ACJ 18 J t x v3 h.b0 h.so h.cz u6 kz boost0 n m0 l j s j0 l1;exact w16 ACJ 19 J t x v1 h.b0 h.so h.cz u6 ut ez boost0 m n m0 a0 j0 l1;exact w16 ACJ 20 J t x v2 v3 h.cz u6 boost0 m n m0 o l j s j0;exact w17 ACZ 12 J t x v2 h.b0 h.so h.cz u6 uv boost0 boost1 m n m0 s i0 q0 u0;exact w17 ACZ 13 J t x v2 v3 u4 h.cz u6 v7 uk boost0 m n m0 s i0 q0;exact w17 ACZ 14 J t x v2 h.b0 h.so h.cz u6 y4 v7 uv boost0 m n m0 s i0 q0;exact w17 ACZ 15 J t x v2 h.b0 h.so h.cz av rb ez boost0 boost1 m n m0 i0 q0 u0;exact w17 ACZ 16 J t x v2 h.b0 h.so h.cz av rb ez boost0 boost1 m n m0 i0 q0 u0;exact w16 ACJ 21 J t x v2 v3 h.b0 h.so h.cz u6 un boost1 m n m0 o l s;rcases h.fix with s|⟨s,o0,v0⟩;exact q1 Afw 0 h0 s;exact w17 ACZ 17 J t x v2 h.cz av uk ez boost0 boost1 m n m0 o l j v0
   ·obtain ⟨ve,vr,vw,_⟩:=v8 o
    rcases h.neg hz with l|⟨l,g0⟩;exact w17 ACZ 18 J t x h.b0 h.so h.cz u6 av ez boost0 m n m0 p0 s0 z0 ve l;rcases splitGap53 h.q.hp (by decide) (4) with j|j;exact q5 ACd 0 m o ve g0 j;exact w17 ACZ 19 J t x u2 v3 h.cz v7 av ez boost0 m n m0 p0 z0 l j
  ·rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with l|l;exact w16 ACJ 22 J t x y v2 h.q.hs u6 uk ez kwz boost0 boost1 m n m0 l;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases splitGap53 h.modT (by decide) (0) with s|s;rcases h.zeros60 with ⟨a0,i0⟩|⟨a0,i0⟩|⟨a0,i0,q0,u0⟩|⟨a0,i0,q0,u0⟩|⟨a0,i0,q0,u0⟩|⟨a0,i0,q0,u0⟩|⟨a0,i0,q0,u0⟩;exact q2 Afy 4 j s a0;rcases splitGap53 (remAeps73 a) (by decide) (0) with d|d;rcases step53 r (8) with j0|j0;exact w16 ACJ 23 J t x y v3 h.b0 h.so u6 boost0 m n m0 o l j s j0;exact w18 AC5 14 J t x y v3 u6 ay ez boost0 m n m0 o j s i0 d j0;rcases step53 k (0) with j0|j0;rcases step53 r (8) with l1|l1;exact w16 ACJ 24 J t x y v3 h.b0 h.so u6 kz boost0 n m0 l j s j0 l1;exact w16 ACJ 25 J t x y v1 h.b0 h.so u6 ut ez boost0 m n m0 a0 j0 l1;exact w16 ACJ 26 J t x y v2 v3 u6 boost0 m n m0 o l j s j0;exact w17 ACZ 20 J t x y v2 h.b0 h.so u6 uv boost0 boost1 m n m0 s i0 q0 u0;exact w17 ACZ 21 J t x y v2 v3 u4 u6 v7 uk boost0 m n m0 s i0 q0;exact w17 ACZ 22 J t x y v2 h.b0 h.so u6 y4 v7 uv boost0 m n m0 s i0 q0;exact w17 ACZ 23 J t x y v2 h.b0 h.so av rb ez boost0 boost1 m n m0 i0 q0 u0;exact w17 ACZ 24 J t x y v2 h.b0 h.so av rb ez boost0 boost1 m n m0 i0 q0 u0;exact w16 ACJ 27 J t x y v2 v3 h.b0 h.so u6 un boost1 m n m0 o l s;rcases h.fix with s|⟨s,o0,v0⟩;exact q1 Afw 0 h0 s;exact w17 ACZ 25 J t x y v2 av uk ez boost0 boost1 m n m0 o l j v0
   ·obtain ⟨ve,vr,vw,_⟩:=v8 o
    rcases h.neg hz with l|⟨l,g0⟩;exact w16 ACJ 28 J t x y h.b0 h.so u6 ut ez boost0 m n m0 s0 z0 ve l;rcases splitGap53 h.q.hp (by decide) (4) with j|j;exact q5 ACd 0 m o ve g0 j;exact w17 ACZ 26 J t x y u2 v3 v7 av ez boost0 m n m0 p0 z0 l j
  ·exact w16 ACJ 29 J t x y v3 h.b0 h.so h.cz u6 uv uk ez kwz boost0 boost1 m n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.hc
  have x:=h.q.he.2
  have y:=h.pay.pos
  have d:=h.q.hL
  have u0:=h.q.hi
  have u1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨n,m⟩|⟨n,m,m0⟩|⟨n,m,m0⟩|⟨n,m⟩;rcases hf with o|o;exact w18 AC5 15 J t d s x u0 h.q.hK h.q.hs h.cz u1 um av hg ie boost0 boost1 m o;exact w18 AC5 16 J t d s x h.q.ha h.b0 h.so h.cz y u1 av hg ie boost0 boost1 n m o;rcases hf with o|o;exact w18 AC5 17 J t d s x h.q.ha h.b0 h.so h.cz y u1 uv hg ie boost0 boost1 n m0 o;rcases h.vCases with l|⟨l,g0,n0,f0,c1,i1⟩;rcases splitGap53 h.modT (by decide) (0) with j|j;exact w18 AC5 18 J t d s h.q.he.1 u0 h.q.ha h.b0 h.so h.cz y av hg boost0 m m0 o l j;exact w18 AC5 19 J t d s h.q.he.1 h.b0 h.so h.cz y u1 un av hg ie boost1 m m0 o j;exact w18 AC5 20 J t d s x u0 h.b0 h.so h.cz y av hg ie boost0 m m0 o g0 c1;rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩;rcases hf with l|l;exact w18 AC5 21 J t s x h.q.hv.1 h.q.ha h.b0 h.so h.cz u1 uv hg ie boost0 boost1 n m m0 l;rcases splitGap53 h.modT (by decide) (0) with j|j;exact w18 AC5 22 J t s x u0 h.b0 h.so h.cz y h.pay.pole.1 av hg ie boost0 n m m0 l j;exact w18 AC5 23 J t s u0 h.q.hv.2 h.b0 h.so h.cz y un av hg ie ef boost1 m m0 l j;rcases hf with l|l;exact w18 AC5 24 J t s x h.q.hs h.b0 h.so h.cz u1 av hg ie boost0 boost1 n m m0 p0 l;exact w18 AC5 25 J t s x u0 h.cz y av hg ie boost0 n m m0 p0 s0 z0 l;exact w18 AC5 26 J d s x u0 h.cz y u1 uv av cm ie gr hw boost0 boost1 n m
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have x:=h.q.hi
  have d:=h.q.he.2
  have u0:=h.pay.floor
  have u1:=h.q.hc
  have u2:=h.q.ha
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
   ·rcases nu with o|o;exact w19 ADb 0 J u1 d x u2 h.b0 h.so h.cz m av hg ie hs hL boost0 boost1 lmu xmu wax1 o;exact w19 ADb 1 J u1 d h.q.hv.1 u2 h.b0 h.so h.cz u0 uv hg ie hk boost0 boost1 lmu xmu wax0 wax1 o
   ·rcases nu with o|o;exact w19 ADb 2 J u1 d u2 h.b0 h.so h.cz m u0 av hg ie hs boost0 boost1 xmu wax0 wax1 wax3 o;exact w19 ADb 3 J u1 u2 h.b0 h.so h.cz m u0 uv hg ie hk rv boost0 boost1 xmu wax0 wax1 wax3 o
   ·rcases nu with o|o
    ·exact w19 ADb 4 J u1 h.q.he.1 x h.q.hv.2 u2 h.q.hs h.cz m av hg hs boost0 boost1 lmu xmu wax1 wax3 o
    ·rcases h.vCases with l|⟨l,n,n0,f0,c1,i1⟩
     ·exact w19 ADb 5 J u1 h.b0 h.so h.cz m u0 uv av hg ie hk boost0 boost1 lmu xmu wax0 wax3 o l
     ·have vr:=hv l
      exact w19 ADb 6 J u1 d x h.b0 h.so h.cz m av hg ie hk boost0 lmu xmu wax0 wax3 o n c1
   ·rcases nu with o|o
    ·exact w19 ADb 7 J u1 d x u2 h.q.hK h.cz u0 av ie hs rv boost0 boost1 lmu xmu wax0 wax2 o
    ·rcases h.vCases with l|⟨l,n,n0,f0,c1,i1⟩
     ·rcases splitGap53 h.modT (by decide) (0) with j|j;exact w17 ACZ 27 J x h.b0 h.so h.cz m ur cm ie hk rv boost0 g0x0 wax0 wax1 wax2 l j;exact w17 ACZ 28 J d x h.b0 h.so h.cz m re un cm ie hk boost1 g0x0 wax0 wax1 wax2 j
     ·have vr:=hv l
      exact w18 AC5 27 J d x h.cz m av cm ie hk boost0 g0x0 wax0 wax1 wax2 n f0 c1 vr
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o
   ·exact w19 ADb 8 J d u2 h.b0 h.so h.cz m u0 av cm ie hs hL boost0 boost1 lmu xmu g0x0 y o
   ·rcases h.bucket hg with l|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩
    ·exact q1 ACb 0 g0x0 l
    ·rcases nearDiv53 nuq with j|⟨j,h0⟩;exact w19 ADb 9 J u2 h.b0 h.so h.cz m u0 uv ie hk rv boost0 boost1 lmu xmu g0x0 y o n j;exact w18 AC5 28 J x h.b0 h.so h.cz m uv ur ie hk rv boost0 boost1 xmu g0x0 y n j h0
    ·rcases nearDiv53 nuq with j|⟨j,h0⟩
     ·exact w18 AC5 29 J d x h.b0 h.so h.cz m uv ie hk boost0 boost1 lmu xmu y o l n j
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases splitGap53 h.modT (by decide) (0) with a0|a0;exact w18 AC5 30 J x h.b0 h.so h.cz m ur ie hk rv boost0 xmu y l n j h0 s a0;exact w20 ADd 0 J h.q.he.1 h.b0 h.so h.cz m u0 h.oddLimit un av yn hk rv boost1 xmu y l n j h0 a0
      ·have vr:=hv s
       exact w19 ADb 10 J x h.b0 h.so h.cz m av ie hk rv boost0 xmu y l n j h0 o0 e1 vr
    ·exact w19 ADb 11 J h.q.he.1 h.b0 h.so h.cz m u0 uv av cm rb hk rv boost0 boost1 lmu xmu y o n
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.pay.pos
  have t:=h.q.hX
  have x:=h.q.hL
  have d:=h.q.he.1
  have u3:=h.q.hc
  have u4:=h.q.ha
  have u5:=h.q.hi
  have u6:=high.w2
  have u7:=h.q.he.2
  have u8:=h.q.hp
  have u9:=h.q.hv.1
  have v1:=high.w5
  have v3:=h.q.hv.2
  have v4:=h.pay.floor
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
   ·exact w18 AC5 31 J u3 d u4 h.b0 h.so h.cz n av hg ie hw m boost0 boost1 wax0 wax1 wax2 wax3
   ·exact w18 AC7 0 J u3 x d u4 h.b0 h.so h.cz n av hg ie hw m boost0 boost1 wax0 wax1 wax2
   ·exact w18 AC7 1 J u3 t d u4 h.b0 h.so h.cz n av hg ie hw m boost0 boost1 wax0 wax1 wax2
   ·rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;rcases splitGap53 u8 (by decide) (14) with j|j;rcases step53 r (28) with s|s;exact w18 AC7 2 J u3 x t u9 u4 h.b0 h.so h.cz n av hg ie m boost0 wax0 wax1 l s;rcases h.uCases with a0|⟨a0,i0,q0,u0,n1⟩;exact w18 AC7 3 J u3 x t u5 h.b0 h.cz n hg la m boost0 wax0 wax1 o l j s a0;exact w18 AC7 4 J u3 x t u7 v3 h.b0 h.so h.cz n av hg m boost0 boost1 wax0 wax1 j q0;rcases h.uCases with s|⟨s,o0,v0,b1,e1⟩;exact w17 ACZ 29 J x t d u5 h.b0 h.so h.cz n cm boost0 g0x0 wax0 wax1 o l j s;rcases step53 r (30) with a0|a0;exact w18 AC7 5 J u3 x t d v3 h.b0 h.so h.cz n av hg m boost0 boost1 wax0 wax1 v0 a0;exact w17 ACZ 30 J x t d u5 h.b0 h.so h.cz n uv cm boost0 g0x0 wax0 wax1 l o0 a0;rcases splitGap53 u8 (by decide) (14) with j|j;exact w18 AC7 6 J u3 x t u4 h.b0 h.so h.cz n un av hg la m boost1 wax0 wax1 l j;exact w18 AC7 7 J x t u7 u5 h.b0 h.so h.cz n un av cm ie m boost1 wax0 wax1 l j;rcases splitGap53 u8 (by decide) (14) with l|l;exact q6 ACf 0 u7 hg m wax0 p0 s0 l;exact w18 AC7 8 J u3 x t u7 u5 h.cz n ut ie m boost0 g0x0 wax0 wax1 p0 z0 l
   ·exact w18 AC7 9 J u3 u7 u4 h.b0 h.so h.cz n v4 av hg ie m boost0 boost1 wax0 wax1 wax2 wax3
   ·rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩;rcases splitGap53 h.modT (by decide) (0) with l|l;rcases step53 r (22) with j|j;rcases splitGap53 u8 (by decide) (10) with s|s;exact q9 ACj 1 u7 u9 v3 u4 h.b0 hg la m wax0 s;exact q9 AfO 0 u9 u4 h.b0 h.so hg ie m wax0 j s;rcases h.uCases with s|⟨s,o0,v0,b1,e1⟩;rcases splitGap53 u8 (by decide) (11) with a0|a0;exact w18 AC7 10 J x u5 h.b0 h.so h.cz n cm la m boost0 g0x0 wax1 wax2 o l j s a0;exact w17 ACZ 31 J x d u5 h.b0 h.so h.cz n cm boost0 g0x0 wax0 wax1 wax2 o l s a0;rcases step53 k (21) with a0|a0;rcases step53 e (0) with e0|e0;exact q9 ACj 2 u9 h.b0 h.so hg ie m wax0 v0 a0 e0;exact w18 AC7 11 J u3 x v3 h.b0 h.so h.cz n av hg m boost0 boost1 wax0 wax1 wax2 v0 a0 e0;exact w18 AC7 12 J u3 x d u5 h.cz n av cm m boost0 boost1 wax0 wax1 wax2 o v0 a0;rcases step53 r (22) with j|j;exact w18 AC7 13 J u3 x u9 u4 h.b0 h.so h.cz n un hg ie m boost1 wax0 wax1 wax2 l j;exact w17 AC1 0 J x d u5 h.b0 h.so h.cz n un cm boost1 g0x0 wax0 wax1 wax2 o l j;rcases splitGap53 u8 (by decide) (11) with l|l;exact q6 AfG 8 u7 hg m wax0 p0 s0 l;exact w18 AC7 14 J x u5 h.cz n av cm ie m boost0 g0x0 wax0 wax1 wax2 o p0 z0 l
   ·rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩;rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0,c1⟩|⟨l,g0,n0,f0,c1⟩;exact w18 AC7 15 J t d u9 h.cz ut av cm ie m u6 v1 boost1 g0x0 wax0 wax1 wax2 g0;rcases splitGap53 u8 (by decide) (10) with j|j;rcases step53 p (53) with s|s;exact q9 ACj 3 u7 u9 v3 u4 lm m wax0 f0 j s;exact w18 AC7 16 J u3 t u7 u9 u4 h.cz av hg m u6 boost0 wax0 wax1 wax2 l j s;exact w18 AC7 17 J t d u5 h.cz ut cm m boost0 g0x0 wax0 wax1 wax2 o l g0 f0 j;rcases splitGap53 u8 (by decide) (10) with j|j;exact w18 AC7 18 J u3 t u7 u4 h.cz av lm m u6 boost0 wax0 wax1 wax2 l g0 f0 j;exact w18 AC7 19 J t u5 h.cz ut cm lm m boost0 g0x0 wax0 wax1 wax2 o l g0 f0 j;exact w18 AC7 20 J t d h.cz ut cm ie m u6 v1 boost0 g0x0 wax0 wax1 wax2 l f0 c1;exact w18 AC7 21 J t d h.cz ut cm ie m u6 v1 boost0 g0x0 wax0 wax1 wax2 l f0 c1;rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0,c1⟩|⟨l,g0,n0,f0,c1⟩;exact q1 Afw 1 z0 l;exact w18 AC7 22 J t u5 h.cz av cm ie m u6 boost0 g0x0 wax0 wax1 wax2 o p0 z0 f0;exact w18 AC7 23 J t u7 u5 h.cz av cm m u6 boost0 g0x0 wax0 wax1 wax2 o p0 z0 f0;exact q6 AfG 2 ie u6 o p0 g0;exact w18 AC7 24 J t d h.b0 h.so h.cz ut cm ie u6 boost0 g0x0 wax0 wax1 wax2 o z0 g0 f0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w18 AC7 25 J x t d h.cz n v4 ut uv cm m u6 v1 boost0 boost1 g0x0 wax0 wax1
    ·exact w18 AC7 26 J x t d h.b0 h.so h.cz n v4 ut cm m u6 v1 boost0 boost1 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w18 AC7 27 J x t u4 h.b0 h.so h.cz n v4 av ie m u6 v1 boost0 boost1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w18 AC7 28 J x t u4 h.b0 h.so h.cz n v4 av ie m u6 v1 boost0 boost1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w18 AC7 29 J x t d u5 v3 u4 h.b0 h.so h.cz n av m v1 boost0 boost1 g0x0 g0x1 y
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
theorem F32Case73x102cAllb8m1u1:RulesB72 .f 32 ⟨3288617369579490662193751943841185504194723200,2707518421567395252294355281131289463217869152,-4280274126520916568284679417193801678199494752,720047889117587582545002470095494844274825776,1802915942915881494281141316916167549856580208,-2522963832033469076826143787011662394131405984,-192374664900911420780191662576440164400806672,0,509948726084945049716707401642387972298469346,2792223850573734451923730639294407763715055392,57906318308028911257069714466430788856201184,0,-1330439996343200125570493280735111286801888684,0,107795778905060364279351850577329844244707029,12871914064708761458758315396994423302333476,28688037950961079469227031074493621330535338⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have x:=h.q.he.1
  have d:=h.q.hr
  have u2:=h.limit
  have u3:=h.q.hv.2
  have u4:=h.q.hv.1
  have u7:=h.pay.pos
  have u8:=h.q.he.2
  have u9:=hz.hw
  have v3:=h.q.hi
  have v4:=h.q.ha
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32∨0≤4*(k-r+w):=by omega
  refine LB fun J=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact w14 ACr 0 J m v3 u4 h.bi u7 un ezr erz boost0 t0 l0 x0 y0
  ·rcases h.noGPay with o|⟨o,p0⟩|o
   ·rcases h.zeros60 with ⟨l,g0⟩|⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩
    ·exact w16 ACJ 30 J m n t x h.bi u7 re ut av erz u9 boost0 boost1 t0 y0 g0
    ·exact w16 ACJ 31 J m n t x h.bi u2 ut av rb ez boost0 boost1 t0 y0 o g0
    ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 l j;exact w16 ACL 0 J m n t x v4 h.bi u2 ut ez boost0 boost1 t0 y0 o f0 j;exact w15 ACt 22 J m n t x u4 d h.bi ezr erz boost0 t0 y0 f0 j;exact w16 ACF 0 J m n t x u4 u3 h.bi u2 ut ezr erz boost0 t0 y0 l j;exact w15 ACt 11 J m n t x h.bi u2 re un ezr erz boost0 t0 y0 j h0;exact w16 ACL 1 J m n t x u4 u3 d h.bi ut erz boost0 t0 y0 l f0 j;exact w15 ACt 12 J m n t x u4 u3 d h.bi u2 ezr erz boost0 t0 y0 j;exact w15 ACt 13 J m n t x u4 u3 d h.bi u2 ezr erz boost0 t0 y0 j
    ·rcases h.zero66 with j|j|j|j
     ·exact q1 Afw 1 l j
     ·exact w16 ACL 2 J m n t u8 u4 u3 h.bi u2 ut boost0 boost1 t0 y0 o f0 j
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.alignedZero73 l g0 with ⟨y,alignedPay⟩|⟨⟨y,i0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with e0|e0;exact w15 ACt 23 J m n t d h.bi ezr erz boost0 t0 y0 o f0 s y e0;exact w16 ACF 10 J m n t x u4 u3 d h.bi u2 ut erz boost0 t0 y0 l e0;rcases alignedPay with e0|⟨e0,a1⟩;exact w15 ACt 24 J m n t x d h.bi un ezr erz boost0 t0 y0 o y e0;exact w15 ACt 4 J m n t x u4 h.bi u2 un ezr erz boost0 t0 y0 e0 a1;exact w16 ACF 11 J m n t x d h.bi ut ezr erz boost0 t0 y0 l f0 y;rcases alignedPay with e0|e0;exact w15 ACt 25 J m n t d h.bi ezr erz boost0 t0 y0 o f0 s y e0;exact w15 ACt 1 J m n t x u3 d h.bi u2 ezr erz u9 boost0 t0 y0 e0;rcases alignedPay with e0|e0;exact w15 ACt 26 J m n t d h.bi ezr erz boost0 t0 y0 o f0 s y e0;exact w15 ACt 2 J m n t x u3 d h.bi u2 ezr erz u9 boost0 t0 y0 e0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       exact w15 ACt 27 J m n t u3 h.bi av erz boost0 t0 y0 o f0 j o0 vr
     ·exact w15 ACt 28 J m n t u8 u3 v4 h.bi ezr erz boost0 t0 y0 o f0 j
    ·exact w16 ACF 12 J m n t x h.bi re ut ez ezr erz boost0 t0 y0 l n0 f0
    ·rcases h.alignedZero73 l g0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with s|s;exact w15 ACt 29 J m n t x d h.bi ezr erz boost0 t0 y0 o f0 j s;exact w16 ACF 0 J m n t x u4 u3 h.bi u2 ut ezr erz boost0 t0 y0 l s;rcases alignedPay with s|⟨s,o0⟩;exact w15 ACt 30 J m n t u4 u3 d h.bi un ezr boost0 t0 y0 o f0 s;exact w15 ACt 4 J m n t x u4 h.bi u2 un ezr erz boost0 t0 y0 s o0;exact w15 ACt 31 J m n t x u4 u3 h.bi un ezr erz boost0 t0 y0 f0 j;rcases alignedPay with s|s;exact w15 ACv 0 J m n t d h.bi un ezr erz boost0 t0 y0 o f0 j s;exact w16 ACF 13 J m n t x u3 d h.bi u2 ut ezr erz boost0 t0 y0 l s;rcases alignedPay with s|s;exact w15 ACv 1 J m n t u3 d h.bi re ezr erz boost0 t0 y0 o f0 s;exact w15 ACt 13 J m n t x u4 u3 d h.bi u2 ezr erz boost0 t0 y0 s
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.zero66 with s|s|s|s;exact q1 Afw 1 l s;exact w16 ACL 3 J m n t u8 u4 u3 h.so u2 u7 ut boost0 boost1 t0 y0 o s;rcases h.alignedZero73 l g0 with ⟨y,alignedPay⟩|⟨⟨y,i0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with e0|e0;exact w15 ACv 2 J m n t d h.bi ezr erz boost0 t0 y0 o f0 j y e0;exact w16 ACF 14 J m n t x u4 h.bi u2 ut ez ezr erz boost0 t0 y0 l e0;rcases alignedPay with e0|⟨e0,a1⟩;exact w15 ACv 3 J m n t d h.bi ezr erz boost0 t0 y0 o f0 j i0 e0;exact w15 ACt 14 J m n t x u4 u3 d h.bi u2 ezr erz boost0 t0 y0 a1;exact w16 ACL 4 J m n t x u3 d h.bi ut ezr erz boost0 t0 y0 l f0 y;rcases alignedPay with e0|e0;exact w15 ACv 4 J m n t d h.bi ezr erz boost0 t0 y0 o f0 j y e0;exact w16 ACF 13 J m n t x u3 d h.bi u2 ut ezr erz boost0 t0 y0 l e0;rcases alignedPay with e0|e0;exact w15 ACt 15 J m n t x d h.bi ezr erz u9 boost0 t0 y0 f0 y e0;exact w16 ACL 5 J m n t x u3 h.bi u2 re ut erz boost0 t0 y0 l j e0;exact w16 ACL 6 J m n t u8 u3 h.bi ut av erz boost0 boost1 t0 y0 o f0 s
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact w16 ACL 7 J m n t h.bi rb ez ezr erz boost0 boost1 t0 y0 o f0 h0 vr
   ·exact w16 ACF 15 J m n t u8 u4 u3 h.bi u2 re ezr az boost0 boost1 t0 y0 p0
   ·rcases h.zeros60 with ⟨l,g0⟩|⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩
    ·exact w16 ACF 15 J m n t u8 u4 u3 h.bi u2 re ezr az boost0 boost1 t0 y0 g0
    ·exact w16 ACF 16 J m n t h.bi h.so u2 u7 rb ez ezr boost0 boost1 t0 y0 o g0
    ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 l j;exact w16 ACL 8 J m n t x h.bi u2 rb ez ezr erz boost0 boost1 t0 y0 o j;exact w16 ACL 9 J m n t x u4 d h.bi ut erz boost0 t0 y0 l f0 j;exact w16 ACF 10 J m n t x u4 u3 d h.bi u2 ut erz boost0 t0 y0 l j;exact w15 ACt 14 J m n t x u4 u3 d h.bi u2 ezr erz boost0 t0 y0 h0;exact w16 ACL 10 J m n t x u3 d h.bi ut ezr erz boost0 t0 y0 l n0 j;exact w15 ACt 12 J m n t x u4 u3 d h.bi u2 ezr erz boost0 t0 y0 j;exact w15 ACt 2 J m n t x u3 d h.bi u2 ezr erz u9 boost0 t0 y0 j
    ·rcases h.zero66 with j|j|j|j
     ·exact q1 Afw 1 l j
     ·exact w16 ACF 16 J m n t h.bi h.so u2 u7 rb ez ezr boost0 boost1 t0 y0 o j
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.alignedZero73 l g0 with ⟨y,alignedPay⟩|⟨⟨y,i0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with e0|e0;exact w15 ACt 5 J m n t x u4 d h.bi ezr erz boost0 t0 y0 y e0;exact w16 ACF 0 J m n t x u4 u3 h.bi u2 ut ezr erz boost0 t0 y0 l e0;rcases alignedPay with e0|⟨e0,a1⟩;exact w15 ACv 5 J m n t x u4 h.bi re ezr erz boost0 t0 y0 i0 e0;exact w15 ACt 11 J m n t x h.bi u2 re un ezr erz boost0 t0 y0 e0 a1;exact w16 ACF 11 J m n t x d h.bi ut ezr erz boost0 t0 y0 l f0 y;rcases alignedPay with e0|e0;exact w15 ACv 6 J m n t x d h.bi ezr erz u9 boost0 t0 y0 f0 y e0;exact w15 ACt 1 J m n t x u3 d h.bi u2 ezr erz u9 boost0 t0 y0 e0;rcases alignedPay with e0|e0;exact w15 ACv 7 J m n t x d h.bi ezr erz u9 boost0 t0 y0 f0 y e0;exact w15 ACv 8 J m n t x u3 d h.bi u2 ezr erz boost0 t0 y0 f0 e0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       exact w15 ACv 9 J m n t u3 h.bi ezr erz boost0 t0 y0 o f0 j o0 vr
     ·rcases h.zero67 with s|s|s|⟨s,o0⟩|s|s|s;exact q1 Afw 1 l s;exact w17 AC1 1 J m n t x h.bi h.oddLimit ay rb ez ezr boost0 boost1 t0 y0 o j s;exact w16 ACL 11 J m n t x v4 h.bi ut rb erz boost0 t0 y0 l f0 j s;exact w15 ACv 10 J m n t x v4 h.bi ur ezr erz boost0 t0 y0 f0 j o0;exact w15 ACv 11 J m n t x v4 h.bi av ezr erz boost0 t0 y0 f0 j s;exact w15 ACv 12 J m n t x v4 h.bi av ezr erz boost0 t0 y0 f0 j s;exact w16 ACL 12 J m n t x v4 h.bi ut ezr erz boost0 t0 y0 l f0 j s
    ·exact w16 ACF 12 J m n t x h.bi re ut ez ezr erz boost0 t0 y0 l n0 f0
    ·rcases h.alignedZero73 l g0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with s|s;exact w15 ACt 5 J m n t x u4 d h.bi ezr erz boost0 t0 y0 j s;exact w16 ACF 0 J m n t x u4 u3 h.bi u2 ut ezr erz boost0 t0 y0 l s;rcases alignedPay with s|⟨s,o0⟩;exact w15 ACv 13 J m n t x u4 h.bi un ezr erz boost0 t0 y0 h0 s;exact w15 ACt 4 J m n t x u4 h.bi u2 un ezr erz boost0 t0 y0 s o0;exact w15 ACv 14 J m n t x u3 d h.bi ezr erz u9 boost0 t0 y0 f0 j;rcases alignedPay with s|s;exact w15 ACv 15 J m n t x d h.bi u2 ezr erz boost0 t0 y0 f0 j s;exact w15 ACt 1 J m n t x u3 d h.bi u2 ezr erz u9 boost0 t0 y0 s;rcases alignedPay with s|s;exact w15 ACv 16 J m n t x d h.bi ezr erz u9 boost0 t0 y0 f0 j s;exact w15 ACt 2 J m n t x u3 d h.bi u2 ezr erz u9 boost0 t0 y0 s
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.alignedZero73 l g0 with ⟨s,alignedPay⟩|⟨⟨s,o0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with y|y;exact w15 ACt 5 J m n t x u4 d h.bi ezr erz boost0 t0 y0 s y;exact w16 ACF 14 J m n t x u4 h.bi u2 ut ez ezr erz boost0 t0 y0 l y;rcases alignedPay with y|⟨y,i0⟩;exact w15 ACv 17 J m n t x u4 d h.bi ezr erz boost0 t0 y0 o0 y;exact w15 ACv 18 J m n t x d h.bi u2 un ezr erz boost0 t0 y0 y i0;exact w15 ACv 19 J m n t x u3 d h.bi ezr erz u9 boost0 t0 y0 f0 s;rcases alignedPay with y|y;exact w15 ACv 20 J m n t x d h.bi u2 ezr erz boost0 t0 y0 f0 s y;exact w15 ACt 1 J m n t x u3 d h.bi u2 ezr erz u9 boost0 t0 y0 y;rcases alignedPay with y|y;exact w15 ACt 15 J m n t x d h.bi ezr erz u9 boost0 t0 y0 f0 s y;exact w15 ACt 2 J m n t x u3 d h.bi u2 ezr erz u9 boost0 t0 y0 y
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact w15 ACv 21 J m n t v3 u3 h.bi ezr boost0 t0 y0 o f0 h0 ve vr
  ·have tf:4*(k-r+w)≤ -32:=by clear J;omega
   rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩
   ·rcases h.fix with l|⟨l,g0,n0⟩;rcases splitGap53 h.q.hp (by decide) (3) with j|j;exact w15 ACv 22 J m n t u8 h.bi u7 ut uk ez kwz boost0 boost1 tf y0 j;rcases splitMultiple53 hb0 (by decide) (-2) with s|s;exact w15 ACv 23 J m n t u8 h.bi h.so u7 ut rb kwz boost0 y0 o l s;rcases h.zeros60 with ⟨y,i0⟩|⟨y,i0⟩|⟨y,i0,q0,u0⟩|⟨y,i0,q0,u0⟩|⟨y,i0,q0,u0⟩|⟨y,i0,q0,u0⟩|⟨y,i0,q0,u0⟩;exact q1 Afw 1 l y;rcases splitGap53 (remAeps73 a) (by decide) (0) with e0|e0;rcases step53 r (8) with j0|j0;exact w15 ACv 24 J m n t v3 h.bi h.so u7 ut boost0 y0 o l j s j0;exact w17 AC1 2 J m n t u8 v3 h.bi u7 ut ay boost0 y0 o l s i0 e0 j0;rcases step53 k (0) with j0|j0;exact w15 ACv 25 J m n t x v3 h.b0 h.so u7 ut boost0 y0 l j s j0;exact w15 ACv 26 J m n t u8 v3 h.bi u7 ut boost0 y0 o l j s j0;exact w16 ACL 13 J m n t u8 h.b0 h.so u7 av rb boost0 boost1 tf y0 i0 q0 u0;exact w16 ACL 14 J m n t x v3 h.bi u7 ut ez erz boost0 tf y0 l i0 q0;exact w15 ACv 27 J m n t u8 h.q.hs h.so u7 v6 av boost0 tf y0 o i0 q0;exact w16 ACL 15 J m n t u8 h.b0 h.so av rb ez boost0 boost1 tf y0 i0 q0 u0;exact w16 ACL 16 J m n t u8 h.b0 h.so av rb ez boost0 boost1 tf y0 i0 q0 u0;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases splitGap53 h.q.hp (by decide) (3) with s|s;exact w16 ACL 17 J m n t u8 h.bi u7 av uk ez kwz boost0 boost1 tf y0 n0 s;rcases splitGap53 h.modT (by decide) (0) with y|y;exact q2 Afy 2 l j y;exact w16 ACL 18 J m n t u8 h.bi h.so u7 v6 un kwz az boost1 y0 o s y;rcases splitGap53 h.q.hp (by decide) (3) with s|s;exact w16 ACL 19 J m n t u8 h.bi u7 uk ez kwz boost0 boost1 tf y0 n0 r0 s;exact w16 ACL 20 J m n t u8 h.bi uv uk ez boost0 boost1 tf y0 n0 j r0 s
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
    rcases h.neg hz with l|⟨l,g0⟩;exact w15 ACv 28 J m n t h.b0 h.so u7 v6 av boost0 tf y0 p0 s0 ve l;rcases splitGap53 h.q.hp (by decide) (4) with j|j;exact q5 ACd 1 tf o ve g0 j;rcases splitMultiple53 hb0 (by decide) (-2) with s|s;exact w15 ACv 29 J m n t h.bi h.so u7 v6 av kwz boost0 y0 p0 ve g0 s;exact w15 ACv 30 J m n t x v3 u3 h.bi v6 av boost0 y0 p0 l j s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨l,j⟩|⟨l,j⟩;rcases more (by clear J;omega) with o|o;exact w16 ACL 21 J h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.b0 h.so h.pay.pos m av hg ie boost0 l j o;exact w16 ACL 22 J h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so m uv av hg ie boost0 l j o;rcases hf with o|o;exact w17 AC1 3 J h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.so m uv av hg lf boost0 boost1 l j o;exact w16 ACL 23 J h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.so h.pay.pos m av ie ef her boost0 j o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have n:=h.pay.floor
  have d:=h.q.hc
  have u0:=h.q.he.1
  have u1:=h.q.hi
  have u2:=h.q.hv.2
  have u3:=h.q.ha
  have u5:=h.q.he.2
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
   ·rcases nu with o|o;exact w17 AC1 4 J d u5 u3 h.bi h.so m n av hg ie hs boost0 lmu xmu wax0 wax1 o;exact w17 AC1 5 J d u0 u1 u2 u3 h.q.hK h.q.hs h.bi n um hg hX boost0 lmu wax0 wax1 o
   ·rcases nu with o|o;exact w17 AC1 6 J d u0 u3 h.bi h.so m n av hg hs rv boost0 xmu wax0 wax1 wax3 o;exact w18 AC7 30 J d u0 u1 u2 h.bi h.so n ut av hg hk boost0 boost1 xmu wax0 wax1 wax3 o
   ·rcases nu with o|o
    ·exact w17 AC1 7 J d u0 u3 h.bi h.so m n av hg hs rv boost0 lmu xmu wax0 wax3 o
    ·rcases splitGap53 h.q.hp (by decide) (7) with l|l
     ·rcases h.cash67 with j|⟨j,h0⟩;exact w17 AC1 8 J d u5 u2 h.bi h.so m ut hg hk boost0 lmu xmu wax0 wax3 o l j;rcases step53 k (4) with s|s;exact w16 ACL 24 J d u2 h.so m um uv hg hk boost0 lmu xmu wax0 wax3 o l s;exact w18 AC7 31 J d u5 h.b0 h.so ut av hg hs boost0 boost1 lmu xmu wax0 wax3 o l h0 s
     ·rcases step53 k (5) with j|j
      ·exact w17 AC1 9 J h.q.hv.1 h.b0 h.so m ut cm ie hk boost0 boost1 lmu xmu wax0 wax3 o l j
      ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
       ·rcases h.fix with a0|⟨a0,i0,q0⟩;exact w17 AC1 10 J d u0 u1 h.bi m ut hs boost0 lmu xmu wax0 wax3 o l j s a0;exact w18 AC9 0 J u5 u1 h.so uv av cm ie hk boost0 boost1 lmu xmu wax0 wax3 o l j q0
       ·have vr:=hv s
        exact w16 ACL 25 J u1 u2 h.bi h.so m av cm ie hk boost0 g0x0 wax1 wax2 wax3 l o0
   ·rcases nu with o|o
    ·exact w17 AC1 11 J d u0 u1 h.q.hs h.bi h.so h.limit m av cm hs rv boost0 lmu xmu wax2 o
    ·rcases h.vCases with l|⟨l,x,n0,f0,c1,i1⟩
     ·exact w15 ACv 31 J u1 h.bi h.so m ur cm ie hk rv boost0 g0x0 wax0 wax1 wax2 l
     ·have vr:=hv l
      exact w16 ACL 26 J u1 h.bi h.so n av cm ie hk rv boost0 g0x0 wax0 wax1 wax2 x vr
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o
   ·exact w17 AC1 12 J u0 u3 h.bi h.so m n av cm hs hL rv boost0 lmu xmu g0x0 y o
   ·rcases h.bucket hg with l|⟨l,x⟩|⟨l,x⟩|⟨l,x⟩
    ·exact q1 ACb 0 g0x0 l
    ·exact w17 AC1 13 J u0 h.q.hv.1 u2 h.bi h.so n uv av hk rv boost0 lmu xmu g0x0 y o x
    ·rcases nearDiv53 nuq with j|⟨j,h0⟩
     ·exact w17 AC1 14 J u0 u3 h.bi h.so m n uv hk rv boost0 lmu xmu y o l x j
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·exact w16 ACL 27 J u1 h.bi h.so m ur ie hk rv boost0 xmu y l x j h0 s
      ·have vr:=hv s
       exact w17 AC1 15 J u1 h.bi h.so n av ie hk rv boost0 xmu y l x j h0 o0 vr
    ·exact w17 AC1 16 J u0 h.q.hv.1 u2 h.bi h.so h.limit n av cm hk rv boost0 lmu xmu y o x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hX
  have t:=h.pay.pos
  have x:=h.q.hL
  have u1:=h.q.he.1
  have u2:=high.w2
  have u3:=high.w5
  have u4:=h.q.ha
  have u5:=h.q.hc
  have u6:=h.pay.floor
  have u7:=h.q.he.2
  have u8:=h.q.hi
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
   ·exact w16 ACL 28 J u5 u1 u4 h.b0 h.so t u6 av hg hw m boost0 wax0 wax1 wax2 wax3
   ·exact w16 ACL 29 J u5 x u1 u4 h.b0 h.so t u6 av hg hw m boost0 wax0 wax1 wax2
   ·exact w16 ACL 30 J u5 n u7 u8 h.q.hK h.b0 t av hg ie la m boost0 wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with o|o;rcases step53 r (28) with l|l;exact w16 ACL 31 J u5 x n h.q.hv.1 u4 h.b0 h.so t av hg m boost0 wax0 wax1 o l;rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩;exact w16 ACN 0 J u5 x n u8 h.b0 t av hg la m boost0 wax0 wax1 o l j;exact q6 AfG 19 u7 hg m wax0 o h0 k0;exact w16 ACN 1 J x n u8 h.bi h.so t uv av cm ie m boost0 g0x0 wax0 wax1 o
   ·exact w16 ACN 2 J u5 u1 u4 h.b0 h.so t u6 av hg hw m boost0 wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with o|o;rcases step53 k (20) with l|l;rcases splitGap53 h.q.hp (by decide) (10) with j|j;exact w16 ACN 3 J u5 x h.q.hv.2 u4 h.b0 h.so t av hg la m boost0 wax0 wax1 wax2 j;exact w16 ACN 4 J x h.q.hv.1 h.b0 h.so t av cm ie m u3 boost0 wax0 wax1 wax2 l j;rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩;rcases step53 r (22) with s|s;exact q5 ACd 2 u4 hg m wax0 l s;rcases h.uCases with a0|⟨a0,i0,q0,u0,n1⟩;exact w16 ACN 5 J x u8 h.bi h.so t cm la m boost0 g0x0 wax1 wax2 o j s a0;exact w16 ACN 6 J u5 x u7 h.b0 h.so t u6 av hg m boost0 wax0 wax1 wax2 o q0;exact q6 ACf 1 u7 hg m wax0 o h0 k0;exact w16 ACN 7 J x u8 h.bi h.so t uv av cm ie m boost0 g0x0 wax0 wax1 wax2 o
   ·rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩;rcases h.mains60 high with ⟨l,d⟩|⟨l,d,n0,f0⟩|⟨l,d,n0,f0⟩|⟨l,d,n0,f0,c1⟩|⟨l,d,n0,f0,c1⟩;exact w17 AC1 17 J n u1 u4 h.bi av cm ie lm u2 u3 boost0 boost1 g0x0 wax0 wax1 wax2 d;rcases splitGap53 h.q.hp (by decide) (10) with j|j;rcases step53 p (53) with s|s;exact w16 ACN 8 J n u7 h.q.hv.2 u4 h.bi av cm lm boost0 wax0 wax1 wax2 d f0 j s;exact w16 ACN 9 J u5 n h.bi un av hg lm m u2 boost0 wax0 wax1 wax2 n0 j s;exact w17 AC1 18 J n u1 h.bi ut cm ie lm m boost0 g0x0 wax0 wax1 wax2 o l f0 j;exact w17 AC1 19 J n u7 h.bi ut av cm lm m boost0 g0x0 wax0 wax1 wax2 o l d f0;exact w17 AC1 20 J n u1 u4 h.bi ut cm ie lm u2 u3 boost0 g0x0 wax0 wax1 wax2 l f0;exact w17 AC1 21 J n u1 h.q.hv.1 u4 h.bi ut cm ie u2 u3 boost0 g0x0 wax0 wax1 wax2 l f0;rcases h.mains60 high with ⟨l,d⟩|⟨l,d,n0,f0⟩|⟨l,d,n0,f0⟩|⟨l,d,n0,f0,c1⟩|⟨l,d,n0,f0,c1⟩;exact q1 Afw 1 z0 l;exact w16 ACN 10 J n u8 h.bi av cm ie m u2 boost0 g0x0 wax0 wax1 wax2 o p0 f0;exact w16 ACN 11 J n u7 u8 h.bi av cm m u2 boost0 g0x0 wax0 wax1 wax2 o p0 f0;exact w16 ACN 12 J n u1 h.bi av cm ie lm u2 u3 boost0 g0x0 wax0 wax1 wax2 f0 c1;exact w16 ACN 13 J n u1 h.bi av cm ie lm u2 u3 boost0 g0x0 wax0 wax1 wax2 f0 c1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w17 AC1 22 J x n u1 h.bi t u6 ut av cm lm u2 u3 boost0 boost1 g0x0 wax0 y7
    ·exact w17 AC1 23 J x n u1 h.bi t u6 ut av cm lm u2 u3 boost0 boost1 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AC1 24 J x n u1 h.so t u6 av la lb m u2 u3 boost0 boost1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 ACN 14 J x n h.b0 h.so t u6 av ie la m u2 u3 boost0 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 AC1 25 J x n u1 h.q.hs h.so t u6 av la lb m u2 u3 boost0 boost1 g0x1 y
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
theorem F32Case73x82cAllb8m0u1:RulesB72 .f 32 ⟨302010598874448928930171725126553942891435040,224783315121039717356218917007599706821613440,-306815421495652497876132764902714000469617280,58552139570094313621760485837463800965815804,153756862674200442472584460149470368698941572,-212309002244294756094344945986934169664757376,-13130663330447107987455021079494331056315780,0,47182466286452782680885587865425125876335702,222475219057418387458924611961759855685946240,4938726200661235346677529357762631445144576,14050493181391420738365173965767282816609904,-115053521492613953006624156739600577225609994,0,9104019420464828801287044240973008524595956,0,2621248127025154593382532659190284770907539⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.he.1
  have y:=h.q.hv.2
  have d:=h.q.hr
  have u1:=h.limit
  have u2:=h.q.hv.1
  have u3:=h.pay.pole.1
  have u6:=h.pay.pos
  have u7:=h.q.hi
  have u8:=h.q.he.2
  have u9:=hz.hw
  have v2:=h.q.ha
  have v3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32∨0≤4*(k-r+w):=by omega
  refine LB fun J=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact w14 ACr 1 J m u7 h.bi u6 u3 re un ezr erz boost0 t0 l0 y0
  ·rcases h.noGPay with o|⟨o,p0⟩|o
   ·rcases h.zeros60 with ⟨l,g0⟩|⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩
    ·exact w15 ACx 0 J m n y h.bi u6 re ut av erz u9 boost0 boost1 t0 y0 g0
    ·exact w15 ACx 1 J m n t h.bi u1 ut av rb ez boost0 boost1 t0 y0 o g0
    ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 l j;exact w15 ACx 2 J m n y v2 h.bi u1 ut ez boost0 boost1 t0 y0 o f0 j;exact w15 ACt 16 J m n t u2 d h.bi u3 ezr erz boost0 t0 y0 f0 j;exact w15 ACt 0 J m n t u2 y h.bi u1 ut ezr erz boost0 t0 y0 l j;exact w15 ACt 6 J m n t u2 h.bi u1 u3 un ezr erz boost0 t0 y0 j h0;exact w15 ACx 3 J m n t u2 y d h.bi ut erz boost0 t0 y0 l f0 j;exact w15 ACx 4 J m n t u2 y d h.bi u1 ut ezr erz boost0 t0 y0 j;exact w15 ACx 5 J m n t u2 y d h.bi u1 ut ezr erz boost0 t0 y0 j
    ·rcases h.zero66 with j|j|j|j;exact q1 Afw 1 l j;exact w15 ACx 6 J m n u8 u2 y h.bi u1 ut boost0 boost1 t0 y0 o f0 j;rcases h.alignedZero73 l g0 with ⟨s,alignedPay⟩|⟨⟨s,o0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with x|x;exact w15 ACx 7 J m n u2 d h.bi u3 ezr erz boost0 t0 y0 o f0 s x;exact w15 ACt 0 J m n t u2 y h.bi u1 ut ezr erz boost0 t0 y0 l x;rcases alignedPay with x|⟨x,i0⟩;exact w15 ACx 8 J m n t d h.bi u3 un ezr erz boost0 t0 y0 o s x;exact w15 ACx 9 J m n t u2 y d h.bi u1 u3 ezr erz boost0 t0 y0 i0;exact w15 ACx 10 J m n t u2 h.bi re ut ezr erz boost0 t0 y0 f0 s;rcases alignedPay with x|x;exact w15 ACx 11 J m n d h.bi u3 ezr erz boost0 t0 y0 o f0 j s x;exact w15 ACt 17 J m n t u2 y d h.bi u1 u3 ezr erz boost0 t0 y0 x;rcases alignedPay with x|x;exact w15 ACx 12 J m n d h.bi u3 ezr erz u9 boost0 t0 y0 o f0 s x;exact w15 ACx 13 J m n t u7 d h.bi u1 ut ez erz boost0 t0 y0 l x;exact w15 ACx 14 J m n u8 d h.bi ut av ez erz boost0 t0 y0 o f0 j
    ·exact w15 ACx 15 J m n u2 y h.bi ut ezr erz boost0 t0 y0 l n0 f0
    ·rcases h.alignedZero73 l g0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with s|s;exact w15 ACx 16 J m n t d h.bi u3 ezr erz boost0 t0 y0 o f0 j s;exact w15 ACt 0 J m n t u2 y h.bi u1 ut ezr erz boost0 t0 y0 l s;rcases alignedPay with s|⟨s,o0⟩;exact w15 ACx 17 J m n y d h.bi u3 re un ezr boost0 t0 y0 o f0 s;exact w15 ACt 6 J m n t u2 h.bi u1 u3 un ezr erz boost0 t0 y0 s o0;exact w15 ACx 18 J m n t y d h.bi ut erz boost0 t0 y0 o l f0 j;rcases alignedPay with s|s;exact w15 ACx 19 J m n t y h.bi u3 re un ezr boost0 t0 y0 o f0 s;exact w15 ACx 20 J m n t y h.bi u1 re ut ezr erz boost0 t0 y0 l s;rcases alignedPay with s|s;exact w15 ACx 21 J m n t d h.bi ut ez ezr erz boost0 t0 y0 l j s;exact w15 ACt 18 J m n t u7 y d h.bi u1 ut erz boost0 t0 y0 l s
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.alignedZero73 l g0 with ⟨s,alignedPay⟩|⟨⟨s,o0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with x|x;exact w15 ACx 22 J m n d h.bi u3 rb ezr erz boost0 t0 y0 o f0 s x;exact w15 ACt 0 J m n t u2 y h.bi u1 ut ezr erz boost0 t0 y0 l x;rcases alignedPay with x|⟨x,i0⟩;exact w15 ACx 23 J m n d h.bi u3 re un ezr az boost0 t0 y0 o f0 x;exact w15 ACt 6 J m n t u2 h.bi u1 u3 un ezr erz boost0 t0 y0 x i0;exact w15 ACx 24 J m n t u2 y h.bi u3 re ezr erz boost0 t0 y0 f0 s;rcases alignedPay with x|x;exact w15 ACx 25 J m n t u7 h.bi u3 re un ezr boost0 t0 y0 o f0 x;exact w15 ACx 26 J m n t y h.bi u1 re ut erz boost0 t0 y0 o l x;rcases alignedPay with x|x;exact w15 ACx 27 J m n t d h.bi ut ezr erz boost0 t0 y0 l f0 s x;exact w15 ACt 18 J m n t u7 y d h.bi u1 ut erz boost0 t0 y0 l x
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact w15 ACx 28 J m n h.bi h.so u3 av ez az boost0 t0 y0 o f0 h0 vr
   ·exact w15 ACx 29 J m n v2 h.bi u1 u6 ez ezr erz u9 boost0 boost1 t0 y0 p0
   ·rcases h.zeros60 with ⟨l,g0⟩|⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩;exact w15 ACx 30 J m n t v2 h.bi u6 ez ezr erz u9 boost0 boost1 t0 y0 g0;exact w15 ACx 31 J m n u8 y h.bi u1 u3 rb ezr erz boost0 t0 y0 o g0;rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 l j;exact w15 ACz 0 J m n h.bi h.so u1 v3 rb ez ezr boost0 boost1 t0 y0 o j;exact w15 ACt 16 J m n t u2 d h.bi u3 ezr erz boost0 t0 y0 f0 j;exact w15 ACt 0 J m n t u2 y h.bi u1 ut ezr erz boost0 t0 y0 l j;exact w15 ACz 1 J m n t y d h.bi u1 u3 ezr erz boost0 t0 y0 j h0;exact w15 ACz 2 J m n t y d h.bi u6 ut erz boost0 t0 y0 l n0 j;exact w15 ACz 3 J m n t u2 y h.bi u1 re ut ezr erz boost0 t0 y0 j;exact w15 ACt 7 J m n t y d h.bi u1 ut ezr erz u9 boost0 t0 y0 j;rcases h.zero66 with j|j|j|j;exact q1 Afw 1 l j;exact w15 ACz 4 J m n u8 u7 y h.bi u1 u3 v3 re uv boost0 t0 y0 j;rcases h.alignedZero73 l g0 with ⟨s,alignedPay⟩|⟨⟨s,o0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with x|x;exact w15 ACt 8 J m n t u2 d h.bi ut ezr erz boost0 t0 y0 s x;exact w15 ACt 0 J m n t u2 y h.bi u1 ut ezr erz boost0 t0 y0 l x;rcases alignedPay with x|⟨x,i0⟩;exact w15 ACt 9 J m n t u2 h.bi u3 re ezr erz boost0 t0 y0 o0 x;exact w15 ACz 5 J m n t h.bi u1 u3 re un ezr erz boost0 t0 y0 x i0;exact w15 ACz 6 J m n t d h.bi ut ezr erz boost0 t0 y0 l f0 s;rcases alignedPay with x|x;exact w15 ACz 7 J m n t d h.bi ut ezr erz boost0 t0 y0 l f0 s x;exact w15 ACz 8 J m n t y d h.bi u1 ut ezr erz u9 boost0 t0 y0 x;rcases alignedPay with x|x;exact w15 ACz 9 J m n t d h.bi ut ezr erz boost0 t0 y0 l f0 s x;exact w15 ACt 7 J m n t y d h.bi u1 ut ezr erz u9 boost0 t0 y0 x;rcases h.zero67 with s|s|s|⟨s,o0⟩|s|s|s;exact q1 Afw 1 l s;exact w15 ACz 10 J m n u8 h.bi u6 rb ez ezr erz boost0 t0 y0 o j s;exact w15 ACz 11 J m n t u7 u2 h.bi ut av erz boost0 t0 y0 f0 j s;exact w16 ACN 15 J m n v2 h.bi u3 h.oddLimit yn ezr erz az boost0 t0 y0 f0 j o0;exact w15 ACz 12 J m n y v2 h.bi u3 av erz boost0 t0 y0 n0 f0 j s;exact w15 ACz 13 J m n t v2 h.bi u3 ezr erz az boost0 t0 y0 f0 j s;exact w15 ACz 14 J m n t v2 h.bi ut ezr erz boost0 t0 y0 l f0 j s;exact w15 ACz 15 J m n t u2 h.bi ut ez ezr erz boost0 t0 y0 l n0 f0;rcases h.alignedZero73 l g0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with s|s;exact w15 ACt 8 J m n t u2 d h.bi ut ezr erz boost0 t0 y0 j s;exact w15 ACz 16 J m n t u2 y d h.bi u1 ut erz boost0 t0 y0 l s;rcases alignedPay with s|⟨s,o0⟩;exact w15 ACt 9 J m n t u2 h.bi u3 re ezr erz boost0 t0 y0 h0 s;exact w15 ACz 17 J m n t u2 y h.bi u1 re ut ezr erz boost0 t0 y0 o0;exact w15 ACz 18 J m n t y d h.bi ut ezr erz u9 boost0 t0 y0 f0 j;rcases alignedPay with s|s;exact w15 ACz 19 J m n t u2 h.bi u3 re ezr erz boost0 t0 y0 f0 j s;exact w15 ACz 20 J m n t u2 y h.bi u1 u3 re ezr erz boost0 t0 y0 s;rcases alignedPay with s|s;exact w15 ACz 21 J m n t d h.bi ut ezr erz u9 boost0 t0 y0 f0 j s;exact w15 ACz 22 J m n t y d h.bi u1 u3 ezr erz u9 boost0 t0 y0 s;rcases h.alignedZero73 l g0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with s|s;exact w15 ACt 8 J m n t u2 d h.bi ut ezr erz boost0 t0 y0 j s;exact w15 ACt 0 J m n t u2 y h.bi u1 ut ezr erz boost0 t0 y0 l s;rcases alignedPay with s|⟨s,o0⟩;exact w15 ACt 9 J m n t u2 h.bi u3 re ezr erz boost0 t0 y0 h0 s;exact w15 ACz 23 J m n t y h.bi u1 re ut ezr erz boost0 t0 y0 s o0;exact w15 ACz 24 J m n t y d h.bi ut ezr erz u9 boost0 t0 y0 f0 j;rcases alignedPay with s|s;exact w15 ACz 25 J m n t u2 h.bi u3 un ezr erz boost0 t0 y0 f0 j s;exact w15 ACt 17 J m n t u2 y d h.bi u1 u3 ezr erz boost0 t0 y0 s;rcases alignedPay with s|s;exact w15 ACz 26 J m n t d h.bi ut ezr erz u9 boost0 t0 y0 f0 j s;exact w15 ACt 7 J m n t y d h.bi u1 ut ezr erz u9 boost0 t0 y0 s
  ·have tf:4*(k-r+w)≤ -32:=by clear J;omega
   rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩
   ·rcases h.fix with l|⟨l,g0,n0⟩;rcases splitGap53 h.q.hp (by decide) (3) with j|j;exact w14 ACr 2 J m n u8 h.bi u6 ut uk ez kwz boost0 tf y0 l j;rcases splitMultiple53 hb0 (by decide) (-2) with s|s;exact w14 ACr 3 J m n u8 u7 h.bi h.so u6 ut ez kwz boost0 y0 l s;rcases h.zeros60 with ⟨x,i0⟩|⟨x,i0⟩|⟨x,i0,q0,u0⟩|⟨x,i0,q0,u0⟩|⟨x,i0,q0,u0⟩|⟨x,i0,q0,u0⟩|⟨x,i0,q0,u0⟩;exact q1 Afw 1 l x;rcases splitGap53 (remAeps73 a) (by decide) (0) with e0|e0;rcases step53 r (8) with j0|j0;exact w14 ACr 4 J m n u7 h.bi h.so u6 ut boost0 y0 o l j s j0;exact w16 ACN 16 J m n u8 u7 h.bi u6 ut ay boost0 y0 o l s i0 e0 j0;rcases step53 k (0) with j0|j0;exact w14 ACr 5 J m n t u7 h.bi h.so u6 ut boost0 y0 l j s j0;exact w14 ACr 6 J m n u8 u7 h.bi u6 ut boost0 y0 o l j s j0;exact w15 ACz 27 J m n u8 h.b0 h.so ut av rb boost0 boost1 tf y0 i0 q0 u0;exact w15 ACz 28 J m n u8 u7 y h.bi h.so u6 ut boost0 tf y0 l i0 q0;exact w15 ACz 29 J m n u8 h.bi h.so u6 v3 ut uv rb boost0 tf y0 i0 q0;exact w15 ACz 30 J m n u8 h.bi h.so u6 av rb ez boost0 tf y0 i0 q0 u0;exact w15 ACz 31 J m n u8 u7 y h.bi h.so um ut boost0 tf y0 i0 q0 u0;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases splitGap53 h.q.hp (by decide) (3) with s|s;exact w15 ACB 0 J m n u8 h.bi u6 av uk ez kwz boost0 boost1 tf y0 n0 s;rcases splitGap53 h.modT (by decide) (0) with x|x;exact q2 Afy 2 l j x;exact w15 ACB 1 J m n u7 h.bi h.so u6 un av ez kwz boost1 y0 n0 s x;exact w15 ACB 2 J m n u8 h.bi uv uk ez kwz boost0 boost1 tf y0 n0 j r0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
    rcases h.neg hz with l|⟨l,g0⟩;exact w15 ACB 3 J m n h.bi h.so u6 v3 ut av boost0 tf y0 s0 z0 ve l;rcases splitGap53 h.q.hp (by decide) (4) with j|j;exact q5 ACd 1 tf o ve g0 j;exact w15 ACB 4 J m n u7 h.bi u6 u3 av kz boost0 y0 o p0 ve g0 j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.pay.pos
  have x:=h.pay.floor
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases hf with o|o;rcases more (by clear J;omega) with l|l;exact w16 ACF 17 J n s h.q.he.1 h.q.ha h.q.hs h.bi h.so t y x av hg boost0 m j l;exact w16 ACN 17 J n s h.q.he.2 h.bi h.so t x ut av hg ie boost0 boost1 j o l;rcases more (by clear J;omega) with l|l;exact w16 ACF 17 J n s h.q.he.1 h.q.ha h.q.hs h.bi h.so t y x av hg boost0 m j l;exact w16 ACN 18 J n s h.q.he.2 h.q.hv.1 h.bi h.so y x av hg ie boost0 m j o l;rcases hf with o|o;exact w15 ACB 5 J n s h.bi h.so t ut uv hg ie her lf boost0 m j o;exact w16 ACN 19 J n s h.q.ha h.bi t y x av hg ie ef her hw boost0 j o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have n:=h.q.he.1
  have x:=h.q.hc
  have d:=h.pay.floor
  have u1:=h.pay.pole.1
  have u2:=h.q.hv.1
  have u4:=h.q.hv.2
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
   ·rcases nu with o|o;exact w17 AC1 26 J x n h.q.ha h.bi h.so m u1 d av rb hg hs boost0 lmu wax0 wax1 o;exact w17 AC1 27 J x n u2 u4 h.q.ha h.q.hK h.q.hs h.bi u1 d uv hg boost0 lmu wax0 wax1 o
   ·rcases nu with o|o;exact w17 AC1 28 J x n h.q.ha h.bi h.so m u1 d av rb hg hs boost0 wax0 wax1 wax3 o;exact w17 AC1 29 J x h.q.he.2 u2 h.bi h.so u1 d um av hg ie hk boost0 wax0 wax1 wax3 o
   ·rcases nu with o|o
    ·exact w17 AC1 30 J x n h.q.ha h.bi h.so m u1 d av rb hg hs boost0 lmu wax0 wax3 o
    ·rcases splitGap53 h.q.hp (by decide) (7) with l|l
     ·rcases h.cash67 with j|⟨j,h0⟩;exact w16 ACN 20 J x h.q.he.2 h.bi h.so m ut hg ie hk boost0 lmu wax0 wax3 o l j;rcases step53 k (4) with s|s;exact w16 ACN 21 J x u2 u4 h.so m ut hg hk boost0 boost1 lmu wax0 wax3 o l s;exact w17 AC1 31 J x h.q.he.2 u4 h.bi m um av hg hk boost0 lmu wax0 wax3 o l h0 s
     ·rcases step53 k (5) with j|j
      ·exact w16 ACN 22 J u2 h.b0 h.so m ut cm ie hk boost0 boost1 lmu wax0 wax3 o l j
      ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
       ·rcases h.fix with a0|⟨a0,i0,q0⟩;exact w16 ACN 23 J x n h.q.hi h.bi m ut hk boost0 lmu wax0 wax3 o l j s a0;exact w17 AC3 0 J h.q.hi h.bi h.so uv av cm ie hk boost0 boost1 lmu wax0 wax3 o l j q0
       ·have vr:=hv s
        exact w15 ACB 6 J h.q.hi h.bi h.so m ut uv cm ie hk boost0 g0x0 wax1 wax3 l s
   ·exact w15 ACB 7 J n h.q.hi h.bi m u1 ut ur cm hk hs rv boost0 g0x0 wax0 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o;exact w17 AC3 1 J h.q.hL n u2 u4 h.q.ha h.q.hK h.bi u1 d av cm hs boost0 lmu g0x0 y o;rcases h.bucket hg with l|⟨l,g0⟩|⟨l,g0⟩|⟨l,g0⟩;exact q1 ACb 0 g0x0 l;exact w17 AC3 2 J n h.bi h.so h.limit m d ut av hk rv boost0 boost1 lmu g0x0 y o g0;rcases nearDiv53 nuq with j|⟨j,h0⟩;exact w17 AC3 3 J n h.bi h.so m d ut av hk rv boost0 boost1 lmu y o l g0 j;exact w16 ACN 24 J h.q.hi h.bi h.so m ut ur ie hk rv boost0 y o l g0 j h0;exact w18 AC9 1 J n h.bi h.so m h.oddLimit ut yn cm rb hk rv boost0 boost1 lmu y o g0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.pay.pos
  have t:=h.q.he.1
  have x:=high.w2
  have d:=h.q.hL
  have u0:=h.pay.pole.1
  have u1:=h.q.hc
  have u2:=high.w5
  have u3:=h.pay.floor
  have u4:=h.q.hi
  have u5:=h.q.ha
  have u6:=h.q.he.2
  have u7:=h.q.hv.1
  have u9:=h.q.hv.2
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
   ·exact w16 ACN 25 J u1 t h.b0 h.so n u0 av hg la lb m x boost0 wax0 wax1 wax3
   ·exact w16 ACN 26 J u1 d t h.b0 n u3 ut av hg la m x boost0 boost1 wax0 wax2
   ·exact w16 ACN 27 J u1 t u4 u9 h.q.hs n ut av hg la lb m boost0 wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with o|o;exact w16 ACN 28 J u1 d u4 u7 u5 h.b0 n u0 av hg la m boost0 wax0 wax1 o;exact w16 ACN 29 J u1 d u6 u4 h.bi h.so n ut av cm ie m boost0 wax0 wax1 o
   ·exact w16 ACN 30 J u1 t h.q.hs h.so n u0 u3 av hg la m x boost0 wax0 wax1 wax3
   ·rcases step53 r (22) with o|o;rcases splitGap53 h.q.hp (by decide) (10) with l|l;exact w16 ACN 31 J u1 d u6 u5 h.b0 n u0 av hg lm la m boost0 wax0 wax2 l;exact q9 AfO 0 u7 u5 h.b0 h.so hg ie m wax0 o l;rcases h.vCases with l|⟨l,g0,n0,f0,c1,i1⟩;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases splitGap53 h.q.hp (by decide) (11) with s|s;exact w16 ACP 0 J d u4 h.bi h.so n ut cm la m boost0 wax0 wax2 o l j s;exact w16 ACP 1 J d t u4 u5 h.bi h.so n u0 cm m boost0 wax0 wax2 l j s;exact w16 ACP 2 J u1 d t u4 h.bi h.so n ut uv hg m boost0 boost1 wax0 wax2 r0;rcases splitGap53 h.q.hp (by decide) (11) with j|j;exact q6 AfG 8 u6 hg m wax0 g0 f0 j;exact w16 ACP 3 J d u4 h.bi h.so n u0 av cm ie m boost0 g0x0 wax2 g0 f0 j
   ·rcases h.mains60 high with ⟨o,p0⟩|⟨o,p0,w0,s0⟩|⟨o,p0,w0,s0⟩|⟨o,p0,w0,s0,z0⟩|⟨o,p0,w0,s0,z0⟩;exact w16 ACP 4 J t u5 h.bi av cm ie lm x u2 boost0 boost1 g0x0 wax0 wax1 wax2 p0;rcases splitGap53 h.q.hp (by decide) (10) with l|l;rcases step53 p (53) with j|j;exact q8 ACh 0 u6 u7 u9 u5 x wax0 s0 l j;exact w16 ACP 5 J u1 u6 u7 u5 h.bi ut av hg m x boost0 wax0 wax1 wax2 l j;exact w16 ACP 6 J t h.bi ut cm ie lm m x boost0 g0x0 wax0 wax1 wax2 o s0 l;rcases h.vCases with l|⟨l,g0,n0,f0,c1,i1⟩;exact w16 ACP 7 J u6 h.bi ut av cm lm m boost0 g0x0 wax0 wax1 wax2 o p0 s0 l;exact w16 ACP 8 J u6 h.bi u0 u3 av cm m x boost0 g0x0 wax0 wax1 wax2 s0 l g0;exact w16 ACF 18 J t u7 u9 h.bi u0 av cm lm x u2 boost0 g0x0 wax0 wax1 wax2 s0;exact w16 ACF 18 J t u7 u9 h.bi u0 av cm lm x u2 boost0 g0x0 wax0 wax1 wax2 s0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w16 ACP 9 J d t h.bi n u0 u3 ut av cm lm x u2 boost0 g0x0 wax0 y7
    ·exact w16 ACP 10 J d t h.bi n u0 u3 ut av cm lm x u2 boost0 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 ACP 11 J d t h.q.hs n ut av la lb m x u2 boost0 boost1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 ACP 12 J d t h.q.hs n u3 ut av la m x u2 boost0 boost1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 ACP 13 J d t h.q.hs n u3 ut av la lb m x u2 boost0 boost1 g0x1 y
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
theorem F64Case73x108cAllb8m0u1:RulesB72 .f 64 ⟨24332046951658396740510750826423117879089472,24332046951658396740510750826423117879089472,-39162487189724716413545146326484261367600320,5764177270314458478060499533431480326778392,17727945795322082710364449503830621571129928,-23492123065636541188424949037262101897908320,-2057581671233907485244252214608462101437928,0,4464129481062023708277076860558987055818963,39162487189724716413545146326484261367600320,558382882072579399733842856467558273056448,0,-12183728032222425699499831730466938769908504,0,868805271520970485002372891275637956313752,330858559400479368442229234199845700423102,257197708931236855138788415425494994779473⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.he.1
  have u1:=h.q.hv.2
  have u2:=h.q.hr
  have u3:=h.limit
  have u5:=h.pay.pos
  have u6:=hz.hw
  have u8:=h.q.hi
  have u9:=h.q.hv.1
  have v1:=h.q.he.2
  have v2:=h.q.ha
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64∨0≤4*(k-r+w):=by omega
  refine LB fun J=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact w14 ACr 7 J m u8 u5 re un ezr erz boost0 t0 l0 x0 y0
  ·rcases h.noGPay with o|⟨o,p0⟩|o
   ·exact w16 ACP 14 J m n t u9 u1 u5 ut av ez u6 boost0 boost1 t0 y0 o
   ·exact w16 ACF 19 J m n t u1 u3 u5 re ut erz az boost0 boost1 t0 y0 p0
   ·rcases h.zeros60 with ⟨l,g0⟩|⟨l,g0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩|⟨l,g0,n0,f0⟩
    ·exact w16 ACF 19 J m n t u1 u3 u5 re ut erz az boost0 boost1 t0 y0 g0
    ·exact w16 ACF 20 J m n t v2 u3 u5 uv rb ez ezr boost0 boost1 t0 y0 g0
    ·rcases h.zero67plus with j|j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 l j;exact w16 ACP 15 J m n t h.b0 h.so u3 rb ez ezr boost0 boost1 t0 y0 o f0 j;exact w16 ACP 16 J m n t y u9 u2 ut ez erz boost0 t0 y0 l f0 j;exact w16 ACP 17 J m n t y u1 u2 u3 ut erz u6 boost0 t0 y0 l j;exact w15 ACB 8 J m n t y u1 u3 re ezr erz boost0 t0 y0 j h0;exact w16 ACP 18 J m n t y u1 u2 ut ezr erz boost0 t0 y0 l n0 j;exact w15 ACt 10 J m n t y u9 u1 u2 u3 ezr erz boost0 t0 y0 j;exact w15 ACt 3 J m n t y u1 u2 u3 ezr erz u6 boost0 t0 y0 j
    ·rcases h.zero66 with j|j|j|j
     ·exact q1 Afw 1 l j
     ·exact w16 ACF 20 J m n t v2 u3 u5 uv rb ez ezr boost0 boost1 t0 y0 j
     ·rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩
      ·rcases h.alignedZero73 l g0 with ⟨x,alignedPay⟩|⟨⟨x,i0⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with d|d;exact w16 ACP 19 J m n t y u2 ut erz u6 boost0 t0 y0 l f0 x d;exact w16 ACF 21 J m n t y u9 u1 u3 ut ezr erz boost0 t0 y0 l d;rcases alignedPay with d|⟨d,a1⟩;exact w15 ACB 9 J m n t y u2 ezr erz u6 boost0 t0 y0 f0 i0 d;exact w15 ACB 10 J m n t y u2 u3 un ezr erz boost0 t0 y0 d a1;exact w16 ACP 20 J m n t y u1 u2 ut ezr erz boost0 t0 y0 l f0 x;rcases alignedPay with d|d;exact w15 ACB 11 J m n t y u2 ezr erz u6 boost0 t0 y0 f0 x d;exact w15 ACB 12 J m n t y u1 u2 u3 ezr erz u6 boost0 t0 y0 d;rcases alignedPay with d|d;exact w15 ACB 13 J m n t y u2 u3 ezr erz boost0 t0 y0 f0 x d;exact w15 ACt 3 J m n t y u1 u2 u3 ezr erz u6 boost0 t0 y0 d
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       exact w15 ACB 14 J m n t u8 u1 ezr erz boost0 t0 y0 f0 j o0 vr
     ·rcases h.zero67 with s|s|s|⟨s,o0⟩|s|s|s;exact q1 Afw 1 l s;exact w17 AC3 4 J m n t h.b0 h.so h.oddLimit ay rb ez ezr boost0 boost1 t0 y0 o j s;exact w17 AC3 5 J m n t y u2 h.oddLimit ut yn erz boost0 t0 y0 l f0 j s;exact w16 ACP 21 J m n t y v2 h.oddLimit yn ezr erz boost0 t0 y0 f0 j o0;exact w16 ACP 22 J m n t y v2 h.oddLimit yn ezr erz boost0 t0 y0 f0 j s;exact w15 ACB 15 J m n t y v2 av ezr erz boost0 t0 y0 f0 j s;exact w15 ACB 16 J m n t y v2 av ezr erz boost0 t0 y0 f0 j s
    ·exact w16 ACP 23 J m n t u1 re ut ezr erz boost0 t0 y0 l n0 f0
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.neg hz with s|⟨s,o0⟩;rcases h.alignedZero73 l g0 with ⟨x,alignedPay⟩|⟨⟨x,i0⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with d|d;exact w15 ACB 17 J m n t y u2 ezr erz u6 boost0 t0 y0 f0 x d;exact w16 ACP 24 J m n t y u9 u3 ut ez ezr erz boost0 t0 y0 l d;rcases alignedPay with d|⟨d,a1⟩;exact w15 ACB 18 J m n t y u2 ezr erz u6 boost0 t0 y0 f0 i0 d;exact w15 ACt 19 J m n t y u9 u1 u3 re ezr erz boost0 t0 y0 a1;exact w15 ACB 19 J m n t y u1 u2 ezr erz u6 boost0 t0 y0 f0 x;rcases alignedPay with d|d;exact w15 ACB 20 J m n t y u2 un ezr erz boost0 t0 y0 f0 x d;exact w15 ACt 10 J m n t y u9 u1 u2 u3 ezr erz boost0 t0 y0 d;rcases alignedPay with d|d;exact w15 ACB 21 J m n t y u2 ezr erz u6 boost0 t0 y0 f0 x d;exact w15 ACt 3 J m n t y u1 u2 u3 ezr erz u6 boost0 t0 y0 d;rcases h.zero67 with x|x|x|⟨x,i0⟩|x|x|x;exact q1 Afw 1 l x;exact w16 ACP 25 J m n t h.b0 h.so u3 u5 rb ez ezr boost0 boost1 t0 y0 o x;exact w16 ACP 26 J m n t y u3 u5 h.oddLimit yn ezr erz boost0 t0 y0 s x;exact w16 ACP 27 J m n t y u8 u3 h.oddLimit un yn ezr boost0 t0 y0 s i0;exact w16 ACP 28 J m n t v1 v2 h.oddLimit re av yn boost0 t0 y0 j s x;exact w16 ACP 29 J m n t y u8 u3 h.oddLimit un yn ezr boost0 t0 y0 s x;exact w15 ACB 22 J m n t y u1 u2 u3 ezr erz boost0 t0 y0 s x
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact w15 ACB 23 J m n t u8 u1 ezr boost0 t0 y0 o f0 h0 ve vr
    ·rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩
     ·rcases h.alignedZero73 l g0 with ⟨s,alignedPay⟩|⟨⟨s,o0⟩,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩|⟨s,alignedPay⟩;rcases alignedPay with x|x;exact w15 ACB 24 J m n t y u2 ezr erz u6 boost0 t0 y0 f0 s x;exact w16 ACF 21 J m n t y u9 u1 u3 ut ezr erz boost0 t0 y0 l x;rcases alignedPay with x|⟨x,i0⟩;exact w15 ACB 25 J m n t y u2 u3 ezr erz boost0 t0 y0 f0 o0 x;exact w15 ACt 19 J m n t y u9 u1 u3 re ezr erz boost0 t0 y0 i0;exact w15 ACB 26 J m n t y u1 u2 ezr erz u6 boost0 t0 y0 f0 s;rcases alignedPay with x|x;exact w15 ACB 27 J m n t y u8 u2 ezr erz boost0 t0 y0 f0 s x;exact w15 ACt 10 J m n t y u9 u1 u2 u3 ezr erz boost0 t0 y0 x;rcases alignedPay with x|x;exact w15 ACB 28 J m n t y u2 ezr erz u6 boost0 t0 y0 f0 s x;exact w15 ACt 3 J m n t y u1 u2 u3 ezr erz u6 boost0 t0 y0 x
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
      exact w15 ACB 29 J m n t u8 u1 ezr boost0 t0 y0 o f0 h0 ve vr
  ·have tf:4*(k-r+w)≤ -64:=by clear J;omega
   rcases h.vCases with o|⟨o,p0,w0,s0,z0,h1⟩
   ·rcases h.fix with l|⟨l,g0,n0⟩;rcases splitGap53 h.q.hp (by decide) (7) with j|j;exact w15 ACB 30 J m n t v1 u5 ut uk ez kwz boost0 boost1 tf y0 j;rcases splitMultiple53 hb0 (by decide) (-2) with s|s;exact w15 ACB 31 J m n t v1 v2 h.b0 h.so u5 v7 uv ez kwz boost0 y0 s;rcases h.zeros60 with ⟨x,i0⟩|⟨x,i0⟩|⟨x,i0,q0,u0⟩|⟨x,i0,q0,u0⟩|⟨x,i0,q0,u0⟩|⟨x,i0,q0,u0⟩|⟨x,i0,q0,u0⟩;exact q1 Afw 1 l x;rcases splitGap53 (remAeps73 a) (by decide) (0) with d|d;exact w17 AC3 6 J m n t u8 h.b0 h.so u5 ut ay boost0 y0 o l j s i0 d;rcases step53 k (0) with j0|j0;exact w15 ACD 0 J m n t y h.b0 h.so u5 ut boost0 y0 o l j s j0;exact w15 ACD 1 J m n t v1 u8 u5 ut boost0 y0 o l j s j0;exact w15 ACD 2 J m n t v1 h.b0 h.so u5 v7 uv boost0 tf y0 i0 q0 u0;exact w15 ACD 3 J m n t v1 u8 u1 h.q.hK um boost0 tf y0 i0 q0 u0;exact w16 ACP 30 J m n t u5 v7 uv rb ez az boost0 boost1 tf y0 i0 q0;exact w16 ACP 31 J m n t v1 h.b0 h.so av rb ez boost0 boost1 tf y0 i0 q0 u0;exact w15 ACD 4 J m n t v1 h.q.hs h.b0 h.so av ez boost0 tf y0 i0 q0 u0;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases splitGap53 h.q.hp (by decide) (7) with s|s;exact w16 ACR 0 J m n t v1 u5 av uk ez kwz boost0 boost1 tf y0 n0 s;rcases splitGap53 h.modT (by decide) (0) with x|x;exact q2 Afy 2 l j x;exact w16 ACR 1 J m n t u8 h.b0 h.so u5 un av ez kwz boost1 y0 n0 s x;exact w16 ACR 2 J m n t u5 uv uk ez kwz boost0 boost1 tf y0 n0 j r0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
    rcases h.neg hz with l|⟨l,g0⟩;exact w15 ACD 5 J m n t u1 h.b0 h.so u5 av boost0 tf y0 p0 s0 ve l;rcases splitGap53 h.q.hp (by decide) (8) with j|j;exact q5 ACd 3 tf o ve g0 j;exact w15 ACD 6 J m n t u8 u1 u5 av kz boost0 y0 p0 ve g0 j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases hf with o|o;rcases more (by clear J;omega) with l|l;exact w16 ACR 3 J h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.q.hK h.pay.floor uv hg ie boost0 j o l;exact w16 ACF 22 J h.q.hc h.q.hL h.q.hX h.q.hs h.b0 h.so n uv hg ie lf boost0 boost1 m j l;rcases more (by clear J;omega) with l|l;exact w16 ACR 4 J h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.2 h.q.ha h.q.hs n um hg boost0 m j l;exact w16 ACF 22 J h.q.hc h.q.hL h.q.hX h.q.hs h.b0 h.so n uv hg ie lf boost0 boost1 m j l;exact w16 ACR 5 J h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.so n h.pay.floor uv av hg ie gr boost0 m j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.1
  have n:=h.pay.pos
  have s:=h.q.ha
  have d:=h.q.hc
  have u0:=h.pay.floor
  have u2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with o|o;exact w18 AC9 2 J d m s h.b0 h.so n av rb hg ie hs hL hX boost0 boost1 wax0 wax1 o;exact w17 AC3 7 J d m h.q.hi u2 s h.q.hK h.q.hs u0 uv hg hX boost0 lmu wax0 wax1 o;rcases nu with o|o;exact w18 AC9 3 J d m s h.b0 h.so n av rb hg ie hs boost0 boost1 xmu wax0 wax1 wax3 o;exact w17 AC3 8 J d m s h.b0 h.so n u0 uv hg hk rv boost0 xmu wax0 wax1 wax3 o;rcases nu with o|o;exact w18 AC9 4 J d m s h.b0 h.so n av rb hg ie hs boost0 boost1 lmu xmu wax0 wax3 o;exact w17 AC3 9 J d m h.b0 h.so n u0 uv av hg ie hk boost0 lmu xmu wax0 wax3 o;exact w15 ACD 7 J m h.q.hi h.b0 h.so n ur cm ie hk rv boost0 g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o;exact w18 AC9 5 J m h.q.hi u2 s h.q.hs n av cm rb hs boost0 boost1 lmu xmu g0x0 y o;rcases nearDiv53 nuq with l|⟨l,g0⟩;exact w17 AC3 10 J m s h.b0 h.so n u0 uv cm hk rv boost0 lmu xmu g0x0 y o l;rcases h.bucket hg with j|⟨j,x⟩|⟨j,x⟩|⟨j,x⟩;exact q1 Afw 3 g0x0 j;exact w17 AC3 11 J m u2 h.b0 h.so h.limit n u0 av hk rv boost0 xmu g0x0 y l g0 x;exact w16 ACR 6 J h.q.hi h.q.hs h.b0 h.so n uk ur ie rv boost0 xmu y l g0 j x;exact w17 AC3 12 J m u2 h.b0 h.so h.limit n u0 av cm hk rv boost0 xmu y l g0 x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hX
  have t:=h.pay.pos
  have x:=h.q.he.1
  have d:=h.q.hL
  have u0:=h.q.hc
  have u1:=h.q.hi
  have u2:=high.w2
  have u3:=h.q.ha
  have u4:=h.q.he.2
  have u5:=high.w5
  have u6:=h.pay.floor
  have u9:=h.q.hv.1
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
   ·exact w16 ACR 7 J u0 x h.b0 h.so t av hg ie la hw m boost0 wax0 wax1 wax2 wax3
   ·exact w16 ACR 8 J u0 d x h.b0 h.so t av hg ie la hw m boost0 wax0 wax1 wax2
   ·exact w16 ACR 9 J u0 n x h.b0 h.so t u6 av hg ie la m boost0 wax0 wax1 wax2
   ·rcases step53 r (57) with o|o;exact w16 ACR 10 J u0 d n u9 u3 h.b0 h.so t av hg ie m boost0 wax0 wax1 o;rcases h.vCases with l|⟨l,g0,n0,f0,c1,i1⟩;rcases h.uCases with j|⟨j,h0,r0,k0,d1⟩;rcases step53 k (35) with s|s;exact w16 ACR 11 J u0 d n u9 h.b0 h.so t av cm ie m boost0 wax0 wax1 o s;exact w15 ACD 8 J d n x u1 t cm boost0 g0x0 wax0 wax1 o l j s;exact w16 ACR 12 J u0 d n x u1 h.b0 h.so t av hg ie m boost0 wax0 wax1 r0;exact w16 ACR 13 J u0 d n u4 u1 t un av hg ie m boost0 wax0 wax1 f0
   ·exact w16 ACR 14 J u0 x u3 h.b0 h.so t u6 av hg ie m boost0 wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with o|o;rcases step53 r (44) with l|l;exact w16 ACR 15 J u0 d u9 u3 h.b0 h.so t av hg ie m boost0 wax0 wax1 wax2 l;rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩;rcases h.uCases with s|⟨s,o0,v0,b1,e1⟩;exact w16 ACR 16 J u0 d u1 h.b0 t cm la m boost0 wax0 wax1 wax2 o l j s;exact w16 ACR 17 J u0 d h.b0 h.so t av hg ie lm m boost0 wax0 wax1 wax2 o v0;exact q6 ACf 2 u4 hg m wax0 o h0 k0;rcases h.uCases with l|⟨l,g0,n0,f0,c1⟩;exact w15 ACD 9 J d x u1 h.b0 h.so t cm ie boost0 g0x0 wax0 wax1 wax2 o l;rcases step53 r (46) with j|j;exact w16 ACR 18 J u0 d u9 h.b0 h.so t av hg ie m boost0 wax0 wax1 wax2 n0 j;exact w15 ACD 10 J d x u1 h.b0 h.so t uv cm ie boost0 g0x0 wax0 wax1 wax2 j
   ·rcases h.mains60 high with ⟨o,p0⟩|⟨o,p0,w0,s0⟩|⟨o,p0,w0,s0⟩|⟨o,p0,w0,s0,z0⟩|⟨o,p0,w0,s0,z0⟩;exact w17 AC3 13 J n x u3 av cm ie lm u2 u5 boost0 boost1 g0x0 wax0 wax1 wax2 p0;rcases splitGap53 h.q.hp (by decide) (21) with l|l;rcases step53 r (42) with j|j;exact q5 ACd 4 u4 u3 hg m p0 j;rcases h.vCases with s|⟨s,o0,v0,b1,e1,g1⟩;rcases step53 p (158) with a0|a0;exact q9 ACj 4 u4 u9 ie m g0x0 wax0 p0 s0 l a0;rcases step53 k (53) with e0|e0;exact w17 AC3 14 J n ut cm m boost0 g0x0 wax0 wax1 wax2 o w0 l j s a0 e0;exact w16 ACR 19 J u0 n u4 u1 un av hg m boost0 wax0 wax1 wax2 s0 l e0;exact w16 ACR 20 J u0 n u4 h.q.hv.2 av m u2 boost0 wax0 wax1 wax2 s0 l s o0;rcases h.vCases with j|⟨j,h0,r0,k0,d1,f1⟩;rcases h.highCash64 high with ⟨s,o0⟩|s|⟨s,o0,v0,b1⟩|⟨s,o0,v0,b1⟩;exact w17 AC3 15 J n u1 u3 av cm m u2 u5 boost0 boost1 g0x0 wax0 wax1 wax2 p0 o0;exact w17 AC3 16 J n x u1 ut cm ie m boost0 g0x0 wax0 wax1 wax2 o s0 l s;exact w17 AC3 17 J n x u1 ut cm m boost0 g0x0 wax0 wax1 wax2 o p0 j o0 b1;exact w17 AC3 18 J n u1 ut cm m boost0 g0x0 wax0 wax1 wax2 o p0 l j v0 b1;exact w16 ACR 21 J n u1 av cm ie m boost0 g0x0 wax0 wax1 wax2 s0 l j h0;rcases h.vCases with l|⟨l,g0,n0,f0,c1,i1⟩;rcases step53 k (53) with j|j;exact q8 AfK 17 u4 lm m g0x0 wax0 p0 l j;exact w17 AC3 19 J u0 n u4 u1 ut m u2 boost0 wax0 wax1 wax2 o w0 s0 l j;exact w16 ACR 22 J n u1 av cm m u2 boost0 g0x0 wax0 wax1 wax2 w0 s0 l g0;exact w16 ACR 23 J n x av cm ie lm u2 u5 boost0 g0x0 wax0 wax1 wax2 s0 z0;exact w16 ACR 24 J n x u1 h.q.hv.2 h.q.hs av cm lm m boost0 g0x0 wax0 wax1 wax2 s0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w17 AC3 20 J d n x t u6 ut av cm m u2 u5 boost0 boost1 g0x0 wax0 y7
    ·exact w17 AC3 21 J d n x t u6 ut av cm lm u2 u5 boost0 boost1 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 ACR 25 J d n x u3 h.b0 h.so t u6 av m u2 u5 boost0 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 ACR 26 J d n x u3 h.b0 h.so t u6 av m u2 u5 boost0 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 ACR 27 J d n x u3 h.q.hs h.b0 u6 av ie la m u5 boost0 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
