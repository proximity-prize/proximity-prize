import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_big_01

import ProximityPrize.SubmissionBinaryLower.EarlyAux64






import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.ProbePrices72
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Pay73J
namespace ProximityPrize.SubmissionBinaryLower.Pay73J7
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 8000
def AfT:FQ.R:=.eq xv4 (.k 16)
def AfU:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv6)) (.mul (6) (.k 16))
def AfV:FQ.R:=.le xv7 (.k 13)
def AfW:FQ.R:=.eq xv1 (.k 16)
def AfX:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv0) xv5)) (.mul (6) (.k 16))
def AfY:FQ.R:=.le (.sub xv0 xv4) (.mul (2) xk5)
def AfZ:FQ.R:=.eq xv6 (.k 16)
def Af0:FQ.R:=.eq (.mul (4) (.add (.sub xv8 xv5) xv7)) (.mul (6) (.k 16))
def Af1:FQ.R:=.le (.mul (2) (.add xk5 xk1)) (.sub xv5 xv4)
def Af2:FQ.R:=.le xv8 (.k 13)
def Af3:FQ.R:=.le (.mul (2) (.add xk5 xk1)) (.sub xv6 xv5)
def Af4:FQ.R:=.le xv6 (.k 12)
def Af5:FQ.R:=.le (.sub xv2 xv3) xv2
def Af6:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv4))) (.add (.mul (3) (.sub xv2 xv1)) xv5)
def Af7:FQ.R:=.le xv6 (.k 11)
def Af8:FQ.R:=.le (.add (.k 22) xk1) xv6
def Af9:FQ.R:=.le xv3 (.k 12)
def Aga:FQ.R:=.le (.k 16) xv0
def Agb:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (6) (.k 16))
def Agc:FQ.R:=.le (.add (.k 13) xk1) xv4
def Agd:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (520843550297) (.sub xv0 xv1)) (.mul (520843550297) xv1)) (.mul (-958455877721) xv2)) (.mul (373536881248) xv3)) (.mul (418575416893) (.sub xv4 xv5))) (.mul (-728731249180) xv6)) (.mul (-147306666061) (.sub xv7 xv5))) (.mul (179558737857) xv8)) (.mul (91892760948) xv9)) (.mul (16276360853) xv10)) (.mul (3961504706) xv11)) (.mul (15315460158) xv12)) xk0
def Age:FQ.R:=.le (.neg (.k 16)) xv10
def Agf:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv11
def Agg:FQ.R:=.le (.mul (-4) (.k 16)) xv12
def Agh:FQ.R:=.le (.add (.sub xv13 (.mul (2) xv7)) xk1) xv3
def Agi:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3592193596) (.sub xv0 xv1)) (.mul (3592193596) xv1)) (.mul (-9999999700) xv2)) (.mul (2576237525) xv3)) (.mul (2886862715) (.sub xv4 xv5))) (.mul (-5025968972) xv6)) (.mul (-1015955791) (.sub xv7 xv5))) (.mul (1238394327) xv8)) (.mul (633772968) xv9)) (.mul (112256041) xv10)) (.mul (27322006) xv11)) (.mul (105628828) xv12)) xk0
def Agj:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3984967057) (.sub xv0 xv1)) (.mul (3984967057) xv1)) (.mul (-9999999700) xv2)) (.mul (2866962215) xv3)) (.mul (3204577454) (.sub xv4 xv5))) (.mul (-6071539629) xv6)) (.mul (-1118004562) (.sub xv7 xv5))) (.mul (67799782) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (1400273041) xv11)) (.mul (713973212) xv12)) (.mul (124530211) xv13)) (.mul (29057049) xv14)) (.mul (118995535) xv15)) xk0
def Agk:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3988745929) (.sub xv0 xv1)) (.mul (3988745929) xv1)) (.mul (-9999999700) xv2)) (.mul (2866201591) xv3)) (.mul (3206822106) (.sub xv4 xv5))) (.mul (-5991335457) xv6)) (.mul (-1122544058) (.sub xv7 xv5))) (.mul (41759779) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (1391408779) xv11)) (.mul (710452394) xv12)) (.mul (124648301) xv13)) (.mul (29566791) xv14)) (.mul (118408732) xv15)) xk0
def Agl:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul (400) (.sub xv0 xv1)) (.mul (400) xv1)) (.mul (-896) xv2)) (.mul (216) xv3)) (.mul (232) (.sub xv4 xv5))) (.mul (-448) xv6)) (.mul (-184) (.sub xv7 xv5))) (.mul (55) xv8)) (.mul (27) xv9)) xk0
def Agm:FQ.R:=.le (.mul (-2) (.k 16)) xv9
def Agn:FQ.R:=.le (.add (.sub xv10 (.mul (2) xv7)) xk1) xv3
def Ago:FQ.R:=.le (.add xv4 (.mul (2) xv7)) (.mul (2) xv10)
def Agp:FQ.R:=.le xv4 xk9
def Agq:FQ.R:=.le (.mul (5) xv6) (.add (.add (.sub (.add (.mul (4) xv4) (.mul (4) xv3)) (.mul (2) xv2)) (.mul (5) xv1)) xk2)
def Agr:FQ.R:=.le (.sub xv8 (.mul (2) xv9)) (.mul (4) xk0)
def Ags:FQ.R:=.le xv10 (.k 65)
def Agt:FQ.R:=.le (.add xv1 (.mul (3) xv3)) xv4
def Agu:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv5))) (.add (.mul (3) (.sub xv4 xv2)) xv0)
def Agv:FQ.R:=.le (.sub xv7 (.mul (2) xv3)) (.mul (4) xk0)
def Agw:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv3) xv2) xv5)
def Agx:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv5) xv4)) (.mul (6) (.k 16))
def Agy:FQ.R:=.le (.sub xv7 (.mul (2) xv1)) (.mul (4) xk0)
def Agz:FQ.R:=.le (.add (.k 13) xk1) xv6
def AgA:FQ.R:=.le xv5 (.k 12)
def AgB:FQ.R:=.le xv5 (.k 10)
def AgC:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv5))) (.add (.mul (3) (.sub xv3 xv2)) xv0)
def AgD:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv3 xv4)
def AgE:FQ.R:=.le (.sub xv4 xv0) (.mul (2) xk5)
def AgF:FQ.R:=.le xv7 (.k 12)
def AgG:FQ.R:=.le (.add xk5 xk1) xv4
def AgH:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (520843550297) (.sub xv0 xv1)) (.mul (520843550297) xv1)) (.mul (-958455877721) xv2)) (.mul (373536881248) xv3)) (.mul (418575416893) (.sub xv4 xv5))) (.mul (-728731249180) xv6)) (.mul (-147306666061) (.sub xv7 xv5))) (.mul (179558737857) xv8)) (.mul (1000000000010) xv6)) (.mul (-330490888124) xv9)) (.mul (91892760948) xv10)) (.mul (16276360853) xv11)) (.mul (3961504706) xv12)) (.mul (15315460158) xv13)) xk0
def AgI:FQ.R:=.eq xv9 (.k 16)
def AgJ:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3592193596) (.sub xv0 xv1)) (.mul (3592193596) xv1)) (.mul (-9999999700) xv2)) (.mul (2576237525) xv3)) (.mul (2886862715) (.sub xv4 xv5))) (.mul (-5025968972) xv6)) (.mul (-1015955791) (.sub xv7 xv5))) (.mul (1238394327) xv8)) (.mul (6896875887) xv6)) (.mul (-2279354613) xv9)) (.mul (633772968) xv10)) (.mul (112256041) xv11)) (.mul (27322006) xv12)) (.mul (105628828) xv13)) xk0
def AgK:FQ.R:=.le (.mul (16) (.add (.neg xk2) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def AgL:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv9) xv14) xv4)
def AgM:FQ.R:=.le (.mul (5) xv7) (.add (.add (.sub (.add (.mul (4) xv9) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def AgN:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv9))) (.add (.mul (3) (.sub xv15 xv0)) xv6)
def AgO:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv9) xv15) xv4)
def AgP:FQ.R:=.le (.add (.k 11) xk1) xv4
def AgQ:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv16
def AgR:FQ.R:=.le xv16 (.k 71)
def AgS:FQ.R:=.le (.sub xv4 xv6) (.mul (2) xk6)
def AgT:FQ.R:=.le xv5 (.mul (3) (.k 16))
def AgU:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3984967057) (.sub xv0 xv1)) (.mul (3984967057) xv1)) (.mul (-9999999700) xv2)) (.mul (2866962215) xv3)) (.mul (3204577454) (.sub xv4 xv5))) (.mul (-6071539629) xv6)) (.mul (-1118004562) (.sub xv7 xv5))) (.mul (67799782) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (1400273041) xv11)) (.mul (8158112512) xv6)) (.mul (-2544567295) xv12)) (.mul (713973212) xv13)) (.mul (124530211) xv14)) (.mul (29057049) xv15)) (.mul (118995535) xv16)) xk0
def AgV:FQ.R:=.le (.mul (-6) (.k 16)) xv16
def AgW:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv17
def AgX:FQ.R:=.le xv17 (.k 71)
def AgY:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3988745929) (.sub xv0 xv1)) (.mul (3988745929) xv1)) (.mul (-9999999700) xv2)) (.mul (2866201591) xv3)) (.mul (3206822106) (.sub xv4 xv5))) (.mul (-5991335457) xv6)) (.mul (-1122544058) (.sub xv7 xv5))) (.mul (41759779) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (1391408779) xv11)) (.mul (8075613497) xv6)) (.mul (-2540825283) xv12)) (.mul (710452394) xv13)) (.mul (124648301) xv14)) (.mul (29566791) xv15)) (.mul (118408732) xv16)) xk0
def AgZ:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.neg xk2))
def Ag0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (400) (.sub xv0 xv1)) (.mul (400) xv1)) (.mul (-896) xv2)) (.mul (216) xv3)) (.mul (232) (.sub xv4 xv5))) (.mul (-448) xv6)) (.mul (-184) (.sub xv7 xv5))) (.mul (55) xv8)) (.mul (496) xv6)) (.mul (-81) xv9)) (.mul (27) xv10)) xk0
def Ag1:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (56211552) (.sub xv0 xv1)) (.mul (56211552) xv1)) (.mul (-53220640) xv2)) (.mul (17961592) xv3)) (.mul (26022408) (.sub xv4 xv5))) (.mul (-43984000) xv6)) (.mul (-11477896) (.sub xv7 xv5))) (.mul (558562) xv8)) (.mul (6113776) xv9)) (.mul (-13059273) xv10)) (.mul (1756611) xv11)) (.mul (565255) xv12)) (.mul (157589) xv13)) xk0
def Ag2:FQ.R:=.le (.mul (-8) (.k 16)) xv12
def Ag3:FQ.R:=.le (.k 16) xv9
def Ag4:FQ.R:=.le (.mul (-6) (.k 16)) xv12
def Ag5:FQ.R:=.le (.mul (-4) (.k 16)) xv11
def Ag6:FQ.R:=.le (.mul (-8) (.k 16)) xv11
def Ag7:FQ.R:=.le (.mul (-12) (.k 16)) xv11
def Ag8:FQ.R:=.le xv13 (.add xk1 (.sub xv13 xv14))
def Ag9:FQ.R:=.le (.sub xv13 xv14) (.mul (2) xk0)
def Aha:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv12
def Ahb:FQ.R:=.le (.sub xv9 (.k 16)) xv8
def Ahc:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv12
def Ahd:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv13
def Ahe:FQ.R:=.le (.sub (.mul (2) xv9) xv0) xv4
def Ahf:FQ.R:=.le (.add (.mul (2) xv9) xv14) (.add xv7 xv4)
def Ahg:FQ.R:=.le (.mul (-12) (.k 16)) xv12
def Ahh:FQ.R:=.le xv9 xv4
def Ahi:FQ.R:=.le (.mul (2) (.k 16)) xv9
def Ahj:FQ.R:=.eq xv8 xv9
def Ahk:FQ.R:=.eq xv9 (.mul (3) (.k 16))
def Ahl:FQ.R:=.le (.mul (2) xv9) (.mul (3) xv8)
def Ahm:FQ.R:=.le (.mul (4) (.k 16)) xv9
def Ahn:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 16))) xv12
def Aho:FQ.R:=.le (.mul (-5) (.k 16)) xv12
def Ahp:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv9)) xv7) xv4)) xv15
def Ahq:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv14
def Ahr:FQ.R:=.le xv14 (.k 16)
def Ahs:FQ.R:=.le (.mul (2) (.k 16)) xv11
def Aht:FQ.R:=.le xv14 (.mul (2) (.k 16))
def Ahu:FQ.R:=.le (.mul (9) (.k 16)) xv12
def Ahv:FQ.R:=.le xv14 (.mul (3) (.k 16))
def Ahw:FQ.R:=.le (.add xk5 xk1) xv7
def Ahx:FQ.R:=.le (.sub xv15 (.k 16)) xv11
def Ahy:FQ.R:=.le (.mul (15) (.k 16)) xv13
def Ahz:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul (2) xv15)) xv13
def AhA:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul (3) xv16)) xv12
def AhB:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv9)) xv7) xv4)) xv16
def AhC:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv16
def AhD:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul (2) xv16)) xv13
def AhE:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul (3) xv15)) xv12
def AhF:FQ.R:=.le (.sub xv14 (.k 16)) xv11
def AhG:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul (2) xv14)) xv13
def AhH:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv15
def AhI:FQ.R:=.le xv14 (.sub (.mul (4) xv9) (.k 16))
def AhJ:FQ.R:=.le (.mul (4) xv9) xv11
def AhK:FQ.R:=.le (.mul (4) xv9) xv14
def AhL:FQ.R:=.le (.mul (-9) (.k 16)) xv12
def AhM:FQ.R:=.le (.mul (-3) (.k 16)) xv12
def AhN:FQ.R:=.le (.mul (0) (.k 16)) xv12
def AhO:FQ.R:=.le (.sub xv15 (.mul (2) xv5)) (.mul (4) xk0)
def AhP:FQ.R:=.le xv16 (.k 65)
def AhQ:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (4) xv15)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv16
def AhR:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv9))) (.add (.mul (3) (.sub xv14 xv0)) xv6)
def AhS:FQ.R:=.eq xv9 (.mul (2) (.k 16))
def AhT:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def AhU:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def AhV:FQ.R:=.le (.mul (-12) (.k 16)) xv15
def AhW:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 16))) xv15
def AhX:FQ.R:=.le (.mul (-5) (.k 16)) xv15
def AhY:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv8 (.mul (2) xv12)) xv7) xv4)) xv17
def AhZ:FQ.R:=.le (.mul (0) (.k 16)) xv16
def Ah0:FQ.R:=.le (.mul (9) (.k 16)) xv15
def Ah1:FQ.R:=.le (.sub xv17 (.k 16)) xv14
def Ah2:FQ.R:=.le (.mul (15) (.k 16)) xv16
def Ah3:FQ.R:=.le (.mul (4) (.k 16)) xv14
def Ah4:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul (2) xv17)) xv16
def Ah5:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul (3) xv18)) xv15
def Ah6:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv8 (.mul (2) xv12)) xv7) xv4)) xv18
def Ah7:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul (2) xv18)) xv16
def Ah8:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul (3) xv17)) xv15
def Ah9:FQ.R:=.le xv17 (.sub (.mul (4) xv12) (.k 16))
def Aia:FQ.R:=.le (.mul (-9) (.k 16)) xv15
def Aib:FQ.R:=.le (.mul (-3) (.k 16)) xv15
def Aic:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (18) xv10)) (.mul (10) xv5)) xv17
def Aid:FQ.R:=.le xv17 (.k 65)
def Aie:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (4) xv10)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv17
def Aif:FQ.R:=.le xv17 (.k 82)
def Aig:FQ.R:=.le (.add (.k 12) xk1) xv3
def Aih:FQ.R:=.le xv17 (.k 49)
def Aii:FQ.R:=.le (.mul (-8) (.k 16)) xv15
def Aij:FQ.R:=.le xv10 (.add xk1 (.sub xv10 xv11))
def Aik:FQ.R:=.le xv3 (.sub xv10 (.mul (2) xv7))
def Ail:FQ.R:=.le (.sub xv10 xv11) (.mul (2) xk0)
def Aim:FQ.R:=.le (.mul (-2) (.k 16)) xv10
def Ain:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv11
def Aio:FQ.R:=.le xv12 (.k 16)
def Aip:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv11 (.mul (2) xv9)) xv7) xv4)) xv12
def Aiq:FQ.R:=.le xv11 (.k 16)
def Air:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv11
def Ais:FQ.R:=.le xv12 (.mul (2) (.k 16))
def Ait:FQ.R:=.le xv11 (.mul (2) (.k 16))
def Aiu:FQ.R:=.le xv12 (.mul (3) (.k 16))
def Aiv:FQ.R:=.le xv11 (.mul (3) (.k 16))
def Aiw:FQ.R:=.le (.mul (3) (.k 16)) xv10
def Aix:FQ.R:=.le (.sub xv12 (.mul (2) (.k 16))) xv10
def Aiy:FQ.R:=.le (.sub xv11 (.mul (2) (.k 16))) xv10
def Aiz:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv9) xv11) xv4)
def AiA:FQ.R:=.le xv3 xk8
def AiB:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 16))
def AiC:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv3) xv2)) (.mul (3) (.k 16))
def AiD:FQ.R:=.le xv3 (.k 14)
def AiE:FQ.R:=.le (.add xk8 xk1) xv3
def AiF:FQ.R:=.le xk3 xv11
def AiG:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (3) (.k 16))
def AiH:FQ.R:=.le (.sub xv4 xv0) (.mul (2) xk7)
def AiI:FQ.R:=.le (.add xv3 xk1) xv4
def AiJ:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv5) xv6) xv3)
def AiK:FQ.R:=.le (.mul (2) (.add xk7 xk1)) (.sub xv3 xv2)
def AiL:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (4) (.k 16))
def AiM:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (4) (.k 16))
def AiN:FQ.R:=.le (.mul (2) (.add xk5 xk1)) (.sub xv8 xv7)
def AiO:FQ.R:=.le xv7 (.k 19)
def AiP:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv6) xv5)) (.mul (4) (.k 16))
def AiQ:FQ.R:=.le (.sub xv6 xv0) (.mul (2) xk6)
def AiR:FQ.R:=.le (.add (.k 19) xk1) xv5
def AiS:FQ.R:=.le xv11 (.add xk1 (.sub xv11 xv12))
def AiT:FQ.R:=.le (.sub xv11 xv12) (.mul (2) xk0)
def AiU:FQ.R:=.le (.sub xv6 xv7) xv6
def AiV:FQ.R:=.le (.k 16) xv8
def AiW:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv8) xv6) xv9)
def AiX:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv9) xv5)) (.mul (4) (.k 16))
def AiY:FQ.R:=.le (.sub xv9 xv0) (.mul (2) xk6)
def AiZ:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv6 xv7)
def Ai0:FQ.R:=.le xv11 xk1
def Ai1:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv8) xv5) xk1) xv0) xv7) (.sub (.add (.mul (3) xv0) xv1) (.mul (2) xv3))
def Ai2:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (4) (.k 16))
def Ai3:FQ.R:=.le (.sub xv4 xv0) (.mul (2) xk6)
def Ai4:FQ.R:=.eq xv11 xk1
def Ai5:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv6) xv5)) (.mul (5) (.k 16))
def Ai6:FQ.R:=.le (.add (.k 21) xk1) xv5
def Ai7:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (5) (.k 16))
def Ai8:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv11) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def Ai9:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (5) (.k 16))
def Aja:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv9))) (.add (.mul (3) (.sub xv11 xv0)) xv6)
def Ajb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (56211552) (.sub xv0 xv1)) (.mul (56211552) xv1)) (.mul (-53220640) xv2)) (.mul (17961592) xv3)) (.mul (26022408) (.sub xv4 xv5))) (.mul (-43984000) xv6)) (.mul (-11477896) (.sub xv7 xv5))) (.mul (558562) xv8)) (.mul (6113776) xv9)) (.mul (1756611) xv10)) (.mul (565255) xv11)) (.mul (157589) xv12)) xk0
def Ajc:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv12
def Ajd:FQ.R:=.le (.mul (6) (.k 16)) xv13
def Aje:FQ.R:=.le xv14 (.sub (.mul (4) xv10) (.k 16))
def Ajf:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul (2) xv15)) xv13
def Ajg:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv10)) xv7) xv4)) xv16
def Ajh:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul (2) xv16)) xv13
def Aji:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul (2) xv14)) xv13
def Ajj:FQ.R:=.le (.mul (4) xv10) xv14
def Ajk:Int:=167039116
def Ajl:Int:=271199128
def Ajm:Int:=29439488
def Ajn:Int:=135599564
def Ajo:Int:=558562
def Ajp:Int:=449024164
def Ajq:Int:=2535091872
def Ajr:Int:=109288024
def Ajs:Int:=422515312
def Ajt:Int:=91892760948
def Aju:Int:=5269833
def Ajv:Int:=1695765
def Ajw:Int:=18341328
def Ajx:Int:=472767
def Ajy:Int:=4953577308
def Ajz:Int:=1756611
def AjA:Int:=565255
def AjB:Int:=157589
def AjC:Int:=7483627696
def AjD:Int:=14368773264
def AjE:Int:=83519558
def AjF:Int:=5565635116
def AjG:Int:=498593204
def AjH:Int:=2841809576
def AjI:Int:=334078232
def AjJ:Int:=118267164
def AjK:Int:=473634928
def AjL:Int:=6113776
def AjM:Int:=39999998800
def AjN:Int:=26942388
def AjO:Int:=5601092164
def AjP:Int:=498120844
def AjQ:Int:=2855892848
def AjR:Int:=116228196
def AjS:Int:=475982140
def AjT:Int:=16276360853
def AjU:Int:=3961504706
def AjV:Int:=15315460158
def AjW:Int:=2800546082
def AjX:Int:=179558737857
def AjY:Int:=40226025784
def AjZ:Int:=2826275
def Aj0:Int:=787945
def Aj1:Int:=520843547309
def Aj2:Int:=8783055
def Aj3:Int:=1041687094618
def Aj4:Int:=36221174224
def Aj5:Int:=542398256
def Aj6:Int:=249060422
def Aj7:Int:=1427946424
def Aj8:Int:=58114098
def Aj9:Int:=237991070
def Aka:Int:=14544512
def Akb:Int:=1675686
def Akc:Int:=30568880
def Akd:Int:=4789591088
def Ake:Int:=43984000
def Akf:Int:=73423488
def Akg:Int:=1085075003328
def Akh:Int:=633772968
def Aki:Int:=67799782
def Akj:Int:=2792810
def Akk:Int:=367571043792
def Akl:Int:=2782817558
def Akm:Int:=718234951428
def Akn:Int:=65105443412
def Ako:Int:=15846018824
def Akp:Int:=61261840632
def Akq:Int:=262591169090
def Akr:Int:=1197397772
def Aks:Int:=3741813848
def Akt:Int:=15939867108
def Aku:Int:=1355995640
def Akv:Int:=249296602
def Akw:Int:=1420904788
def Akx:Int:=59133582
def Aky:Int:=236817464
def Akz:Int:=120741232152
def AkA:Int:=6950880
def AkB:Int:=271268750832
def AkC:Int:=24767886540
def AkD:Int:=2245120820
def AkE:Int:=12675459360
def AkF:Int:=546440120
def AkG:Int:=2112576560
def AkH:Int:=3901946656
def AkI:Int:=8671190424
def AkJ:Int:=131952000
def AkK:Int:=266929959961
def AkL:Int:=97658165118
def AkM:Int:=-2576237525
def AkN:Int:=-181441981
def AkO:Int:=5229399487
def AkP:Int:=28005460820
def AkQ:Int:=2490604220
def AkR:Int:=14279464240
def AkS:Int:=2711991280
def AkT:Int:=581140980
def AkU:Int:=2379910700
def AkV:Int:=813597384
def AkW:Int:=19999999400
def AkX:Int:=2316960
def AkY:Int:=219920000
def AkZ:Int:=60787296
def Ak0:Int:=69211424
def Ak1:Int:=3861600
def Ak2:Int:=73073024
def Ak3:Int:=36536512
def Ak4:Int:=551356565688
def Ak5:Int:=23769028236
def Ak6:Int:=112256041
def Ak7:Int:=27322006
def Ak8:Int:=105628828
def Ak9:Int:=7483627660
def Ala:Int:=-2866962215
def Alb:Int:=40978741812
def Alc:Int:=-2866201591
def Ald:Int:=15954982596
def Ale:Int:=501117348
def Alf:Int:=2505586740
def Alg:Int:=14259754
def Alh:Int:=2497100
def Ali:Int:=-73073024
def Alj:Int:=752721448
def Alk:Int:=40978736212
def All:Int:=406798692
def Alm:Int:=41759779
def Aln:Int:=4001516980
def Alo:Int:=43633536
def Alp:Int:=459463804740
def Alq:Int:=90422916944
def Alr:Int:=14368774384
def Als:Int:=1238394327
def Alt:Int:=18709069240
def Alu:Int:=10244685453
def Alv:Int:=7969933554
def Alw:Int:=83916758876
def Alx:Int:=5313289036
def Aly:Int:=250558674
def Alz:Int:=7977491298
def AlA:Int:=82883787716
def AlB:Int:=7104523920
def AlC:Int:=5318327532
def AlD:Int:=40247077384
def AlE:Int:=12227552
def AlF:Int:=-4490398
def AlG:Int:=34953088
def AlH:Int:=80849683
def AlI:Int:=44903980
def AlJ:Int:=41903968
def AlK:Int:=7272256
def AlL:Int:=3833823510884
def AlM:Int:=2669299599610
def AlN:Int:=2083374189236
def AlO:Int:=1334649799805
def AlP:Int:=183785521896
def AlQ:Int:=4338793857
def AlR:Int:=266929956973
def AlS:Int:=1041687076702
def AlT:Int:=1627612504992
def AlU:Int:=1077352427142
def AlV:Int:=-39461774563
def AlW:Int:=359117475714
def AlX:Int:=327864072
def AlY:Int:=1267545936
def AlZ:Int:=598487548
def Al0:Int:=36819656352
def Al1:Int:=36819650752
def Al2:Int:=1870906924
def Al3:Int:=7728712575
def Al4:Int:=1400273041
def Al5:Int:=713973212
def Al6:Int:=124530211
def Al7:Int:=29057049
def Al8:Int:=118995535
def Al9:Int:=6071539669
def Ama:Int:=4444344912
def Amb:Int:=42861587160
def Amc:Int:=5778201817
def Amd:Int:=31066137724
def Ame:Int:=2866201591
def Amf:Int:=6073023697
def Amg:Int:=4335595212
def Amh:Int:=7478898060
def Ami:Int:=2157741684
def Amj:Int:=45879057124
def Amk:Int:=42627143640
def Aml:Int:=5011173480
def Amm:Int:=40015169800
def Amn:Int:=83484526740
def Amo:Int:=122898940716
def Amp:Int:=1774007460
def Amq:Int:=4490398
def Amr:Int:=31452352
def Ams:Int:=13059273
def Amt:Int:=53220640
def Amu:Int:=63381048961
def Amv:Int:=1085312693828
def Amw:Int:=1627612504980
def Amx:Int:=37911364233
def Amy:Int:=1050364676360
def Amz:Int:=542537501664
def AmA:Int:=186768440624
def AmB:Int:=3168864840
def AmC:Int:=1748525072
def AmD:Int:=12273218784
def AmE:Int:=9055293556
def AmF:Int:=2301228522
def AmG:Int:=1015955791
def AmH:Int:=163932036
def AmI:Int:=1427946433
def AmJ:Int:=348684588
def AmK:Int:=1427946420
def AmL:Int:=4283839272
def AmM:Int:=747181266
def AmN:Int:=713973210
def AmO:Int:=174342294
def AmP:Int:=8600886645
def AmQ:Int:=1391408779
def AmR:Int:=710452394
def AmS:Int:=124648301
def AmT:Int:=29566791
def AmU:Int:=118408732
def AmV:Int:=326752960
def AmW:Int:=747889806
def AmX:Int:=835195580
def AmY:Int:=93348398052
def AmZ:Int:=30724739379
def Am0:Int:=27122528
def Am1:Int:=-1675686
def Am2:Int:=18268256
def Am3:Int:=5087295
def Am4:Int:=72722560
def Am5:Int:=22989257
def Am6:Int:=1158480
def Am7:Int:=4964992
def Am8:Int:=-2792810
def Am9:Int:=897793689285
def Ana:Int:=81381804265
def Anb:Int:=19807523530
def Anc:Int:=76577300790
def Ane:Int:=-93384220312
def Anf:Int:=538676213571
def Ang:Int:=48829082559
def Anh:Int:=275678282844
def Ani:Int:=11884514118
def Anj:Int:=45946380474
def Ank:Int:=998299185908
def Anl:Int:=449261672556
def Anm:Int:=176507043017
def Ann:Int:=203369031798
def Ano:Int:=32552721706
def Anp:Int:=7923009412
def Anq:Int:=30630920316
def Anr:Int:=6191971635
def Ans:Int:=561280205
def Ant:Int:=136610030
def Anu:Int:=528144140
def Anv:Int:=3778824576
def Anw:Int:=2576237525
def Anx:Int:=20103875888
def Any:Int:=14860731924
def Anz:Int:=1347072492
def AnA:Int:=7605275616
def AnB:Int:=18524010000
def AnC:Int:=18295646352
def AnD:Int:=28052220444
def AnE:Int:=3802637808
def AnF:Int:=673536246
def AnG:Int:=14967255392
def AnH:Int:=7803893312
def AnI:Int:=1494362532
def AnJ:Int:=8567678544
def AnK:Int:=4173145784
def AnL:Int:=4173145766
def AnM:Int:=3414895151
def AnN:Int:=2222172456
def AnO:Int:=15628229636
def AnP:Int:=8003033960
def AnQ:Int:=4262714364
def AnR:Int:=177400746
def AnS:Int:=710452392
def AnT:Int:=7977491858
def AnU:Int:=1495779612
def AnV:Int:=8525428728
def AnW:Int:=354801492
def AnX:Int:=1420904784
def AnY:Int:=3413859931
def AnZ:Int:=417597790
def An0:Int:=1252793370
def An1:Int:=208798895
def An2:Int:=1083898803
def An3:Int:=26772064
def An4:Int:=42196256
def An5:Int:=50903680
def An6:Int:=499006620639
def An7:Int:=144506652910
def An8:Int:=207887701871
def An9:Int:=813806252496
def Aoa:Int:=99768609589
def Aob:Int:=3355653870476
def Aoc:Int:=361691667776
def Aod:Int:=735142087584
def Aoe:Int:=3493974504985
def Aof:Int:=2481104545596
def Aog:Int:=439461743031
def Aoh:Int:=413517424266
def Aoi:Int:=106960627062
def Aoj:Int:=-266929959961
def Aok:Int:=1085075003320
def Aol:Int:=2083374201188
def Aom:Int:=1321963552496
def Aon:Int:=147306666061
def Aoo:Int:=2712687508320
def Aop:Int:=406903126248
def Aoq:Int:=678171877080
def Aor:Int:=103876488
def Aos:Int:=5631226136
def Aot:Int:=2558998643
def Aou:Int:=1870906915
def Aov:Int:=1197397501
def Aow:Int:=2142104196
def Aox:Int:=1534152348
def Aoy:Int:=9999999700
def Aoz:Int:=21852402044
def AoA:Int:=-36819656352
def AoB:Int:=14967255356
def AoC:Int:=9117418452
def AoD:Int:=37854964980
def AoE:Int:=199999994000
def AoF:Int:=44443449120
def AoG:Int:=8888689824
def AoH:Int:=16803276492
def AoI:Int:=7969934114
def AoJ:Int:=8346291532
def AoK:Int:=13659580604
def AoL:Int:=2656644518
def AoM:Int:=871711470
def AoN:Int:=677997820
def AoO:Int:=12323403628
def AoP:Int:=-40978741812
def AoQ:Int:=5089134590
def AoR:Int:=338998910
def AoS:Int:=1111086228
def AoT:Int:=7930684856
def AoU:Int:=8337112192
def AoV:Int:=1426010307
def AoW:Int:=27828175580
def AoX:Int:=2492966020
def AoY:Int:=14209047880
def AoZ:Int:=1670391160
def Ao0:Int:=591335820
def Ao1:Int:=2368174640
def Ao2:Int:=4168556096
def Ao3:Int:=13655439724
def Ao4:Int:=8337112160
def Ao5:Int:=16006067920
def Ao6:Int:=2659163766
def Ao7:Int:=28415056773
def Ao8:Int:=3552261960
def Ao9:Int:=6219006723
def Apa:Int:=3552261970
def Apb:Int:=623241505
def Apc:Int:=592043660
def Apd:Int:=147833955
def Ape:Int:=16696905348
def Apf:Int:=5081650566
def Apg:Int:=15954983716
def Aph:Int:=15787943480
def Api:Int:=106968229
def Apj:Int:=142634912
def Apk:Int:=-83642493
def Apl:Int:=-357693888759
def Apm:Int:=2914924996720
def Apn:Int:=1829849993392
def Apo:Int:=681235158188
def App:Int:=271268750830
def Apq:Int:=295581775494
def Apr:Int:=1208030677186
def Aps:Int:=150932150267
def Apt:Int:=120336600565
def Apu:Int:=1797046690224
def Apv:Int:=706028172068
def Apw:Int:=813476127192
def Apx:Int:=1067719827892
def Apy:Int:=606581827728
def Apz:Int:=2669299581682
def ApA:Int:=-157847098252
def ApB:Int:=792112298141
def ApC:Int:=264037433709
def ApD:Int:=2756782828440
def ApE:Int:=488290825590
def ApF:Int:=118845141180
def ApG:Int:=1436469902856
def ApH:Int:=130210886824
def ApI:Int:=4253524207836
def ApJ:Int:=122523681264
def ApK:Int:=2170150006656
def ApL:Int:=2170150006648
def ApM:Int:=1312955845450
def ApN:Int:=-280152660936
def ApO:Int:=105435765145
def ApP:Int:=108059394459
def ApQ:Int:=138595678784
def ApR:Int:=229018592740
@[reducible] def ApS:List FQ.C:=[⟨[Aga,CN,Agb,Cf,Agc,Af9],[8,-4,1,4,4,8]⟩,⟨[An,AV,Av,Bc,AgG,De],[7,3,1,1,1,2]⟩,⟨[An,V1,Fv,AiC,Ur,AiD],[4,8,-4,1,4,8]⟩,⟨[Aga,CN,Ai9,Ab,DK,Af9],[12,-6,1,-6,2,10]⟩]
theorem ApT:FQ.allOk 5 ApS=true:=by decide +kernel
@[reducible] def ApU:List FQ.C:=[⟨[An,AV,Av,V4,Ia,HI,AgB],[3,2,3,4,1,1,6]⟩,⟨[AJ,Ao,Bg,V4,HH,AgE,C4],[5,3,3,4,1,6,3]⟩,⟨[AJ,BY,V4,AaP,AgT,Ab,AbU],[2,2,4,1,1,-2,2]⟩,⟨[An,Fg,Tr,AaF,LO,Px,BT],[2,1,2,1,2,1,2]⟩,⟨[AJ,V1,BM,AiG,Bs,C5,AiH],[10,12,-6,1,-6,2,10]⟩,⟨[AJ,V1,BM,Ai2,Bs,C5,Ai3],[10,12,-6,1,-6,2,10]⟩]
theorem ApV:FQ.allOk 6 ApU=true:=by decide +kernel
@[reducible] def ApW:List FQ.C:=[⟨[Dt,HB,AfW,AfX,AfY,Tu,Ad8,AL],[4,12,8,-3,4,4,12,12]⟩,⟨[An,GN,V4,CW,HK,Af3,IT,Af4],[3,3,4,3,1,2,3,8]⟩,⟨[An,AV,Af5,V5,FP,Af6,XG,Af7],[3,2,3,4,1,1,3,6]⟩,⟨[An,BX,CQ,CP,AfT,Af8,Af9,AK],[3,3,1,3,2,3,3,2]⟩,⟨[AJ,Ao,Bg,PQ,V6,AgC,Ace,AgD],[5,3,3,3,4,1,6,3]⟩,⟨[AJ,BY,V4,Ep,KD,Ab,A8,Ace],[3,1,2,-1,1,-5,-1,3]⟩,⟨[An,BA,AiI,AiJ,SN,Dn,Lv,AiK],[2,2,1,1,2,-2,1,2]⟩,⟨[AJ,Ao,Av,Vd,AiP,AiQ,AiR,AL],[4,8,2,2,1,4,6,6]⟩,⟨[AJ,Ao,Bg,Aw,By,Ai5,Ace,Ai6],[4,14,6,2,2,1,4,6]⟩]
theorem ApX:FQ.allOk 7 ApW=true:=by decide +kernel
@[reducible] def ApY:List FQ.C:=[⟨[An,BX,CQ,CP,AfT,AfU,AfV,AK],[12,12,4,12,8,-3,12,8]⟩,⟨[An,AV,Av,Aw,Bx,V7,Bu,RI,Agp],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[AJ,Ao,Bg,Agt,V6,Agu,MW,Agv,Ace],[10,12,6,6,8,2,9,9,12]⟩,⟨[An,Vq,V4,Agw,Agx,MW,Agy,Agz,AgA],[4,4,8,-4,1,6,6,4,8]⟩,⟨[An,AV,BX,CQ,CP,AfT,AfU,AgF],[12,8,4,4,12,8,-3,12]⟩,⟨[An,AV,Av,Bc,V6,Bt,AiB,AiA,IA],[56,24,8,8,8,-4,-1,20,4]⟩]
theorem ApZ:FQ.allOk 8 ApY=true:=by decide +kernel
@[reducible] def Ap0:List FQ.C:=[⟨[An,Fg,EF,FF,FB,AfZ,Af0,Af1,Af2,J4],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[AJ,Ao,Av,Aw,V5,H9,HC,RW,Acl,CM],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Bz,V8,Bv,AiL,Acl],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[An,Ao,Av,CU,V7,Dz,Ds,AiM,AiN,Aex],[14,6,2,2,12,6,-6,1,6,16]⟩,⟨[AJ,Ao,Bg,Aw,By,V7,Fy,AiM,Acm,MW],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[AJ,Ao,Av,Vd,V7,Fy,AiM,Acm,Ai1],[7,5,2,2,6,-3,1,1,3]⟩,⟨[AJ,Ao,Bg,Aw,By,V7,Fy,Ai7,Acl,Cg],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[An,Ao,Dx,V6,FU,Fx,Rw,X4,Cg,Aex],[14,2,2,12,6,-6,1,6,6,16]⟩]
theorem Ap1:FQ.allOk 9 Ap0=true:=by decide +kernel
@[reducible] def Ap2:List FQ.C:=[⟨[Agl,AA,Agm,An,XJ,AK,AN,CM,AgK],[1,55,27,400,448,896,48,400,54]⟩,⟨[Agl,AA,Agm,Av,Ae,A0,Zt,XJ,AN,AU],[1,55,27,304,400,400,46,48,48,400]⟩,⟨[Agl,AA,Agm,AP,An,Zt,AK,AN,Dw,BT],[1,55,27,448,400,58,896,48,48,448]⟩,⟨[Agl,AA,Agm,AP,Ae,Am,AK,AN,CM,AgZ],[1,55,27,400,48,448,848,48,400,58]⟩,⟨[Agl,AA,Ay,Ad,Ak,Aa,AB],[1,55,48,48,400,-216,27]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,QX],[1,55,27,48,48,400,-54]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,Q7],[1,55,27,48,48,400,-54]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,YK],[1,55,27,48,48,400,54]⟩,⟨[Agl,AA,Agm,AP,A3,Ae,Am,AK,AN,AgZ],[1,55,27,400,400,48,48,848,48,58]⟩,⟨[Agl,AA,Agm,A3,Zt,XJ,AK,AN,Bo],[1,55,27,400,46,48,896,48,400]⟩,⟨[Agl,AA,Agm,AP,AM,Zt,XJ,AK,AW],[1,55,27,400,400,46,48,896,352]⟩,⟨[Agl,AA,Agm,An,Zt,Ab,EJ,AN,A9,Bi],[1,55,27,400,58,896,224,48,448,272]⟩,⟨[Agl,AA,Agm,A0,Zt,Ab,AN,A9,G5],[1,55,27,400,58,48,48,448,48]⟩,⟨[AJ,Ao,Bg,Aw,By,AiU,AiV,AiW,AiX,AiY,AiZ],[10,14,6,2,2,6,12,-6,1,10,6]⟩]
theorem Ap3:FQ.allOk 10 Ap2=true:=by decide +kernel
@[reducible] def Ap4:List FQ.C:=[⟨[Agl,AA,Agm,AP,Ao,Af,Zt,AK,AN,Agn,Ago],[3,165,81,1344,400,400,310,1088,144,1088,544]⟩,⟨[An,BX,CQ,CP,Agq,AfT,AfU,Wf,Agr,Ags,Aaz,AfV],[292,292,92,316,80,584,-139,8,40,8,8,236]⟩,⟨[Ag0,AA,Av,Ao,Af,Ah,AgI,Rc,Ap,X3,AN,Adh],[1,55,440,248,248,344,81,-16,27,296,48,344]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Ahh,TK,AG],[3,81,944,334,400,400,144,165,610,78,466,38]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Ahh,TK,QX],[3,81,944,334,400,400,144,165,610,78,466,38]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Bp,Ahh,TK],[1,27,416,162,108,32,48,55,254,76,26,130]⟩,⟨[Ag0,Aim,An,Ag,Ai,Ahb,Ah,Ahh,TK,AT,ZT],[1,27,1248,778,48,55,70,26,22,400,54]⟩,⟨[Ag0,Aim,An,Ag,Ai,Ahb,Ah,Ahh,TK,AT,Z6],[1,27,1248,778,48,55,70,26,22,400,54]⟩,⟨[Ag0,AA,An,Ao,Af,A1,Ah,Bk,AF,AgI,Aiw],[3,165,72,324,324,72,144,76,472,243,81]⟩,⟨[Ag0,AA,Aim,Av,Ao,Af,Ah,AgI,Q9,X7,AiA,AN],[1,55,27,440,248,248,344,81,-16,296,344,48]⟩,⟨[Ag0,AA,Aim,An,AgI,Q9,AK,AiE,TF,AN,PV],[1,55,27,400,81,46,896,400,96,48,48]⟩,⟨[Ag0,AA,Aim,Az,Ao,Af,AgI,Q9,AK,AN,I1],[3,165,81,688,400,400,243,38,1088,144,544]⟩,⟨[Ag0,AA,An,AgI,Ra,Age,AK,TB,AN,AgS,AiO],[1,55,400,81,-54,27,896,496,48,48,400]⟩,⟨[Ag0,AA,Az,Ao,Af,AgI,Ra,Age,AK,AN,X7],[3,165,688,400,400,243,38,81,1088,144,544]⟩,⟨[Ag0,AA,AgI,Rc,Ap,Tw,AK,Ab5,AN,Aei,AU],[1,55,81,-54,27,496,896,48,48,400,400]⟩,⟨[Ag0,AA,Az,An,AgI,Rc,Ap,AK,X3,AN,Tv],[1,55,96,400,81,46,27,896,48,48,400]⟩,⟨[Ag0,AA,Az,Ao,Af,AO,AgI,Rc,Ap,AK,TB],[3,165,144,400,400,144,243,38,81,1088,544]⟩,⟨[Ag0,AA,Aim,AP,An,Ai,Ah,AS,AgM,AgI,Z8],[3,165,81,768,1264,144,1264,320,176,947,162]⟩,⟨[Ag0,Aim,AP,An,Ai,Ah,AS,AgM,Ahk,Ahl,XC],[3,81,768,1264,144,1264,320,176,837,55,162]⟩]
theorem Ap5:FQ.allOk 11 Ap4=true:=by decide +kernel
@[reducible] def Ap6:List FQ.C:=[⟨[Agl,AA,Agm,A3,Aij,Ae,XJ,AK,AN,Aik,Ail,Dw],[1,55,27,616,400,216,232,680,48,400,400,616]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,Age,Aiq,Air],[3,165,400,800,324,324,144,845,144,76,81,272,272]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,Ait,Ap,Air],[3,165,400,800,324,324,144,845,144,76,272,81,272]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,Aiv,V2,Air],[3,165,400,800,324,324,144,845,144,76,272,81,272]⟩,⟨[Ag0,An,Ag,Ao,Af,Ai,Ahb,Ah,Bk,AF,Aiy,Ahi,Air],[3,18,36,324,324,144,165,144,76,382,81,246,81]⟩,⟨[Ag0,AA,Aim,AP,Ao,Af,Ay,Ain,Ag3,Ah,Aiz,Q7],[5,275,135,304,848,848,1392,544,683,544,-544,154]⟩,⟨[Ag0,AA,Aim,Ao,Af,AO,Ag3,Ah,Aiz,Q9,AK,AiE,AiF],[3,165,81,448,448,144,349,144,-296,100,752,152,296]⟩,⟨[Ag0,AA,Aiz,AgI,Ra,Age,AK,TB,AN,AgS,AU,Ai0],[1,55,400,881,-54,27,896,896,48,48,400,400]⟩,⟨[Ag0,AA,Ag,Ao,Af,AO,Ag3,Ah,Aiz,Ra,Age,AK,AiF],[5,275,304,848,848,240,683,240,-544,154,135,544,544]⟩,⟨[Ag0,AA,An,Ah,Aiz,AgI,Ra,Age,Ai4,AN,X7],[1,55,1296,896,400,881,-54,27,400,48,848]⟩,⟨[Ag0,AA,Az,An,Aiz,AgI,Rc,Ap,AK,X3,AN,Ai0],[1,55,896,400,400,881,-54,27,896,848,48,400]⟩,⟨[Ag0,AA,Az,An,Aiz,AgI,Rc,Ap,AK,AN,MT,Tv],[1,55,48,400,-24,33,52,27,896,48,24,424]⟩,⟨[Ag0,AA,Ao,Af,Ag3,Aiz,Rc,Ap,AK,X3,AN,Ai8],[7,385,1392,1392,809,-688,318,189,1392,1040,336,688]⟩,⟨[Ag0,AA,An,Ah,Aiz,AgI,Rc,Ap,Ab,Ai4,AN,TB],[1,55,448,48,400,881,-54,27,848,400,48,848]⟩,⟨[Ag0,AA,Aim,Az,Ain,Ah,Aja,Aiz,AS,AgI,Z6,AK],[3,165,81,496,48,48,400,1152,48,947,162,2400]⟩,⟨[Ag0,AA,Aim,An,Ah,Aiz,AS,AgI,Z6,Ab,Ai4,AN],[3,165,81,496,144,352,848,947,162,-848,352,144]⟩,⟨[Ag0,Aim,Az,An,Aq,Ao,Af,Ain,Ah,Aiz,AS,AhS,Ahj],[3,81,32,32,32,324,324,48,112,-80,308,-82,-165]⟩,⟨[Ag0,Aim,Ag,Ao,Af,Ay,Ain,Ah,Aiz,Ahk,Ahl,Zk],[15,405,912,2544,2544,4176,1632,720,-1632,-2599,275,462]⟩,⟨[Ag0,Az,Ao,Af,Ain,Ah,Aiz,AS,Ahk,Ahl,Q3,Age],[3,96,300,300,48,48,-48,348,37,55,-12,81]⟩,⟨[Ag0,Aim,Az,An,Aq,Ao,Af,Ain,Ahb,Ah,Aiz,AS,ZE],[3,81,32,32,32,324,324,48,83,112,-80,308,82]⟩]
theorem Ap7:FQ.allOk 12 Ap6=true:=by decide +kernel
@[reducible] def Ap8:List FQ.C:=[⟨[Agd,AA,Age,AP,Av,Ao,Af,AB,Ae,Zt,Agf,Agg,AN,Dw],[4,Akm,Akn,245625409062,5172374461902,1584224596282,1584224596282,Akk,2669299587658,371037360421,Ako,Akp,Akg,AlM]⟩,⟨[Agi,AA,Age,AP,Av,Ao,Af,AB,Ae,Zt,Agf,Agg,AN,Dw],[4,Ajy,Ajp,1694048832,22114630176,10926200480,10926200480,Ajq,18409827056,Aot,Ajr,Ajs,AjC,18409828176]⟩,⟨[Agd,AA,An,Av,AH,AB,Ay,Ad,Ak,Aa,Ap,Aq,Ar],[5,Am9,14940,2495033103195,Amu,Alp,1483105852082,1419724803121,2223931442779,-1614160210396,Ana,Anb,Anc]⟩,⟨[Agd,AA,An,Av,AH,Ay,Ad,Ak,Aa,Ap,Aq,Ag3,Ag4],[5,Am9,14940,2495033103195,Amu,1483105852082,1419724803121,2223931442779,-1614160210396,Ana,Anb,Alp,Anc]⟩,⟨[Agd,AA,Age,An,Av,Ax,AB,Ay,Ad,Ak,QX,Ag5,Agg],[1,AjX,AjT,2988,An6,Amu,Ajt,An7,An8,Aj1,Ane,AjU,AjV]⟩,⟨[Agd,AA,Age,An,Av,Ax,Ay,Ad,Ak,QX,Ag5,Ag3,Ag4],[1,AjX,AjT,2988,An6,Amu,An7,An8,Aj1,Ane,AjU,Ajt,AjV]⟩,⟨[Agd,AA,Age,An,Av,Ax,AB,Ay,Ad,Ak,Q7,Ag6,Ag4],[1,AjX,AjT,2988,An6,Amu,Ajt,An7,An8,Aj1,Ane,AjU,AjV]⟩,⟨[Agd,AA,Age,An,Av,Ax,AB,Ay,Ad,Ak,YK,Ag7,Ag4],[1,AjX,AjT,2988,An6,Amu,Ajt,An7,An8,Aj1,93384220312,AjU,AjV]⟩,⟨[Agd,AA,Age,An,A3,AB,Agf,Rh,Agg,XJ,AK,AN,CM],[4,Akm,Akn,1829850005344,253524195844,Akk,Ako,Apl,Akp,Apm,AlL,Akg,Apn]⟩,⟨[Agd,AA,Age,An,AB,Am,Agf,Rh,Agg,XJ,AK,AN,CM],[4,Akm,Akn,1829850005344,Akk,253524195844,Ako,Apl,Akp,Apm,AlL,Akg,AlN]⟩,⟨[Agd,AA,Age,AP,An,AB,AM,Zt,Agf,Agg,XJ,AK,AW],[4,Akm,Akn,Apn,11952,Akk,AlN,Aoa,Ako,Akp,Akg,AlL,Ank]⟩,⟨[Agd,AA,Age,An,AB,A0,Zt,Agf,Agg,XJ,Ab,AN,A9],[4,Akm,Akn,11952,Akk,AlN,Aoa,Ako,Akp,Akg,-332924867588,Akg,Apn]⟩,⟨[Agd,AA,Age,AP,An,Ao,Af,AM,Ae,Am,Zt,Agf,Ag3,Ag4],[12,2154704854284,195316330236,1236501201140,3254749628984,Ank,Ank,3255225009984,7508273789020,4253524195892,1113112081263,47538056472,1102713131376,AlP]⟩,⟨[Agd,AA,Age,AP,An,Ao,Af,AB,AM,Ae,Am,Agf,Zg,Aha],[12,2154704854284,195316330236,1236501201140,3254749628984,Ank,Ank,1102713131376,3255225009984,7508273789020,4253524195892,47538056472,1113112081263,AlP]⟩,⟨[Agi,AA,An,Av,AH,AB,Ay,Ad,Ak,Aa,Ap,Aq,Ar],[5,Anr,1400,259691220,437131268,AmB,10228797156,9791665888,15338178972,-11132662553,Ans,Ant,Anu]⟩,⟨[Agi,AA,An,Av,AH,Ay,Ad,Ak,Aa,Ap,Aq,Ag3,Ag4],[5,Anr,1400,259691220,437131268,10228797156,9791665888,15338178972,-11132662553,Ans,Ant,AmB,Anu]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,QX,Ag5,Agg],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,AkM,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AQ,Ay,Ad,Ak,QX,Ag5,Ag3,Ag4],[4,Ajy,Ajp,Ae7,AmC,Aor,Anv,Aos,AjD,AkM,Ajr,Ajq,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,Q7,Ag6,Ag4],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,AkM,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,YK,Ag7,Ag4],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,Anw,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,A3,AB,Agf,Rh,Agg,AK,XJ,AN,CM],[4,Ajy,Ajp,12620249312,AmC,Ajq,Ajr,-2466970329,Ajs,AjM,Anx,AjC,12620248192]⟩,⟨[Agi,AA,Age,An,AB,Am,Agf,Rh,Agg,AK,XJ,AN,CM],[4,Ajy,Ajp,12620249312,Ajq,AmC,Ajr,-2466970329,Ajs,AjM,Anx,AjC,AjD]⟩,⟨[Agi,AA,Age,AP,An,AB,AM,Zt,Agf,Agg,AK,XJ,AW],[4,Ajy,Ajp,12620248192,Ae7,Ajq,AjD,688091719,Ajr,Ajs,AjM,AjC,6885145568]⟩,⟨[Agi,AA,Age,An,AB,Agf,Rh,Agg,Ab,EJ,AN,A9,Bi],[4,Ajy,Ajp,Alr,Ajq,Ajr,Aot,Ajs,AjM,10926200480,AjC,Anx,18409828176]⟩,⟨[Agi,AA,Age,An,AB,A0,Zt,Agf,Agg,Ab,AN,A9,G5],[4,Ajy,Ajp,Ae7,Ajq,AjD,Aot,Ajr,Ajs,Anv,AjC,Anx,AjC]⟩,⟨[Agi,AA,Age,An,Ai,AM,Ae,A0,Am,Zt,Agf,Ag3,Ag4],[12,Any,Anz,37860747936,6125831776,16325051312,60311627664,26781268480,22450883088,7676995929,AlX,AnA,AlY]⟩,⟨[Agi,AA,Age,An,AB,Ai,AM,Ae,A0,Am,Agf,Zg,Aha],[12,Any,Anz,37860747936,AnA,6125831776,16325051312,60311627664,26781268480,22450883088,AlX,7676995929,AlY]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,Age,Aio,Aip],[5,275,304,540,540,1392,544,683,240,308,135,136,136]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,Ais,Ap,Aip],[5,275,304,540,540,1392,544,683,240,308,136,135,136]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,Aiu,V2,Aip],[5,275,304,540,540,1392,544,683,240,308,136,135,136]⟩,⟨[Ag0,AP,Ao,Af,Ay,Ain,Ahb,Ah,Ac,AF,Aix,Ahi,Aip],[3,180,508,508,828,324,165,324,368,4,81,570,81]⟩,⟨[Ag0,AA,AiS,Aiz,AgI,Ra,Age,AK,TB,AN,AgS,AU,AiT],[1,55,400,400,881,-54,27,896,896,48,48,400,400]⟩]
theorem Ap9:FQ.allOk 13 Ap8=true:=by decide +kernel
@[reducible] def Aqa:List FQ.C:=[⟨[Ajb,AA,An,Av,Ay,Gs,Ad,Ak,Aa,Ap,Aq,Ar],[1,Ajo,An3,34747360,An3,AjL,Aka,Ajm,-17961592,Ajz,AjA,AjB]⟩,⟨[Ajb,AA,Age,An,Av,Ay,Gs,Al,Ak,QX,Ag5,AhM],[1,Ajo,Ajz,AlE,5658336,AlE,AjL,Aka,Ajm,AlF,AjA,AjB]⟩,⟨[Ajb,AA,Age,An,Av,Ay,Gs,Al,Ak,Q7,Ag6,Ag4],[1,Ajo,Ajz,AlE,5658336,AlE,AjL,Aka,Ajm,AlF,AjA,AjB]⟩,⟨[Ajb,AA,Age,An,Av,Ay,Gs,Al,Ak,YK,Ag7,Ag4],[1,Ajo,Ajz,AlE,5658336,AlE,AjL,Aka,Ajm,Amq,AjA,AjB]⟩,⟨[Ajb,AA,Age,AP,An,Ao,Af,Gs,AM,Ae,Agf,Rh,WD,XJ],[3,Akb,Aju,10024128,131488000,Am0,Am0,Ajw,AkA,51171808,Ajv,-3259505,Ajx,70756064]⟩,⟨[Ajb,AA,Age,AP,An,Ao,Af,Gs,AM,Ae,Am,Zt,Agf,AhN],[3,Akb,Aju,80780192,60731936,Am0,Am0,Ajw,AkA,51171808,70756064,14429511,Ajv,Ajx]⟩,⟨[Ajb,AA,Age,AP,An,Ao,Af,Gs,AM,Ae,Am,Agf,Zg,Ajc],[3,Akb,Aju,80780192,60731936,Am0,Am0,Ajw,AkA,51171808,70756064,Ajv,13956744,Ajx]⟩]
theorem Aqb:FQ.allOk 13 Aqa=true:=by decide +kernel
@[reducible] def Aqc:List FQ.C:=[⟨[Agd,AA,Age,AP,An,Ao,Af,AB,Zt,Agf,Agg,AK,AN,Agh,VG],[3,Anf,Ang,2186193747540,8964,Aj1,Aj1,Anh,611940470267,Ani,Anj,791993443927,An9,AlM,AlO]⟩,⟨[Agi,AA,Age,AP,An,Ao,Af,AB,Zt,Agf,Agg,AK,AN,Agh,VG],[4,Ajy,Ajp,Anx,Ae7,Akd,Akd,Ajq,5627303339,Ajr,Ajs,20841634448,AjC,24546437568,AmD]⟩,⟨[AgH,AA,Az,An,Ap,AO,AgI,Rd,Aq,Agg,W5,AK,TE,TB],[4,Akm,Aok,Aol,Akk,Akg,Aom,Aon,Akn,Ako,Akp,AlL,AlN,Akg]⟩,⟨[AgJ,AA,Az,An,Ap,AO,AgI,Rd,Aq,Agg,W5,AK,TE,TB],[4,Ajy,Ak9,Alr,Ajq,AjC,AoC,AmG,Ajp,Ajr,Ajs,AjM,AjD,AjC]⟩,⟨[AgH,AA,An,Ap,AgI,Aq,Agg,Rd,W5,AK,Ab5,Tw,AN,TE],[4,Akm,Aol,Akk,Aom,Akn,Ako,Aon,Akp,AlL,Aok,ApL,Akg,AlN]⟩,⟨[AgH,AA,Ap,AO,Ah,AgM,AgI,Rd,Aq,Agg,W5,AK,Adj,TB],[1,AjX,Ajt,AkB,799343618248,ApC,1386640622960,-293220125621,AjT,AjU,AjV,159112259473,799343621236,535306184541]⟩,⟨[AgJ,AA,An,Ap,AgI,Aq,Agg,Rd,W5,AK,Ab5,Tw,AN,TE],[4,Ajy,Alr,Ajq,AoC,Ajp,Ajr,AmG,Ajs,AjM,Ak9,AoB,AjC,AjD]⟩,⟨[AgJ,AA,Ap,AO,Ah,AgM,AgI,Rd,Aq,Agg,W5,AK,Adj,TB],[6,7430365962,AnE,11225441544,33077843534,10926201022,57380931766,-12133817591,AnF,AmH,Akh,26922154666,33077845214,22151642566]⟩,⟨[AgH,Aae,Ag,Ao,Af,Ap,Ay,Ai,AM,Ahb,Ag3,Ah,Ahc,Ahd,Ahe],[1,AjT,99768606603,Aoa,Aoa,Ajt,138613049642,188344081932,221537718542,AjX,591142570575,App,AjU,AjV,371037360421]⟩,⟨[AgH,Aae,Av,Ag,Ao,Af,Ap,AO,Ahb,Ag3,Ah,QX,Ahg,W5,Ahe],[6,AkL,Amv,AlS,Aj3,Aj3,Ak4,AlT,AlU,4433006297618,Amw,AlV,Ak5,Ajt,AlM]⟩,⟨[AgH,Aae,Az,An,Ao,Af,Ap,AO,Ai,Ahh,QX,Ahg,Ahi,Ahj,W5],[6,AkL,Amw,17928,Aj3,Aj3,Ak4,43625617138,1583986887854,AlM,AlV,Ak5,1763706698008,-1077352427142,Ajt]⟩,⟨[AgH,Aae,Az,An,Ao,Af,Ap,AO,Ai,Ahh,QX,Ahg,Ahk,Ahl,W5],[6,AkL,Amw,17928,Aj3,Aj3,Ak4,43625617138,1583986887854,AlM,AlV,Ak5,-1404589222294,AlW,Ajt]⟩,⟨[AgH,Aae,Av,Ag,Ao,Af,Ap,AO,Ah,QX,Ahg,Ahm,ZE,Ahe,W5],[6,AkL,Amv,AlS,Aj3,Aj3,Ak4,AlT,Amw,AlV,Ak5,Aob,AlU,AlM,Ajt]⟩,⟨[AgH,Av,Ag,Ao,Af,Ap,AO,Ahb,Ag3,Ah,Yh,Ahn,Aq,W5,Ahe],[6,Amv,AlS,Aj3,Aj3,Ak4,AlT,AlU,4433006297618,Amw,110768859271,Ak5,AkL,Ajt,AlM]⟩,⟨[AgH,Aae,AP,An,Ap,Ai,Ahb,Ah,Ahh,TK,AT,Ahn,YK,W5],[1,AjT,Apq,Apr,Ajt,AkB,AjX,687187126889,Aps,Apt,Aj1,AjU,105268734430,AjV]⟩,⟨[AgH,Aae,An,Ag,Ap,Ai,Ahb,Ah,Ahh,TK,AT,ZT,Agg,W5],[1,AjT,Apr,Apq,Ajt,AkB,AjX,391605351395,Aps,Apt,Aj1,93384220312,AjU,AjV]⟩,⟨[AgH,Aae,An,Ag,Ap,Ai,Ahb,Ah,Ahh,TK,AT,Z6,Ahg,W5],[1,AjT,Apr,Apq,Ajt,AkB,AjX,391605351395,Aps,Apt,Aj1,93384220312,AjU,AjV]⟩,⟨[AgH,AA,Av,Ao,Af,Ap,AO,Ah,Ac,AgI,Ahs,Ahu,YL,Ahw,Tt],[1,AjX,368962607945,ApC,ApC,Ajt,AkB,App,418575416893,330490888124,AjT,AjU,AjV,535306184541,264037430723]⟩,⟨[AgH,AA,Az,AH,Ao,Af,Ap,AM,A1,Ac,AF,AgI,ZC,Ahu,Ahy],[30,5386762135710,8138062524900,249693668619,1996360687292,1996360687292,ApD,8138062345680,89640,1923451957300,10384116791231,9914726643720,ApE,ApF,Alp]⟩,⟨[AgH,AA,Aae,Av,Ao,Af,Ap,Ah,AgI,Rc,AhN,WE,X3,AN,Adh],[8,ApG,ApH,17940274030708,ApI,ApI,Aod,8593824221132,2643927104992,-768767719837,31692037648,ApJ,6423674214492,ApK,8593824245036]⟩,⟨[AgH,AA,Aae,Az,An,Ap,AgI,Rc,AhN,WE,X3,AN,Tv,AK],[4,Akm,Akn,ApL,Aol,Akk,Aom,Aon,Ako,Akp,Akg,Akg,AlN,AlL]⟩,⟨[AgH,AA,Ap,AO,AgM,AgI,Rd,Aq,Agg,W5,AK,Adj,BU,X3],[5,Am9,Alp,1356343754160,520843550297,3735828641808,-466921105295,Ana,Anb,Anc,4792279388605,14940,4275218159201,1877187304457]⟩,⟨[AgH,AA,Av,Ap,Ah,AgM,AgI,Rd,Aq,Agg,W5,X3,AN,Adj],[8,ApG,9433225615036,Aod,17100872636804,ApI,19658023936336,-5022291927673,ApH,31692037648,ApJ,6423674214492,ApK,17100872660708]⟩,⟨[AgH,AA,Az,An,Ap,AgI,Rd,Aq,Agg,W5,AK,X3,AN,TE],[4,Akm,ApL,Aol,Akk,Aom,Aon,Akn,Ako,Akp,AlL,Akg,Akg,AlN]⟩,⟨[AgJ,Aae,An,Ag,Ao,Af,Ap,Ai,AM,Ahb,Ag3,Ah,Ahc,Ahd,Ahe],[1,Ak6,4345645696,5033737144,688091719,688091719,Akh,342988765,1527918159,Als,4077037000,Aou,Ak7,Ak8,Aot]⟩,⟨[AgJ,Aae,Ag,Ao,Af,Ap,Ay,Ai,Ahb,Ag3,Ah,QX,Ahg,W5,Ahe],[4,Ajp,4789590004,Akd,Akd,Ajq,1084789088,8568416784,Ajy,20382596424,Ak9,AkN,Ajr,Ajs,AmD]⟩,⟨[AgJ,Aae,An,Ag,Ao,Af,Ap,Ai,Ah,Ahh,QX,Ahg,Ahi,Ahj,W5],[4,Ajp,13358007872,5874379092,Akd,Akd,Ajq,AjC,Ak9,AmD,AkN,Ajr,8109377640,-4953577308,Ajs]⟩,⟨[AgJ,Aae,An,Ag,Ao,Af,Ap,Ai,Ah,Ahh,QX,Ahg,Ahk,Ahl,W5],[4,Ajp,13358007872,5874379092,Akd,Akd,Ajq,AjC,Ak9,AmD,AkN,Ajr,-6458185204,1651192436,Ajs]⟩,⟨[AgJ,Aae,Ag,Ao,Af,Ap,Ay,Ai,Ah,QX,Ahg,Ahm,ZE,Ahe,W5],[4,Ajp,4789590004,Akd,Akd,Ajq,1084789088,8568416784,Ak9,AkN,Ajr,15429019116,Ajy,AmD,Ajs]⟩,⟨[AgJ,An,Ag,Ao,Af,Ap,Ai,Ahb,Ag3,Ah,Yh,Ahn,Aq,W5,Ahe],[4,1084789088,5874379092,Akd,Akd,Ajq,AjC,Ajy,20382596424,Ak9,509306053,Ajr,Ajp,Ajs,AmD]⟩,⟨[AgJ,Aae,An,Ag,Ap,Ai,Ahb,Ah,Ahh,TK,AT,Ahn,YK,W5],[4,Ajp,46885145488,21712956892,Ajq,AjC,Ajy,10803414212,4163841144,3319786552,AjD,Ajr,2904101597,Ajs]⟩,⟨[AgJ,Aae,An,Ag,Ap,Ai,Ahb,Ah,Ahh,TK,AT,ZT,Agg,W5],[4,Ajp,46885145488,21712956892,Ajq,AjC,Ajy,10803414212,4163841144,3319786552,AjD,Anw,Ajr,Ajs]⟩]
theorem Aqd:FQ.allOk 14 Aqc=true:=by decide +kernel
@[reducible] def Aqe:List FQ.C:=[⟨[AgJ,Aae,An,Ag,Ap,Ai,Ahb,Ah,Ahh,TK,AT,Z6,Ahg,W5],[4,Ajp,46885145488,21712956892,Ajq,AjC,Ajy,10803414212,4163841144,3319786552,AjD,Anw,Ajr,Ajs]⟩,⟨[AgJ,AA,Av,Ao,Af,Ap,AO,Ah,Ac,AgI,Ahs,Ahu,YL,N3,G7],[2,2476788654,24153665453,7334007435,7334007435,AlY,Aks,14817635113,-5302095853,4558709226,224512082,54644012,211257656,11075821283,14817635673]⟩,⟨[AgJ,AA,Az,An,Ap,AO,Ac,AgI,Ahs,Ahu,YL,N3,Ev,AK],[1,Als,3741813839,3592193596,Akh,Al2,AmG,2279354613,Ak6,Ak7,Ak8,Al2,3592193316,Aoy]⟩,⟨[AgJ,AA,An,Ao,Af,Ap,Ah,Ac,AgI,Ahs,Ahu,YL,N3,Ab,AN],[1,Als,4939211891,Akr,Akr,Akh,4939211611,AkN,2279354613,Ak6,Ak7,Ak8,3068304696,271197001,Al2]⟩,⟨[AgJ,AA,Az,An,Ao,Af,Ap,A1,Ah,Ac,AF,AgI,ZC,Ahu,Ahy],[1,Als,926200771,9252962,Akr,Akr,Akh,935453462,944706144,AkN,2132851234,2279354613,Ak6,Ak7,Ak8]⟩,⟨[AgJ,AA,Aae,Av,Ao,Af,Ap,Ah,AgI,Rc,AhN,WE,X3,AN,Adh],[8,9907154616,898048328,96614661812,29336029740,29336029740,5070183744,59270540452,18234836904,-5302095853,218576048,845030624,44303285132,AnG,59270542692]⟩,⟨[AgJ,AA,Aae,Az,An,Ap,AgI,Rc,AhN,WE,X3,AN,AK,Tv],[4,Ajy,Ajp,AoB,Alr,Ajq,AoC,AmG,Ajr,Ajs,AjC,AjC,AjM,AjD]⟩,⟨[AgJ,AA,Ap,AO,AgM,AgI,Rd,Aq,Agg,W5,AK,Adj,BU,X3],[20,AkC,AkE,37418138480,Alr,103062189796,-12881189025,AkD,AkF,AkG,AoE,5600,117942599932,51786912864]⟩,⟨[AgJ,AA,Av,Ap,Ah,AgM,AgI,Rd,Aq,Agg,W5,X3,AN,Adj],[8,9907154616,37942602332,5070183744,117942599932,29336029740,135578955864,-34638125593,898048328,218576048,845030624,44303285132,AnG,117942602172]⟩,⟨[AgJ,AA,Az,An,Ap,AgI,Rd,Aq,Agg,W5,AK,X3,AN,TE],[4,Ajy,AoB,Alr,Ajq,AoC,AmG,Ajp,Ajr,Ajs,AjM,AjC,AjC,AjD]⟩,⟨[Ag1,Aae,AP,An,Ag,A3,Ao,Af,Gs,AM,Aa3,V2,Ahc,UW,GH],[1,Ajz,Ake,45125792,36962720,14929088,4064480,4064480,AjL,AkX,Ajo,24717273,AjA,AjB,18608992]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,Gs,Ai,Aa3,V2,Ah,QX,Ahg,W5,GH],[3,Aju,166905088,An4,Ajm,Ajm,Ajw,AkA,Akb,108643915,AlG,1248550,Ajv,Ajx,Ak2]⟩,⟨[Ag1,Aae,AP,An,Ag,Ao,Af,Gs,Ai,GV,QX,Ahg,Yj,HE,W5],[3,Aju,AkJ,115269280,AlG,Ajm,Ajm,Ajw,AkA,Ak2,1248550,Ajv,35570891,Am1,Ajx]⟩,⟨[Ag1,Aae,AP,An,Ag,Ao,Af,Gs,Ai,GV,QX,Ahg,Sq,Ja,W5],[3,Aju,AkJ,115269280,AlG,Ajm,Ajm,Ajw,AkA,Ak2,1248550,Ajv,-35012329,Ajo,Ajx]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,Gs,Ai,Ah,QX,Ahg,ZB,ZE,GH,W5],[3,Aju,166905088,An4,Ajm,Ajm,Ajw,AkA,AlG,1248550,Ajv,Api,Akb,Ak2,Ajx]⟩,⟨[Ag1,AP,An,Ao,Af,Gs,Ai,Aa3,Ah,GV,TK,Yh,Ahn,Aq,W5],[3,131334197,115269280,Ajm,Ajm,Ajw,AkA,Akb,AlG,37502133,35570891,3838745,Ajv,Aju,Ajx]⟩,⟨[Ag1,Aae,AP,An,Gs,Ai,Aa3,Ah,GV,TK,AT,Ahn,YK,W5],[1,Ajz,92843879,107115232,AjL,AkX,Ajo,An5,12500711,2043801,Ajm,AjA,6186163,AjB]⟩,⟨[Ag1,Aae,AP,An,Gs,Ai,Aa3,Ah,GV,TK,AT,ZT,Agg,W5],[1,Ajz,92843879,107115232,AjL,AkX,Ajo,An5,12500711,2043801,Ajm,Amq,AjA,AjB]⟩,⟨[Ag1,Aae,AP,An,Gs,Ai,Aa3,Ah,GV,TK,AT,Z6,Ahg,W5],[1,Ajz,92843879,107115232,AjL,AkX,Ajo,An5,12500711,2043801,Ajm,Amq,AjA,AjB]⟩,⟨[Ag1,AA,An,Ay,Gs,Al,Ac,Sm,ZC,Ahu,Ajd,AK,CM],[1,Ajo,AlE,41667040,AjL,Ake,-17961592,Ams,Ajz,AjA,AjB,Amt,Ajm]⟩,⟨[Ag1,AA,AP,An,AB,Ac,Sm,ZC,Ahu,Ajd,AK,Dw,AN,BT],[1,Ajo,Ake,56211552,AjL,26022408,Ams,Ajz,AjA,AjB,Amt,Aka,Aka,Ake]⟩,⟨[Ag1,AA,AP,Ao,Af,AB,AQ,Bk,Sm,ZC,Ahu,Ajd,AK,AN,AU],[3,Akb,58878976,AjN,AjN,Ajw,Ak2,Alh,39177819,Aju,Ajv,Ajx,AlJ,Alo,80316192]⟩,⟨[Ag1,AA,AP,An,AM,A1,Ac,Sm,ZC,Ahu,Ajd,AK,AW,F4],[1,Ajo,Ake,AlE,Ajm,Aka,11477896,Ams,Ajz,AjA,AjB,Amt,Ake,AjL]⟩,⟨[Ag1,AA,AP,An,Ao,Af,AB,Ac,Sm,ZC,Ahu,Ajd,Ab,AN,BE],[3,Akb,58878976,80316192,Ajm,Ajm,Ajw,4994200,39177819,Aju,Ajv,Ajx,AlJ,Alo,Ak2]⟩,⟨[Ag1,AA,Aae,An,AB,Sm,Rc,AhN,Xq,AN,Aei,X3,AK],[1,Ajo,Ajz,56211552,AjL,Ams,AlF,AjA,AjB,Aka,Ajm,Ake,Amt]⟩,⟨[Ag1,AA,Aae,AP,Ag,AB,Sm,Rc,AhN,Xq,Tw,AN,Aei,AU],[1,Ajo,Ajz,Ake,Amt,AjL,Ams,AlF,AjA,AjB,Ake,Aka,Ajm,109432192]⟩,⟨[Ag1,AA,Aae,AP,Av,Ag,Ao,Af,Sm,Rc,AhN,Xq,AN,TR,F4],[1,Ajo,Ajz,Ake,44511808,9764448,21992000,21992000,Ams,6505602,AjA,AjB,Aka,Ak3,AjL]⟩,⟨[Ag1,AA,Aae,AP,Av,Ao,Af,AB,Sm,Rc,AhN,Xq,AN,TR,X3],[1,Ajo,Ajz,37474368,21728096,18737184,18737184,AjL,Ams,4878194,AjA,AjB,Aka,An3,6509632]⟩,⟨[Ag1,Aae,AP,An,AB,OV,So,HE,AhM,WE,AK,Xy,AN,ES],[5,Aj2,58878976,133860320,Akc,Ajm,180261507,Am8,AjZ,Aj0,266103200,22451990,Am4,102162048]⟩]
theorem Aqf:FQ.allOk 14 Aqe=true:=by decide +kernel
@[reducible] def Aqg:List FQ.C:=[⟨[AgH,AA,Ap,Ol,AgM,AgI,Aq,Agg,Rd,W5,AK,P8,GF,TB,AgS],[5,Am9,Alp,Aoq,Aj1,3735828629856,Ana,Anb,-466921101560,Anc,4792279381135,Aoq,7470,4275218172647,2398030871178]⟩,⟨[AgH,AA,Az,An,Ap,Ol,AgM,AgI,Rd,Aq,Agg,W5,AK,P8,X7],[5,Am9,4275218150237,14940,Alp,Aoq,Aj1,3735828629856,-466921101560,Ana,Anb,Anc,4792279388605,Aoq,1877187301469]⟩,⟨[AgJ,AA,Ap,Ol,AgM,AgI,Aq,Agg,Rd,W5,AK,P8,GF,TB,AgS],[20,AkC,AkE,Alt,AjD,103062185316,AkD,AkF,-12881187625,AkG,199999991200,Alt,2800,117942604972,66155693228]⟩,⟨[AgJ,AA,Az,An,Ap,Ol,AgM,AgI,Rd,Aq,Agg,W5,AK,P8,X7],[20,AkC,117942596572,5600,AkE,Alt,AjD,103062185316,-12881187625,AkD,AkF,AkG,AoE,Alt,51786911744]⟩,⟨[Ag1,AA,AP,An,At,Gs,V2,SZ,Rd,Aq,Agg,WN,AK,QG,TE],[1,Ajo,Ake,56211552,AlK,AlK,1485239,-7272256,4687538,Ajz,AjA,AjB,Amt,Am6,36711744]⟩,⟨[Ag1,AA,AP,Ag,Gs,Td,SZ,Sm,Rd,Aq,Agg,WN,AK,QG,Pk],[1,Ajo,9929984,AkX,AlK,19509504,Ake,Am5,AlF,Ajz,AjA,AjB,An5,Am6,Aka]⟩,⟨[Ag1,AA,Aae,AP,An,At,Gs,V2,SZ,Rf,Ag2,W5,AK,QG,TM],[1,Ajo,Ajz,Ake,56211552,AlK,AlK,1485239,-7272256,4687538,AjA,AjB,Amt,Am6,36711744]⟩,⟨[Ag1,AA,Aae,AP,Ag,Gs,Td,SZ,Sm,Z6,Ag2,W5,AK,QG,Pk],[1,Ajo,Ajz,9929984,AkX,AlK,19509504,Ake,Am5,Amq,AjA,AjB,An5,Am6,Aka]⟩,⟨[Agd,AA,Age,An,Ao,Af,AB,Ag8,Agf,Rh,Agg,XJ,AK,AN,AdF,Ag9],[4,Akm,Akn,681235170140,467379677016,467379677016,Akk,Apo,Ako,Apl,Akp,Apm,1964304802820,Akg,Apo,Apo]⟩,⟨[AgH,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ahb,Ag3,Ah,AG,Ahc,Ahd,Ahf],[1,AjT,AlQ,Anl,Anm,Akq,Akq,Ajt,Alq,AjX,382927769655,AlR,26026850115,AjU,AjV,AkK]⟩,⟨[AgH,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ahb,Ag3,Ah,QX,Ahg,W5,Ahf],[1,AjT,AlQ,Anl,Anm,Akq,Akq,Ajt,Alq,AjX,382927769655,AlR,Amx,AjU,AjV,AkK]⟩,⟨[AgH,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ah,QX,Ahg,Ahm,ZE,Ahf,W5],[1,AjT,AlQ,Anl,Anm,Akq,Akq,Ajt,Alq,AlR,Amx,AjU,Ann,AjX,AkK,AjV]⟩,⟨[AgH,Az,Ao,Ap,Ay,Bd,Ahb,Ag3,Ah,Bp,AT,Yh,Ahn,Aq,W5,Ahf],[17,5403918803547,2687330105204,1562176936116,6336779539878,3649449434674,3052498543569,4733052314809,1894980065767,2687330105204,1754469318111,445903432708,67345580002,276698134501,260362822686,3649449434674]⟩,⟨[AgH,AA,AP,Av,Ao,Af,Ap,AO,Ag3,Ah,Ac,Aq,Aho,Ahq,Ahr,WE],[6,AlU,AlS,Amv,Aj3,Aj3,Ak4,AlT,Aob,Apz,ApA,AkL,Ak5,AlO,AlO,Ajt]⟩,⟨[AgH,AA,AP,Av,Ao,Af,Ap,AO,Ag3,Ah,Ac,Ahs,Yk,Ahq,Aht,Xq],[6,AlU,AlS,Amv,Aj3,Aj3,Ak4,AlT,Aob,Apz,ApA,AkL,Ak5,AlO,AlO,Ajt]⟩,⟨[AgH,AA,An,Ap,AO,Ag3,Ah,Ac,Ahs,Ahu,Ahq,Ahv,YL,Aeo,AK],[2,AlW,5972,AlP,Amz,2507467416316,542537501660,-747073762496,Ano,Anp,ApB,ApB,Anq,Aj3,1374374253782]⟩,⟨[AgH,AA,Ag,Ap,Ag3,Ah,Ac,Bk,Ahv,Ahs,Ahu,Ahq,YL,Ab,AN],[6,AlU,AlS,Ak4,Aob,Amw,-2241221287488,Aj3,AlO,AkL,Ak5,AlO,Ajt,-1085312693828,AlT]⟩,⟨[AgH,AA,Av,At,Ao,Af,Ap,Bd,Ag3,Ah,Aj,AgL,Q7,Aq,AhL,W5],[2,AlW,918771049778,354460350653,528074867418,528074867418,AlP,180845833888,409630592834,542537501660,7231323095,-535306184541,77268993085,Ano,Anp,Anq]⟩,⟨[AgH,AA,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ag3,Ah,AgL,Q9,Ag4,Xq],[1,AjX,AjT,AlQ,Anl,Anm,Akq,Akq,Ajt,Alq,Ann,AlR,Aoj,Amx,AjU,AjV]⟩,⟨[AgH,AA,Az,Av,At,Ao,Af,Ap,Bd,Ag3,Ah,AgL,Ra,Aq,AhM,YL],[1,AjX,AlQ,Anl,Anm,Akq,Akq,Ajt,Alq,Ann,AlR,Aoj,Amx,AjT,AjU,AjV]⟩,⟨[AgH,AA,Aae,Ag,At,Ap,Bd,Ah,AgL,AgI,Rc,AhN,WE,Ux,AU],[4,Akm,Akn,2387056839788,180845833888,Akk,Aoc,Aok,-542537501664,236888549168,282941041477,Ako,Akp,2625911690900,5555506044296]⟩,⟨[AgH,AA,Aae,Az,An,Ap,Ah,AgL,AgI,Rc,AhN,WE,X3,AN,BK],[1,AjX,AjT,625768718559,1479299428018,Ajt,958455877721,Aj1,1372177982742,Ane,AjU,AjV,ApM,AkB,Aj1]⟩,⟨[AgH,AA,Aae,Az,Av,Ao,Af,Ap,Ag3,Ah,AgL,Rc,AhN,WE,AN,MU],[1,AjX,AjT,AlQ,358838755612,Akq,Akq,Ajt,Ann,AlR,Aoj,Amx,AjU,AjV,AkB,AkK]⟩,⟨[AgH,AA,Aae,An,Av,Ao,Af,Ap,Ag3,AgL,Rc,AhN,WE,X3,AN,Aaq],[2,AlW,Ano,5976,495078681332,756458755786,756458755786,AlP,566707396492,-613844586370,191460937269,Anp,Anq,685151671080,Amz,613844586370]⟩,⟨[AgH,AA,Aae,Az,Av,Ao,Af,Ap,AO,Ag3,Ah,AgL,Rc,AhN,WE,EI],[1,AjX,AjT,AlQ,358838755612,Akq,Akq,Ajt,AkB,Ann,AlR,Aoj,Amx,AjU,AjV,AkK]⟩,⟨[AgH,AA,An,Ap,Ah,AgL,AS,AgI,Rd,Aq,Agg,W5,Ab,Bq,AN],[3,Anf,1063381057931,Anh,813806252490,249574796477,ApM,1490622257326,ApN,Ang,Ani,Anj,-3190262001127,249574796477,An9]⟩,⟨[AgH,AA,Aae,An,Ap,Ai,Bd,Ah,AhR,AgL,AS,AgI,Z6,Ag2,W5],[27,4848085922139,Aog,9570429521379,Aof,553122237612,2257044678284,11827474118987,4503217846577,11252608861447,2810166915896,13415600315934,2521373948424,Aoi,Aoh]⟩,⟨[AgH,AA,Aae,An,Ap,Ai,Bd,Ah,AhR,AgL,AS,AgI,Ahg,Z8,W5],[27,4848085922139,Aog,9570429521379,Aof,553122237612,2257044678284,11827474118987,4503217846577,11252608861447,2810166915896,13415600315934,Aoi,2521373948424,Aoh]⟩,⟨[AgH,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ah,AhR,AgL,AhS,Ahj,AhM,WU],[1,AjT,ApO,ApP,ApQ,AmA,AmA,Ajt,Alq,ApR,63185607055,AlV,-180733827079,-179558737857,AjU,AjV]⟩,⟨[AgH,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ah,AhR,AgL,Ahk,Ahl,AhM,WU],[1,AjT,ApO,ApP,ApQ,AmA,AmA,Ajt,Alq,ApR,63185607055,AlV,-120880914460,59852912619,AjU,AjV]⟩,⟨[AgH,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ah,AhR,AgL,Ahm,ZE,AhM,WU],[1,AjT,ApO,ApP,ApQ,AmA,AmA,Ajt,Alq,ApR,63185607055,AlV,1175089222,AjX,AjU,AjV]⟩,⟨[Agi,AA,Age,An,Ao,Af,AB,Ag8,Agf,Rh,Agg,AK,XJ,AN,AdF,Ag9],[20,AkC,AkD,23491976912,16117298336,16117298336,AkE,23491971312,AkF,-12334851645,AkG,135530800656,100519379440,37418138480,23491971312,23491971312]⟩]
theorem Aqh:FQ.allOk 15 Aqg=true:=by decide +kernel
@[reducible] def Aqi:List FQ.C:=[⟨[AgJ,Aae,Az,Av,Ao,Af,Ap,Ay,Bd,Ahb,Ag3,Ah,AG,Ahc,Ahd,Ahf],[20,AkD,AlZ,AnB,Aj4,Aj4,AkE,73040830576,Al0,AkC,52820106984,Al1,3590079127,AkF,AkG,Al0]⟩,⟨[AgJ,Aae,Az,Av,Ao,Af,Ap,Ay,Bd,Ahb,Ag3,Ah,QX,Ahg,W5,Ahf],[20,AkD,AlZ,AnB,Aj4,Aj4,AkE,73040830576,Al0,AkC,52820106984,Al1,AkO,AkF,AkG,Al0]⟩,⟨[AgJ,Aae,Az,At,Ao,Af,Ap,Ay,Bd,Ah,QX,Ahg,Ahm,ZE,Ahf,W5],[20,AkD,AlZ,AnB,Aj4,Aj4,AkE,17468800576,AnC,Al1,AkO,AkF,AnD,AkC,Al0,AkG]⟩,⟨[AgJ,An,Ao,Af,Ap,Ay,Bd,Ahb,Ag3,Ah,Bp,Yh,Ahn,Aq,W5,Ahf],[4,5856446774,5331985090,551360703,Ajq,11739791483,6407806393,Ajy,8651771642,12264252047,4780624387,238109052,Ajr,Ajp,Ajs,6407806393]⟩,⟨[AgJ,AA,AP,Ao,Af,Ap,Ay,Ai,Ag3,Ah,Ac,Aq,Aho,Ahq,Ahr,WE],[1,Als,Aov,Akr,Akr,Akh,271197272,Aow,3857254779,3068304416,AkN,Ak6,Ak7,Aox,Aox,Ak8]⟩,⟨[AgJ,AA,AP,Ao,Af,Ap,Ay,Ai,Ag3,Ah,Ac,Ahs,Yk,Ahq,Aht,Xq],[1,Als,Aov,Akr,Akr,Akh,271197272,Aow,3857254779,3068304416,AkN,Ak6,Ak7,Aox,Aox,Ak8]⟩,⟨[AgJ,AA,AP,Ap,Ai,Ag3,Ah,Ac,Ahs,Ahu,Ahq,Ahv,YL,PT,Aeo],[1,Als,12516371993,Akh,Al2,21163218131,8129092776,AkM,Ak6,Ak7,5860643186,5860643186,Ak8,6258186132,3592193316]⟩,⟨[AgJ,AA,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,Aj,AgL,Q7,Aq,AhL,W5],[12,Any,12012137322,Aoz,Aoz,AnA,7967632644,10139505244,16951029776,22450882980,299243774,-22151642566,3197488447,Anz,AlX,AlY]⟩,⟨[AgJ,AA,Aae,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,AgL,Q9,Ag4,Xq],[20,AkC,AkD,AlZ,AnB,Aj4,Aj4,AkE,17468800576,AnC,AnD,Al1,AoA,AkO,AkF,AkG]⟩,⟨[AgJ,AA,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,AgL,Ra,Aq,AhM,YL],[20,AkC,AlZ,AnB,Aj4,Aj4,AkE,17468800576,AnC,AnD,Al1,AoA,AkO,AkD,AkF,AkG]⟩,⟨[AgJ,AA,Aae,Ag,At,Ap,Bd,Ah,AgL,AgI,Rc,AhN,WE,Ux,AU],[12,Any,Anz,90065485724,Aks,AnA,AjC,22450882980,-11225441544,4901372268,5854227759,AlX,AlY,54331761336,155622691856]⟩,⟨[AgJ,AA,Aae,Az,An,Ap,AgL,AgI,Rc,AhN,WE,X3,AN,AK,BK],[4,Ajy,Ajp,43704801884,Alr,Ajq,AjD,AoD,AkM,Ajr,Ajs,Aj4,AjC,AjM,AjD]⟩,⟨[AgJ,AA,Aae,Az,Ao,Af,Ap,Ag3,Ah,AgL,Rc,AhN,WE,AN,AK,MU],[20,AkC,AkD,AlZ,Aj4,Aj4,AkE,AnD,Al1,AoA,AkO,AkF,AkG,37418138480,AnC,Al0]⟩,⟨[AgJ,AA,Aae,An,Ao,Af,Ap,Ag3,AgL,Rc,AhN,WE,X3,AN,AK,Aaq],[28,34675041156,3143169148,7840,73040830504,73040830504,17745643104,54719149500,-59270539332,18486752577,765016168,2957607184,66155685044,52385393872,47107208916,59270539332]⟩,⟨[AgJ,AA,Aae,An,Ap,Ah,AgL,AgI,Rc,AhN,WE,X3,AN,Ab,Bq],[4,Ajy,Ajp,58073576268,Ajq,43704801884,AjD,AoD,AkM,Ajr,Ajs,Aj4,AjC,-3704803084,AjD]⟩,⟨[AgJ,AA,Aae,Az,Ao,Af,Ap,AO,Ai,Ag3,Ah,AgL,Rc,AhN,WE,EI],[20,AkC,AkD,AlZ,Aj4,Aj4,AkE,19122492128,AnC,AnD,Al1,AoA,AkO,AkF,AkG,Al0]⟩,⟨[AgJ,AA,An,Ap,Ah,AgL,AgI,Rd,Aq,Agg,W5,Ab,Bq,AN,X3],[4,Ajy,58073576268,Ajq,43704801884,AjD,AoD,AkM,Ajp,Ajr,Ajs,-3704803084,AjD,AjC,Aj4]⟩,⟨[AgJ,AA,Aae,An,Ap,Ai,Bd,Ah,AhR,AgL,AS,AgI,Z6,Ag2,W5],[108,133746587316,12123652428,264024287172,68447480544,137286605028,21590447588,285614704520,83556757700,229079825512,158877052616,370102918428,69558413175,2950776648,11407913424]⟩,⟨[AgJ,AA,Aae,An,Ap,Ai,Bd,Ah,AhR,AgL,AS,AgI,Ahg,Z8,W5],[108,133746587316,12123652428,264024287172,68447480544,137286605028,21590447588,285614704520,83556757700,229079825512,158877052616,370102918428,2950776648,69558413175,11407913424]⟩,⟨[AgJ,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ah,AgL,AS,AhS,Ahj,AhM,WU],[6,AnF,4363065854,2436639532,3120563468,Al3,Al3,AnE,Aks,6862375636,-6862377316,AkO,-7478992916,-7430365962,AmH,Akh]⟩,⟨[AgJ,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ah,AgL,AS,Ahk,Ahl,AhM,WU],[6,AnF,4363065854,2436639532,3120563468,Al3,Al3,AnE,Aks,6862375636,-6862377316,AkO,-5002204262,2476788654,AmH,Akh]⟩,⟨[AgJ,Aae,Az,Ao,Af,Ap,Ay,Bd,Ah,AhR,AgL,AS,Ahm,ZE,AhM,WU],[6,AnF,4363065854,Al3,Al3,AnE,12140291904,7788577816,7788576136,926200500,-5009976316,3376998487,48626954,7430365962,AmH,Akh]⟩,⟨[Ag1,Aae,AP,An,Av,At,Ao,Af,Gs,Bd,Aa3,V2,AG,Ahc,UW,U3],[5,Aj2,AkY,AkZ,Amr,Ak0,Akf,Akf,Akc,Ak1,Akj,83642493,4992984,AjZ,Aj0,Ak2]⟩,⟨[Ag1,Aae,AP,An,Av,At,Ao,Af,Gs,Bd,Aa3,V2,QX,Ahg,W5,U3],[5,Aj2,AkY,AkZ,Amr,Ak0,Akf,Akf,Akc,Ak1,Akj,83642493,Alg,AjZ,Aj0,Ak2]⟩,⟨[Ag1,Aae,AP,An,Av,At,Ao,Af,Gs,Bd,QX,Ahg,ZB,ZE,U3,W5],[5,Aj2,AkY,AkZ,Amr,Ak0,Akf,Akf,Akc,Ak1,Alg,AjZ,AlH,Akj,Ak2,Aj0]⟩,⟨[Ag1,AA,AP,An,Ag,Ao,Af,Gs,Ai,V2,Bk,Aq,Aho,AaJ,Ahr,WU],[3,Akb,AkJ,An4,AlG,AjN,AjN,Ajw,AkA,Api,Alh,Aju,Ajv,Ak3,Ak3,Ajx]⟩,⟨[Ag1,AA,AP,An,Ag,Ao,Af,Gs,Ai,V2,Bk,Ahs,Yk,AaJ,Aht,Xq],[3,Akb,AkJ,An4,AlG,AjN,AjN,Ajw,AkA,Api,Alh,Aju,Ajv,Ak3,Ak3,Ajx]⟩,⟨[Ag1,AA,AP,An,Ag,Ao,Af,Gs,Ai,V2,Bk,Ahs,Ahu,AaJ,Ahv,Xq],[3,Akb,AkJ,An4,AlG,AjN,AjN,Ajw,AkA,Api,Alh,Aju,Ajv,Ak3,Ak3,Ajx]⟩,⟨[Ag1,AA,AP,An,Ao,Af,AB,Bk,Sm,ZC,Ahu,AaJ,Ajd,AK,AN,Aje],[3,Akb,AkJ,7243168,AjN,AjN,Ajw,Alh,39177819,Aju,Ajv,Ak3,Ajx,AlJ,Alo,Ak3]⟩,⟨[Ag1,AA,AP,An,Ao,Af,AB,Ac,Sm,ZC,Ahu,AaJ,Ajd,Ab,AN,Aje],[3,Akb,AkJ,7243168,Ajm,Ajm,Ajw,4994200,39177819,Aju,Ajv,Ak3,Ajx,AlJ,Alo,Ak3]⟩,⟨[Ag1,AA,AP,Av,Ao,Af,Gs,Bd,V2,Ah,Mn,SZ,Q7,Aq,AhL,W5],[5,Akj,159132704,39876480,Apj,4212064,Akc,Ak1,AlH,8424128,Ak0,Ali,Alg,Aj2,AjZ,Aj0]⟩,⟨[Ag1,AA,Aae,AP,Av,Ao,Af,AB,V2,Mn,SZ,Q9,Ag4,WU,X7,AN],[3,Akb,Aju,85651040,11640160,82983616,2667424,Ajw,41138373,40158096,-40158096,7941566,Ajv,Ajx,6142864,Alo]⟩]
theorem Aqj:FQ.allOk 15 Aqi=true:=by decide +kernel
@[reducible] def Aqk:List FQ.C:=[⟨[Ag1,AA,Aae,AP,An,Av,Ao,Af,AO,V2,SZ,Q9,Ag4,WU,F4,EI],[5,Akj,Aj2,AkY,AkZ,27590752,Akf,Akf,Am4,AlH,Ali,Alg,AjZ,Aj0,Akc,Ak2]⟩,⟨[Ag1,AA,AP,Av,Ao,Af,Gs,Bd,V2,Ah,Mn,SZ,Ra,Aq,AhM,WE],[5,Akj,159132704,39876480,Apj,4212064,Akc,Ak1,AlH,8424128,Ak0,Ali,Alg,Aj2,AjZ,Aj0]⟩,⟨[Ag1,AA,Aae,An,AB,Ah,SZ,Sm,Rc,AhN,Xq,AN,X3,Ab,Bq],[1,Ajo,Ajz,85651040,AjL,Ajm,Ajm,71938249,AlF,AjA,AjB,Aka,Akf,23781152,Ajm]⟩,⟨[Ag1,AA,Aae,AP,Av,Ao,Af,AB,V2,SZ,Rc,AhN,Xq,AN,TR,Aaq],[1,Ajo,Ajz,83041792,54276256,31756448,31756448,AjL,25998519,-19528896,11387826,AjA,AjB,Aka,An3,19528896]⟩,⟨[Ag1,AA,Aae,AP,An,Av,Ao,Af,AO,V2,SZ,Rc,AhN,Xq,F4,EI],[5,Akj,Aj2,AkY,AkZ,27590752,Akf,Akf,Am4,AlH,Ali,Alg,AjZ,Aj0,Akc,Ak2]⟩,⟨[Ag1,AA,AP,An,Bd,Td,OV,Sm,Rd,Aq,Agg,WN,AK,F4,P0],[5,Akj,144014016,82779296,51081024,17027008,Ajm,114946285,-22451990,Aj2,AjZ,Aj0,215022176,70829136,40260256]⟩,⟨[Ag1,AA,AP,An,At,Bd,Td,SZ,Sm,Rd,Aq,Agg,WN,AK,Jg],[1,Ajo,31746752,19499808,6499936,772320,12237248,Ajm,Am5,AlF,Ajz,AjA,AjB,52448320,AjL]⟩,⟨[Ag1,AA,At,Gs,Td,SZ,Sm,Rd,Aq,Agg,WN,AK,QG,Pn,Adj],[1,Ajo,16739812,AlK,AjL,20536628,29677425,-6998461,Ajz,AjA,AjB,34285528,Am6,18935112,10032252]⟩,⟨[Ag1,AA,AP,An,AB,SZ,AS,Sm,Rd,Aq,Agg,WN,Ab,Bq,AN],[1,Ajo,Ake,31737056,AjL,Am7,24474496,Am5,AlF,Ajz,AjA,AjB,-44677344,Am7,Aka]⟩,⟨[Ag1,AA,Aae,AP,An,Bd,Td,OV,Sm,Z6,Ag2,W5,AK,F4,P0],[5,Akj,Aj2,144014016,82779296,51081024,17027008,Ajm,114946285,22451990,AjZ,Aj0,215022176,70829136,40260256]⟩,⟨[Ag1,AA,Aae,AP,An,At,Bd,Td,SZ,Sm,Z6,Ag2,W5,AK,Jg],[1,Ajo,Ajz,31746752,19499808,6499936,772320,12237248,Ajm,Am5,Amq,AjA,AjB,52448320,AjL]⟩,⟨[Ag1,AA,Aae,At,Gs,Td,SZ,Sm,Z6,Ag2,W5,AK,QG,Pn,Adn],[1,Ajo,Ajz,16739812,AlK,AjL,20536628,29677425,6998461,AjA,AjB,34285528,Am6,18935112,10032252]⟩,⟨[Ag1,AA,Aae,AP,An,AB,SZ,AS,Sm,Z6,Ag2,W5,Ab,Bq,AN],[1,Ajo,Ajz,Ake,31737056,AjL,Am7,24474496,Am5,Amq,AjA,AjB,-44677344,Am7,Aka]⟩,⟨[Ag1,AA,Aae,AP,An,Gs,Ai,Bd,Td,SZ,AS,Sm,Ahg,Z8,W5],[5,Akj,Aj2,191457856,130223136,Akc,673248,3637184,28462144,81749248,65448192,114946285,AjZ,22451990,Aj0]⟩,⟨[Ag1,Aae,AP,Av,Ag,Ao,Af,Gs,Bd,Mn,SZ,So,HE,AhM,WE,Zq],[5,Aj2,150708576,39876480,8424128,Apj,4212064,Akc,Ak1,Ak0,Ali,Apk,Am8,AjZ,Aj0,Alg]⟩,⟨[Ag1,AP,Av,Ag,Ao,Af,Gs,Bd,Mn,SZ,So,HE,AhM,WE,Q1,Aq],[5,150708576,39876480,8424128,Apj,4212064,Akc,Ak1,Ak0,Ali,Apk,Am8,AjZ,Aj0,Alg,Aj2]⟩,⟨[Ag1,Aae,AP,Av,At,Gs,Bd,Td,AS,So,HE,AhM,WE,Xy,Qy],[3,Aju,105179936,195928896,77999232,Ajw,AkX,An3,88318464,-69586123,Am1,Ajv,Ajx,13471194,205317312]⟩,⟨[Ag1,Aae,AP,An,AO,Td,OV,So,HE,AhM,WE,AK,Xy,F4,EI],[5,Aj2,144014016,82779296,Am4,17027008,Ajm,112153475,Am8,AjZ,Aj0,266103200,22451990,Akc,51081024]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,AB,SZ,So,HE,AhM,WE,Ab,Bq,AN,Zq],[5,Aj2,AkY,AkZ,Akf,Akf,Akc,Ali,Apk,Am8,AjZ,Aj0,-27590752,Ali,Am4,Alg]⟩,⟨[Ag1,AP,An,Ao,Af,AB,SZ,So,HE,AhM,WE,Ab,Bq,AN,Q1,Aq],[5,AkY,AkZ,Akf,Akf,Akc,Ali,Apk,Am8,AjZ,Aj0,-27590752,Ali,Am4,Alg,Aj2]⟩,⟨[Ag1,Aae,AP,An,AB,SZ,AS,So,HE,AhM,WE,Ab,Bq,AN,Xy],[1,Ajz,Ake,31737056,AjL,Am7,24474496,22430695,-558562,AjA,AjB,-44677344,Am7,Aka,Amq]⟩,⟨[Ag1,Aae,AP,Av,Ag,Ao,Af,Gs,Bd,Mn,SZ,Sq,Ja,AhM,WE,Zk],[15,26349165,452125728,119629440,25272384,427904736,12636192,91706640,11584800,207634272,-219219072,-248134669,Akj,8478825,2363835,42779262]⟩,⟨[Ag1,AP,Ao,Gs,Bd,Td,Mn,SZ,Sq,Ja,AhM,WE,AK,Q3,Aq],[3,88740320,77999232,Ajw,AkX,4212064,38999616,-28680384,-36148329,Ajo,Ajv,Ajx,1346496,6028614,Aju]⟩,⟨[Ag1,Aae,AP,An,At,Gs,Bd,Td,SZ,Sq,Ja,AhM,WE,AK,XC],[3,Aju,95240256,58499424,19499808,Ajw,AkX,36711744,88318464,67850647,Ajo,Ajv,Ajx,157344960,13471194]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,AB,SZ,Sq,Ja,AhM,WE,Ab,Bq,AN,Zk],[15,26349165,659760000,182361888,220270464,220270464,91706640,-219219072,-248134669,Akj,8478825,2363835,-82772256,-219219072,218167680,42779262]⟩,⟨[Ag1,AP,An,AB,SZ,AS,Sq,Ja,AhM,WE,Ab,Bq,AN,Q3,Aq],[3,AkJ,95211168,Ajw,14894976,Akf,67850647,Ajo,Ajv,Ajx,-134032032,14894976,Alo,-13471194,Aju]⟩,⟨[Ag1,Aae,AP,An,AB,SZ,AS,Sq,Ja,AhM,WE,Ab,Bq,AN,XC],[3,Aju,AkJ,95211168,Ajw,14894976,Akf,67850647,Ajo,Ajv,Ajx,-134032032,14894976,Alo,13471194]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,Gs,Bd,Td,Mn,SZ,AS,ZB,ZE,AhM,WE],[3,Aju,97115096,24451080,53716464,168312,Ajw,AkX,8062828,26774076,-4902552,12393852,2878597,Akb,Ajv,Ajx]⟩]
theorem Aql:FQ.allOk 15 Aqk=true:=by decide +kernel
@[reducible] def Aqm:List FQ.C:=[⟨[Agj,Aq,Aaf,AP,An,Ao,Af,Ar,Ap,KI,Zt,Gt,WW,AK,AN,H8,FW],[12,AoH,AnI,72858475548,813600744,15668667980,15668667980,AnJ,1627194768,AkV,19151362961,AmJ,AmK,57325324480,26666069472,83855877520,42334737452]⟩,⟨[Agk,Aq,Aaf,AP,An,Ao,Af,Ar,Ap,KI,Zt,Gt,WW,AK,AN,H8,FW],[6,8348452674,AmW,35948012742,250560354,7893971740,7893971740,AnQ,Ale,Aly,9503220265,AnR,AnS,28424111240,13006785636,41550956078,20900757376]⟩,⟨[AgH,AA,Ap,Kl,Ah,AgL,AgI,Aq,Agg,Rd,W5,AK,Tw,AN,AU,J8],[1,AjX,Ajt,Aj1,App,Aj1,1372177982742,AjT,AjU,Ane,AjV,687187126891,ApM,AkB,792112301127,Aj1]⟩,⟨[AgH,AA,Ap,Ol,AgN,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,GF,AgP,BU],[3,Anf,Anh,Aop,Aj1,1562530641927,2033159758990,ApN,Ang,Ani,Anj,2875367628681,Aop,4482,An9,1334649813245]⟩,⟨[AgH,AA,Ag,Ap,Ol,AgN,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,TT,BU],[3,Anf,813806243532,Anh,Aop,ApB,2376336894423,2575697260654,ApN,Ang,Ani,Anj,2061561389631,Aop,An9,1605918550631]⟩,⟨[AgJ,AA,Ap,Kl,Ah,AgL,AgI,Aq,Agg,Rd,W5,AK,Tw,AN,AU,J8],[4,Ajy,Ajq,AjD,Ak9,AjD,AoD,Ajp,Ajr,AkM,Ajs,32516371140,Aj4,AjC,Aoz,AjD]⟩,⟨[AgJ,AA,Ap,Ol,AgN,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,GF,AgP,BU],[4,Ajy,Ajq,Aks,Akd,AjD,18696600628,AkM,Ajp,Ajr,Ajs,39999998240,Aks,560,AjC,12273220428]⟩,⟨[AgJ,AA,Ag,Ap,Ol,AgN,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,TT,BU],[12,Any,22450879728,AnA,11225441544,21852400960,65557202880,71057057276,-7728712575,Anz,AlX,AlY,97549116672,11225441544,22450883088,44303283940]⟩,⟨[AgH,AA,Az,Av,At,Ao,Af,Ap,Bd,Ag3,Ah,Ac,Aq,Aho,Ahp,AcN,WE],[4,Akm,17355175428,Apu,Apv,Amy,Amy,Akk,Aoc,Apw,Apx,Apy,Akn,Ako,AkK,AkK,Akp]⟩,⟨[AgH,AA,Az,Av,At,Ao,Af,Ap,Bd,Ag3,Ah,Ac,Ahs,Yk,Ahp,AcQ,Xq],[4,Akm,17355175428,Apu,Apv,Amy,Amy,Akk,Aoc,Apw,Apx,Apy,Akn,Ako,AkK,AkK,Akp]⟩,⟨[AgH,AA,Az,Av,At,Ao,Af,Ap,Bd,Ag3,Ah,Ac,Ahs,Ahu,Ahp,AcT,YL],[4,Akm,17355175428,Apu,Apv,Amy,Amy,Akk,Aoc,Apw,Apx,Apy,Akn,Ako,AkK,AkK,Akp]⟩,⟨[AgH,AA,Az,Ax,Ao,Af,Ap,Bd,A1,Ah,Ac,AF,Ahx,AgI,Ahu,Ahp,Ahy],[6,AlU,1009122600648,1763377515825,1171897981442,1171897981442,Ak4,390632660472,227857261788,618489904332,102574675396,27010387877,AkL,1201680007800,Ak5,AkL,Ajt]⟩,⟨[AgH,An,AH,Ao,Af,Ap,AQ,A1,Ah,Ac,AhF,Ahi,AhG,AhE,Ahq,AhH,Ahj],[27,5065525677473,596808710398,Aoe,Aoe,Aof,4578154406117,3662128136232,11902410678527,-710311942134,Aog,2274345833787,Aoh,Aoi,1266496591563,320881881186,-4848085922139]⟩,⟨[AgH,AP,Av,Ao,Af,Ap,AO,Ah,Ac,AhF,AhG,AhE,Ahq,AhH,Ahk,Ahl,AhI],[6,AlS,Amv,Aj3,Aj3,Ak4,AlT,Apz,ApA,AkL,Ajt,Ak5,1263342715097,71307084708,-146292709572,AlW,981899028083]⟩,⟨[AgH,Az,AH,Ao,Af,Ap,AM,Ah,Ac,AF,AhG,AhE,AhH,Ahk,Ahl,AhJ,AhK],[30,7424991767460,178386557019,2138974850732,2138974850732,ApD,8138062524960,713070757440,1923452017060,9742353085631,Alp,ApF,356535423540,-731463547860,1795587378570,ApE,918927609480]⟩,⟨[AgH,An,AH,Ao,Af,Ap,AQ,A1,Ahb,Ah,Ac,AhF,AhG,AhE,Ahq,AhH,ZE],[27,5065525677473,596808710398,Aoe,Aoe,Aof,4578154406117,3662128136232,2573740088352,11902410678527,-710311942134,Aog,Aoh,Aoi,1266496591563,320881881186,2274345833787]⟩,⟨[AgH,AA,At,Ap,Om,AgL,AgI,Rd,Aq,Agg,W5,AK,D6,Pn,Ab5,Tw],[2,AlW,5976,AlP,AkB,520843544321,1702668864890,-186768440624,Ano,Anp,Anq,1396068205145,AkB,520843550297,1584224602254,2647605642263]⟩,⟨[AgH,AA,Az,An,Ap,Ol,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,BC,X3],[2,AlW,1085075003324,1041687100594,AlP,AkB,Aj1,1702668870866,-186768440624,Ano,Anp,Anq,1916911755442,AkB,Aj1,1063381048973]⟩,⟨[AgH,AA,An,At,Ap,Om,Ag3,AgL,Rd,Aq,Agg,W5,AK,D6,Aaq,TE],[8,ApG,6336898409016,542537501668,Aod,Akg,611297904984,-1627612504988,972785209199,ApH,31692037648,ApJ,8752722025088,Akg,Aok,6879435886780]⟩,⟨[AgJ,AA,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,Ac,Aq,Aho,Ahp,AcN,WE],[5,Anr,149621887,4631002500,AmE,AmE,AmB,4367200144,4573911588,7013055111,9204912688,AkO,Ans,Ant,AmF,AmF,Anu]⟩,⟨[AgJ,AA,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,Ac,Ahs,Yk,Ahp,AcQ,Xq],[5,Anr,149621887,4631002500,AmE,AmE,AmB,4367200144,4573911588,7013055111,9204912688,AkO,Ans,Ant,AmF,AmF,Anu]⟩,⟨[AgJ,AA,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,Ac,Ahs,Ahu,Ahp,AcT,YL],[5,Anr,149621887,4631002500,AmE,AmE,AmB,4367200144,4573911588,7013055111,9204912688,AkO,Ans,Ant,AmF,AmF,Anu]⟩,⟨[AgJ,AA,An,AH,Ao,Af,Ap,Ay,Bd,Al,Ah,Ac,Ahx,AgI,Ahu,Ahp,Ahy],[27,33436646829,38390841837,84457325,36202042670,36202042670,17111870136,48410152423,12123652428,62553682087,113068168792,3183501465,3030913107,37295269695,737694162,3030913107,2851978356]⟩,⟨[AgJ,An,Ao,Af,Ap,Ai,A1,Ah,Ac,AF,AhF,Ahi,AhG,AhE,Ahq,AhH,Ahj],[4,1193695301,Akd,Akd,Ajq,1391436178,3046095759,Ak9,-725767924,5983285305,Ajp,2323834296,Ajs,Ajr,1294054788,AlX,-4953577308]⟩,⟨[AgJ,Ag,Ao,Af,Ap,AO,Ah,Ac,AhF,AhG,AhE,Ahq,AhH,Ahk,Ahl,AK,AhI],[1,Aov,Akr,Akr,Akh,Al2,Aou,AkN,Ak6,Ak8,Ak7,1452186330,81966018,-168160465,412798109,Aow,1128672633]⟩,⟨[AgJ,Az,Ax,Ap,Ay,AM,Ah,Bk,AhG,AhE,AhH,Ahk,Ahl,AK,AhJ,AhK],[3,5120925477,6136880455,1901318904,2115991803,Al3,491795268,AmG,316886484,81966018,245898054,-504481395,Als,25444380668,336768123,Akh]⟩,⟨[AgJ,Ag,Ao,Af,Ap,Ah,Ac,AhF,AhG,AhE,Ahq,AhH,Ahk,Ahl,Ab,AN,AhI],[1,Aov,Akr,Akr,Akh,Aou,AkN,Ak6,Ak8,Ak7,1452186330,81966018,-168160465,412798109,Aow,Al2,1128672633]⟩,⟨[AgJ,An,Ao,Af,Ap,Ah,Ac,AhG,AhE,AhH,Ahk,Ahl,Ab,AN,AE,AhJ,AhK],[1,1706975159,Akr,Akr,Akh,Aou,AkN,Ak8,Ak7,81966018,-168160465,412798109,3339501697,Al2,2904372660,Ak6,211257656]⟩,⟨[AgJ,An,Ao,Af,Ap,Ai,A1,Ahb,Ah,Ac,AF,AhF,AhG,AhE,Ahq,AhH,ZE],[4,1193695301,Akd,Akd,Ajq,1391436178,3046095759,2629743012,Ak9,-725767924,5983285305,Ajp,Ajs,Ajr,1294054788,AlX,2323834296]⟩,⟨[AgJ,AA,At,Ap,Om,AgL,AgI,Rd,Aq,Agg,W5,AK,D6,Pn,Ab5,Tw],[4,Ajy,Ae7,Ajq,Aks,7184386072,23486190596,AkM,Ajp,Ajr,Ajs,32815611608,Aks,7184387192,Aoz,36520414692]⟩,⟨[AgJ,AA,Az,An,Ap,Ol,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,BC,X3],[4,Ajy,AoB,Alr,Ajq,Aks,7184386632,23486191716,AkM,Ajp,Ajr,Ajs,AjM,Aks,7184386632,14668014328]⟩,⟨[AgJ,AA,An,At,Ap,Om,Ag3,AgL,Rd,Aq,Agg,W5,AK,D6,Aaq,TE],[16,19814309232,87409608176,7483627732,10140367488,AnG,8432092296,-22450883052,13418357757,1796096656,437152096,1690061248,174967250520,AnG,14967255320,94893231428]⟩]
theorem Aqn:FQ.allOk 16 Aqm=true:=by decide +kernel
@[reducible] def Aqo:List FQ.C:=[⟨[Agj,Aq,Av,AH,Ar,Ay,A2,Al,Iv,Ad,Ak,Aa,As,At,Au],[1,Al4,2143078998,8,Al5,2222172192,Ajn,280,Aki,2086572620,3984966729,-2866962183,Al6,Al7,Al8]⟩,⟨[Agj,Aq,Av,AH,Ay,A2,Al,Iv,Ad,Ak,Aa,As,At,V3,W6],[1,Al4,2143078998,8,2222172192,Ajn,280,Aki,2086572620,3984966729,-2866962183,Al6,Al7,Al5,Al8]⟩,⟨[Agj,Aq,Aaf,An,Ar,AQ,Ay,A2,A1,Iv,Ad,Ak,QX,WV,WW],[4,AjO,AjP,960,AjQ,4286159116,316371592,Aj5,160,Ajl,4060132292,Akt,Ala,AjR,AjS]⟩,⟨[Agj,Aq,Aaf,An,AQ,Ay,A2,A1,Iv,Ad,Ak,QX,WV,V3,W6],[4,AjO,AjP,960,4286159116,316371592,Aj5,160,Ajl,4060132292,Akt,Ala,AjR,AjQ,AjS]⟩,⟨[Agj,Aq,Aaf,Ax,Ar,AQ,Ay,A2,Al,Iv,Ad,Ak,Q7,Xe,W6],[4,AjO,AjP,160,AjQ,4286157996,316372392,Aj5,Ae7,Ajl,4060132292,Akt,Ala,AjR,AjS]⟩,⟨[Agj,Aq,Aaf,Av,Ax,Ar,Ay,A2,Al,Iv,Ad,Ak,YK,Wu,W6],[4,AjO,AjP,8572315992,160,AjQ,8888688384,Aj5,Ae7,Ajl,8346290288,Akt,2866962215,AjR,AjS]⟩,⟨[Agj,Aq,Aaf,An,Ar,Iv,Am,Gt,Rh,WW,XJ,AK,AN,Ci,CM],[4,AjO,AjP,15939868068,AjQ,Ajl,160,AjR,-3215646763,AjS,24286158516,AjM,AnH,Aj5,Akt]⟩,⟨[Agj,Aq,Aaf,AP,Av,Ao,Af,Ar,KI,Ae,GJ,Zt,Gt,WW,AN,Ci,Dw],[2,AjW,Aj6,1627195237,14802043297,Al9,Al9,Aj7,Ajn,10515884021,Ajn,AmI,Aj8,Aj9,AkH,Ajl,10515884581]⟩,⟨[Agj,Aq,Aaf,An,Ao,Af,Ar,Ap,KI,Gt,Rh,WW,XJ,AK,AN,Ha,PZ],[20,AkP,AkQ,31879739336,15939867268,15939867268,AkR,AkS,31879733736,AkT,-16078233815,AkU,121430792580,136240524928,AoF,31879733736,30523738096]⟩,⟨[Agj,Aq,Aaf,An,A3,Ar,Ap,Gt,Rh,WW,XJ,AK,AN,NW,CM],[4,AjO,AjP,15939868068,160,AjQ,Aj5,AjR,-3215646763,AjS,24286158516,AjM,AoG,Ajl,15939866948]⟩,⟨[Agj,Aq,Aaf,AP,Av,Ao,Af,Ar,Ap,Ae,Zt,Gt,WW,AN,NW,Dw],[2,AjW,Aj6,1898394365,14530844169,Al9,Al9,Aj7,Ajl,10244684893,AmI,Aj8,Aj9,Ama,Ajn,Alu]⟩,⟨[Agj,Aq,Aaf,AP,An,Ar,AM,KI,Zt,Gt,WW,XJ,AK,AW,AZ,F8],[2,AjW,Aj6,7969933474,560,Aj7,Alv,Ajn,384659987,Aj8,Aj9,AnK,AkW,3525588642,Ajl,Ajn]⟩,⟨[Agj,Aq,Aaf,An,Ar,Ap,Iv,Gt,Rh,WW,Ab,EJ,AN,A9,Bi],[2,AjW,Aj6,AoI,Aj7,Ajl,Ajn,Aj8,AmI,Aj9,AkW,Al9,Ama,12143079258,Alu]⟩,⟨[Agj,Aq,Aaf,An,Ar,Ap,Iv,A0,Zt,Gt,WW,Ab,AN,A9,G5],[2,AjW,Aj6,560,Aj7,Ajl,Ajn,Alv,AmI,Aj8,Aj9,-113013492,Ama,12143079258,AnK]⟩,⟨[Agj,Aq,Aaf,AP,An,A2,AM,Iv,Ae,A0,Am,Zt,Gt,V3,W6],[2,AjW,Aj6,279053654,7690880380,Ajl,AkH,Ajn,11864025604,4067986898,AnK,AmI,Aj8,Aj7,Aj9]⟩,⟨[Agj,Aq,Aaf,An,Ao,Af,Ar,A2,AM,Iv,Ae,A0,Am,Gt,Zg,UV],[2,AjW,Aj6,7830407207,139526827,139526827,Aj7,Ajl,AkH,Ajn,12143079258,3649406417,4312672611,Aj8,AmI,Aj9]⟩,⟨[Agk,Aq,An,Ar,AQ,Ay,A2,Iv,Ad,Ak,A0,Aa,As,At,Au],[1,AmQ,280,AmR,1073023847,21749912,AjE,Alm,1011254201,3907057409,81688240,-2784513351,AmS,AmT,AmU]⟩,⟨[Agk,Aq,An,AQ,Ay,A2,Iv,Ad,Ak,A0,Aa,As,At,V3,W6],[1,AmQ,280,1073023847,21749912,AjE,Alm,1011254201,3907057409,81688240,-2784513351,AmS,AmT,AmR,AmU]⟩,⟨[Agk,Aq,Aaf,An,Av,Ar,Ay,A2,Iv,Ad,Ak,AR,QX,WV,WW],[4,AjF,AjG,Ae7,AoT,AjH,AkI,AjI,Ajk,AoU,AnO,AmV,Alc,AjJ,AjK]⟩,⟨[Agk,Aq,Aaf,An,Av,Ay,A2,Iv,Ad,Ak,AR,QX,WV,V3,W6],[4,AjF,AjG,Ae7,AoT,AkI,AjI,Ajk,AoU,AnO,AmV,Alc,AjJ,AjH,AjK]⟩,⟨[Agk,Aq,Aaf,An,Av,Ar,Ay,A2,Iv,Ad,Ak,AR,Q7,Xe,W6],[4,AjF,AjG,Ae7,AoT,AjH,AkI,AjI,Ajk,AoU,AnO,AmV,Alc,AjJ,AjK]⟩,⟨[Agk,Aq,Aaf,An,Av,Ar,Ay,A2,Iv,Ad,Ak,AR,YK,Wu,W6],[4,AjF,AjG,Ae7,AoT,AjH,AkI,AjI,Ajk,AoU,AnO,AmV,Ame,AjJ,AjK]⟩,⟨[Agk,Aq,Aaf,An,A3,Ar,Iv,Gt,Rh,WW,AK,XJ,AN,Ci,CM],[4,AjF,AjG,15628230756,AmV,AjH,Ajk,AjJ,-3139314843,AjK,AjM,23965341828,AnP,AjI,AnO]⟩,⟨[Agk,Aq,Aaf,AP,Av,Ao,Af,Ar,KI,Ae,GJ,Zt,Gt,WW,AN,Ci,Dw],[2,Akl,Akv,1574052565,14700713737,Amf,Amf,Akw,AjE,10408618349,AjE,AoV,Akx,Aky,Aln,Ajk,10408618909]⟩,⟨[Agk,Aq,Aaf,An,Ao,Af,Ar,Ap,KI,Gt,Rh,WW,AK,XJ,AN,Ha,PZ],[20,AoW,AoX,30929711912,16281735556,16281735556,AoY,AoZ,30929706312,Ao0,-15696574215,Ao1,134873051776,119826709140,43355952120,30929706312,30094510732]⟩,⟨[Agk,Aq,Aaf,An,Ar,Ap,Am,Gt,Rh,WW,AK,XJ,AN,NW,CM],[4,AjF,AjG,15628230756,AjH,AjI,AmV,AjJ,-3139314843,AjK,AjM,23965341828,AkI,Ajk,Ald]⟩,⟨[Agk,Aq,Aaf,AP,Av,Ao,Af,Ar,Ap,Ae,Zt,Gt,WW,AN,NW,Dw],[2,Akl,Akv,1741091681,14533674621,Amf,Amf,Akw,Ajk,10241579233,AoV,Akx,Aky,Amg,AjE,10241579793]⟩,⟨[Agk,Aq,Aaf,AP,An,Ar,AM,KI,Zt,Gt,WW,AK,XJ,AW,AZ,F8],[2,Akl,Akv,7814114818,560,Akw,Alz,AjE,383871283,Akx,Aky,AkW,Ao2,3641896086,Ajk,AjE]⟩,⟨[Agk,Aq,Aaf,An,Ar,Ap,Iv,Gt,Rh,WW,Ab,EJ,AN,A9,Bi],[2,Akl,Akv,AnT,Akw,Ajk,AjE,Akx,AoV,Aky,AkW,Amf,Amg,11982670914,10241579793]⟩,⟨[Agk,Aq,Aaf,An,Ar,Ap,Iv,A0,Zt,Gt,WW,Ab,AN,A9,G5],[2,Akl,Akv,560,Akw,Ajk,AjE,Alz,AoV,Akx,Aky,-123539292,Amg,11982670914,Ao2]⟩,⟨[Agk,Aq,Aaf,An,A2,FS,AM,Iv,KI,Ae,A0,Am,Zt,Gt,V3,W6],[14,19479722906,1745076214,54698807646,1169273812,65379850,27814479310,519257056,65379850,83878696398,28027959776,29179892672,9982072149,413935074,9946333516,1657722248]⟩,⟨[Agk,Aq,Aaf,An,Ar,A2,FS,AM,Iv,KI,Ae,A0,Am,Gt,Zg,UV],[14,19479722906,1745076214,54698807646,9946333516,1169273812,65379850,27814479310,519257056,65379850,83878696398,28027959776,29179892672,413935074,9982072149,1657722248]⟩]
theorem Aqp:FQ.allOk 16 Aqo=true:=by decide +kernel
@[reducible] def Aqq:List FQ.C:=[⟨[Ag1,AA,AP,An,Av,At,Ao,Af,Gs,Bd,V2,Bk,Aq,Aho,ZH,AcN,WU],[5,Akj,AkY,AkZ,Amr,Ak0,AlI,AlI,Akc,Ak1,AlH,28519508,Aj2,AjZ,Am2,Am2,Aj0]⟩,⟨[Ag1,AA,AP,An,Av,At,Ao,Af,Gs,Bd,V2,Bk,Ahs,Yk,ZH,AcQ,Xq],[5,Akj,AkY,AkZ,Amr,Ak0,AlI,AlI,Akc,Ak1,AlH,28519508,Aj2,AjZ,Am2,Am2,Aj0]⟩,⟨[Ag1,AA,AP,An,Av,At,Ao,Af,Gs,Bd,V2,Bk,Ahs,Ahu,ZH,AcT,Xq],[5,Akj,AkY,AkZ,Amr,Ak0,AlI,AlI,Akc,Ak1,AlH,28519508,Aj2,AjZ,Am2,Am2,Aj0]⟩,⟨[Ag1,AA,AP,An,At,Ao,Af,Ay,Gs,Bd,Al,V2,Bk,Ahx,Ahu,ZH,Ajd],[3,Akb,94011196,21296056,7281140,AjN,AjN,72384500,Ajw,13798192,37940804,2980845,9523544,Aju,Ajv,Aju,Ajx]⟩,⟨[Ag1,AP,An,Ao,Af,AO,Gs,Bk,AhF,Yj,Aji,AhE,AaJ,AaK,HE,AK,Aje],[3,AkJ,7243168,AjN,AjN,AkA,Ajw,Alh,Aju,7708515,Ajx,Ajv,31449217,Am3,Am1,AlJ,25233850]⟩,⟨[Ag1,AP,An,Ao,Af,Ay,Gs,Al,Bk,Yj,Aji,AhE,AaK,HE,AK,ZM,Ajj],[3,69053566,7243168,AjN,AjN,55947554,Ajw,62898434,Alh,7708515,Ajx,Ajv,Am3,Am1,AlJ,Aju,945534]⟩,⟨[Ag1,AP,An,Ao,Af,AB,Bk,AhF,Yj,Aji,AhE,AaJ,AaK,HE,Ab,AN,Aje],[3,AkJ,7243168,AjN,AjN,Ajw,Alh,Aju,7708515,Ajx,Ajv,31449217,Am3,Am1,AlJ,Alo,25233850]⟩,⟨[Ag1,AP,An,Ao,Af,AB,Ac,Yj,Aji,AhE,AaK,HE,Ab,AN,AE,ZM,Ajj],[3,AkJ,70141602,Ajm,Ajm,Ajw,4994200,7708515,Ajx,Ajv,Am3,Am1,AlJ,Alo,62898434,Aju,945534]⟩,⟨[Ag1,AP,An,Ao,Af,AQ,Gs,Al,Bk,AF,AhF,Aji,AhE,AaJ,AaK,Sq,Ja],[3,102436284,50759988,AjN,AjN,22564836,Ajw,AkA,Alh,20951984,Aju,Ajx,Ajv,6215367,Am3,-7149953,Ajo]⟩,⟨[Ag1,AP,An,Ao,Af,AQ,Gs,Al,Bk,AF,AhF,Aji,AhE,AaJ,AaK,ZB,ZE],[3,102436284,50759988,AjN,AjN,22564836,Ajw,AkA,Alh,20951984,Aju,Ajx,Ajv,6215367,Am3,6032829,Akb]⟩]
theorem Aqr:FQ.allOk 16 Aqq=true:=by decide +kernel
@[reducible] def Aqs:List FQ.C:=[⟨[AgH,AA,Az,Ap,Ol,Ah,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,AgQ,AgR,TE],[20,3591174757140,26150458554156,1837855218960,Aoo,976416529004,Aoo,12035192779120,2771048961545,325527217060,79230094120,306309203160,18192701025416,Aoo,Amz,Amz,40256433537700]⟩,⟨[AgJ,AA,Az,Ap,Ol,Ah,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,AgQ,AgR,TE],[20,AkC,180356473332,AkE,Alt,6734218888,Alt,83005230740,19111580885,AkD,AkF,AkG,193265775112,Alt,Aks,Aks,277643627960]⟩,⟨[AgU,Aq,As,A2,KI,Th,S1,Sw,Rd,At,WW,AgV,AK,A5,GF,AgP,BU],[12,AoH,AnJ,13333034736,AkV,15668667980,47819601324,63499338268,-8600886645,AnI,AmJ,AmK,119593196028,11705839968,406800372,26666069472,41927943692]⟩,⟨[AgU,Aq,Ag,As,A2,Th,S1,Sw,Rd,At,WW,AgV,AK,A5,NW,TT,BU],[12,AoH,25038871344,AnJ,13333034736,24286158676,72858476028,79107124892,-8600886645,AnI,AmJ,AmK,94961125056,11705839968,AkV,25038874704,49325033272]⟩,⟨[AgU,Aq,As,A2,KI,S1,GB,Sw,Rd,At,WW,AgV,AK,A5,GF,TB,AgS],[4,AjO,AjQ,Ama,Ajl,Ajl,3133733596,23255601820,Ala,AjP,AjR,AjS,39864398676,AkH,135600124,27042982516,15020559096]⟩,⟨[AgU,Aq,Az,An,As,A2,KI,S1,GB,Sw,Rd,At,WW,AgV,AK,A5,X7],[4,AjO,26636182144,271200248,AjQ,Ama,Ajl,Ajl,3133733596,23255601820,Ala,AjP,AjR,AjS,AjM,AkH,12022423420]⟩,⟨[AgY,Aq,As,A2,KI,Th,S1,Sw,Rd,At,WW,AgV,AK,A5,GF,AgP,BU],[12,Ape,AnV,13006785636,Ale,Aph,47864947788,63068025052,-8598604773,AnU,AnW,AnX,119749436046,12004550940,250560354,26013571272,41550961022]⟩,⟨[AgY,Aq,Ag,As,A2,Th,S1,Sw,Rd,At,WW,AgV,AK,A5,NW,TT,BU],[12,Ape,25011333216,AnV,13006785636,24292094788,72876284364,79074092972,-8598604773,AnU,AnW,AnX,94988663184,12004550940,Ale,25011336576,49303431268]⟩,⟨[AgY,Aq,As,A2,KI,S1,GB,Sw,Rd,At,WW,AgV,AK,A5,GF,TB,AgS],[4,AjF,AjH,Amg,Ajk,Ajk,3157588696,23127734148,Alc,AjG,AjJ,AjK,39916478682,Aln,83520118,26731629026,14902849906]⟩,⟨[AgY,Aq,Az,An,As,A2,KI,S1,GB,Sw,Rd,At,WW,AgV,AK,A5,X7],[4,AjF,26481068672,167040236,AjH,Amg,Ajk,Ajk,3157588696,23127734148,Alc,AjG,AjJ,AjK,AjM,Aln,11828779120]⟩,⟨[AgH,Az,At,AH,Ao,Af,Ap,Ay,Bd,Ahb,Ah,Bk,Ahx,Ahi,Ahz,AhA,Ahp,AhB],[3,108304718010,289167206069,158813894065,242677533742,242677533742,Anh,435196759629,416334337375,Anf,705501534480,195705406585,Ang,958206636087,Anj,Ani,140721843507,35653542354]⟩,⟨[AgH,Az,AH,Ao,Af,Ap,Ay,Bd,Ahb,Ah,Ac,AF,Ahx,Ahi,Ahz,AhA,Ahp,AhC],[30,1796118027180,1805999062011,3472728595828,3472728595828,ApD,8748558695880,5628873740280,5386762135710,6341944497720,2963347002260,1445971855159,ApE,8155924666710,Alp,ApF,1407218435070,356535423540]⟩,⟨[AgH,Az,Ax,AH,Ao,Af,Ap,Ay,Bd,Ahb,Ah,Ac,Ahx,Ahi,AhD,AhE,AhC,Ahp],[24,2336721919248,4182947160067,518227067845,4031442241854,4031442241854,2205426262752,1599881971680,2703443997216,4309409708568,4173728100672,1170907605136,390632660472,4725084738360,Akk,95076112944,Aod,675860999304]⟩,⟨[AgH,AA,Az,An,Ap,AO,AgL,AgI,Rd,Aq,Agg,W5,AK,AhO,AhP,AhQ,TE],[20,3591174757140,8138062524920,36458671085812,1837855218960,4340300013312,Aoo,12035192779120,2771048961545,325527217060,79230094120,306309203160,19169117554420,ApK,Amz,Amz,40256433537700]⟩,⟨[AgJ,An,AH,Ao,Af,Ap,Ay,Bd,Al,Ahb,Ah,Bk,Ahx,Ahi,Ahz,AhA,Ahp,AhB],[6,1493930010,540054826,6648602923,6648602923,AnE,19619682686,9731513160,1650584750,7430365962,12876026240,2699511777,AnF,13217264604,Akh,AmH,1941082182,491796108]⟩,⟨[AgJ,An,Ax,Ao,Af,Ap,Ay,Bd,Ahb,Ah,Bk,AF,Ahx,Ahi,Ahz,AhA,Ahp,AhC],[2,825840742,1175188835,Anw,Anw,AlY,4022514880,2588109576,2476788654,3741813830,681261211,320040525,224512082,3750026724,211257656,54644012,647027394,AmH]⟩,⟨[AgJ,Az,AH,Ao,Af,Ap,Ay,Bd,Ahb,Ah,Bk,AF,Ahx,Ahi,AhD,AhE,AhC,Ahp],[30,20145109410,1511055564,35621451747,35621451747,19013189040,13792733520,23306647080,37151829810,35982098040,5047252645,39018214156,3367681230,40735404300,AmB,819660180,6337729680,5826661770]⟩,⟨[AgJ,AA,Az,An,Ap,AO,AgL,AgI,Rd,Aq,Agg,W5,AK,AhO,AhP,AhQ,TE],[20,AkC,56127207540,251450936624,AkE,29934510784,Alt,83005230740,19111580885,AkD,AkF,AkG,AoE,AnG,Aks,Aks,277643627960]⟩,⟨[AgU,Aag,An,Ag,Ao,Af,As,A2,Ai,AM,Iv,Abd,V3,Ah,AhT,AhU,GI],[1,Al6,3792860745,4562180448,769319974,769319974,Al5,Ajn,273966473,1677006855,Aki,Al4,4567491478,2086572883,Al7,Al8,2855892866]⟩,⟨[AgU,Aag,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,Abd,V3,Ah,AG,AhT,AhU,U5],[20,AkQ,Alj,Amb,AjY,AjY,AkR,Alw,AkS,Alb,Aku,AkP,59071598544,Alk,4034778877,AkT,AkU,Alb]⟩,⟨[AgU,Aag,Ag,Ao,Af,As,AO,A2,Ai,FS,KI,Abd,V3,Ah,QX,AhV,AgV,GI],[4,AjP,5313287952,Alx,Alx,AjQ,2174231884,Aj5,4816064044,Ajl,Ajl,AjO,22741984192,AoJ,-210317697,AjR,AjS,AoK]⟩,⟨[AgU,Aag,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,Abd,V3,Ah,QX,AhV,AgV,U5],[20,AkQ,Alj,Amb,AjY,AjY,AkR,Alw,AkS,Alb,Aku,AkP,59071598544,Alk,Amc,AkT,AkU,Alb]⟩,⟨[AgU,Aag,An,Ag,Ao,Af,As,A2,Ai,Iv,Ah,GW,QX,AhV,Yk,Sv,AgV],[4,AjP,10942950464,2596657812,Alx,Alx,AjQ,Aj5,AnH,Ajl,AoJ,AoK,-210317697,AjR,9082403588,-5601092164,AjS]⟩,⟨[AgU,Aag,An,Ag,Ao,Af,As,A2,Ai,Iv,Ah,GW,QX,AhV,Sy,Yx,AgV],[12,AnI,32828851392,7789973436,Akt,Akt,AnJ,1627194768,23411679936,AkV,25038874596,Alb,-630953091,AmJ,-21646118600,AjO,AmK]⟩,⟨[AgU,Aag,Ag,Ao,Af,As,AO,A2,Ai,FS,KI,Ah,QX,AhV,ZD,ZC,GI,AgV],[4,AjP,5313287952,Alx,Alx,AjQ,2174231884,Aj5,4816064044,Ajl,Ajl,AoJ,-210317697,AjR,17140892028,AjO,AoK,AjS]⟩,⟨[AgU,Aag,Az,Av,AA,Ao,Af,As,A2,FS,Iv,Ah,QX,AhV,ZD,ZC,U5,AgV],[60,7471812660,2258164344,44668002604,Alw,120678077352,120678077352,42838392720,8135973840,39019466560,4067986920,122936208636,17334605451,1743422940,93198413172,84016382460,122936225436,7139732100]⟩,⟨[AgU,Ag,Ao,Af,As,AO,A2,Ai,FS,KI,Abd,V3,Ah,Yh,AhW,At,AgV,GI],[4,5313287952,Alx,Alx,AjQ,2174231884,Aj5,4816064044,Ajl,Ajl,AjO,22741984192,AoJ,559002285,AjR,AjP,AjS,AoK]⟩,⟨[AgU,Az,An,Ao,As,Ay,A2,FS,Iv,Abd,V3,Ah,Bp,Yh,AhW,At,AgV,U5],[4,4125601632,2920832792,5746575112,AjQ,13335406708,Aj5,7046433340,Ajl,AjO,9515689664,9967265012,5746575112,342359247,AjR,AjP,AjS,7046433340]⟩,⟨[AgU,Aag,An,Ag,As,A2,Ai,Iv,Abd,Ah,GW,TK,AT,AhW,YK,AgV],[4,AjP,48135973716,20080699404,AjQ,Aj5,AnH,Ajl,AjO,12115406084,4577177016,3769114552,Akt,AjR,3215646803,AjS]⟩,⟨[AgU,Aag,An,Ag,As,A2,Ai,Iv,Abd,Ah,GW,TK,AT,ZT,WW,AgV],[4,AjP,48135973716,20080699404,AjQ,Aj5,AnH,Ajl,AjO,12115406084,4577177016,3769114552,Akt,2866962215,AjR,AjS]⟩,⟨[AgU,Aag,An,Ag,As,A2,Ai,Iv,Abd,Ah,GW,TK,AT,Z6,AhV,AgV],[4,AjP,48135973716,20080699404,AjQ,Aj5,AnH,Ajl,AjO,12115406084,4577177016,3769114552,Akt,2866962215,AjR,AjS]⟩,⟨[AgU,Aq,An,As,Ap,Iv,Ah,Ac,Bk,Sw,Yl,Ah0,YM,Ab,AN,N3],[1,Al4,5501468314,Al5,Ajn,Aki,5501468034,Ala,1328322259,2544567295,Al6,Al7,Al8,-814757370,AnN,AnM]⟩]
theorem Aqt:FQ.allOk 17 Aqs=true:=by decide +kernel
@[reducible] def Aqu:List FQ.C:=[⟨[AgU,Aq,Av,Ao,Af,As,AO,A2,FS,KI,Ah,Ac,Sw,Yl,Ah0,YM,Ahw,Tt],[3,4200819123,749278655,6071539940,6071539940,2141919636,5242721946,All,203399346,203399346,6259718649,9613732362,7633701885,373590633,87171147,356986605,12331258616,6071539127]⟩,⟨[AgU,Aq,An,AH,Ao,Af,As,A2,A1,Iv,Ah,Ac,AF,Sw,Ah3,Ah0,Ah2],[10,14002730410,11110864990,2278679193,8725864204,8725864204,7139732120,Aku,9754866640,AoN,20865728830,-2103176970,22115405677,25445672950,1245302110,290570490,1189955350]⟩,⟨[AgU,Aq,Av,Ao,Af,As,Ay,A2,FS,Iv,V3,Ah,Aj,S1,Q7,At,Aia,AgV],[12,AoH,26846034468,24286159760,24286159760,AnJ,50575871760,1627194768,24662517232,AkV,18790226924,25038874596,376360724,-24662517232,3542193235,AnI,AmJ,AmK]⟩,⟨[AgU,Aq,Aag,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,V3,Ah,S1,Q9,W6,AhZ],[20,AkP,AkQ,Alj,Amb,AjY,AjY,AkR,Alw,AkS,Alb,Aku,Amd,Alk,AoP,Amc,AkT,AkU]⟩,⟨[AgU,Aq,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,V3,Ah,S1,Ra,At,Aib,YM],[20,AkP,Alj,Amb,AjY,AjY,AkR,Alw,AkS,Alb,Aku,Amd,Alk,AoP,Amc,AkQ,AkT,AkU]⟩,⟨[AgU,Aq,Aag,Ag,AA,As,A2,FS,Iv,Ah,S1,Sw,Rc,Xr,WF,Ux,AU],[3,4200819123,373590633,21789307123,1178886010,2141919636,All,1950973328,203399346,6259718649,-3129859338,1373983209,1620968256,87171147,356986605,15084759669,40003926943]⟩,⟨[AgU,Aq,Aag,Av,Ao,Af,As,KI,Ah,S1,Sw,Rc,Xr,WF,X3,AN,Ci,Adh],[2,AjW,Aj6,30086053258,8293712396,8293712396,Aj7,Ajn,16911203074,Ajn,5360333718,-1548325709,Aj8,Aj9,12738057308,AkH,Ajl,17046803198]⟩,⟨[AgU,Aq,Aag,Az,An,As,Iv,Sw,Rc,Xr,WF,X3,AN,Ci,Tv,AK],[2,AjW,Aj6,8346291550,AoI,Aj7,Ajn,AoQ,559002281,Aj8,Aj9,AnK,AkH,Ajl,Alv,AkW]⟩,⟨[AgU,Aq,Aag,Az,An,As,Ap,Iv,Ah,S1,Sw,Rc,Xr,WF,X3,AN,Ec],[4,AjO,AjP,8572318516,55939867028,AjQ,Aj5,Ajl,AjM,Akt,42058003396,Ala,AjR,AjS,AjY,AoG,Akt]⟩,⟨[AgU,Aq,Aag,Az,Av,Ao,Af,As,Ap,KI,V3,Ah,S1,Rc,Xr,WF,AN,Wf],[20,AkP,AkQ,Alj,1882845348,AjY,AjY,AkR,AkS,Aku,Amd,Alk,AoP,Amc,AkT,AkU,AoF,42334737452]⟩,⟨[AgU,Aq,Aag,AP,An,Ao,Af,As,Ap,KI,V3,S1,Rc,Xr,WF,X3,AN,Aar],[4,AjO,AjP,4293947408,271200248,12866265924,12866265924,AjQ,Aj5,Ajl,12209462356,-11193865768,3566170747,AjR,AjS,10289890852,AoG,11465064896]⟩,⟨[AgU,Aq,Aag,Az,Av,Ao,Af,As,AO,KI,V3,Ah,S1,Rc,Xr,WF,AZ,F8],[20,AkP,AkQ,Alj,1882845348,AjY,AjY,AkR,AoF,Aku,Amd,Alk,AoP,Amc,AkT,AkU,AkS,42334737452]⟩,⟨[AgU,Aq,As,AO,KI,S1,GB,Sw,Rd,At,WW,AgV,AK,AZ,Adj,BU,X3],[20,AkP,AkR,AoF,Aku,Aku,15939868228,117362810092,-14673811385,AkQ,AkT,AkU,AoE,AkS,1356001240,133994511464,60383317348]⟩,⟨[AgU,Aq,Az,An,As,AO,KI,S1,Sw,Rd,At,WW,AgV,AK,AZ,TE,TB],[1,Al4,2086572883,3984967057,Al5,AnN,Aki,Aki,2680166859,262551195,Al6,Al7,Al8,Aoy,Ajn,3917166995,AnN]⟩,⟨[AgU,Aq,As,Iv,Ah,Sw,At,WW,Rd,AgV,AK,Ci,Tw,AN,AU,Aig],[2,AjW,Aj7,Ajn,AnL,AoQ,Aj6,Aj8,559002281,Aj9,15826853634,Ajl,AnK,AkH,12143079880,Alv]⟩,⟨[AgU,Aq,An,As,Iv,Sw,At,WW,Rd,AgV,AK,Ci,Ab5,Tw,AN,TE],[2,AjW,AoI,Aj7,Ajn,AoQ,Aj6,Aj8,559002281,Aj9,AkW,Ajl,AnL,8346291550,AkH,Alv]⟩,⟨[AgU,Aq,Av,As,KI,Ah,S1,GB,Sw,Rd,At,WW,AgV,Ci,X3,AN,Adj],[2,AjW,13498628466,Aj7,Ajn,33498627866,Ajn,8293712396,38535183302,-9842038105,Aj6,Aj8,Aj9,Ajl,12738057308,AkH,33634227990]⟩,⟨[AgU,Aq,Az,An,As,KI,S1,Sw,Rd,At,WW,AgV,AK,Ci,X3,AN,TE],[1,Al4,4308745339,3984967057,Al5,Aki,Aki,2680166859,262551195,Al6,Al7,Al8,Aoy,Ajn,AnN,1950973328,3917166995]⟩,⟨[AgU,Aq,As,AO,Ah,GB,Sw,Rd,At,WW,AgV,AK,Ci,Adj,XL,TB],[6,8401638246,AmL,11705839968,36805597058,12143079880,63839723290,-13501843007,AmM,AmO,AmN,23194401142,AkV,36805598738,All,24662517232]⟩,⟨[AgU,Aq,Az,An,As,AO,KI,S1,Sw,Rd,At,WW,AgV,AK,Ci,TE,TB],[1,Al4,2086572883,3984967057,Al5,1950973328,Aki,Aki,2680166859,262551195,Al6,Al7,Al8,Aoy,Ajn,3917166995,AnN]⟩,⟨[AgU,Aq,AA,As,A2,Iv,S1,Sw,Rd,At,WW,AgV,AK,A5,GG,Ab5,Tw],[4,AjO,Ae7,AjQ,Ama,Ajl,7969932994,26118135168,Ala,AjP,AjR,AjS,32030064686,AkH,AoI,24286159760,40602383202]⟩,⟨[AgU,Aq,Az,An,As,A2,KI,S1,Sw,Rd,At,WW,AgV,AK,A5,FY,X3],[4,AjO,17234981356,15939868228,AjQ,Ama,Ajl,8105533118,26389335416,Ala,AjP,AjR,AjS,AjM,AkH,7834333990,16723023814]⟩,⟨[AgU,Aq,An,AA,As,A2,Iv,V3,S1,Rd,At,WW,AgV,AK,A5,Aar,TE],[16,22404368656,97144639040,8346291604,11423571392,17777379648,1084796512,9364672616,-25038874668,14904882681,1992483376,464912784,1903928560,176692578264,15607786624,16692583064,105490926164]⟩,⟨[AgU,Aq,An,As,Ap,Iv,Ah,S1,Sw,Rd,At,WW,AgV,Ab,FC,AN,X3],[4,AjO,64512185544,AjQ,Aj5,Ajl,48572317316,Akt,42058003396,Ala,AjP,AjR,AjS,-8572318516,Akt,AoG,AjY]⟩,⟨[AgU,Aq,Aag,An,As,A2,Ai,FS,KI,Ah,Th,S1,AS,Sw,Z6,Aii,AgV],[108,151229488428,13449262788,293692081464,77109106896,14644752912,85020676896,41894814176,7322376456,328264488944,102914617580,274171415020,156204996896,411497627580,77407979805,3138161292,12851517780]⟩,⟨[AgU,Aq,Aag,An,As,A2,Ai,FS,KI,Ah,Th,S1,AS,Sw,AhV,Z8,AgV],[108,151229488428,13449262788,293692081464,77109106896,14644752912,85020676896,41894814176,7322376456,328264488944,102914617580,274171415020,156204996896,411497627580,3138161292,77407979805,12851517780]⟩,⟨[AgU,Aag,Az,Av,AA,Ao,Af,As,A2,FS,Iv,Ah,S1,AS,Sx,Sv,Aib,WX],[6,AmM,4848377888,9089361714,3769114434,AmP,AmP,AmL,AkV,AkH,All,7671059410,-7671061090,Amc,-8476356656,-8401638246,AmO,AmN]⟩,⟨[AgU,Aag,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,Ah,S1,AS,Sy,Yx,Aib,WX],[6,AmM,4848377888,12858476148,AmP,AmP,AmL,11307343302,AkV,7671061090,All,7671059410,-7671061090,Amc,-5675810574,AjW,AmO,AmN]⟩,⟨[AgU,Aag,Az,Ao,Af,As,Ay,A2,FS,Iv,Ah,Th,S1,AS,ZD,ZC,Aib,WX],[6,AmM,4848377888,AmP,AmP,AmL,17736581376,AkV,9814140448,All,9814138768,2143079358,-3384902374,1492043101,74718410,8401638246,AmO,AmN]⟩,⟨[AgY,Aag,AP,Ao,Af,As,Ay,A2,Ai,AM,Iv,Abd,V3,Ah,AhT,AhU,GI],[1,AmS,767742294,767742566,767742566,AmR,3761768563,AjE,4077009102,1685517951,Alm,AmQ,4554624724,2852020334,AmT,AmU,2852020614]⟩,⟨[AgY,Aag,Az,Av,AA,Ao,Af,As,A2,FS,Iv,Abd,V3,Ah,AG,AhT,AhU,U5],[60,Amh,Ami,Amj,AlA,Akz,Akz,Amk,Aml,Amm,Alf,Amn,176832924792,Amo,12055569831,Amp,AlB,122898957516]⟩,⟨[AgY,Aag,AP,Ao,Af,As,AO,A2,Ai,FS,KI,Abd,V3,Ah,QX,AhV,AgV,GI],[4,AjG,5318326444,AlC,AlC,AjH,2597705660,AjI,4904210952,Ajk,Ajk,AjF,22713213432,13655438604,-207037825,AjJ,AjK,Ao3]⟩]
theorem Aqv:FQ.allOk 17 Aqu=true:=by decide +kernel
@[reducible] def Aqw:List FQ.C:=[⟨[AgY,Aag,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,Abd,V3,Ah,QX,AhV,AgV,U5],[20,AoX,719247228,42920948280,AlD,AlD,AoY,AlA,AoZ,40966319172,AmX,AoW,58944308264,40966313572,5792530737,Ao0,Ao1,40966319172]⟩,⟨[AgY,Aag,An,Ao,Af,As,Ay,A2,Ai,Iv,Ah,GW,QX,AhV,Yk,Sv,AgV],[4,AjG,8337113280,AlC,AlC,AjH,2386542552,AjI,10389576512,Ajk,Ao4,Ao3,-207037825,AjJ,9057773708,-5565635116,AjK]⟩,⟨[AgY,Aag,An,Ao,Af,As,Ay,A2,Ai,Iv,Ah,GW,QX,AhV,Sy,Yx,AgV],[12,AnU,25011339840,Ald,Ald,AnV,7159627656,1002234696,31168729536,Ale,25011336480,40966319172,-621113475,AnW,-21607686008,AjF,AnX]⟩,⟨[AgY,Aag,Ag,Ao,Af,As,AO,A2,Ai,FS,KI,Ah,QX,AhV,ZD,ZC,GI,AgV],[4,AjG,5318326444,AlC,AlC,AjH,2597705660,AjI,4904210952,Ajk,Ajk,Ao4,-207037825,AjJ,17147578316,AjF,Ao3,AjK]⟩,⟨[AgY,Aag,Az,Av,AA,Ao,Af,As,A2,FS,Iv,Ah,QX,AhV,ZD,ZC,U5,AgV],[60,Amh,Ami,Amj,AlA,Akz,Akz,Amk,Aml,Amm,Alf,Amo,17377592211,Amp,AmY,Amn,122898957516,AlB]⟩,⟨[AgY,AP,Ao,Af,As,AO,A2,Ai,FS,KI,Abd,V3,Ah,Yh,AhW,At,AgV,GI],[4,5318326444,AlC,AlC,AjH,2597705660,AjI,4904210952,Ajk,Ajk,AjF,22713213432,13655438604,561839317,AjJ,AjG,AjK,Ao3]⟩,⟨[AgY,Az,An,Ao,As,A2,FS,Iv,Abd,V3,Ah,Bp,TK,Yh,AhW,At,AgV,U5],[24,11643230636,96251900184,27933990874,17050857456,2004469392,Ao5,1002234696,33393810696,4426139744,112257961384,27933990874,45944528186,5359023061,709602984,2991559224,2841809568,Ao5]⟩,⟨[AgY,Aag,An,As,Ay,A2,Ai,Iv,Abd,Ah,GW,TK,AT,AhW,YK,AgV],[4,AjG,28031542052,AjH,19920406504,AjI,27923440464,Ajk,AjF,12076558336,4597666016,3739446176,Ald,AjJ,3221003083,AjK]⟩,⟨[AgY,Aag,An,As,Ay,A2,Ai,Iv,Abd,Ah,GW,TK,AT,ZT,WW,AgV],[4,AjG,28031542052,AjH,19920406504,AjI,27923440464,Ajk,AjF,12076558336,4597666016,3739446176,Ald,Ame,AjJ,AjK]⟩,⟨[AgY,Aag,An,As,Ay,A2,Ai,Iv,Abd,Ah,GW,TK,AT,Z6,AhV,AgV],[4,AjG,28031542052,AjH,19920406504,AjI,27923440464,Ajk,AjF,12076558336,4597666016,3739446176,Ald,Ame,AjJ,AjK]⟩,⟨[AgY,Aq,An,As,Ap,Iv,Ah,Ac,Bk,Sw,Yl,Ah0,YM,Ab,AN,N3],[1,AmQ,5498138251,AmR,AjE,Alm,5498137971,Alc,1329581883,2540825283,AmS,AmT,AmU,-816465803,2167797606,AnY]⟩,⟨[AgY,Aq,Av,Ao,Af,As,AO,A2,FS,KI,Ah,Ac,Sw,Yl,Ah0,YM,Ahw,Tt],[1,AmQ,223403411,2024341323,2024341323,AmR,1875479153,AjE,Alm,Alm,2084278040,3206822106,2540825283,AmS,AmT,AmU,4108619371,2024341051]⟩,⟨[AgY,Aq,Az,AH,Ao,Af,As,A2,A1,Iv,Ah,Ac,AF,Sw,Ah3,Ah0,Ah2],[10,13914087790,10838990750,1145668169,11004482492,11004482492,7104523940,AmX,10003792450,AnZ,10003789650,-2070378250,22989138691,25408252830,1246483010,295667910,1184087320]⟩,⟨[AgY,Aq,Av,AA,Ao,Af,As,A2,FS,Iv,V3,Ah,Aj,S1,Q7,At,Aia,AgV],[12,Ape,10182757544,16648682266,24292095876,24292095876,AnV,1002234696,AnP,Ale,18813529056,25011336480,359623614,-24651716226,3547443165,AnU,AnW,AnX]⟩,⟨[AgY,Aq,Aag,Az,Av,AA,Ao,Af,As,A2,FS,Iv,V3,Ah,S1,Q9,W6,AhZ],[60,Amn,Amh,Ami,Amj,AlA,Akz,Akz,Amk,Aml,Amm,Alf,AmY,Amo,-122898957516,17377592211,Amp,AlB]⟩,⟨[AgY,Aq,Az,Av,AA,Ao,Af,As,A2,FS,Iv,V3,Ah,S1,Ra,At,Aib,YM],[60,Amn,Ami,Amj,AlA,Akz,Akz,Amk,Aml,Amm,Alf,AmY,Amo,-122898957516,17377592211,Amh,Amp,AlB]⟩,⟨[AgY,Aq,Aag,Ag,AA,As,A2,FS,Iv,Ah,S1,Sw,Rc,Xr,WF,Ux,AU],[6,8348452674,AmW,43492812980,2251317164,AnQ,Ale,Aln,Aly,12505668240,-6252834144,2739283410,3247024623,AnR,AnS,30185308038,79930956794]⟩,⟨[AgY,Aq,Aag,Av,Ao,Af,As,KI,Ah,S1,Sw,Rc,Xr,WF,X3,AN,Ci,Adh],[8,11131270232,997186408,118833039068,32963286300,32963286300,5683619152,AjI,66979891468,AjI,20994758728,-6079253017,236534328,947269856,50305667148,Ao5,668156464,67313971940]⟩,⟨[AgY,Aq,Aag,Az,An,As,Iv,Sw,Rc,Xr,WF,X3,AN,Ci,Tv,AK],[2,Akl,Akv,8337112176,AnT,Akw,AjE,Apf,561272029,Akx,Aky,Ao2,Aln,Ajk,Alz,AkW]⟩,⟨[AgY,Aq,Aag,Az,An,As,Ap,Iv,Ah,S1,Sw,Rc,Xr,WF,X3,AN,Ec],[4,AjF,AjG,8584190744,55954982516,AjH,AjI,Ajk,AjM,Ald,42073266324,Alc,AjJ,AjK,AlD,AkI,Ald]⟩,⟨[AgY,Aq,Aag,Az,Av,Ao,Af,As,Ap,KI,V3,Ah,S1,Rc,Xr,WF,AN,Wf],[20,AoW,AoX,719247228,1954629108,AlD,AlD,AoY,AoZ,AmX,31116132684,40966313572,-40966319172,5792530737,Ao0,Ao1,43355952120,41801514752]⟩,⟨[AgY,Aq,Aag,AP,An,Ao,Af,As,Ap,KI,V3,S1,Rc,Xr,WF,X3,AN,Aar],[4,AjF,AjG,4258220080,167040236,12842410824,12842410824,AjH,AjI,Ajk,12241909628,-11202605380,3555003821,AjJ,AjK,10143956752,AkI,11369644496]⟩,⟨[AgY,Aq,Aag,Az,Av,Ao,Af,As,AO,KI,V3,Ah,S1,Rc,Xr,WF,AZ,F8],[20,AoW,AoX,719247228,1954629108,AlD,AlD,AoY,43355952120,AmX,31116132684,40966313572,-40966319172,5792530737,Ao0,Ao1,AoZ,41801514752]⟩,⟨[AgY,Aq,As,AO,KI,S1,GB,Sw,Rd,At,WW,AgV,AK,AZ,Adj,BU,X3],[10,13914087790,7104523940,21677976060,AnZ,AnZ,AnT,58153415842,-7269904125,1246483010,295667910,1184087320,99999997000,AmX,417600590,66453232034,29655467918]⟩,⟨[AgY,Aq,Az,An,As,AO,KI,S1,Sw,Rd,At,WW,AgV,AK,AZ,TE,TB],[4,AjF,Ao4,Apg,AjH,AkI,Ajk,Ajk,10497379364,1080784279,AjG,AjJ,AjK,AjM,AjI,Aph,AkI]⟩,⟨[AgY,Aq,As,Iv,Ah,Sw,At,WW,Rd,AgV,AK,Ci,Tw,AN,AU,Aig],[2,Akl,Akw,AjE,4168556080,Apf,Akv,Akx,561272029,Aky,15831443320,Ajk,Ao2,Aln,12146047938,Alz]⟩,⟨[AgY,Aq,An,As,Iv,Sw,At,WW,Rd,AgV,AK,Ci,Ab5,Tw,AN,TE],[2,Akl,AnT,Akw,AjE,Apf,Akv,Akx,561272029,Aky,AkW,Ajk,4168556080,8337112176,Aln,Alz]⟩,⟨[AgY,Aq,Av,As,KI,Ah,S1,GB,Sw,Rd,At,WW,AgV,Ci,X3,AN,Adj],[8,11131270232,52906466468,5683619152,AjI,132906464068,AjI,32963286300,152847903928,-39042539317,997186408,236534328,947269856,668156464,50305667148,Ao5,133240544540]⟩,⟨[AgY,Aq,Az,An,As,KI,S1,Sw,Rd,At,WW,AgV,AK,Ci,X3,AN,TE],[4,AjF,17008302584,Apg,AjH,Ajk,Ajk,10497379364,1080784279,AjG,AjJ,AjK,AjM,AjI,AkI,AnP,Aph]⟩,⟨[AgY,Aq,As,AO,Ah,GB,Sw,Rd,At,WW,AgV,AK,Ci,Adj,XL,TB],[4,AjF,AjH,AnP,24531842744,8097365292,42552762300,-8999162557,AjG,AjJ,AjK,15468156056,AjI,24531843864,Ajk,16434477484]⟩,⟨[AgY,Aq,Az,An,As,AO,KI,S1,Sw,Rd,At,WW,AgV,AK,Ci,TE,TB],[4,AjF,Ao4,Apg,AjH,AnP,Ajk,Ajk,10497379364,1080784279,AjG,AjJ,AjK,AjM,AjI,Aph,AkI]⟩,⟨[AgY,Aq,AA,As,A2,Iv,S1,Sw,Rd,At,WW,AgV,AK,A5,GG,Ab5,Tw],[4,AjF,Ae7,AjH,Amg,Ajk,7977490738,26118282608,Alc,AjG,AjJ,AjK,32022506942,Aln,AnT,24292095876,40606697686]⟩]
theorem Aqx:FQ.allOk 17 Aqw=true:=by decide +kernel
@[reducible] def Aqy:List FQ.C:=[⟨[AgY,Aq,Az,An,As,A2,KI,S1,Sw,Rd,At,WW,AgV,AK,A5,FY,X3],[4,AjF,17008302584,Apg,AjH,Amg,Ajk,8061010856,26285322844,Alc,AjG,AjJ,AjK,AjM,Aln,7893971740,16565162164]⟩,⟨[AgY,Aq,An,AA,As,A2,Iv,V3,S1,Rd,At,WW,AgV,AK,A5,Aar,TE],[1,AmQ,6073023969,521069514,AmR,An2,Alm,585591785,-1563208534,931972903,AmS,AmT,AmU,11042138720,1000379245,1042139020,6594093203]⟩,⟨[AgY,Aq,An,As,Ap,Iv,Ah,S1,Sw,Rd,At,WW,AgV,Ab,FC,AN,X3],[4,AjF,64539173260,AjH,AjI,Ajk,48584189544,Ald,42073266324,Alc,AjG,AjJ,AjK,-8584190744,Ald,AkI,AlD]⟩,⟨[AgY,Aq,Aag,An,As,A2,Ai,FS,KI,Ah,Th,S1,AS,Sw,Z6,Aii,AgV],[108,150272148132,13462016508,293662892196,76728858552,9020112264,95507476608,40191480104,4510056132,329344285928,104242257608,277045348852,153739181240,411530797836,77387442957,3193213428,12788143056]⟩,⟨[AgY,Aq,Aag,An,As,A2,Ai,FS,KI,Ah,Th,S1,AS,Sw,AhV,Z8,AgV],[108,150272148132,13462016508,293662892196,76728858552,9020112264,95507476608,40191480104,4510056132,329344285928,104242257608,277045348852,153739181240,411530797836,3193213428,77387442957,12788143056]⟩,⟨[AgY,Aag,Az,Ao,Af,As,Ay,A2,FS,Iv,Ah,Th,S1,AS,Sx,Sv,Aib,WX],[2,Akv,1616599586,Ame,Ame,Akw,5800401596,Ajk,3267306192,AjE,3267305632,715349138,-1121258778,500145303,-2805081100,-2782817558,Akx,Aky]⟩,⟨[AgY,Aag,Az,Ao,Af,As,Ay,A2,FS,Iv,Ah,Th,S1,AS,Sy,Yx,Aib,WX],[6,AmW,4849798758,8598604773,8598604773,AnQ,17401204788,Ale,9801918576,Aly,9801916896,2146047414,-3363776334,1500435909,-5632425742,Akl,AnR,AnS]⟩,⟨[AgY,Aag,Az,Ao,Af,As,Ay,A2,FS,Iv,Ah,Th,S1,AS,ZD,ZC,Aib,WX],[2,Akv,1616599586,Ame,Ame,Akw,5800401596,Ajk,3267306192,AjE,3267305632,715349138,-1121258778,500145303,22263542,Akl,Akx,Aky]⟩,⟨[Ag1,AP,An,Av,At,Ao,Af,Gs,Bd,Aa3,Bk,Aq,Ahx,Yj,Ajf,AhA,ZH,Ajg],[5,AkY,AkZ,Amr,Ak0,AlI,AlI,Akc,Ak1,Akj,28519508,569514,8213541,83642493,Aj0,AjZ,9789431,8478825]⟩,⟨[Ag1,AP,An,At,Ao,Af,Ay,Gs,Bd,Al,Aa3,Bk,Ahx,Yj,Ajf,AhA,ZH,Ps],[1,36829782,7939160,5368708,8980796,8980796,13592602,AjL,2918448,7154218,Ajo,3594752,Ajz,10856661,AjB,AjA,2071789,Ajv]⟩,⟨[Ag1,AP,An,Av,At,Ao,Af,AQ,Gs,Bd,Aa3,Bk,Ahx,Yj,Ajh,AhE,Ps,ZH],[3,129817564,36996612,15651008,39111552,AjN,AjN,2134436,Ajw,AkX,Akb,16306604,Aju,49137027,Ajx,Ajv,945534,10357128]⟩]
theorem Aqz:FQ.allOk 17 Aqy=true:=by decide +kernel
@[reducible] def AqA:List FQ.C:=[⟨[AgU,Aq,Az,As,A2,KI,Ah,S1,Sw,Rd,At,WW,AgV,AK,A5,AgW,AgX,TE],[5,7001365205,51468338032,3569866060,5555431140,AoR,3407975503,5894430050,24511696575,5479329330,622651055,145285245,594977675,46592022997,4877433320,AoS,AoS,80695577515]⟩,⟨[AgY,Aq,Az,As,A2,KI,Ah,S1,Sw,Rd,At,WW,AgV,AK,A5,AgW,AgX,TE],[5,6957043895,50959197102,Apa,5419494015,An1,2818145218,5628292910,23960712235,5415600860,Apb,Apd,Apc,47181853282,5001896225,An2,An2,79349363515]⟩,⟨[AgU,Aq,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,V3,Ah,Ac,At,AhX,AhY,Ac1,WF],[20,AkP,Alj,Amb,AjY,AjY,AkR,Alw,AkS,Alb,Aku,Amd,Alk,23112807268,AkQ,AkT,Alu,Alu,AkU]⟩,⟨[AgU,Aq,Ag,Ao,Af,As,AO,A2,Ai,FS,KI,V3,Ah,Ac,At,AhX,JH,Ac1,WF],[2,AjW,2656643976,AoL,AoL,Aj7,1087115942,Ajl,2408032022,Ajn,Ajn,8570446014,AnL,-420635394,Aj6,Aj8,AnM,AnM,Aj9]⟩,⟨[AgU,Aq,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,V3,Ah,Ac,Yl,Ym,AhY,Ac3,AhZ],[20,AkP,Alj,Amb,AjY,AjY,AkR,Alw,AkS,Alb,Aku,Amd,Alk,23112807268,AkQ,AkT,Alu,Alu,AkU]⟩,⟨[AgU,Aq,Ag,Ao,Af,As,AO,A2,Ai,FS,KI,V3,Ah,Ac,Yl,Ym,JH,Ac3,AhZ],[2,AjW,2656643976,AoL,AoL,Aj7,1087115942,Ajl,2408032022,Ajn,Ajn,8570446014,AnL,-420635394,Aj6,Aj8,AnM,AnM,Aj9]⟩,⟨[AgU,Aq,Az,Av,Ao,Af,As,Ay,A2,FS,Iv,V3,Ah,Ac,Yl,Ah0,AhY,Ac5,YM],[20,AkP,Alj,Amb,AjY,AjY,AkR,Alw,AkS,Alb,Aku,Amd,Alk,23112807268,AkQ,AkT,Alu,Alu,AkU]⟩,⟨[AgU,Aq,An,As,AO,A2,FS,KI,V3,Ah,Ac,Yl,Ah0,JH,Ac5,YM,Aeo,AK],[2,AjW,542,Aj7,3495147964,Ajl,Ajn,Ajn,19197024086,AnL,-5733924430,Aj6,Aj8,Al9,Al9,Aj9,Alv,15691254070]⟩,⟨[AgU,Aq,An,AH,Ao,Af,As,A2,FS,A1,Iv,Ah,Ac,AF,Ah1,Sw,Ah0,AhY,Ah2],[30,42008191230,40804407630,9824762643,25181350924,25181350924,21419196360,4067986920,14943625320,6849161940,2033993460,62597186490,3652885970,60866887747,3735906330,46449768210,AoM,3735906330,3569866050]⟩,⟨[AgU,Aq,Az,An,As,AO,KI,S1,Sw,Rd,At,WW,AgV,AK,Aic,Fa,Aid,TE],[5,7001365205,15988295555,19924835285,3569866060,38643108568,AoR,5894430050,24511696575,5479329330,622651055,145285245,594977675,49999998500,AoS,19321554284,AoS,80695577515]⟩,⟨[AgU,Aq,As,Iv,Ah,S1,Sw,At,WW,Rd,AgV,AK,Aie,Tw,AN,Aif,AU,Aig],[4,AjO,AjQ,Ajl,9024289352,AoN,11534264820,AjP,AjR,1626502927,AjS,30975709448,Ajn,6990295928,7532694184,Ajn,31472936652,23397843128]⟩,⟨[AgU,Aq,An,AA,As,Iv,Sw,At,WW,Rd,AgV,AK,Aie,Ab5,Tw,AN,Aif,TE],[2,AjW,11224323650,AoR,Aj7,Ajn,AoQ,Aj6,Aj8,898001191,Aj9,AkW,Aki,4512144676,7329294820,3766347092,Aki,12037920474]⟩,⟨[AgU,Aq,As,AO,Ah,S1,GB,Sw,Rd,At,WW,AgV,AK,Aie,Aih,Adj,XL,TB],[2,AjW,Aj7,3766347092,15003123560,AoR,5245489442,26749090178,-5743610339,Aj6,Aj8,Aj9,4996875840,Aki,Aki,14528525646,Ajn,8740637406]⟩,⟨[AgU,Aq,Az,An,As,AO,KI,S1,Sw,Rd,At,WW,AgV,AK,Aie,F8,Aih,TE],[2,AjW,4512144676,11224323650,Aj7,3766347092,Ajn,-1408575072,2271984446,1250144959,Aj6,Aj8,Aj9,AkW,Aki,1883173546,Aki,13446495546]⟩,⟨[AgY,Aq,Az,Av,AA,Ao,Af,As,A2,FS,Iv,V3,Ah,Ac,At,AhX,AhY,Ac1,WF],[60,Amn,Ami,Amj,AlA,Akz,Akz,Amk,Aml,Amm,Alf,AmY,Amo,69510368844,Amh,Amp,AmZ,AmZ,AlB]⟩,⟨[AgY,Aq,AP,Ao,Af,As,AO,A2,Ai,FS,KI,V3,Ah,Ac,At,AhX,JH,Ac1,WF],[2,Akl,2659163222,Ao6,Ao6,Akw,1298852830,Ajk,2452105476,AjE,AjE,8573789158,6827719302,-414075650,Akv,Akx,AnY,AnY,Aky]⟩,⟨[AgY,Aq,Az,Av,AA,Ao,Af,As,A2,FS,Iv,V3,Ah,Ac,Yl,Ym,AhY,Ac3,AhZ],[60,Amn,Ami,Amj,AlA,Akz,Akz,Amk,Aml,Amm,Alf,AmY,Amo,69510368844,Amh,Amp,AmZ,AmZ,AlB]⟩,⟨[AgY,Aq,AP,Ao,Af,As,AO,A2,Ai,FS,KI,V3,Ah,Ac,Yl,Ym,JH,Ac3,AhZ],[2,Akl,2659163222,Ao6,Ao6,Akw,1298852830,Ajk,2452105476,AjE,AjE,8573789158,6827719302,-414075650,Akv,Akx,AnY,AnY,Aky]⟩,⟨[AgY,Aq,Az,Av,AA,Ao,Af,As,A2,FS,Iv,V3,Ah,Ac,Yl,Ah0,AhY,Ac5,YM],[60,Amn,Ami,Amj,AlA,Akz,Akz,Amk,Aml,Amm,Alf,AmY,Amo,69510368844,Amh,Amp,AmZ,AmZ,AlB]⟩,⟨[AgY,Aq,An,As,AO,A2,FS,KI,V3,Ah,Ac,Yl,Ah0,JH,Ac5,YM,Aeo,AK],[2,Akl,544,Akw,3750958306,Ajk,AjE,AjE,19210444222,4168556080,-5732403182,Akv,Akx,Amf,Amf,Aky,Alz,15747923762]⟩,⟨[AgY,Aq,Az,AH,Ao,Af,As,A2,FS,A1,Iv,Ah,Ac,AF,Ah1,Sw,Ah0,AhY,Ah2],[6,8348452674,7999174062,1136134785,6702408136,6702408136,AnQ,Ale,2991559224,1514936634,Aly,4506494178,752145866,12846156127,AmW,9261833250,AnR,AmW,AnS]⟩,⟨[AgY,Aq,Az,An,As,AO,KI,S1,Sw,Rd,At,WW,AgV,AK,Aic,Fa,Aid,TE],[5,6957043895,15840884215,19943729645,Apa,38185161328,An1,5628292910,23960712235,5415600860,Apb,Apd,Apc,49999998500,An2,19092580664,An2,79349363515]⟩,⟨[AgY,Aq,As,Iv,Ah,S1,Sw,At,WW,Rd,AgV,AK,Aie,Tw,AN,Aif,AU,Aig],[8,11131270232,5683619152,AjI,17509419900,AmX,21996993424,997186408,236534328,2871484801,947269856,62490577700,Ajk,15003833224,15671989688,Ajk,57437264900,41097116572]⟩,⟨[AgY,Aq,An,AA,As,Iv,Sw,At,WW,Rd,AgV,AK,Aie,Ab5,Tw,AN,Aif,TE],[2,Akl,9981961250,An1,Akw,AjE,Apf,Akv,Akx,770070924,Aky,AkW,Alm,4377354975,7710715491,3917997422,Alm,10483078038]⟩,⟨[AgY,Aq,As,AO,Ah,S1,GB,Sw,Rd,At,WW,AgV,AK,Aie,Aih,Adj,XL,TB],[12,Ape,AnV,23507984532,83701394750,An0,28718632450,147870019936,-31591063361,AnU,AnW,AnX,36298601650,Aly,Aly,81947487392,Ale,51224382286]⟩,⟨[AgY,Aq,Az,An,As,AO,KI,S1,Sw,Rd,At,WW,AgV,AK,Aie,F8,Aih,TE],[4,AjF,8754709950,19963922500,AjH,7835994844,Ajk,-3333360516,3496580100,2373481977,AjG,AjJ,AjK,AjM,AjE,3917997422,AjE,24299516592]⟩]
theorem AqB:FQ.allOk 18 AqA=true:=by decide +kernel
@[reducible] def AqC:List FQ.C:=[⟨[AgU,An,AH,Ao,Af,As,AQ,Ay,A2,FS,Iv,Abd,Ah,Bk,Ah1,Yk,Ah4,Ah5,AhY,Ah6],[18,8657609120,4027874356,17746911223,17746911223,12851517816,3477147002,62016044544,2440792152,32377854816,1220396076,25204914738,41035458896,8899758999,2241543798,44158413060,2141919630,523026882,6525383058,1569080646]⟩,⟨[AgU,Az,Ax,AH,Ao,Af,As,Ay,A2,FS,Iv,Abd,Ah,Bk,Ah1,Yk,Ah4,Ah5,AhY,Pt],[4,1848582980,3134353053,160624215,5412676000,5412676000,AjQ,9597128176,Aj5,5800340496,Ajl,AjO,6497708552,1512811438,AjP,8418242328,AjS,AjR,1450085124,AmJ]⟩,⟨[AgU,Az,AH,Ao,Af,As,Ay,A2,FS,Iv,Abd,Ah,Bk,AF,Ah1,Yk,Ah7,Ah8,Pt,AhY],[30,22913567730,5001291654,33001849917,33001849917,21419196360,17683289040,4067986920,25404162960,2033993460,42008191230,39683618760,5313288865,40825827076,3735906330,45038426700,3569866050,AoM,7139732100,6351040740]⟩,⟨[AgU,An,AH,Ao,Af,As,A2,A1,Iv,Ah,Ac,AF,Ah1,Yk,Ah4,Ah5,JH,Pt,Sv],[10,2117016430,479909481,AoO,AoO,7139732120,Aku,9754866640,AoN,20865728830,-2103176970,14920326829,1245302110,6544754580,1189955350,290570490,3625212810,AoM,-14002730410]⟩,⟨[AgU,AP,Ao,Af,As,AO,A2,Ai,FS,KI,Ah,Ac,Ah1,Ah4,Ah5,JH,Pt,Sy,Yx,Ah9],[6,7969931928,Alv,Alv,AmL,3261347826,AkV,7224096066,All,All,20489369226,-1261906182,AmM,AmN,AmO,9721658571,523026882,-1126306666,AjW,7546530885]⟩,⟨[AgU,An,AH,Ao,Af,As,A2,A1,Iv,Ah,Ac,AF,Ah4,Ah5,Pt,Sy,Yx,Jp,Jq],[6,5620465230,1157996763,5653940028,5653940028,AmL,AkV,5852919984,All,12519437298,-1261906182,12432400395,AmN,AmO,523026882,-1126306666,AjW,AmM,AmK]⟩,⟨[AgU,An,AH,Ao,Af,As,A2,A1,Iv,Abd,Ah,Ac,AF,Ah1,Ah4,Ah5,JH,Pt,ZC],[10,2117016430,479909481,AoO,AoO,7139732120,Aku,9754866640,AoN,7457975830,20865728830,-2103176970,14920326829,1245302110,1189955350,290570490,3625212810,AoM,6544754580]⟩,⟨[AgY,An,AH,Ao,Af,As,Ay,A2,FS,Iv,Abd,Ah,Bk,AF,Ah1,Yk,Ah4,Ah5,AhY,Ah6],[30,8508413040,7288983546,Ao7,Ao7,21313571820,102037054980,Alf,54019936560,An0,41742263370,62528341200,14901078145,5093586784,3739449030,73557378000,Ao8,887003730,10843972950,2661011190]⟩,⟨[AgY,An,AH,Ao,Af,As,Ay,A2,FS,Iv,Abd,Ah,Bk,AF,Ah1,Yk,Ah4,Ah5,AhY,Pt],[30,13830435420,7288983546,Ao7,Ao7,21313571820,70104920700,Alf,43375891800,An0,41742263370,62528341200,11353063225,17511639004,3739449030,62913333240,Ao8,887003730,10843972950,2661011190]⟩,⟨[AgY,Az,AH,Ao,Af,As,Ay,A2,FS,Iv,Abd,Ah,Ac,AF,Ah1,Yk,Ah7,Ah8,Pt,AhY],[15,11358730440,2508618729,19193464267,19193464267,10656785910,8391383970,An0,12800920440,626396685,20871131685,19905440160,5428379585,20259888916,1869724515,22569641160,1776130980,443501865,Ao8,3200230110]⟩,⟨[AgY,An,AH,Ao,Af,As,A2,A1,Iv,Ah,Ac,AF,Ah1,Yk,Ah4,Ah5,JH,Pt,Sv],[5,917833995,214451346,Ao9,Ao9,Apa,AnZ,5001896225,An1,10421390200,-1035189125,7351290704,Apb,3256240240,Apc,Apd,1807328825,443501865,-6957043895]⟩,⟨[AgY,AP,Ao,Af,As,AO,A2,Ai,FS,KI,Ah,Ac,Ah1,Ah4,Ah5,JH,Pt,Sy,Yx,Ah9],[6,7977489666,Alz,Alz,AnQ,3896558490,Ale,7356316428,Aly,Aly,20483157906,-1242226950,AmW,AnS,AnR,9709377555,532202238,-1124670730,Akl,7540582965]⟩,⟨[AgY,Az,AH,Ao,Af,As,A2,A1,Iv,Ah,Ac,AF,Ah4,Ah5,Pt,Sy,Yx,Jp,Jq],[30,27194949870,2904802269,34077851952,34077851952,21313571820,Alf,30011377350,An0,35333391330,-6211134750,64177595931,Ao8,887003730,2661011190,-5623353650,13914087790,3739449030,AlB]⟩,⟨[AgY,An,AH,Ao,Af,As,A2,A1,Iv,Abd,Ah,Ac,AF,Ah1,Ah4,Ah5,JH,Pt,ZC],[5,917833995,214451346,Ao9,Ao9,Apa,AnZ,5001896225,An1,3700803655,10421390200,-1035189125,7351290704,Apb,Apc,Apd,1807328825,443501865,3256240240]⟩]
theorem AqD:FQ.allOk 19 AqC=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.Pay73J7
open ProximityPrize.SubmissionBinaryLower.Pay73J7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10 → q10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → q11
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → q12
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → q13
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → q18
open ProximityPrize.SubmissionBinaryLower.FQ renaming f19 → q19
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9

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
theorem early73at125:MixRules62 .aux 16 ⟨520843550297,520843550297,-958455877721,373536881248,418575416893,-728731249180,-147306666061,0,179558737857,1000000000010,0,0,-330490888124,91892760948,16276360853,0,3961504706⟩ 15315460158:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hc
  have y:=h.q.hi
  have d:=h.q.hL
  have u2:=h.q.he.2
  have u3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,u0,e1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·have mixZ:=pickZero73_0 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t,w0⟩|⟨o,h0,t,w0,j1⟩;exact q13 Ap9 2 J x y u3 h.q.hs h.cz un ezr erz m n e1 w0;exact q13 Ap9 3 J x y u3 h.q.hs un ezr erz m n e1 w0 j1
  ·have mixZ:=pickZero73_1 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩|⟨o,h0,t⟩;exact q13 Ap9 4 J x d y u3 h.q.hr h.cz un ezr erz m n h0;exact q13 Ap9 5 J x d y u3 h.q.hr un ezr erz m n h0 t
  ·have mixZ:=pickZero73_2 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·exact q13 Ap9 6 J x d y u3 h.q.hr h.cz un ezr erz m n h0
  ·have mixZ:=pickZero73_3 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·exact q13 Ap9 7 J x d y u3 h.q.hr h.cz un ezr erz m n h0
  ·have mixZ:=pickZero73_4 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t⟩|⟨o,h0,t⟩|⟨o,h0⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with j|j
    ·exact q6 AfG 4 u3 ez kwz m j
    ·rcases h.vCases with l|⟨l,g0,k0,l0,z0,t1⟩
     ·rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.zeros60 with ⟨f0,n0⟩|⟨f0,n0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;rcases splitGap53 h.modT (by decide) (0) with d0|d0;exact q2 Afy 0 s f0 d0;rcases step53 w (0) with e0|e0;exact q13 Ap9 8 J x d y h.q.hK h.cz n o t j l s e0;exact q13 Ap9 0 J x d u2 u3 h.b0 h.so h.cz ez m n t s e0;rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0;exact q15 Aqh 8 J x d y h.b0 h.so h.cz ay n o t j l s n0 d0;rcases step53 w (0) with e0|e0;exact q13 Ap9 9 J x d y h.cz kwz n o t j l s e0;exact q13 Ap9 0 J x d u2 u3 h.b0 h.so h.cz ez m n t s e0;exact q14 Aqd 0 J x d u2 y h.b0 h.so h.cz m n t l s n0 t0;exact q14 Aqd 0 J x d u2 y h.b0 h.so h.cz m n t l s n0 t0;exact q14 Aqd 0 J x d u2 y h.b0 h.so h.cz m n t l s n0 t0;exact q14 Aqd 0 J x d u2 y h.b0 h.so h.cz m n t l s n0 t0;exact q14 Aqd 0 J x d u2 y h.b0 h.so h.cz m n t l s n0 t0;exact q13 Ap9 10 J x d u2 y h.cz uk m n t j l s
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact q13 Ap9 11 J x d y h.cz kz m n t j l t1 ve
   ·exact q13 Ap9 12 J x d u2 y h.b0 h.so uk ez kwz m n h0 t
   ·exact q13 Ap9 13 J x d u2 y h.b0 h.so h.cz uk ez kwz n o h0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hL
  have y:=h.q.hv.2
  have d:=h.q.he.1
  have u1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=jointFarLeft73 mix m
   rcases hf with j|j;exact q14 Aqd 8 J x y h.b0 h.so h.cz un uv uk cm hg ie n t j;exact q15 Aqh 9 J x d u1 h.q.ha h.b0 h.so h.cz av cm hg ie m n t j
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=jointFarOne73 mix m (by decide)
    rcases hf with l|l;exact q14 Aqd 9 J x u1 y h.b0 h.so h.cz um cm hg ie m n y0 l;exact q15 Aqh 10 J x d u1 h.q.ha h.b0 h.so h.cz av cm hg ie m n y0 l
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q14 Aqd 10 J x d h.q.hi h.b0 h.so h.cz um uv gr m n o p0 k0
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q14 Aqd 11 J x d h.q.hi h.b0 h.so h.cz um uv gr m n j p0 k0
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q14 Aqd 12 J x u1 y h.b0 h.so h.cz um ie m n j p0 l s0
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q15 Aqh 11 J x d u1 h.q.ha h.b0 h.so h.cz av ie m n j p0 l s0
  ·rcases jointFarTwo73 mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;rcases hf with j|j;exact q14 Aqd 13 J u1 y h.b0 h.so h.cz um cm hg ie m u0 t c0 j;exact q15 Aqh 12 J d h.b0 h.cz un av cm hg ie ef hw m u0 t c0 j;exact q14 Aqd 14 J x h.q.he.2 h.q.hi h.cz uv cm ie gr her hw u0 o t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q14 Aqd 15 J x h.q.hi y h.cz uv cm ie gr her hw m u0 t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q14 Aqd 16 J x h.q.hi y h.cz uv cm ie gr her hw m n t
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.q.he.1
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q16 Aqn 8 J n x d h.q.ha h.b0 h.so h.cz av hg ie hk hL wax1 o l m
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q15 Aqh 13 J n h.q.he.2 d h.b0 h.so h.cz um hg ie hk hL wax1 o l m
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q16 Aqn 9 J n x d h.q.ha h.b0 h.so h.cz av hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q15 Aqh 14 J n h.q.he.2 d h.b0 h.so h.cz um hg ie hk wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q16 Aqn 10 J n x d h.q.ha h.b0 h.so h.cz av hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     rcases step53 w (5) with s|s
     ·rcases h.vCases with f0|⟨f0,n0,t0,x0,u1,r1⟩
      ·exact q15 Aqh 15 J n h.q.hi h.cz um hg ie hk wax1 wax3 o l l0 s f0
      ·have vr:=hv f0
       exact q15 Aqh 16 J n h.q.hv.2 h.cz hg ie hk hs wax0 wax1 wax3 j l0 f0 r1
     ·rcases step53 k (1) with f0|f0;exact q5 ApT 1 d h.q.hv.2 h.b0 h.so s f0;exact q14 Aqd 17 J n d h.b0 h.so h.cz um ie hk g0x0 wax1 wax3 l0 s f0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q16 Aqn 11 J n x h.q.hr h.b0 h.so h.cz av ur ie hk rv lmu g0x0 wax2 o k0
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q14 Aqd 18 J n x h.q.hs h.b0 h.so h.cz uk ur hk rv g0x0 wax0 wax2 k0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o;rcases nu with j|j;exact q17 Aqt 10 J x h.q.ha h.q.hs h.b0 h.so h.cz un av cm ie hs lmu2 g0x0 y2 y o j;exact q17 Aqt 11 J x h.q.hs h.b0 h.so h.cz un av cm ie hk rv lmu2 g0x0 y2 y o j;rcases nu with j|j;exact q17 Aqt 12 J x h.q.hr h.q.hs h.b0 h.so h.cz un av cm ie hk lmu g0x0 y2 y o j;rcases h.bucket hg with l|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩;exact q1 Afw 2 g0x0 l;exact q16 Aqn 12 J h.q.hi h.q.hs h.b0 h.so h.cz re ur ie hk lmu2 g0x0 y2 y o j m;rcases nearDiv53 nuq2 with s|⟨s,r0⟩;exact q16 Aqn 13 J h.q.he.2 d h.b0 h.so h.cz um ie hk lmu2 y2 y o j l m s;exact q16 Aqn 14 J x h.q.hs h.b0 h.so h.cz uk ie hk rv y2 y j l m s r0;exact q16 Aqn 15 J h.q.hi h.q.hs h.b0 h.so h.cz re ur cm ie hk lmu2 y2 y o j m
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u0:=h.q.hc
  have u1:=h.q.hv.1
  have u2:=h.q.he.1
  have u3:=h.q.hi
  have u4:=h.q.ha
  have u5:=h.q.hv.2
  have u7:=h.q.hL
  have u9:=high.w5
  have v2:=h.q.hp
  have v3:=h.q.he.2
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
   ·exact q8 AfK 2 u1 u5 u4 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 3 u1 u5 u4 h.b0 h.so hg hw m wax0
   ·obtain ⟨o,h0,d⟩:=mixCell
    exact q15 Aqh 17 J u0 u1 u4 h.b0 h.so h.cz av hg ie hw m wax0 wax1 wax2 d
   ·obtain ⟨o,h0⟩:=mixCell
    exact q15 Aqh 18 J u0 u7 u2 u1 u4 h.b0 h.so h.cz av hg ie m wax0 wax1 h0
   ·obtain ⟨o,h0,d,w0⟩:=mixCell
    exact q15 Aqh 19 J u0 u2 u1 u4 h.b0 h.so h.cz av hg ie m wax0 wax1 wax3 w0
   ·obtain ⟨o,h0,d⟩:=mixCell
    rcases splitGap53 v2 (by decide) (5) with j|j;rcases step53 k (9) with l|l;exact q8 ApZ 1 u1 u5 u4 h.b0 h.so hg m wax0 l;rcases step53 i (0) with s|s;exact q9 Ap1 1 v3 u1 u4 h.b0 hg la m wax0 j s;exact q15 Aqh 20 J u0 u7 u5 u4 h.cz av ie m g0x0 wax0 wax2 d l s;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.highCash64 high with ⟨s,r0⟩|s|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩;rcases splitGap53 h.modT (by decide) (0) with f0|f0;exact q2 Afy 0 l s f0;rcases step53 k (10) with n|n;exact q14 Aqd 19 J u0 u7 u1 h.b0 h.so h.cz ie g0x0 wax0 wax2 d j l n;rcases h.vCases with t|⟨t,h1,d1,p1,k1,v1⟩;exact q14 Aqd 20 J u0 u7 u2 u3 h.cz g0x0 wax0 wax2 d j l n t;exact q1 Afw 0 s k1;exact q15 Aqh 21 J u0 u7 u2 u3 h.cz ie m g0x0 wax0 wax2 d j l s;exact q15 Aqh 22 J u0 u7 u2 u1 h.b0 h.so h.cz hg ie m wax0 wax2 d l r0;exact q15 Aqh 23 J u0 u7 u3 u1 h.b0 h.so h.cz hg m wax0 wax2 d j l s0;exact q15 Aqh 24 J u0 u7 u2 u1 h.b0 h.so h.cz um hg ie m wax0 wax2 d k0
   ·obtain ⟨o,h0,d,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with s|s;rcases step53 p (65) with f0|f0;rcases h.cash67 with n|⟨n,i1⟩;exact q1 Afw 0 l n;rcases step53 k (13) with t|t;exact q11 Ap5 1 u1 ie lm m u9 g0x0 wax0 l s f0 i1 t;exact q17 Aqt 13 J u0 u2 u3 h.cz um m g0x0 wax0 wax1 wax2 d j s f0 i1 t;rcases step53 k (13) with n|n;rcases h.cash67 with t|⟨t,h1⟩;exact q1 Afw 0 l t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 n x;rcases splitGap53 v2 (by decide) (5) with o0|o0;exact q8 ApZ 2 v3 u1 u5 av hg lm l s o0;exact q14 Aqd 21 J u0 h.cz um u9 g0x0 wax0 wax1 wax2 d j n x o0;rcases step53 r (12) with t|t;exact q8 ApZ 3 u1 av hg m wax0 l s n t;exact q14 Aqd 2 J u0 u2 u3 h.cz um g0x0 wax0 wax1 wax2 d j n t;rcases h.cash67 with f0|⟨f0,n0⟩;exact q1 Afw 0 l f0;rcases splitGap53 v2 (by decide) (5) with n|n;rcases step53 r (10) with t|t;exact q6 ApV 0 u1 u5 u4 hg ie lm t;rcases h.uCases with x|⟨x,o1,l1,s1,w1⟩;rcases step53 p (82) with o0|o0;rcases step53 k (13) with m0|m0;rcases step53 i (0) with q0|q0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;rcases splitGap53 (remAeps73 a) (by decide) (0) with v0|v0;exact q16 Aqn 2 J u0 h.cz ay ie m g0x0 wax1 wax2 o d j t x q0 v0;exact q7 ApX 4 v3 u1 u5 ya hg lm n v0;exact q14 Aqd 4 J u0 u3 h.cz g0x0 wax1 wax2 o d j n t x m0;rcases step53 k (13) with m0|m0;rcases step53 i (0) with q0|q0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;rcases splitGap53 (remAeps73 a) (by decide) (0) with v0|v0;exact q16 Aqn 2 J u0 h.cz ay ie m g0x0 wax1 wax2 o d j t x q0 v0;exact q7 ApX 4 v3 u1 u5 ya hg lm n v0;exact q14 Aqd 4 J u0 u3 h.cz g0x0 wax1 wax2 o d j n t x m0;exact q6 ApV 1 v3 u1 u5 hg lm n l1;rcases h.uCases with t|⟨t,h1,d1,p1,k1⟩;rcases step53 k (13) with x|x;exact q14 Aqd 22 J u0 u1 h.cz ie u9 g0x0 wax0 wax1 wax2 d n t x;exact q14 Aqd 23 J u0 u2 u3 h.cz g0x0 wax0 wax1 wax2 d j n t x;rcases step53 p (49) with x|x;rcases step53 k (13) with o0|o0;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;rcases step53 r (12) with q0|q0;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q14 Aqd 5 J u0 h.cz um ie u9 g0x0 wax0 wax1 wax2 d j o0 q0;rcases step53 r (12) with m0|m0;exact q5 ApT 0 hg m wax0 d1 o0 m0;exact q14 Aqd 2 J u0 u2 u3 h.cz um g0x0 wax0 wax1 wax2 d j o0 m0;rcases step53 k (13) with o0|o0;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;rcases step53 r (12) with q0|q0;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q14 Aqd 5 J u0 h.cz um ie u9 g0x0 wax0 wax1 wax2 d j o0 q0;rcases step53 r (12) with m0|m0;exact q5 ApT 0 hg m wax0 d1 o0 m0;exact q14 Aqd 2 J u0 u2 u3 h.cz um g0x0 wax0 wax1 wax2 d j o0 m0
     ·rcases splitGap53 v2 (by decide) (5) with s|s;rcases step53 r (10) with f0|f0;exact q7 AfI 0 u1 u5 u4 hg lm m g0 f0;exact q16 Aqn 16 J u0 u4 h.cz ut m g0x0 wax0 wax1 wax2 d j l k0 s f0;exact q16 Aqn 17 J u0 u2 u3 h.cz ut m g0x0 wax0 wax1 wax2 d j l g0 s
     ·rcases step53 k (13) with s|s;exact q8 AfK 4 v3 lm m g0x0 wax0 j g0 s;exact q16 Aqn 18 J u0 u3 u4 h.cz ut hg m wax0 wax1 wax2 d j l k0 s
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact q8 AfK 0 u1 ay ie lm m g0 s;rcases step53 p (71) with f0|f0;rcases step53 r (11) with n|n;exact q7 ApX 2 u1 u5 ya hg ie lm s n;rcases step53 k (13) with t|t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t x;exact q16 Aqn 3 J u0 h.cz ut lm m g0x0 wax0 wax1 wax2 d j l k0 n x;exact q17 Aqt 0 J u0 u2 h.cz ut ie m g0x0 wax0 wax1 wax2 d j l l0 f0 t;rcases step53 w (22) with n|n;exact q6 AfG 3 u2 ya hg m g0 s n;rcases step53 r (12) with t|t;rcases step53 e (0) with x|x;exact q7 ApX 3 u1 ie lm m g0x0 n t x;exact q16 Aqn 4 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 d j l n x;rcases splitGap53 v2 (by decide) (6) with x|x;exact q15 Aqh 0 J u0 h.cz ut u9 g0x0 wax1 wax2 o d j l k0 t x;exact q15 Aqh 1 J u0 u2 u3 h.cz ut u9 g0x0 wax0 wax1 wax2 d j l x
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact q8 AfK 0 u1 ay ie lm m g0 s;rcases step53 p (71) with f0|f0;rcases step53 r (11) with n|n;exact q7 ApX 2 u1 u5 ya hg ie lm s n;rcases step53 k (13) with t|t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t x;exact q16 Aqn 3 J u0 h.cz ut lm m g0x0 wax0 wax1 wax2 d j l k0 n x;exact q17 Aqt 0 J u0 u2 h.cz ut ie m g0x0 wax0 wax1 wax2 d j l l0 f0 t;rcases step53 w (22) with n|n;exact q6 AfG 3 u2 ya hg m g0 s n;rcases step53 r (12) with t|t;rcases step53 e (0) with x|x;exact q7 ApX 3 u1 ie lm m g0x0 n t x;exact q16 Aqn 4 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 d j l n x;rcases splitGap53 v2 (by decide) (6) with x|x;exact q15 Aqh 0 J u0 h.cz ut u9 g0x0 wax1 wax2 o d j l k0 t x;exact q15 Aqh 1 J u0 u2 u3 h.cz ut u9 g0x0 wax0 wax1 wax2 d j l x
    ·exact q15 Aqh 25 J u0 u3 h.cz ie m high.w2 g0x0 wax0 wax1 wax2 d j p0 a1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,h0⟩:=mixCell
     exact q15 Aqh 26 J u0 u7 u3 h.cz uv av ie lm m high.w2 g0x0 wax0 y7 h0
    ·obtain ⟨o,h0⟩:=mixCell
     exact q15 Aqh 27 J u0 u7 u3 h.cz uv av ie lm m high.w2 g0x0 wax1 ge8 h0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q15 Aqh 28 J u7 u2 u1 u4 h.b0 h.so h.cz av ie lm m g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q15 Aqh 29 J u7 u2 u1 u4 h.b0 h.so h.cz av ie lm m g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q15 Aqh 30 J u7 u2 u1 u4 h.b0 h.so h.cz av ie lm m g0x0 g0x1 y y2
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
theorem early73at128:MixRules62 .aux 16 ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ 105628828:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hc
  have y:=h.q.hi
  have d:=h.q.hL
  have u3:=h.q.he.2
  have u5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,u0,e1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·have mixZ:=pickZero73_0 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t,w0⟩|⟨o,h0,t,w0,j1⟩;exact q13 Ap9 14 J x y u5 h.q.hs h.cz un ezr erz m n e1 w0;exact q13 Ap9 15 J x y u5 h.q.hs un ezr erz m n e1 w0 j1
  ·have mixZ:=pickZero73_1 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩|⟨o,h0,t⟩;exact q13 Ap9 16 J x d y h.q.hr h.cz re un ezr erz m n h0;exact q13 Ap9 17 J x d y h.q.hr re un ezr erz m n h0 t
  ·have mixZ:=pickZero73_2 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·exact q13 Ap9 18 J x d y h.q.hr h.cz re un ezr erz m n h0
  ·have mixZ:=pickZero73_3 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·exact q13 Ap9 19 J x d y h.q.hr h.cz re un ezr erz m n h0
  ·have mixZ:=pickZero73_4 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t⟩|⟨o,h0,t⟩|⟨o,h0⟩
   ·rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with l|l;exact q6 AfG 4 u5 ez kwz m l;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.zeros60 with ⟨f0,n0⟩|⟨f0,n0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;rcases splitGap53 h.modT (by decide) (0) with d0|d0;exact q2 Afy 0 s f0 d0;rcases step53 w (0) with e0|e0;exact q13 Ap9 20 J x d y h.q.hK h.cz n o t j l s e0;exact q13 Ap9 1 J x d u3 u5 h.b0 h.so h.cz ez m n t s e0;rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0;exact q15 Aqh 31 J x d y h.b0 h.so h.cz ay n o t j l s n0 d0;rcases step53 w (0) with e0|e0;exact q13 Ap9 21 J x d y h.cz kwz n o t j l s e0;exact q13 Ap9 1 J x d u3 u5 h.b0 h.so h.cz ez m n t s e0;exact q14 Aqd 1 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q14 Aqd 1 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q14 Aqd 1 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q14 Aqd 1 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q14 Aqd 1 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q13 Ap9 22 J x d u3 y h.cz uk m n t j l s
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,g0⟩;exact q13 Ap9 23 J x d y h.cz n o t j c1 a1 ve l;exact q13 Ap9 24 J x d y h.cz kz m n t j a1 ve g0
   ·exact q13 Ap9 25 J x d y uv uk ez kz kwz m n h0 t
   ·exact q13 Ap9 26 J x d y h.cz uv uk ez kz kwz n o h0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hL
  have y:=h.q.hv.2
  have d:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=jointFarLeft73 mix m
   rcases hf with j|j;exact q14 Aqd 24 J x d y h.b0 h.so h.cz uv uk cm hg ie n t j;exact q15 Aqj 0 J x h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un av cm hg ie m n t j
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=jointFarOne73 mix m (by decide)
    rcases hf with l|l;exact q14 Aqd 25 J x y h.b0 h.so h.cz un uv cm hg ie m n y0 l;exact q15 Aqj 1 J x h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un av cm hg ie m n y0 l
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q14 Aqd 26 J x d y h.b0 h.so h.cz uv ie gr m n o p0 k0
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q14 Aqd 27 J x d y h.b0 h.so h.cz uv ie gr m n j p0 k0
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q14 Aqd 28 J x y h.b0 h.so h.cz un uv ie m n j p0 l s0
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q15 Aqj 2 J x h.q.he.1 h.q.ha h.b0 h.so h.cz un av ie m n j p0 l s0
  ·rcases jointFarTwo73 mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;rcases hf with j|j;exact q14 Aqd 29 J d y h.b0 h.so h.cz uv cm hg ie m u0 t c0 j;exact q15 Aqj 3 J d h.b0 h.so h.cz un av cm hg ie ef m u0 t c0 j;exact q14 Aqd 30 J x d y h.cz uv cm ie gr her hw u0 o t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q14 Aqd 31 J x d y h.cz uv cm ie gr her hw m u0 t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q14 Aqf 0 J x d y h.cz uv cm ie gr her hw m n t
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.q.hi
  have d:=h.q.he.1
  have u1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q16 Aqn 19 J n d h.q.ha h.b0 h.so h.cz un av hg ie hk hL wax1 o l m
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q15 Aqj 4 J n u1 h.b0 h.so h.cz un uv hg ie hk hL wax1 o l m
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q16 Aqn 20 J n d h.q.ha h.b0 h.so h.cz un av hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q15 Aqj 5 J n u1 h.b0 h.so h.cz un uv hg ie hk wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q16 Aqn 21 J n d h.q.ha h.b0 h.so h.cz un av hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with s|s
     ·rcases step53 w (5) with f0|f0;exact q15 Aqj 6 J n u1 h.cz uv hg ie hk wax1 wax3 o l l0 s f0;exact q5 AfE 3 u1 h.q.hv.1 h.q.hv.2 hs s f0
     ·rcases step53 k (2) with f0|f0
      ·exact q14 Aqf 1 J n h.q.hv.1 h.b0 h.so h.cz um ie hk g0x0 wax1 wax3 l0 s f0
      ·rcases h.vCases with d0|⟨d0,i1,x1,y1,z1,a2⟩
       ·exact q14 Aqf 2 J n d x h.cz um hk g0x0 wax1 wax3 l0 s f0 d0
       ·have vr:=hv d0
        exact q14 Aqf 3 J n x h.b0 h.so h.cz ie hk g0x0 wax1 wax3 l0 s d0 a2
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q16 Aqn 22 J n x h.q.hs h.b0 h.so h.cz un av ue ie hk lmu g0x0 wax2 o k0
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q14 Aqf 4 J n d x h.b0 h.so h.cz ur ie hk rv g0x0 wax0 wax2 k0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o
   ·rcases nu with j|j;exact q17 Aqt 14 J x h.q.hs h.b0 h.so h.cz un av ue cm ie hs lmu2 g0x0 y2 y o j;exact q17 Aqt 15 J x h.q.hr h.b0 h.so h.cz un av cm ie hs rv lmu2 g0x0 y2 y o j
   ·rcases nu with j|j
    ·exact q17 Aqt 16 J d h.q.hs h.b0 h.so h.cz un av cm ie hs rv lmu g0x0 y2 y o j
    ·rcases h.bucket hg with l|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
     ·exact q1 Afw 2 g0x0 l
     ·exact q16 Aqn 23 J x h.b0 h.so h.cz uv ur ie hk rv lmu2 g0x0 y2 y o j m
     ·rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
      ·rcases nearDiv53 nuq2 with f0|⟨f0,n0⟩;exact q16 Aqn 24 J h.q.hv.2 h.b0 h.so h.cz um ie hk lmu2 y2 y o j l m s f0;exact q16 Aqn 25 J d h.q.hr h.cz un uk ie hs y2 y j l m s f0 n0
      ·have vr:=hv s
       rcases nearDiv53 nuq2 with f0|⟨f0,n0⟩;exact q16 Aqn 26 J h.q.hv.2 h.b0 h.so h.cz ie hk lmu2 y2 y o j l m s m1 f0;exact q16 Aqn 27 J x h.b0 h.so h.cz ie hk y2 y j l m s m1 vr f0 n0
     ·exact q16 Aqn 28 J x h.b0 h.so h.cz uv ur cm ie hk rv lmu2 y2 y o j m
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u0:=h.q.hc
  have u1:=h.q.hv.1
  have u2:=h.q.he.1
  have u4:=h.q.hi
  have u5:=h.q.hv.2
  have u6:=h.q.ha
  have u7:=h.q.hL
  have u9:=high.w5
  have v1:=high.w2
  have v2:=h.q.he.2
  have v3:=h.q.hp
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
   ·exact q8 AfK 2 u1 u5 u6 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 3 u1 u5 u6 h.b0 h.so hg hw m wax0
   ·obtain ⟨o,h0,x⟩:=mixCell
    exact q15 Aqj 7 J u0 u6 h.b0 h.so h.cz un av hg ie hw m wax0 wax1 wax2 x
   ·obtain ⟨o,h0⟩:=mixCell
    exact q15 Aqj 8 J u0 u7 u2 u6 h.b0 h.so h.cz un av hg ie m wax0 wax1 h0
   ·obtain ⟨o,h0,x,w0⟩:=mixCell
    exact q15 Aqj 9 J u0 u2 u6 h.b0 h.so h.cz un av hg ie m wax0 wax1 wax3 w0
   ·obtain ⟨o,h0,x⟩:=mixCell
    rcases splitGap53 v3 (by decide) (5) with j|j;rcases step53 k (9) with l|l;exact q8 ApZ 1 u1 u5 u6 h.b0 h.so hg m wax0 l;rcases step53 i (0) with s|s;exact q9 Ap1 1 v2 u1 u6 h.b0 hg la m wax0 j s;exact q15 Aqj 10 J u0 u7 u5 u6 h.cz av ie m g0x0 wax0 wax2 x l s;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩;rcases h.highCash64 high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;rcases splitGap53 h.modT (by decide) (0) with n|n;exact q2 Afy 0 l f0 n;rcases step53 k (10) with t|t;exact q14 Aqf 5 J u0 u7 u1 h.b0 h.so h.cz ie g0x0 wax0 wax2 x j l t;exact q14 Aqf 6 J u0 u7 u2 u4 h.cz g0x0 wax0 wax2 x j l s t;exact q15 Aqj 11 J u0 u7 u2 u4 h.cz m g0x0 wax0 wax2 x j l s f0;exact q15 Aqj 12 J u0 u7 u2 h.b0 h.so h.cz hg ie m wax0 wax2 x l s n0;exact q15 Aqj 13 J u0 u7 u4 h.b0 h.so h.cz hg m wax0 wax2 x j l s t0;exact q15 Aqj 14 J u0 u7 u4 h.cz ie m g0x0 wax0 wax2 x j l s r0;exact q15 Aqj 15 J u0 u7 u2 h.b0 h.so h.cz um uv hg ie m wax0 wax2 x k0
   ·obtain ⟨o,h0,x,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with s|s;rcases step53 p (65) with f0|f0;rcases h.cash67 with n|⟨n,i1⟩;exact q1 Afw 0 l n;rcases step53 k (13) with t|t;exact q11 Ap5 1 u1 ie lm m u9 g0x0 wax0 l s f0 i1 t;exact q17 Aqt 17 J u0 u2 u4 h.cz um m g0x0 wax0 wax1 wax2 x j s f0 i1 t;rcases step53 k (13) with n|n;rcases h.cash67 with t|⟨t,h1⟩;exact q1 Afw 0 l t;rcases step53 e (0) with d|d;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 n d;rcases splitGap53 v3 (by decide) (5) with o0|o0;exact q8 ApZ 2 v2 u1 u5 av hg lm l s o0;exact q14 Aqf 7 J u0 h.cz um u9 g0x0 wax0 wax1 wax2 x j n d o0;rcases step53 r (12) with t|t;exact q8 ApZ 3 u1 av hg m wax0 l s n t;exact q14 Aqd 3 J u0 u2 u4 h.cz um g0x0 wax0 wax1 wax2 x j n t;rcases h.cash67 with f0|⟨f0,n0⟩;exact q1 Afw 0 l f0;rcases splitGap53 v3 (by decide) (5) with n|n;rcases step53 r (10) with t|t;exact q6 ApV 0 u1 u5 u6 hg ie lm t;rcases h.uCases with d|⟨d,o1,l1,s1,w1⟩;rcases step53 p (82) with o0|o0;rcases step53 k (13) with m0|m0;rcases step53 i (0) with q0|q0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;rcases splitGap53 (remAeps73 a) (by decide) (0) with v0|v0;exact q16 Aqn 5 J u0 h.cz ay ie m g0x0 wax1 wax2 o x j t d q0 v0;exact q7 ApX 4 v2 u1 u5 ya hg lm n v0;exact q14 Aqd 6 J u0 u4 h.cz g0x0 wax1 wax2 o x j n t d m0;rcases step53 k (13) with m0|m0;rcases step53 i (0) with q0|q0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;rcases splitGap53 (remAeps73 a) (by decide) (0) with v0|v0;exact q16 Aqn 5 J u0 h.cz ay ie m g0x0 wax1 wax2 o x j t d q0 v0;exact q7 ApX 4 v2 u1 u5 ya hg lm n v0;exact q14 Aqd 6 J u0 u4 h.cz g0x0 wax1 wax2 o x j n t d m0;exact q6 ApV 1 v2 u1 u5 hg lm n l1;rcases h.uCases with t|⟨t,h1,d1,p1,k1⟩;rcases step53 k (13) with d|d;exact q14 Aqf 8 J u0 u1 h.cz ie u9 g0x0 wax0 wax1 wax2 x n t d;exact q14 Aqf 9 J u0 u2 u4 h.cz g0x0 wax0 wax1 wax2 x j n t d;rcases step53 p (49) with d|d;rcases step53 k (13) with o0|o0;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;rcases step53 r (12) with q0|q0;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q14 Aqd 7 J u0 h.cz um ie u9 g0x0 wax0 wax1 wax2 x j o0 q0;rcases step53 r (12) with m0|m0;exact q5 ApT 0 hg m wax0 d1 o0 m0;exact q14 Aqd 3 J u0 u2 u4 h.cz um g0x0 wax0 wax1 wax2 x j o0 m0;rcases step53 k (13) with o0|o0;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;rcases step53 r (12) with q0|q0;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q14 Aqd 7 J u0 h.cz um ie u9 g0x0 wax0 wax1 wax2 x j o0 q0;rcases step53 r (12) with m0|m0;exact q5 ApT 0 hg m wax0 d1 o0 m0;exact q14 Aqd 3 J u0 u2 u4 h.cz um g0x0 wax0 wax1 wax2 x j o0 m0
     ·rcases splitGap53 v3 (by decide) (5) with s|s;rcases step53 r (10) with f0|f0;exact q7 AfI 0 u1 u5 u6 hg lm m g0 f0;exact q16 Aqn 29 J u0 u6 h.cz ut m g0x0 wax0 wax1 wax2 x j l k0 s f0;exact q16 Aqn 30 J u0 u2 u4 h.cz ut m g0x0 wax0 wax1 wax2 x j l g0 s
     ·rcases step53 k (13) with s|s;exact q8 AfK 4 v2 lm m g0x0 wax0 j g0 s;exact q16 Aqn 31 J u0 u4 u6 h.cz ut hg m wax0 wax1 wax2 x j l k0 s
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact q8 AfK 0 u1 ay ie lm m g0 s;rcases step53 p (71) with f0|f0;rcases step53 r (11) with n|n;exact q7 ApX 2 u1 u5 ya hg ie lm s n;rcases step53 k (13) with t|t;rcases step53 e (0) with d|d;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t d;exact q16 Aqn 6 J u0 h.cz ut lm m g0x0 wax0 wax1 wax2 x j l k0 n d;exact q17 Aqt 1 J u0 u2 h.cz ut ie m g0x0 wax0 wax1 wax2 x j l l0 f0 t;rcases step53 w (22) with n|n;exact q6 AfG 3 u2 ya hg m g0 s n;rcases step53 r (12) with t|t;rcases step53 e (0) with d|d;exact q7 ApX 3 u1 ie lm m g0x0 n t d;exact q16 Aqn 7 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 x j l n d;rcases splitGap53 v3 (by decide) (6) with d|d;exact q15 Aqh 2 J u0 h.cz ut u9 g0x0 wax1 wax2 o x j l k0 t d;exact q15 Aqh 3 J u0 u2 u4 h.cz ut u9 g0x0 wax0 wax1 wax2 x j l d
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact q8 AfK 0 u1 ay ie lm m g0 s;rcases step53 p (71) with f0|f0;rcases step53 r (11) with n|n;exact q7 ApX 2 u1 u5 ya hg ie lm s n;rcases step53 k (13) with t|t;rcases step53 e (0) with d|d;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t d;exact q16 Aqn 6 J u0 h.cz ut lm m g0x0 wax0 wax1 wax2 x j l k0 n d;exact q17 Aqt 1 J u0 u2 h.cz ut ie m g0x0 wax0 wax1 wax2 x j l l0 f0 t;rcases step53 w (22) with n|n;exact q6 AfG 3 u2 ya hg m g0 s n;rcases step53 r (12) with t|t;rcases step53 e (0) with d|d;exact q7 ApX 3 u1 ie lm m g0x0 n t d;exact q16 Aqn 7 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 x j l n d;rcases splitGap53 v3 (by decide) (6) with d|d;exact q15 Aqh 2 J u0 h.cz ut u9 g0x0 wax1 wax2 o x j l k0 t d;exact q15 Aqh 3 J u0 u2 u4 h.cz ut u9 g0x0 wax0 wax1 wax2 x j l d
    ·rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;exact q1 Afw 1 f1 l;rcases splitGap53 v3 (by decide) (5) with s|s;exact q7 ApX 5 v2 u5 hg m v1 j p0 s;exact q15 Aqj 16 J u0 u4 h.cz ie m g0x0 wax0 wax1 wax2 x j p0 a1 s;exact q6 AfG 7 v2 u4 v1 j p0 k0;exact q6 AfG 2 ie v1 j p0 g0;exact q6 AfG 2 ie v1 j p0 g0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,h0⟩:=mixCell
     exact q15 Aqj 17 J u0 u7 u4 h.cz uv av ie lm m v1 g0x0 wax0 y7 h0
    ·obtain ⟨o,h0⟩:=mixCell
     exact q15 Aqj 18 J u0 u7 u4 h.cz uv av ie lm m v1 g0x0 wax1 ge8 h0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q15 Aqj 19 J u7 u2 u1 u6 h.b0 h.so h.cz av ie m v1 g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q15 Aqj 20 J u7 u2 u1 u6 h.b0 h.so h.cz av ie m v1 g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q15 Aqj 21 J u7 u2 h.b0 h.so h.cz un av ie lm m v1 g0x0 g0x1 y y2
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
theorem early73at133:MixRules62 .aux 16 ⟨3984967057,3984967057,-9999999700,2866962215,3204577454,-6071539629,-1118004562,67799782,1400273041,8158112512,0,0,-2544567295,713973212,124530211,0,29057049⟩ 118995535:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hc
  have y:=h.q.hL
  have u1:=h.q.hi
  have u3:=h.pay.pole.1
  have u5:=h.q.he.2
  have u6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,u0,e1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·have mixZ:=pickZero73_0 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,d,t,w0⟩|⟨o,d,t,w0,j1⟩;exact q16 Aqp 0 J x u6 h.q.hs h.cz un ut ue yn ezr erz m n e1 w0;exact q16 Aqp 1 J x u6 h.q.hs un ut ue yn ezr erz m n e1 w0 j1
  ·have mixZ:=pickZero73_1 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,d⟩|⟨o,d,t⟩;exact q16 Aqp 2 J x y u1 h.cz re un ut ur yn ezr erz m n d;exact q16 Aqp 3 J x y u1 re un ut ur yn ezr erz m n d t
  ·have mixZ:=pickZero73_2 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,d⟩
   ·exact q16 Aqp 4 J x y h.q.hr h.cz re un ut ue yn ezr erz m n d
  ·have mixZ:=pickZero73_3 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,d⟩
   ·exact q16 Aqp 5 J x y u6 h.q.hr h.cz un ut ue yn ezr erz m n d
  ·have mixZ:=pickZero73_4 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,d,t⟩|⟨o,d,t⟩|⟨o,d⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with j|j
    ·exact q6 AfG 4 u6 ez kwz m j
    ·rcases h.vCases with l|⟨l,g0,k0,l0,z0,t1⟩
     ·rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.zeros60 with ⟨f0,n0⟩|⟨f0,n0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;rcases splitGap53 h.modT (by decide) (0) with d0|d0;exact q2 Afy 0 s f0 d0;rcases step53 w (0) with e0|e0;exact q16 Aqp 6 J x y u1 h.cz yn kwz n o t j l s d0 e0;exact q16 Aqp 7 J x y u5 u6 h.b0 h.so h.cz ay ez az m n t s d0 e0;rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0;exact q16 Aqp 8 J x y u1 h.b0 h.so h.cz u3 ay n o t j l s n0 d0;rcases step53 w (0) with e0|e0;exact q16 Aqp 9 J x y u1 h.q.hK h.cz u3 n o t j l s d0 e0;exact q16 Aqp 10 J x y u5 u6 h.b0 h.so h.cz u3 ez m n t s d0 e0;exact q16 Aqn 0 J x y u5 u1 h.b0 h.so h.cz u3 ay m n t l s n0 t0;exact q16 Aqn 0 J x y u5 u1 h.b0 h.so h.cz u3 ay m n t l s n0 t0;exact q16 Aqn 0 J x y u5 u1 h.b0 h.so h.cz u3 ay m n t l s n0 t0;exact q16 Aqn 0 J x y u5 u1 h.b0 h.so h.cz u3 ay m n t l s n0 t0;exact q16 Aqn 0 J x y u5 u1 h.b0 h.so h.cz u3 ay m n t l s n0 t0;exact q16 Aqp 11 J x y u5 u1 h.cz uk ay m n t j l s r0 s0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      rcases h.neg hz with s|⟨s,r0⟩;exact q16 Aqp 12 J x y u1 h.cz u3 yn n o t l l0 t1 ve s;exact q16 Aqp 13 J x y u1 h.cz u3 yn kz m n t l t1 ve r0
   ·exact q16 Aqp 14 J x y u5 u1 ut uk yn ez kz kwz m n d t
   ·exact q16 Aqp 15 J x y u1 h.b0 h.so h.cz ut uk yn ez kz kwz n o d
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hL
  have y:=h.q.hv.2
  have d:=h.q.hi
  have u1:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=jointFarLeft73 mix m
   rcases hf with j|j;exact q17 Aqt 18 J x d y h.b0 h.so h.cz ut uv uk yn cm hg ie n t j;exact q17 Aqt 19 J x u1 h.q.hv.1 h.b0 h.so h.cz un ut av yn cm hg ie m n t j
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=jointFarOne73 mix m (by decide)
    rcases hf with l|l;exact q17 Aqt 20 J x y h.b0 h.so h.cz um ut uv av ay cm hg ie m n y0 l;exact q17 Aqt 21 J x u1 h.q.hv.1 h.b0 h.so h.cz un ut av yn cm hg ie m n y0 l
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q17 Aqt 22 J x d y h.b0 h.so h.cz ut uv yn ie gr m n o p0 k0
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q17 Aqt 23 J x d y h.b0 h.so h.cz ut uv yn ie gr m n j p0 k0
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q17 Aqt 24 J x y h.b0 h.so h.cz um ut uv av ay ie m n j p0 l s0
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q17 Aqt 25 J x u1 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn ie m n j p0 l s0
  ·rcases jointFarTwo73 mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;rcases hf with j|j;exact q17 Aqt 26 J y h.b0 h.so h.cz um ut uv av ay cm hg ie m u0 t c0 j;exact q17 Aqt 27 J u1 d h.b0 h.cz un ut av yn cm hg ie ef m u0 t c0 j;exact q17 Aqt 28 J x d y h.cz ut uv yn cm ie gr her hw u0 o t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q17 Aqt 29 J x d y h.cz ut uv yn cm ie gr her hw m u0 t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q17 Aqt 30 J x d y h.cz ut uv yn cm ie gr her hw m n t
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.q.hi
  have d:=h.q.he.1
  have u0:=h.q.hv.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q18 AqB 2 J n d u0 h.b0 h.so h.cz un ut av yn hg ie hk hL wax1 o l m
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q18 AqB 3 J n u3 h.b0 h.so h.cz um ut uv av ay hg ie hk hL wax1 o l m
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q18 AqB 4 J n d u0 h.b0 h.so h.cz un ut av yn hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q18 AqB 5 J n u3 h.b0 h.so h.cz um ut uv av ay hg ie hk wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q18 AqB 6 J n d u0 h.b0 h.so h.cz un ut av yn hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     rcases step53 w (5) with s|s
     ·rcases h.vCases with f0|⟨f0,n0,t0,x0,u1,r1⟩
      ·exact q18 AqB 7 J n x h.cz um ut av ay hg ie hk wax1 wax3 o l l0 s f0
      ·have vr:=hv f0
       rcases splitGap53 h.q.hp (by decide) (3) with d0|d0;exact q6 ApV 2 h.q.he.2 u3 hg o l f0 d0;exact q17 Aqt 31 J n x h.cz h.pay.pole.1 yn ie hk hs g0x0 wax1 wax3 l0 f0 r1 d0
     ·rcases step53 k (1) with f0|f0;exact q5 ApT 1 u0 u3 h.b0 h.so s f0;exact q17 Aqv 0 J n u0 h.b0 h.so h.cz um ut av ay ie hk g0x0 wax1 wax3 l0 s f0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q18 AqB 8 J n x h.q.hs h.b0 h.so h.cz ut av ur yn ie hk rv lmu g0x0 wax2 o k0
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q17 Aqv 1 J n x h.q.hs h.b0 h.so h.cz ut ur yn ie hk rv g0x0 wax0 wax2 k0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o;rcases nu with j|j;exact q19 AqD 0 J x h.q.hs h.b0 h.so h.cz re un ut av yn cm ie hs lmu2 g0x0 y2 y o j;exact q19 AqD 1 J d h.q.hr h.q.hs h.b0 h.so h.cz un ut av yn cm ie hs lmu2 g0x0 y2 y o j;rcases nu with j|j;exact q19 AqD 2 J d h.q.hs h.b0 h.so h.cz un ut av yn cm ie hs rv lmu g0x0 y2 y o j;rcases h.bucket hg with l|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩;exact q1 Afw 2 g0x0 l;exact q19 AqD 3 J x h.q.hs h.b0 h.so h.cz ut ur yn ie hk rv lmu2 g0x0 y2 y o j m;rcases nearDiv53 nuq2 with s|⟨s,r0⟩;exact q19 AqD 4 J h.q.he.2 h.b0 h.so h.cz um ut uv av ay ie hk lmu2 y2 y o j l m s;exact q19 AqD 5 J x h.q.hs h.b0 h.so h.cz ut ur yn ie hk rv y2 y j l m s r0;exact q19 AqD 6 J x h.q.hs h.b0 h.so h.cz ut ur yn cm ie hk rv lmu2 y2 y o j m
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u0:=h.q.hc
  have u1:=h.q.hv.1
  have u3:=h.q.he.1
  have u4:=h.q.hi
  have u5:=h.q.hv.2
  have u6:=h.q.hL
  have u7:=h.q.ha
  have u9:=high.w5
  have v2:=high.w2
  have v3:=h.q.hp
  have v4:=h.q.he.2
  have v7:=h.pay.pole.1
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
   ·exact q8 AfK 2 u1 u5 u7 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 3 u1 u5 u7 h.b0 h.so hg hw m wax0
   ·obtain ⟨o,h0,d⟩:=mixCell
    exact q17 Aqv 2 J u0 u1 h.b0 h.so h.cz un ut av yn hg ie hw m wax0 wax1 wax2 d
   ·obtain ⟨o,h0⟩:=mixCell
    exact q17 Aqv 3 J u0 u6 u3 u1 h.b0 h.so h.cz un ut av yn hg ie m wax0 wax1 h0
   ·obtain ⟨o,h0,d,w0⟩:=mixCell
    exact q17 Aqv 4 J u0 u3 u1 h.b0 h.so h.cz un ut av yn hg ie m wax0 wax1 wax3 w0
   ·obtain ⟨o,h0,d⟩:=mixCell
    rcases splitGap53 v3 (by decide) (5) with j|j;rcases step53 k (9) with l|l;exact q8 ApZ 1 u1 u5 u7 h.b0 h.so hg m wax0 l;rcases step53 i (0) with s|s;exact q9 Ap1 1 v4 u1 u7 h.b0 hg la m wax0 j s;exact q17 Aqv 5 J u0 u6 u5 u7 h.cz ut av yn ie m g0x0 wax0 wax2 d l s;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.highCash64 high with ⟨s,r0⟩|s|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩;rcases splitGap53 h.modT (by decide) (0) with f0|f0;exact q2 Afy 0 l s f0;rcases step53 k (10) with n|n;exact q17 Aqv 6 J u0 u6 u1 h.b0 h.so h.cz ay ie m g0x0 wax0 wax2 d j l f0 n;rcases h.vCases with t|⟨t,h1,d1,p1,k1,v1⟩;exact q17 Aqv 7 J u0 u6 u3 u4 h.cz yn g0x0 wax0 wax2 d j l f0 n t;exact q1 Afw 0 s k1;exact q17 Aqv 8 J u0 u6 u3 u4 h.cz v7 yn ie m g0x0 wax0 wax2 d j l s;exact q17 Aqv 9 J u0 u6 u3 u1 h.b0 h.so h.cz v7 ay hg ie m wax0 wax2 d l r0;exact q17 Aqv 10 J u0 u6 v4 u4 h.b0 h.so h.cz v7 ay hg m wax0 wax2 d j l s0;exact q17 Aqv 11 J u0 u6 u3 u1 h.b0 h.so h.cz um ay hg ie m wax0 wax2 d g0 k0
   ·obtain ⟨o,h0,d,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with s|s;rcases step53 p (65) with f0|f0;rcases h.cash67 with n|⟨n,i1⟩;exact q1 Afw 0 l n;rcases step53 k (13) with t|t;exact q11 Ap5 1 u1 ie lm m u9 g0x0 wax0 l s f0 i1 t;exact q18 AqB 9 J u0 u3 u4 h.cz um ay m g0x0 wax0 wax1 wax2 d j g0 s f0 t;rcases step53 k (13) with n|n;rcases h.cash67 with t|⟨t,h1⟩;exact q1 Afw 0 l t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 n x;rcases splitGap53 v3 (by decide) (5) with o0|o0;exact q8 ApZ 2 v4 u1 u5 av hg lm l s o0;exact q17 Aqv 12 J u0 h.cz um ay m u9 g0x0 wax0 wax1 wax2 d j l n x o0;rcases step53 r (12) with t|t;exact q8 ApZ 3 u1 av hg m wax0 l s n t;exact q17 Aqv 13 J u0 u3 u4 h.cz um ay m g0x0 wax0 wax1 wax2 d j l n t;rcases h.cash67 with f0|⟨f0,n0⟩;exact q1 Afw 0 l f0;rcases splitGap53 v3 (by decide) (5) with n|n;rcases step53 r (10) with t|t;exact q6 ApV 0 u1 u5 u7 hg ie lm t;rcases h.uCases with x|⟨x,o1,l1,s1,w1⟩;rcases step53 p (82) with o0|o0;rcases step53 k (13) with m0|m0;rcases step53 i (0) with q0|q0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;rcases step53 k (12) with v0|v0;exact q8 ApZ 4 u1 u5 ie lm m g0x0 wax0 v0;exact q18 AqB 10 J u0 h.cz yn ie m g0x0 wax1 wax2 o d j n0 t x o0 q0 v0;exact q18 AqB 11 J u0 u4 u7 h.cz yn g0x0 wax1 wax2 o d j n0 n t x o0 m0;rcases step53 k (13) with m0|m0;rcases step53 i (0) with q0|q0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;rcases step53 k (12) with v0|v0;exact q8 ApZ 4 u1 u5 ie lm m g0x0 wax0 v0;exact q17 Aqv 14 J u0 h.cz yn ie g0x0 wax1 wax2 o d j s t x q0 v0;exact q17 Aqv 15 J u0 u4 h.cz yn g0x0 wax1 wax2 o d j s n t x m0;exact q6 ApV 1 v4 u1 u5 hg lm n l1;rcases h.uCases with t|⟨t,h1,d1,p1,k1⟩;rcases step53 k (13) with x|x;exact q17 Aqv 16 J u0 u1 h.cz ay ie m u9 g0x0 wax0 wax1 wax2 d s n t x;exact q17 Aqv 17 J u0 u3 u4 h.cz ay m g0x0 wax0 wax1 wax2 d j s n t x;rcases step53 p (49) with x|x;rcases step53 k (13) with o0|o0;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;rcases step53 r (12) with q0|q0;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q18 AqB 12 J u0 h.cz um ie m u9 g0x0 wax0 wax1 wax2 d j n0 x o0 m0 q0;exact q18 AqB 13 J u0 u3 u4 h.cz um ay m g0x0 wax0 wax1 wax2 d j n0 d1 x o0;rcases step53 k (13) with o0|o0;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;rcases step53 r (12) with q0|q0;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q17 Aqv 18 J u0 h.cz um ie u9 g0x0 wax0 wax1 wax2 d j s o0 m0 q0;rcases step53 r (12) with m0|m0;exact q5 ApT 0 hg m wax0 d1 o0 m0;exact q17 Aqv 19 J u0 u3 u4 h.cz um ay m g0x0 wax0 wax1 wax2 d j s o0 m0
     ·rcases splitGap53 v3 (by decide) (5) with s|s;rcases step53 r (10) with f0|f0;exact q7 AfI 0 u1 u5 u7 hg lm m g0 f0;exact q17 Aqv 20 J u0 u7 h.cz ut yn m g0x0 wax0 wax1 wax2 d j l k0 s f0;exact q17 Aqv 21 J u0 u3 u4 h.cz ut ay m g0x0 wax0 wax1 wax2 d j l g0 s
     ·rcases step53 k (13) with s|s;exact q8 AfK 4 v4 lm m g0x0 wax0 j g0 s;exact q17 Aqv 22 J u0 u4 u7 h.cz ut yn hg m wax0 wax1 wax2 d j l k0 s
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact q8 AfK 0 u1 ay ie lm m g0 s;rcases step53 p (71) with f0|f0;rcases step53 r (11) with n|n;exact q7 ApX 2 u1 u5 ya hg ie lm s n;rcases step53 k (13) with t|t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t x;exact q17 Aqt 2 J u0 h.cz ut ay lm m g0x0 wax0 wax1 wax2 d j l k0 n x;exact q18 AqB 0 J u0 u3 h.cz ut ay ie m g0x0 wax0 wax1 wax2 d j l l0 f0 t;rcases step53 w (22) with n|n;exact q6 AfG 3 u3 ya hg m g0 s n;rcases step53 r (12) with t|t;rcases step53 e (0) with x|x;exact q7 ApX 3 u1 ie lm m g0x0 n t x;exact q17 Aqt 3 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 d j l s n x;rcases splitGap53 v3 (by decide) (6) with x|x;exact q17 Aqt 4 J u0 h.cz ut ay m u9 g0x0 wax0 wax1 wax2 d j l k0 t x;exact q17 Aqt 5 J u0 u3 u4 h.cz ut ay m u9 g0x0 wax0 wax1 wax2 d j l x
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact q8 AfK 0 u1 ay ie lm m g0 s;rcases step53 p (71) with f0|f0;rcases step53 r (11) with n|n;exact q7 ApX 2 u1 u5 ya hg ie lm s n;rcases step53 k (13) with t|t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t x;exact q17 Aqt 2 J u0 h.cz ut ay lm m g0x0 wax0 wax1 wax2 d j l k0 n x;exact q18 AqB 0 J u0 u3 h.cz ut ay ie m g0x0 wax0 wax1 wax2 d j l l0 f0 t;rcases step53 w (22) with n|n;exact q6 AfG 3 u3 ya hg m g0 s n;rcases step53 r (12) with t|t;rcases step53 e (0) with x|x;exact q7 ApX 3 u1 ie lm m g0x0 n t x;exact q17 Aqt 3 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 d j l s n x;rcases splitGap53 v3 (by decide) (6) with x|x;exact q17 Aqt 4 J u0 h.cz ut ay m u9 g0x0 wax0 wax1 wax2 d j l k0 t x;exact q17 Aqt 5 J u0 u3 u4 h.cz ut ay m u9 g0x0 wax0 wax1 wax2 d j l x
    ·rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;exact q1 Afw 1 f1 l;rcases splitGap53 v3 (by decide) (5) with s|s;exact q7 ApX 5 v4 u5 hg m v2 j p0 s;exact q17 Aqv 23 J u0 u4 h.cz v7 yn ie m g0x0 wax0 wax1 wax2 d j p0 a1 s;exact q6 AfG 7 v4 u4 v2 j p0 k0;exact q6 AfG 2 ie v2 j p0 g0;exact q6 AfG 2 ie v2 j p0 g0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,h0⟩:=mixCell
     exact q17 Aqv 24 J u0 u6 u4 h.cz ut uv av ay ie lm m v2 g0x0 wax0 y7 h0
    ·obtain ⟨o,h0⟩:=mixCell
     exact q17 Aqv 25 J u0 u6 u4 h.cz ut uv av ay ie lm m v2 g0x0 wax1 ge8 h0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q17 Aqv 26 J u6 u3 u1 u7 h.b0 h.so h.cz ut av yn ie m v2 g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q17 Aqv 27 J u6 u3 u1 h.b0 h.so h.cz un ut av yn ie m v2 g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q17 Aqv 28 J u6 u3 h.b0 h.so h.cz un ut av yn ie lm m v2 g0x0 g0x1 y y2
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
theorem early73at134:MixRules62 .aux 16 ⟨3988745929,3988745929,-9999999700,2866201591,3206822106,-5991335457,-1122544058,41759779,1391408779,8075613497,0,0,-2540825283,710452394,124648301,0,29566791⟩ 118408732:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hc
  have y:=h.q.hi
  have d:=h.q.hL
  have u3:=h.pay.pole.1
  have u5:=h.q.he.2
  have u6:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,u0,e1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·have mixZ:=pickZero73_0 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t,w0⟩|⟨o,h0,t,w0,j1⟩;exact q16 Aqp 16 J x y h.cz re un ut yn ezr erz kz m n e1 w0;exact q16 Aqp 17 J x y re un ut yn ezr erz kz m n e1 w0 j1
  ·have mixZ:=pickZero73_1 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩|⟨o,h0,t⟩;exact q16 Aqp 18 J x d y u6 h.cz un ut yn ezr erz hz.hw m n h0;exact q16 Aqp 19 J x d y u6 un ut yn ezr erz hz.hw m n h0 t
  ·have mixZ:=pickZero73_2 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·exact q16 Aqp 20 J x d y u6 h.cz un ut yn ezr erz hz.hw m n h0
  ·have mixZ:=pickZero73_3 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·exact q16 Aqp 21 J x d y u6 h.cz un ut yn ezr erz hz.hw m n h0
  ·have mixZ:=pickZero73_4 (by decide) m mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t⟩|⟨o,h0,t⟩|⟨o,h0⟩
   ·rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with l|l;exact q6 AfG 4 u6 ez kwz m l;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.zeros60 with ⟨f0,n0⟩|⟨f0,n0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;rcases splitGap53 h.modT (by decide) (0) with d0|d0;exact q2 Afy 0 s f0 d0;rcases step53 w (0) with e0|e0;exact q16 Aqp 22 J x d y h.q.hK h.cz yn n o t j l s d0 e0;exact q16 Aqp 23 J x d u5 u6 h.b0 h.so h.cz ay ez az m n t s d0 e0;rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0;exact q16 Aqp 24 J x d y h.b0 h.so h.cz u3 ay n o t j l s n0 d0;rcases step53 w (0) with e0|e0;exact q16 Aqp 25 J x d y h.cz u3 kwz n o t j l s d0 e0;exact q16 Aqp 26 J x d u5 u6 h.b0 h.so h.cz u3 ez m n t s d0 e0;exact q16 Aqn 1 J x d u5 y h.b0 h.so h.cz u3 ay m n t j s n0 t0;exact q16 Aqn 1 J x d u5 y h.b0 h.so h.cz u3 ay m n t j s n0 t0;exact q16 Aqn 1 J x d u5 y h.b0 h.so h.cz u3 ay m n t j s n0 t0;exact q16 Aqn 1 J x d u5 y h.b0 h.so h.cz u3 ay m n t j s n0 t0;exact q16 Aqn 1 J x d u5 y h.b0 h.so h.cz u3 ay m n t j s n0 t0;exact q16 Aqp 27 J x d u5 y h.cz uk ay m n t j l s r0 s0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,g0⟩;exact q16 Aqp 28 J x d y h.cz u3 yn n o t j c1 a1 ve l;exact q16 Aqp 29 J x d y h.cz u3 yn kz m n t j a1 ve g0
   ·exact q16 Aqp 30 J x d y ut av uk yn ay ez kz kwz m n h0 t
   ·exact q16 Aqp 31 J x d y h.cz ut av uk yn ay ez kz kwz n o h0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hL
  have y:=h.q.hi
  have d:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=jointFarLeft73 mix m
   rcases hf with j|j;exact q17 Aqv 29 J x h.q.he.2 h.b0 h.so h.cz un ut uv uk yn cm hg ie n t j;exact q17 Aqv 30 J x d h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg ie m n t j
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=jointFarOne73 mix m (by decide)
    rcases hf with l|l;exact q17 Aqv 31 J x h.q.he.2 h.b0 h.so h.cz um ut uv av ay cm hg ie m n y0 l;exact q17 Aqx 0 J x d h.q.hv.1 h.b0 h.so h.cz un ut av yn cm hg ie m n y0 l
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q17 Aqx 1 J x y h.b0 h.so h.cz un ut uv yn ie gr m n o p0 k0
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q17 Aqx 2 J x y h.b0 h.so h.cz un ut uv yn ie gr m n j p0 k0
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q17 Aqx 3 J x h.q.hv.2 h.b0 h.so h.cz um ut uv av ay ie m n j p0 l s0
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q17 Aqx 4 J x d h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn ie m n j p0 l s0
  ·rcases jointFarTwo73 mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;rcases hf with j|j;exact q17 Aqx 5 J h.q.he.2 h.b0 h.so h.cz um ut uv av ay cm hg ie m u0 t c0 j;exact q17 Aqx 6 J d y h.b0 h.cz ut av yn cm hg ie ef her m u0 t c0 j;exact q17 Aqx 7 J x y h.cz un ut uv yn cm ie gr her hw u0 o t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q17 Aqx 8 J x y h.cz un ut uv yn cm ie gr her hw m u0 t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q17 Aqx 9 J x y h.cz un ut uv yn cm ie gr her hw m n t
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.q.he.1
  have d:=h.q.hi
  have u0:=h.q.hv.1
  have u3:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q18 AqB 14 J n x u0 h.q.ha h.b0 h.so h.cz ut av yn hg ie hk hL wax1 o l m
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q18 AqB 15 J n u3 h.b0 h.so h.cz um ut uv av ay hg ie hk hL wax1 o l m
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q18 AqB 16 J n x u0 h.q.ha h.b0 h.so h.cz ut av yn hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q18 AqB 17 J n u3 h.b0 h.so h.cz um ut uv av ay hg ie hk wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q18 AqB 18 J n x u0 h.q.ha h.b0 h.so h.cz ut av yn hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     rcases step53 w (5) with s|s
     ·rcases h.vCases with f0|⟨f0,n0,t0,x0,u1,r1⟩
      ·exact q18 AqB 19 J n d h.cz um ut av ay hg ie hk wax1 wax3 o l l0 s f0
      ·have vr:=hv f0
       rcases splitGap53 h.q.hp (by decide) (3) with d0|d0;exact q6 ApV 2 u3 h.q.hv.2 hg o l f0 d0;exact q17 Aqx 10 J n d h.cz h.pay.pole.1 yn ie hk hs g0x0 wax1 wax3 l0 f0 r1 d0
     ·rcases step53 k (1) with f0|f0;exact q5 ApT 1 u0 h.q.hv.2 h.b0 h.so s f0;exact q17 Aqx 11 J n u0 h.b0 h.so h.cz um ut av ay ie hk g0x0 wax1 wax3 l0 s f0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q18 AqB 20 J n x h.q.hs h.b0 h.so h.cz ut av ur yn ie hk rv lmu g0x0 wax2 o k0
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q17 Aqx 12 J n x h.q.hs h.b0 h.so h.cz ut ur yn ie hk rv g0x0 wax0 wax2 k0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o;rcases nu with j|j;exact q19 AqD 7 J d h.q.hs h.b0 h.so h.cz un ut av yn cm ie hs rv lmu2 g0x0 y2 y o j;exact q19 AqD 8 J d h.q.hs h.b0 h.so h.cz un ut av yn cm ie hs rv lmu2 g0x0 y2 y o j;rcases nu with j|j;exact q19 AqD 9 J x h.q.hs h.b0 h.so h.cz un ut av yn cm ie hk rv lmu g0x0 y2 y o j;rcases h.bucket hg with l|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩;exact q1 Afw 2 g0x0 l;exact q19 AqD 10 J d h.q.hs h.b0 h.so h.cz ut ur yn ie hk rv lmu2 g0x0 y2 y o j m;rcases nearDiv53 nuq2 with s|⟨s,r0⟩;exact q19 AqD 11 J u3 h.b0 h.so h.cz um ut uv av ay ie hk lmu2 y2 y o j l m s;exact q19 AqD 12 J x h.q.hs h.b0 h.so h.cz ut ur yn ie hk rv y2 y j l m s r0;exact q19 AqD 13 J d h.q.hs h.b0 h.so h.cz ut ur yn cm ie hk rv lmu2 y2 y o j m
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u0:=h.q.hc
  have u1:=h.q.hv.1
  have u3:=h.q.he.1
  have u4:=h.q.hi
  have u5:=h.q.hv.2
  have u6:=h.q.ha
  have u7:=h.q.hL
  have u9:=high.w5
  have v2:=high.w2
  have v3:=h.q.hp
  have v4:=h.q.he.2
  have v7:=h.pay.pole.1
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
   ·exact q8 AfK 2 u1 u5 u6 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 3 u1 u5 u6 h.b0 h.so hg hw m wax0
   ·obtain ⟨o,h0,d⟩:=mixCell
    exact q17 Aqx 13 J u0 u1 u6 h.b0 h.so h.cz ut av yn hg ie hw m wax0 wax1 wax2 d
   ·obtain ⟨o,h0⟩:=mixCell
    exact q17 Aqx 14 J u0 u7 u3 u1 u6 h.b0 h.so h.cz ut av yn hg ie m wax0 wax1 h0
   ·obtain ⟨o,h0,d,w0⟩:=mixCell
    exact q17 Aqx 15 J u0 u3 u1 u6 h.b0 h.so h.cz ut av yn hg ie m wax0 wax1 wax3 w0
   ·obtain ⟨o,h0,d⟩:=mixCell
    rcases splitGap53 v3 (by decide) (5) with j|j;rcases step53 k (9) with l|l;exact q8 ApZ 1 u1 u5 u6 h.b0 h.so hg m wax0 l;rcases step53 i (0) with s|s;exact q9 Ap1 1 v4 u1 u6 h.b0 hg la m wax0 j s;exact q17 Aqx 16 J u0 u7 u5 u6 h.cz ut av yn ie m g0x0 wax0 wax2 d l s;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.highCash64 high with ⟨s,r0⟩|s|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩;rcases splitGap53 h.modT (by decide) (0) with f0|f0;exact q2 Afy 0 l s f0;rcases step53 k (10) with n|n;exact q17 Aqx 17 J u0 u7 u1 h.b0 h.so h.cz ay ie m g0x0 wax0 wax2 d j l f0 n;rcases h.vCases with t|⟨t,h1,d1,p1,k1,v1⟩;exact q17 Aqx 18 J u0 u7 u3 u4 h.cz yn g0x0 wax0 wax2 d j l f0 n t;exact q1 Afw 0 s k1;exact q17 Aqx 19 J u0 u7 u3 u4 h.cz v7 yn ie m g0x0 wax0 wax2 d j l s;exact q17 Aqx 20 J u0 u7 u3 u1 h.b0 h.so h.cz v7 ay hg ie m wax0 wax2 d l r0;exact q17 Aqx 21 J u0 u7 v4 u4 h.b0 h.so h.cz v7 ay hg m wax0 wax2 d j l s0;exact q17 Aqx 22 J u0 u7 u3 u1 h.b0 h.so h.cz um ay hg ie m wax0 wax2 d g0 k0
   ·obtain ⟨o,h0,d,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩
     ·rcases splitGap53 h.modT (by decide) (0) with s|s;rcases step53 p (65) with f0|f0;rcases h.cash67 with n|⟨n,i1⟩;exact q1 Afw 0 l n;rcases step53 k (13) with t|t;exact q11 Ap5 1 u1 ie lm m u9 g0x0 wax0 l s f0 i1 t;exact q18 AqB 21 J u0 u3 u4 h.cz um ay m g0x0 wax0 wax1 wax2 d j g0 s f0 t;rcases step53 k (13) with n|n;rcases h.cash67 with t|⟨t,h1⟩;exact q1 Afw 0 l t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 n x;rcases splitGap53 v3 (by decide) (5) with o0|o0;exact q8 ApZ 2 v4 u1 u5 av hg lm l s o0;exact q17 Aqx 23 J u0 h.cz um ay m u9 g0x0 wax0 wax1 wax2 d j l n x o0;rcases step53 r (12) with t|t;exact q8 ApZ 3 u1 av hg m wax0 l s n t;exact q17 Aqx 24 J u0 u3 u4 h.cz um ay m g0x0 wax0 wax1 wax2 d j l n t;rcases h.cash67 with f0|⟨f0,n0⟩;exact q1 Afw 0 l f0;rcases splitGap53 v3 (by decide) (5) with n|n;rcases step53 r (10) with t|t;exact q6 ApV 0 u1 u5 u6 hg ie lm t;rcases h.uCases with x|⟨x,o1,l1,s1,w1⟩;rcases step53 p (82) with o0|o0;rcases step53 k (13) with m0|m0;rcases step53 i (0) with q0|q0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;rcases step53 k (12) with v0|v0;exact q8 ApZ 4 u1 u5 ie lm m g0x0 wax0 v0;exact q18 AqB 22 J u0 h.cz yn ie m g0x0 wax1 wax2 o d j n0 t x o0 q0 v0;exact q18 AqB 23 J u0 u4 u6 h.cz yn g0x0 wax1 wax2 o d j n0 n t x o0 m0;rcases step53 k (13) with m0|m0;rcases step53 i (0) with q0|q0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;rcases step53 k (12) with v0|v0;exact q8 ApZ 4 u1 u5 ie lm m g0x0 wax0 v0;exact q17 Aqx 25 J u0 h.cz yn ie g0x0 wax1 wax2 o d j s t x q0 v0;exact q17 Aqx 26 J u0 u4 h.cz yn g0x0 wax1 wax2 o d j s n t x m0;exact q6 ApV 1 v4 u1 u5 hg lm n l1;rcases h.uCases with t|⟨t,h1,d1,p1,k1⟩;rcases step53 k (13) with x|x;exact q17 Aqx 27 J u0 u1 h.cz ay ie m u9 g0x0 wax0 wax1 wax2 d s n t x;exact q17 Aqx 28 J u0 u3 u4 h.cz ay m g0x0 wax0 wax1 wax2 d j s n t x;rcases step53 p (49) with x|x;rcases step53 k (13) with o0|o0;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;rcases step53 r (12) with q0|q0;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q18 AqB 24 J u0 h.cz um ie m u9 g0x0 wax0 wax1 wax2 d j n0 x o0 m0 q0;exact q18 AqB 25 J u0 u3 u4 h.cz um ay m g0x0 wax0 wax1 wax2 d j n0 d1 x o0;rcases step53 k (13) with o0|o0;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;rcases step53 r (12) with q0|q0;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q17 Aqx 29 J u0 h.cz um ie u9 g0x0 wax0 wax1 wax2 d j s o0 m0 q0;rcases step53 r (12) with m0|m0;exact q5 ApT 0 hg m wax0 d1 o0 m0;exact q17 Aqx 30 J u0 u3 u4 h.cz um ay m g0x0 wax0 wax1 wax2 d j s o0 m0
     ·rcases splitGap53 v3 (by decide) (5) with s|s;rcases step53 r (10) with f0|f0;exact q7 AfI 0 u1 u5 u6 hg lm m g0 f0;exact q17 Aqx 31 J u0 u6 h.cz ut yn m g0x0 wax0 wax1 wax2 d j l k0 s f0;exact q17 Aqz 0 J u0 u3 u4 h.cz ut ay m g0x0 wax0 wax1 wax2 d j l g0 s
     ·rcases step53 k (13) with s|s;exact q8 AfK 4 v4 lm m g0x0 wax0 j g0 s;exact q17 Aqz 1 J u0 u4 u6 h.cz ut yn hg m wax0 wax1 wax2 d j l k0 s
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact q8 AfK 0 u1 ay ie lm m g0 s;rcases step53 p (71) with f0|f0;rcases step53 r (11) with n|n;exact q7 ApX 2 u1 u5 ya hg ie lm s n;rcases step53 k (13) with t|t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t x;exact q17 Aqt 6 J u0 h.cz ut ay lm m g0x0 wax0 wax1 wax2 d j l k0 n x;exact q18 AqB 1 J u0 u3 h.cz ut ay ie m g0x0 wax0 wax1 wax2 d j l l0 f0 t;rcases step53 w (22) with n|n;exact q6 AfG 3 u3 ya hg m g0 s n;rcases step53 r (12) with t|t;rcases step53 e (0) with x|x;exact q7 ApX 3 u1 ie lm m g0x0 n t x;exact q17 Aqt 7 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 d j l s n x;rcases splitGap53 v3 (by decide) (6) with x|x;exact q17 Aqt 8 J u0 h.cz ut ay m u9 g0x0 wax0 wax1 wax2 d j l k0 t x;exact q17 Aqt 9 J u0 u3 u4 h.cz ut ay m u9 g0x0 wax0 wax1 wax2 d j l x
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with s|s;exact q8 AfK 0 u1 ay ie lm m g0 s;rcases step53 p (71) with f0|f0;rcases step53 r (11) with n|n;exact q7 ApX 2 u1 u5 ya hg ie lm s n;rcases step53 k (13) with t|t;rcases step53 e (0) with x|x;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t x;exact q17 Aqt 6 J u0 h.cz ut ay lm m g0x0 wax0 wax1 wax2 d j l k0 n x;exact q18 AqB 1 J u0 u3 h.cz ut ay ie m g0x0 wax0 wax1 wax2 d j l l0 f0 t;rcases step53 w (22) with n|n;exact q6 AfG 3 u3 ya hg m g0 s n;rcases step53 r (12) with t|t;rcases step53 e (0) with x|x;exact q7 ApX 3 u1 ie lm m g0x0 n t x;exact q17 Aqt 7 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 d j l s n x;rcases splitGap53 v3 (by decide) (6) with x|x;exact q17 Aqt 8 J u0 h.cz ut ay m u9 g0x0 wax0 wax1 wax2 d j l k0 t x;exact q17 Aqt 9 J u0 u3 u4 h.cz ut ay m u9 g0x0 wax0 wax1 wax2 d j l x
    ·rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;exact q1 Afw 1 f1 l;rcases splitGap53 v3 (by decide) (5) with s|s;exact q7 ApX 5 v4 u5 hg m v2 j p0 s;exact q17 Aqz 2 J u0 u4 h.cz v7 yn ie m g0x0 wax0 wax1 wax2 d j p0 a1 s;exact q6 AfG 7 v4 u4 v2 j p0 k0;exact q6 AfG 2 ie v2 j p0 g0;exact q6 AfG 2 ie v2 j p0 g0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,h0⟩:=mixCell
     exact q17 Aqz 3 J u0 u7 u4 h.cz ut uv av ay ie lm m v2 g0x0 wax0 y7 h0
    ·obtain ⟨o,h0⟩:=mixCell
     exact q17 Aqz 4 J u0 u7 u4 h.cz ut uv av ay ie lm m v2 g0x0 wax1 ge8 h0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q17 Aqz 5 J u7 u3 h.b0 h.so h.cz un ut av yn ie lm m v2 g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q17 Aqz 6 J u7 u3 h.b0 h.so h.cz un ut av yn ie lm m v2 g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q17 Aqz 7 J u7 u3 h.b0 h.so h.cz un ut av yn ie lm m v2 g0x0 g0x1 y y2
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
theorem early73at200:MixRules62 .skip 16 ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hX
  have u1:=h.q.he.2
  have u3:=h.q.hv.1
  have u5:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,i0,u0,e1⟩|⟨m,i0⟩|⟨m,i0⟩|⟨m,i0⟩|⟨m,i0⟩
  ·exact q10 Ap3 4 J n un ezr erz m u0
  ·exact q10 Ap3 5 J n t un ezr erz m
  ·exact q10 Ap3 6 J n t un ezr erz m
  ·exact q10 Ap3 7 J n t un ezr erz m
  ·rcases splitGap53 h.q.hp (by decide) (1) with o|o
   ·exact q6 AfG 4 u3 ez kwz m o
   ·rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.zeros60 with ⟨s,r0⟩|⟨s,r0⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩;rcases splitGap53 h.modT (by decide) (0) with f0|f0;exact q2 Afy 0 l s f0;rcases step53 w (0) with y|y;rcases splitMultiple53 hb0 (by decide) (-2) with x|x;exact q10 Ap3 8 J n t u1 h.q.hK ez kwz j l x;exact q10 Ap3 0 J n t u5 o j l y x;rcases splitGap53 (remAeps73 a) (by decide) (0) with x|x;rcases step53 e (0) with d|d;exact q10 Ap3 9 J n t h.q.hK m o j l d;exact q6 ApV 3 u3 ay ez az y x d;rcases step53 k (0) with d|d;rcases step53 i (0) with o0|o0;exact q5 AfE 0 u3 h.b0 h.so y d o0;exact q10 Ap3 1 J n t u3 ez kz m o l o0;exact q10 Ap3 2 J n t u1 u5 m j l y d;rcases splitGap53 (remAeps73 a) (by decide) (0) with f0|f0;rcases step53 w (0) with y|y;rcases splitMultiple53 hb0 (by decide) (-2) with x|x;exact q10 Ap3 3 J n t u1 ez kwz j l y x;exact q10 Ap3 0 J n t u5 o j l y x;exact q12 Ap7 0 J n t h.q.hK ay ez o j l r0 f0 y;rcases step53 w (0) with y|y;rcases splitMultiple53 hb0 (by decide) (-2) with x|x;exact q10 Ap3 3 J n t u1 ez kwz j l y x;exact q10 Ap3 0 J n t u5 o j l y x;rcases step53 k (0) with x|x;rcases step53 i (0) with d|d;exact q5 AfE 0 u3 h.b0 h.so y x d;exact q10 Ap3 1 J n t u3 ez kz m o l d;exact q10 Ap3 2 J n t u1 u5 m j l y x;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q10 Ap3 10 J n t u1 uk m o j l
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,g0⟩;exact q10 Ap3 11 J n t u5 m j c1 a1 ve l;exact q10 Ap3 12 J n t kz m j a1 ve g0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,u0⟩|⟨j,l,u0⟩|⟨j,l⟩;exact q11 Ap5 3 J h.q.hX h.q.hi m h.b0 h.so uv cm ie gr her j;exact q11 Ap5 4 J h.q.hX h.q.hi m h.b0 h.so uv cm ie gr her j;exact q11 Ap5 5 J h.q.hX h.q.hi m h.b0 h.so uv cm ie ef gr her;exact q11 Ap5 6 J h.q.hX h.q.hi m uv cm ie gr her hw j;exact q11 Ap5 7 J h.q.hX h.q.hi m uv cm ie gr her hw j
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.hc
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with o|o;exact q13 Ap9 27 J j l h.b0 h.so un av hg ie hs hX wax0 o;exact q12 Ap7 1 J j h.q.hi l h.b0 h.so uv hg ie hs hX wax0 o;rcases nu with o|o;exact q13 Ap9 28 J j l h.b0 h.so un av hg ie hs wax0 wax2 o;exact q12 Ap7 2 J j h.q.hi l h.b0 h.so uv hg ie hs wax0 wax2 o;rcases nu with o|o;exact q13 Ap9 29 J j l h.b0 h.so un av hg ie hs wax0 wax2 o;exact q12 Ap7 3 J j h.q.hi l h.b0 h.so uv hg ie hs wax0 wax2 o;exact q11 Ap5 8 J j h.q.hi h.b0 h.so ur ie hs rv g0x0 wax1
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o|o;exact q13 Ap9 30 J h.q.he.2 h.b0 h.so un av cm ie hk rv xmu g0x0 o;exact q12 Ap7 4 J h.q.hi l h.b0 h.so uv cm ie hs rv xmu g0x0 o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hc
  have x:=h.q.hv.1
  have d:=h.q.he.2
  have u2:=h.q.hi
  have u3:=h.q.hv.2
  have u4:=h.q.hX
  have u5:=h.q.ha
  have u6:=h.q.he.1
  have u7:=h.q.hp
  have v0:=high.w2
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
   ·exact XF (q8 AfK 2 x u3 u5 h.b0 h.so hg hw m wax0)
   ·exact XF (q8 AfK 3 x u3 u5 h.b0 h.so hg hw m wax0)
   ·exact LB fun J=>q12 Ap7 5 J n u4 d h.b0 h.so un av hg ie m wax0
   ·rcases splitGap53 u7 (by decide) (6) with o|o;exact XF (q9 AfO 4 d x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases step53 k (8) with l|l;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;exact LB fun J=>q11 Ap5 9 J n u4 x h.b0 h.so ie g0x0 wax0 o l s;exact XF (q8 ApZ 5 x u3 h.b0 h.so hg m wax0 l s0);rcases step53 r (14) with s|s;exact XF (q5 ApT 2 u5 hg m wax0 l s);rcases h.uCases with f0|⟨f0,n0,t0,x0,u1⟩;rcases splitGap53 u7 (by decide) (7) with t|t;exact LB fun J=>q11 Ap5 10 J n u4 u2 g0x0 wax0 j l s f0 t;exact LB fun J=>q11 Ap5 11 J n u4 u6 h.b0 h.so g0x0 wax0 j f0 t;exact LB fun J=>q12 Ap7 6 J n u4 h.b0 h.so um hg ie m wax0 j l t0;rcases splitGap53 u7 (by decide) (7) with l|l;exact XF (q6 ApV 4 d hg m wax0 p0 c1 l);exact XF (q7 ApX 6 u2 ie hw m g0x0 j p0 l)
   ·rcases splitGap53 u7 (by decide) (5) with o|o;exact XF (q9 Ap1 2 d x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases step53 r (12) with l|l;exact XF (q9 Ap1 3 x u5 h.b0 h.so hg ie m wax0 o l);rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases splitGap53 u7 (by decide) (6) with f0|f0;rcases step53 w (19) with t|t;exact LB fun J=>q11 Ap5 12 J n u2 g0x0 wax0 wax2 j l s f0 t;rcases step53 i (0) with e0|e0;exact XF (q7 ApX 7 d x h.b0 h.so wax0 f0 t e0);rcases h.highCash64 high with ⟨j0,o1⟩|j0|⟨j0,o1,l1,s1⟩|⟨j0,o1,l1,s1⟩;rcases splitGap53 h.modT (by decide) (0) with o0|o0;exact XF (q2 Afy 0 s j0 o0);rcases splitGap53 (remAeps73 a) (by decide) (0) with m0|m0;exact LB fun J=>q13 Ap9 31 J n ay m g0x0 wax0 wax2 j l s f0 e0 m0;exact XF (q10 Ap3 13 d x u3 h.b0 h.so ya hg m wax0 f0 m0);exact LB fun J=>q12 Ap7 7 J n m g0x0 wax0 wax2 j l s f0 e0 j0;exact XF (q9 Ap1 4 d x u3 h.b0 h.so hg m wax0 f0 o1);exact XF (q9 Ap1 5 d x h.b0 h.so hg m wax0 f0 l1);exact LB fun J=>q11 Ap5 13 J n u6 h.b0 h.so g0x0 wax0 wax2 j s f0;exact LB fun J=>q12 Ap7 8 J n u3 h.b0 h.so um hg ie m wax0 wax2 j s0;rcases splitGap53 u7 (by decide) (6) with l|l;exact XF (q6 ApV 5 d hg m wax0 p0 c1 l);exact LB fun J=>q12 Ap7 9 J n u2 ie m g0x0 wax0 wax2 p0 a1 l
   ·rcases step53 r (10) with o|o;exact XF (q8 AfK 24 x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases splitGap53 u7 (by decide) (5) with l|l;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases step53 w (21) with f0|f0;rcases step53 i (0) with t|t;exact XF (q9 Ap1 1 d x u5 h.b0 hg la m wax0 l t);exact LB fun J=>q11 Ap5 14 J n g0x0 wax0 wax1 o j l s f0 t;exact XF (q7 ApX 8 d x u3 h.b0 h.so wax0 l f0);exact XF (q9 Ap1 6 d x u3 h.b0 h.so hg m wax0 l s0);rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.highCash64 high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;rcases splitGap53 h.modT (by decide) (0) with t|t;exact XF (q2 Afy 0 s f0 t);rcases step53 k (10) with e0|e0;exact LB fun J=>q11 Ap5 2 J n x h.b0 h.so ie g0x0 wax0 wax1 l s e0;exact LB fun J=>q11 Ap5 15 J n u6 u2 g0x0 wax0 wax1 j l s e0;exact LB fun J=>q12 Ap7 10 J n u6 u2 m g0x0 wax0 wax1 j l s f0;rcases splitGap53 (remAeps73 a) (by decide) (0) with t|t;exact XF (q2 Afy 3 ay n0 t);rcases step53 k (10) with e0|e0;exact LB fun J=>q11 Ap5 2 J n x h.b0 h.so ie g0x0 wax0 wax1 l s e0;exact LB fun J=>q12 Ap7 11 J n u6 u2 m g0x0 wax0 wax1 j s n0 e0;exact LB fun J=>q12 Ap7 12 J n h.b0 h.so hg m wax0 wax1 j l s t0;rcases step53 r (12) with f0|f0;exact XF (q9 Ap1 7 x h.b0 h.so hg ie m wax0 l s0 f0);exact LB fun J=>q11 Ap5 16 J n u6 h.b0 h.so um g0x0 wax0 wax1 j f0;rcases step53 r (12) with l|l;exact XF (q5 ApT 3 hg m wax0 p0 c1 l);exact LB fun J=>q12 Ap7 13 J n u2 ie m g0x0 wax0 wax1 j p0 a1 l
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with o|⟨o,h0,c0,w0,j1,n1⟩;exact LB fun J=>q12 Ap7 14 J n u4 u6 av ie lm m v0 g0x0 wax0 o;exact LB fun J=>q12 Ap7 15 J n u4 u2 ie m v0 g0x0 wax0 o h0 n1
    ·exact LB fun J=>q11 Ap5 17 J n u4 d u2 uv ie v0 high.w5 g0x0 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact LB fun J=>q12 Ap7 16 J u4 u6 u2 u5 h.b0 h.so av ie m v0 g0x0 g0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o|⟨o,h0,c0⟩|o;exact LB fun J=>q12 Ap7 17 J u4 u3 h.b0 h.so un av ie m g0x0 g0x1 o;exact LB fun J=>q12 Ap7 18 J u6 h.b0 h.so av ie m v0 g0x0 g0x1 o c0;exact LB fun J=>q11 Ap5 18 J u4 d u2 uv ie v0 high.w5 g0x0 g0x1 o
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact LB fun J=>q12 Ap7 19 J u4 u6 u2 u5 h.b0 h.so av cm ie m v0 g0x1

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
theorem early73at46:MixRules62 .psi 16 ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ 157589:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hi
  have y:=h.q.hL
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨l,m,u0,e1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=rootZero73 (by decide) l mix (by decide)
   obtain ⟨o,n,x,w0⟩:=mixZ
   exact q13 Aqb 0 J s t d un ut ezr erz l m e1 w0
  ·have mixZ:=rootOne73 (by decide) l mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨o,n⟩:=mixZ
   exact q13 Aqb 1 J s y t d un ut ue erz l m n
  ·have mixZ:=pickZero73_2 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨o,n⟩
   ·exact q13 Aqb 2 J s y t d un ut ue erz l m n
  ·have mixZ:=pickZero73_3 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨o,n⟩
   ·exact q13 Aqb 3 J s y t d un ut ue erz l m n
  ·have mixZ:=pickZero73_4 (by decide) l mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨o,n,x⟩|⟨o,n,x⟩|⟨o,n⟩;rcases splitGap53 h.q.hp (by decide) (1) with j|j;exact q6 AfG 4 d ez kwz l j;exact q13 Aqb 4 J s y h.q.he.2 t h.b0 h.so ut uk ez m o x j;exact q13 Aqb 5 J s y h.q.he.2 t h.b0 h.so ut uk ez kwz l m x;exact q13 Aqb 6 J s y h.q.he.2 t h.b0 h.so ut uk ez kwz m o n
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.he.2
  have y:=h.q.hi
  have d:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=jointFarLeft73 mix m
   rcases hf with j|j;exact q14 Aqf 10 J d x y h.q.hv.2 h.q.hK h.b0 h.so ut uk cm hg n t j;exact q15 Aqj 22 J d x y h.q.hv.1 h.q.ha h.b0 h.so ut av cm hg m n t j
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=jointFarOne73 mix m (by decide)
    rcases hf with l|l;exact q14 Aqf 11 J d x y h.b0 h.so ut uv cm hg ie m n y0 l;exact q15 Aqj 23 J d x y h.q.hv.1 h.q.ha h.b0 h.so ut av cm hg m n y0 l
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q14 Aqf 12 J d x y h.q.hv.2 h.b0 h.so ut uv gr m n o p0 k0
    ·obtain ⟨l,g0,k0⟩:=jointFarOne73 mix m (by decide)
     exact q14 Aqf 13 J d x y h.q.hv.2 h.b0 h.so ut uv gr m n j p0 k0
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q14 Aqf 14 J d x y h.b0 h.so ut uv ie m n j p0 l s0
     ·obtain ⟨s,r0,s0⟩:=jointFarOne73 mix m (by decide)
      exact q15 Aqj 24 J d x y h.q.hv.1 h.q.ha h.b0 h.so ut av m n j p0 l s0
  ·rcases jointFarTwo73 mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;exact q14 Aqf 15 J x y h.b0 h.so ut uv cm ie gr her m u0 t c0;exact q14 Aqf 16 J d x y ut uv cm ie gr her hw u0 o t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q14 Aqf 17 J d x y ut uv cm ie gr her hw m u0 t
  ·obtain ⟨o,t⟩:=jointFarRest73 mix m (by decide) (by decide)
   exact q14 Aqf 18 J d x y ut uv cm ie gr her hw m n t
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.q.hi
  have d:=h.q.hc
  have u1:=h.q.ha
  have u2:=h.pay.pole.1
  have u3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x⟩:=mixCell
     exact q16 Aqr 0 J d m n u3 u1 h.b0 h.so ut av hg hs hL wax1 o l x
    ·have j:=o
     obtain ⟨l,x⟩:=mixCell
     exact q15 Aqj 25 J d m n h.q.hv.2 h.b0 h.so ut uv hg hs hL wax1 o l x
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     exact q16 Aqr 1 J d m n u3 u1 h.b0 h.so ut av hg hs wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     exact q15 Aqj 26 J d m n h.q.hv.2 h.b0 h.so ut uv hg hs wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     exact q16 Aqr 2 J d m n u3 u1 h.b0 h.so ut av hg hs wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     exact q15 Aqj 27 J d m n h.q.hv.2 h.b0 h.so ut uv hg hs wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0⟩:=mixCell
     exact q16 Aqr 3 J d m n u1 h.b0 h.so un ut av ue hg hs lmu wax2 o k0
    ·have j:=o
     obtain ⟨l,x,k0⟩:=mixCell
     rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
     ·rcases step53 w (0) with f0|f0;exact q14 Aqf 19 J d n un ut ue hk g0x0 wax0 wax2 k0 s f0;rcases h.uCases with d0|⟨d0,i1,x1,y1,z1⟩;rcases step53 i (0) with e0|e0;rcases nearDiv53 nuq with j0|⟨j0,o1⟩;exact q15 Aqj 28 J d m n h.b0 h.so u2 hs g0x0 wax0 wax2 o k0 s d0 j0;rcases step53 k (0) with o0|o0;exact q5 AfE 2 u3 h.b0 h.so f0 e0 o0;exact q14 Aqf 20 J d m n u2 hk g0x0 wax0 wax2 k0 s f0 d0 o0;exact q14 Aqf 21 J d m h.b0 h.so u2 re hs g0x0 wax0 wax2 k0 s d0 e0;exact q14 Aqf 22 J d m n uk ur hk g0x0 wax0 wax2 k0 s d0 i1
     ·have vr:=hv s
      rcases nearDiv53 nuq with f0|⟨f0,n0⟩;exact q15 Aqj 29 J d m n h.b0 h.so u2 hk g0x0 wax0 wax2 o k0 s m1 f0;rcases splitGap53 h.q.hp (by decide) (0) with d0|d0;exact q2 Afy 1 m vr d0;exact q14 Aqf 23 J d m n h.b0 h.so u2 hk g0x0 wax0 wax2 k0 s m1 d0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o|o
   ·rcases nu with j|j;exact q17 Aqz 8 J m n u3 u1 h.b0 h.so ut av cm hs hL lmu2 g0x0 y2 y o j;exact q17 Aqz 9 J m n u1 h.b0 h.so un ut av ue cm hs lmu2 g0x0 y2 y o j
   ·rcases nu with j|j
    ·exact q17 Aqz 10 J m n u3 u1 h.b0 h.so re ut av cm hs lmu g0x0 y2 y o j
    ·rcases h.bucket hg with l|⟨l,x⟩|⟨l,x⟩|⟨l,x⟩
     ·exact q1 Afw 2 g0x0 l
     ·rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
      ·rcases nearDiv53 nuq2 with f0|⟨f0,n0⟩;exact q16 Aqr 4 J m n h.b0 h.so um ut hs lmu2 g0x0 y2 y o j x s f0;exact q16 Aqr 5 J m n h.b0 h.so un ut ue hs g0x0 y2 y j x s f0 n0
      ·have vr:=hv s
       rcases nearDiv53 nuq2 with f0|⟨f0,n0⟩;exact q16 Aqr 6 J m n h.b0 h.so u2 hs lmu2 g0x0 y2 y o j x s m1 f0;exact q16 Aqr 7 J m n h.b0 h.so u2 hk g0x0 y2 y j x s m1 vr f0 n0
     ·exact q16 Aqr 8 J m n h.b0 h.so re ut ue hs rv lmu2 y2 y o j l x
     ·exact q16 Aqr 9 J m n h.b0 h.so re ut ue hs rv lmu2 y2 y o j l x
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=high.eq
  have t:=h.q.hL
  have x:=h.q.hc
  have u0:=h.q.hi
  have u3:=h.q.hv.1
  have u4:=h.q.hv.2
  have u5:=h.q.ha
  have u6:=h.pay.pole.1
  have u8:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 2 u3 u4 u5 h.b0 h.so hg hw n wax0
   ·exact q8 AfK 3 u3 u4 u5 h.b0 h.so hg hw n wax0
   ·obtain ⟨o,d,c0⟩:=mixCell
    exact q15 Aqj 30 J x m u3 h.b0 h.so ut av hg ie la n wax0 wax1 wax2 c0
   ·obtain ⟨o,d⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (6) with j|j;exact q9 AfO 4 m u3 u4 u5 h.b0 h.so hg n wax0 j;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;exact q15 Aqj 31 J x t m u3 h.b0 h.so u6 hg la n wax0 wax1 d j l;exact q15 Aql 0 J x t m u0 u3 h.b0 h.so um hg n wax0 wax1 d g0 k0
   ·obtain ⟨o,d,c0,w0⟩:=mixCell
    exact q15 Aql 1 J x m u3 h.b0 h.so ut av hg ie la n wax0 wax1 wax3 w0
   ·obtain ⟨o,d,c0⟩:=mixCell
    rcases step53 r (10) with j|j;exact q8 AfK 24 u3 u4 u5 h.b0 h.so hg n wax0 j;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases step53 w (21) with s|s;rcases step53 i (0) with f0|f0;rcases splitGap53 h.q.hp (by decide) (5) with d0|d0;exact q9 AfO 14 m u3 u5 h.b0 hg la n wax0 f0 d0;rcases h.vCases with e0|⟨e0,h1,d1,p1,k1,v1⟩;exact q14 Aqf 24 J x t u0 u6 g0x0 wax0 wax2 c0 l s d0 e0;exact q15 Aql 2 J x t u0 u6 ie n g0x0 wax0 wax2 c0 l d0 e0 h1;exact q14 Aqf 25 J x t m u4 u6 g0x0 wax0 wax2 c0 j l s f0;rcases h.highCash64 high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;exact q14 Aqf 26 J x t m u3 u4 h.b0 h.so g0x0 wax0 wax2 c0 l s f0;exact q8 AfM 8 u3 u4 h.b0 h.so n g0x0 wax0 s f0;rcases splitGap53 h.q.hp (by decide) (5) with d0|d0;exact q7 AfI 12 m u3 u4 hg n n0 t0 d0;exact q14 Aqf 27 J x t m u3 h.b0 h.so u6 g0x0 wax0 wax2 c0 l s d0;exact q15 Aql 3 J x t m u3 h.b0 h.so u6 hg n wax0 wax2 c0 l s t0;exact q15 Aql 4 J x t m u0 u3 h.b0 h.so um hg n wax0 wax2 c0 g0 k0
   ·obtain ⟨o,d,c0,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;rcases splitGap53 h.modT (by decide) (0) with s|s;exact q15 Aql 5 J x m u0 av lm high.w5 g0x0 wax0 wax1 wax2 c0 j l s;exact q15 Aql 6 J x m u0 u5 av lm n g0x0 wax0 wax1 wax2 c0 j s;rcases step53 k (13) with s|s;exact q15 Aql 7 J x u5 ut lm n g0x0 wax0 wax1 wax2 c0 j l k0 s;exact q15 Aqh 4 J x m u0 u5 ut hg n wax0 wax1 wax2 c0 j l s;rcases step53 k (13) with s|s;exact q8 AfK 4 m lm n g0x0 wax0 j g0 s;exact q15 Aqh 4 J x m u0 u5 ut hg n wax0 wax1 wax2 c0 j l s;exact q15 Aqh 5 J x m u4 ut lm n g0x0 wax0 wax1 wax2 c0 j l g0;exact q15 Aqh 5 J x m u4 ut lm n g0x0 wax0 wax1 wax2 c0 j l g0;exact q15 Aql 8 J x m u0 u6 n u8 g0x0 wax0 wax1 wax2 c0 j p0 a1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,d⟩:=mixCell
     rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases h.mains60 high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;rcases splitGap53 h.modT (by decide) (0) with s|s;exact q15 Aql 9 J x t m u0 av lm high.w5 g0x0 wax0 y7 d j l s;exact q15 Aql 10 J x t m u0 u5 av lm n g0x0 wax0 y7 d j s;rcases step53 k (17) with s|s;exact q15 Aql 11 J x t u5 ut lm n g0x0 wax0 y7 d j l k0 s;exact q15 Aqh 6 J x t m u0 u5 ut hg n eq7 y7 d j l s;rcases step53 k (17) with s|s;exact q8 AfM 9 m lm n g0x0 wax0 j g0 s;exact q15 Aqh 6 J x t m u0 u5 ut hg n eq7 y7 d j l s;exact q15 Aqh 7 J x t m u4 ut lm n g0x0 wax0 y7 d j l g0;exact q15 Aqh 7 J x t m u4 ut lm n g0x0 wax0 y7 d j l g0;exact q15 Aql 12 J x t m u0 u6 n u8 g0x0 wax0 y7 d j p0 a1
    ·obtain ⟨o,d⟩:=mixCell
     exact q15 Aql 13 J x t m u0 ut uv av lm n u8 g0x0 wax1 ge8 d
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with o|⟨o,d,c0,w0,j1,n1⟩;rcases hb2 g0x0 with j|⟨j,p0⟩|j;exact q15 Aql 14 J t m u3 u4 h.b0 h.so ut av la n g0x0 g0x1 y y2 j;exact q15 Aql 15 J m u3 u4 h.b0 h.so ut av la n g0x0 g0x1 y y2 j p0;rcases step53 r (21) with l|l;exact q15 Aql 16 J t m u3 u5 ut av lm u8 g0x0 g0x1 y y2 j l;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases splitGap53 h.q.hp (by decide) (10) with f0|f0;exact q2 Afy 19 m l f0;exact q14 Aqf 28 J t m u0 u6 high.w5 g0x0 g0x1 y y2 o j s f0;exact q15 Aql 17 J t m u0 um lm high.w5 g0x0 g0x1 y y2 o j r0 s0;rcases hb2 g0x0 with j|⟨j,p0⟩|j;exact q15 Aql 18 J t m u0 h.b0 h.so u6 n g0x0 g0x1 y y2 o d n1 j;exact q15 Aql 19 J m u0 h.b0 h.so u6 n g0x0 g0x1 y y2 o d n1 j p0;exact q15 Aql 20 J t m u0 u6 n u8 g0x0 g0x1 y y2 o d n1 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with o|⟨o,d,c0,w0,j1,n1⟩;rcases hb3 g0x0 with j|⟨j,p0,y0⟩|j;exact q15 Aql 21 J t m u3 u4 h.b0 h.so ut av la n g0x0 g0x1 y y2 j;exact q15 Aql 22 J m h.b0 ut av lm la n g0x0 g0x1 y y2 o j p0;exact q15 Aql 23 J t m u0 u5 ut av lm n g0x0 g0x1 y y2 o j;rcases hb3 g0x0 with j|⟨j,p0,y0⟩|j;exact q15 Aql 24 J t m u0 h.b0 h.so u6 n g0x0 g0x1 y y2 o d n1 j;exact q15 Aql 25 J m u0 u6 n u8 g0x0 g0x1 y y2 o d n1 j p0;exact q15 Aql 26 J t m u0 u6 n u8 g0x0 g0x1 y y2 o d n1 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   exact q15 Aql 27 J t m u0 h.b0 h.so ut av lm la n u8 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
