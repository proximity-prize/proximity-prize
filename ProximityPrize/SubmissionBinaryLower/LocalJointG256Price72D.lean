import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.ProbePrices72
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Pay73J
namespace ProximityPrize.SubmissionBinaryLower.Pay73J12
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 8000
private abbrev _R:=FQ.R
def AfT:_R:=.le (.sub xv3 xv4) (.mul (2) xk7)
def AfU:_R:=.le (.mul (4) (.add (.sub xv0 xv3) xv1)) (.neg (.k 64))
def AfV:_R:=.le xk2 (.sub (.add (.mul (3) xv4) xv6) (.mul (2) xv3))
def AfW:_R:=.eq (.mul (4) (.add (.sub xv5 xv0) xv7)) (.mul (6) (.k 64))
def AfX:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7284744809) (.sub xv0 xv1)) (.mul (3000) xv1)) (.mul (-13145795054) xv2)) (.mul (2862786722) xv3)) (.mul (3876555665) (.sub xv4 xv5))) (.mul (-6739341987) xv6)) (.mul (-2124628569) (.sub xv7 xv5))) (.mul (169855725) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (230870481) xv11)) (.mul (52013241) xv12)) (.mul (200) xv10)) (.mul (19207723139) xv13)) (.mul (44860150) xv14)) (.mul (66241922) xv15)) (.mul (220116717) xv16)) xk0
def AfY:_R:=.le (.mul (-3) (.k 64)) xv16
def AfZ:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (767061116796159753166884978858762376192) (.sub xv0 xv1)) (.mul (767061116796159753166884978858762376192) xv1)) (.mul (-5074422012891973206351012654388183629824) xv2)) (.mul (-72493064473079804611273789548431530256) xv3)) (.mul (2609704070919066407786780116742523345168) (.sub xv4 xv5))) (.mul (-2537211006445986603175506327194091814912) xv6)) (.mul (-162183637296003175207287000156858833168) (.sub xv7 xv5))) (.mul (95779944919382529220560647667468680677) xv8)) (.mul (122376021681153161628974655829283225600) xv9)) (.mul (182165449416802277739130844820161601536) xv10)) (.mul (145431345038978479748049061434757942592) xv11)) (.mul (88192232681353571641913000534601265793) xv12)) (.mul (63894215461475948344550189988096403937) xv13)) xk0
def Af0:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (351421925962677513622203242999396598848) (.sub xv0 xv1)) (.mul (351421925962677513622203242999396598848) xv1)) (.mul (-504995637974850924960315395794441008448) xv2)) (.mul (85536851493377993244059939293229243468) xv3)) (.mul (228438679035900041090188639170128064692) (.sub xv4 xv5))) (.mul (-313975530529278034334248578463357308160) xv6)) (.mul (10051822236107772325841085279683152332) (.sub xv7 xv5))) (.mul (102336495606992044503218396440750646621) xv8)) (.mul (8443098114895627523117787107796363392) xv9)) (.mul (12297555949956674870628081222225137984) xv10)) (.mul (52998871417132332735975898406987618316) xv11)) (.mul (11823989496632938320438924557281956357) xv12)) (.mul (2692606615122327343354908413491186068) xv13)) (.mul (8833145236188722122662649734497936386) xv14)) xk0
def Af1:_R:=.le (.sub xv5 xv4) (.mul (2) xk7)
def Af2:_R:=.le (.mul (4) (.add (.sub xv0 xv5) xv1)) (.neg (.k 64))
def Af3:_R:=.le xk4 (.sub (.mul (2) xv5) xv1)
def Af4:_R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv1)) (.mul (5) (.k 64))
def Af5:_R:=.le (.add (.sub (.mul (4) xv5) (.mul (3) xv6)) xv0) (.sub (.mul (2) xv7) xv1)
def Af6:_R:=.le (.add xv6 xv5) xv8
def Af7:_R:=.le (.mul (2) (.add (.k 22) xk1)) (.sub xv4 xv8)
def Af8:_R:=.eq (.mul (4) (.add (.sub xv7 xv4) xv1)) (.mul (5) (.k 64))
def Af9:_R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv1))) (.add (.mul (3) (.sub xv2 xv4)) xv6)
def Aga:_R:=.le (.sub xv3 xv6) (.mul (2) (.k 21))
def Agb:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv7) (.mul (4) xv0)) (.k 34)) (.mul (31) xv4)) xv2) xv6) xv5
def Agc:_R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv0)) (.mul (6) (.k 64))
def Agd:_R:=.le xv0 (.k 52)
def Age:_R:=.ge (.mul (2) (.sub (.mul (3) xv7) (.mul (2) xv5))) (.add (.mul (3) (.sub xv6 xv1)) xv3)
def Agf:_R:=.eq (.mul (4) (.add (.sub xv0 xv7) xv4)) (.mul (6) (.k 64))
def Agg:_R:=.le xv1 (.k 99)
def Agh:_R:=.le (.add (.k 52) xk1) xv2
def Agi:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv2) (.mul (4) xv5)) xv6) xv0)) (.mul (4) xv1)) (.mul (10) xv7)) (.mul (48) xv3)) (.k 28)) xv8
def Agj:_R:=.eq xv5 (.sub (.add (.mul (2) xv4) xv6) xv9)
def Agk:_R:=.le xv8 (.k 30)
def Agl:_R:=.le (.sub xv9 xv0) (.mul (2) (.k 21))
def Agm:_R:=.eq (.mul (4) (.add (.sub xv2 xv9) xv5)) (.mul (6) (.k 64))
def Agn:_R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (6) (.k 64))
def Ago:_R:=.eq xv2 (.sub (.add (.mul (2) xv4) xv3) xv1)
def Agp:_R:=.le xv1 (.k 44)
def Agq:_R:=.le (.add (.k 53) xk1) xv0
def Agr:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (180480) (.sub xv0 xv1)) (.mul (90240) xv1)) (.mul (-137088) xv2)) (.mul (66416) xv3)) (.mul (47248) (.sub xv4 xv5))) (.mul (-113664) xv6)) (.mul (-23824) (.sub xv7 xv5))) (.mul (9187) xv8)) (.mul (11712) xv9)) (.mul (6650) xv10)) (.mul (3186) xv11)) (.mul (4851) xv12)) (.mul (929) xv13)) xk0
def Ags:_R:=.le (.k 64) xv10
def Agt:_R:=.le (.add (.k 57) xk1) xv5
def Agu:_R:=.le (.add xv1 xv0) xv6
def Agv:_R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.mul (3) (.k 64))
def Agw:_R:=.le xv1 (.sub (.add (.mul (2) xv2) xv3) (.mul (4) xv0))
def Agx:_R:=.le (.sub (.add (.add (.sub (.mul (2) xv2) xv1) xk1) xv4) xv5) xk0
def Agy:_R:=.le (.sub (.add (.add (.sub (.mul (2) xv0) xv1) xk1) xv2) xv3) xk0
def Agz:_R:=.le (.add xv4 xv5) xv2
def AgA:_R:=.le xv1 (.sub (.add (.mul (2) xv0) xv4) (.mul (4) xv5))
def AgB:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40238834918133632) (.sub xv0 xv1)) (.mul (36755116199082240) xv1)) (.mul (-52259985089446144) xv2)) (.mul (11699148438212280) xv3)) (.mul (24490552836044200) (.sub xv4 xv5))) (.mul (-36189701274256480) xv6)) (.mul (-8420269020854536) (.sub xv7 xv5))) (.mul (1461076413078462) xv8)) (.mul (536635443226304) xv9)) (.mul (781621189047008) xv10)) (.mul (1244574383026055) xv11)) (.mul (1334279334746954) xv12)) xk0
def AgC:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def AgD:_R:=.le (.mul (-3) (.k 64)) xv12
def AgE:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def AgF:_R:=.le xv13 (.add (.add (.mul (2) xv4) xv0) xk1)
def AgG:_R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv16
def AgH:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7284744809) (.sub xv0 xv1)) (.mul (3000) xv1)) (.mul (-13145795054) xv2)) (.mul (2862786722) xv3)) (.mul (3876555665) (.sub xv4 xv5))) (.mul (-6739341987) xv6)) (.mul (-2124628569) (.sub xv7 xv5))) (.mul (169855725) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (230870481) xv11)) (.mul (120) xv6)) (.mul (52013241) xv12)) (.mul (200) xv10)) (.mul (-1620938111) xv13)) (.mul (19207723139) xv14)) (.mul (44860150) xv15)) (.mul (66241922) xv16)) (.mul (220116717) xv17)) xk0
def AgI:_R:=.le (.neg (.k 64)) xv15
def AgJ:_R:=.le (.mul (-2) (.k 64)) xv16
def AgK:_R:=.eq xv13 (.k 64)
def AgL:_R:=.le (.mul (-6) (.k 64)) xv17
def AgM:_R:=.eq xv13 (.mul (2) (.k 64))
def AgN:_R:=.le (.mul (-2) (.k 64)) xv17
def AgO:_R:=.eq xv5 (.mul (3) (.k 64))
def AgP:_R:=.le (.sub xv4 xv0) (.mul (2) (.k 63))
def AgQ:_R:=.eq xv13 (.mul (3) (.k 64))
def AgR:_R:=.le (.neg (.k 64)) xv16
def AgS:_R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 258))
def AgT:_R:=.le (.mul (4) (.add (.k 258) xk1)) (.sub xv10 (.mul (2) xv5))
def AgU:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (767061116796159753166884978858762376192) (.sub xv0 xv1)) (.mul (767061116796159753166884978858762376192) xv1)) (.mul (-5074422012891973206351012654388183629824) xv2)) (.mul (-72493064473079804611273789548431530256) xv3)) (.mul (2609704070919066407786780116742523345168) (.sub xv4 xv5))) (.mul (-2537211006445986603175506327194091814912) xv6)) (.mul (-162183637296003175207287000156858833168) (.sub xv7 xv5))) (.mul (95779944919382529220560647667468680677) xv8)) (.mul (-15959112464788040669449856064092603247104) xv6)) (.mul (122376021681153161628974655829283225600) xv9)) (.mul (182165449416802277739130844820161601536) xv10)) (.mul (-1390179875820469027086367707110522337463) xv11)) (.mul (145431345038978479748049061434757942592) xv12)) (.mul (88192232681353571641913000534601265793) xv13)) (.mul (63894215461475948344550189988096403937) xv14)) xk0
def AgV:_R:=.le (.mul (4) (.sub (.sub (.add xv16 (.mul (2) xv11)) xv7) xv4)) xv15
def AgW:_R:=.le xv0 xk7
def AgX:_R:=.le xk1 xv1
def AgY:_R:=.le (.mul (4) (.add xk1 xk1)) (.sub xv0 (.mul (2) xv1))
def AgZ:_R:=.le xv0 xk2
def Ag0:_R:=.le (.add xv4 xv5) xv3
def Ag1:_R:=.eq xv0 (.sub xv2 xv1)
def Ag2:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 229))
def Ag3:_R:=.le (.k 512) xv3
def Ag4:_R:=.eq (.mul (4) (.add (.sub xv8 xv0) xv2)) (.mul (3) (.k 512))
def Ag5:_R:=.le (.mul (2) (.add (.k 229) xk1)) (.sub xv4 xv6)
def Ag6:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 230))
def Ag7:_R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv3)) xv4) (.sub (.mul (2) xv5) xv6)
def Ag8:_R:=.eq (.mul (4) (.add (.sub xv5 xv0) xv6)) (.mul (3) (.k 512))
def Ag9:_R:=.le (.sub xv3 xv4) (.mul (2) (.k 230))
def Aha:_R:=.eq (.mul (4) (.add (.sub xv5 xv3) xv0)) (.mul (3) (.k 512))
def Ahb:_R:=.le (.sub xv4 xv8) (.mul (2) (.k 179))
def Ahc:_R:=.eq (.mul (4) (.add (.sub xv7 xv4) xv1)) (.mul (5) (.k 512))
def Ahd:_R:=.eq xv1 (.sub (.add (.mul (2) xv2) xv0) xv3)
def Ahe:_R:=.le (.sub xv3 xv5) (.mul (2) (.k 179))
def Ahf:_R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv4))) (.add (.mul (3) (.sub xv0 xv1)) xv5)
def Ahg:_R:=.eq xv3 (.mul (2) (.k 512))
def Ahh:_R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv3))) (.add (.mul (3) (.sub xv2 xv0)) xv5)
def Ahi:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (351421925962677513622203242999396598848) (.sub xv0 xv1)) (.mul (351421925962677513622203242999396598848) xv1)) (.mul (-504995637974850924960315395794441008448) xv2)) (.mul (85536851493377993244059939293229243468) xv3)) (.mul (228438679035900041090188639170128064692) (.sub xv4 xv5))) (.mul (-313975530529278034334248578463357308160) xv6)) (.mul (10051822236107772325841085279683152332) (.sub xv7 xv5))) (.mul (102336495606992044503218396440750646621) xv8)) (.mul (552466031801285847750278302913168525184) xv6)) (.mul (8443098114895627523117787107796363392) xv9)) (.mul (12297555949956674870628081222225137984) xv10)) (.mul (-204026596065463531211889619968017545830) xv11)) (.mul (52998871417132332735975898406987618316) xv12)) (.mul (11823989496632938320438924557281956357) xv13)) (.mul (2692606615122327343354908413491186068) xv14)) (.mul (8833145236188722122662649734497936386) xv15)) xk0
def Ahj:_R:=.le xv4 (.k 70)
def Ahk:_R:=.le (.add (.k 70) xk1) xv4
def Ahl:_R:=.le (.sub xv3 xv0) (.mul (2) (.k 15))
def Ahm:_R:=.le (.add xv5 xv2) xk1
def Ahn:_R:=.le (.sub (.mul (4) xv4) (.mul (2) (.add xv3 xv5))) xv1
def Aho:_R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) xv16)) xv14
def Ahp:_R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) xv18)) xv15
def Ahq:_R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv1 xv2)
def Ahr:_R:=.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv5)) xv2)
def Ahs:_R:=.eq xv6 (.sub (.add (.mul (2) xv3) xv4) xv1)
def Aht:_R:=.le xv4 (.add xk1 (.sub xv4 xv7))
def Ahu:_R:=.le (.sub xv4 xv7) (.mul (2) xk1)
def Ahv:_R:=.le (.add xv5 xv0) xv2
def Ahw:_R:=.eq (.mul (4) (.add (.sub xv8 xv1) xv6)) (.mul (6) (.k 64))
def Ahx:_R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv13
def Ahy:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (180480) (.sub xv0 xv1)) (.mul (90240) xv1)) (.mul (-137088) xv2)) (.mul (66416) xv3)) (.mul (47248) (.sub xv4 xv5))) (.mul (-113664) xv6)) (.mul (-23824) (.sub xv7 xv5))) (.mul (9187) xv8)) (.mul (137088) xv6)) (.mul (11712) xv9)) (.mul (-41232) xv10)) (.mul (6650) xv11)) (.mul (3186) xv12)) (.mul (4851) xv13)) (.mul (929) xv14)) xk0
def Ahz:_R:=.le (.add (.mul (2) xv10) xv15) (.add xv7 xv4)
def AhA:_R:=.le (.sub xv10 (.k 64)) xv8
def AhB:_R:=.le (.mul (2) (.k 64)) xv10
def AhC:_R:=.le (.mul (4) (.sub (.sub (.add xv15 (.mul (2) xv10)) xv7) xv4)) xv16
def AhD:_R:=.le (.k 64) xv13
def AhE:_R:=.eq xv2 (.sub xv3 xv4)
def AhF:_R:=.le (.add (.sub (.mul (4) xv1) (.mul (3) xv0)) xv5) (.sub (.mul (2) xv2) xv4)
def AhG:_R:=.le xv6 (.mul (3) (.k 64))
def AhH:_R:=.le xv2 xk9
def AhI:_R:=.le (.sub (.mul (4) xv7) (.mul (2) (.add xv3 xv0))) xv6
def AhJ:_R:=.le (.sub xv4 xv6) (.mul (2) (.k 15))
def AhK:_R:=.eq xv10 (.k 64)
def AhL:_R:=.le xv3 (.mul (3) (.k 64))
def AhM:_R:=.le xv0 xk9
def AhN:_R:=.le (.add (.sub (.mul (4) xv5) (.mul (3) xv6)) xv4) (.sub (.mul (2) xv0) xv2)
def AhO:_R:=.le (.sub (.mul (4) xv7) (.mul (2) (.add xv1 xv6))) xv3
def AhP:_R:=.le (.mul (15) (.k 64)) xv14
def AhQ:_R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) xv16)) xv14
def AhR:_R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) xv15)) xv14
def AhS:_R:=.le xv15 (.sub (.mul (4) xv10) (.k 64))
def AhT:_R:=.eq xv10 (.mul (3) (.k 64))
def AhU:_R:=.eq xv7 (.sub (.add (.mul (2) xv10) xv15) xv4)
def AhV:_R:=.le (.sub xv0 xv1) (.mul (2) (.k 28))
def AhW:_R:=.le (.add (.k 57) xk1) xv0
def AhX:_R:=.le (.add xv6 xv0) xv1
def AhY:_R:=.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv6)) xv1)
def AhZ:_R:=.eq (.mul (4) (.add (.sub xv7 xv5) xv2)) (.mul (6) (.k 64))
def Ah0:_R:=.le (.sub xv1 xv2) (.mul (2) (.k 21))
def Ah1:_R:=.le (.add xv4 (.mul (3) xv5)) xv6
def Ah2:_R:=.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv0))) (.add (.mul (3) (.sub xv6 xv3)) xv2)
def Ah3:_R:=.le (.sub xv7 (.mul (2) xv5)) (.mul (4) xk0)
def Ah4:_R:=.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv4))) (.add (.mul (3) (.sub xv3 xv0)) xv2)
def Ah5:_R:=.eq xv6 (.sub (.add (.mul (2) xv1) xv2) xv0)
def Ah6:_R:=.le xv2 (.add xk1 (.sub xv2 xv7))
def Ah7:_R:=.le (.sub (.add (.add (.sub (.mul (2) xv0) xv6) xk1) xv4) xv2) xk0
def Ah8:_R:=.le (.sub xv2 xv7) (.mul (2) xk0)
def Ah9:_R:=.le (.sub xv2 xv6) xv2
def Aia:_R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv2 xv6)
def Aib:_R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv3 xv2)
def Aic:_R:=.le (.sub xv5 xv8) (.mul (2) xk1)
def Aid:_R:=.le xv5 (.add xk1 (.sub xv5 xv8))
def Aie:_R:=.eq xv1 (.sub (.add (.mul (2) xv6) xv3) xv0)
def Aif:_R:=.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv6))) (.add (.mul (3) (.sub xv3 xv4)) xv2)
def Aig:_R:=.le xv3 (.add xk1 (.sub xv3 xv7))
def Aih:_R:=.le (.sub xv3 xv7) (.mul (2) xk0)
def Aii:_R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv5 xv6)
def Aij:_R:=.le (.sub xv2 xv5) (.mul (2) xk1)
def Aik:_R:=.le (.add xv7 xv4) xv8
def Ail:_R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv3 xv8)
def Aim:_R:=.le xv2 (.add xk1 (.sub xv2 xv5))
def Ain:_R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv1))) (.add (.mul (3) (.sub xv2 xv7)) xv8)
def Aio:_R:=.eq (.mul (4) (.add (.sub xv6 xv3) xv0)) (.mul (6) (.k 64))
def Aip:_R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv0 xv4)
def Aiq:_R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv2 xv6)
def Air:_R:=.le xv0 (.k 44)
def Ais:_R:=.eq xv10 (.mul (2) (.k 64))
def Ait:_R:=.le (.mul (4) (.k 64)) xv10
def Aiu:_R:=.le (.sub (.mul (2) xv7) (.mul (2) xv0)) xv13
def Aiv:_R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def Aiw:_R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6)) (.mul (40) xv4)) (.mul (10) xv13)) xk2) (.mul (3) (.add (.add xv9 (.k 34)) (.mul (31) xv0)))
def Aix:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def Aiy:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def Aiz:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.add xv13 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv7))))
def AiA:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv13)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def AiB:_R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv13) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def AiC:_R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv13) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def AiD:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def AiE:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.sub (.add xv13 xk3) (.mul (4) xv7)))) (.mul (2) xv9)
def AiF:_R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv13)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def AiG:_R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv13) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def AiH:_R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv13) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def AiI:_R:=.le xv13 (.mul (2) xv4)
def AiJ:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.mul (3) xv4) (.mul (2) xv13)) xk3))) (.mul (2) xv9)
def AiK:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (10) (.add (.sub (.sub (.mul (7) xv13) (.mul (12) xv7)) (.mul (4) xv4)) xk3))) (.mul (2) xv9)
def AiL:_R:=.le (.add xv2 (.mul (3) xv5)) xv13
def AiM:_R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.sub (.mul (3) xv13) (.mul (5) xv7)) (.mul (2) xv4)) xk1))) (.mul (2) xv9)
def AiN:_R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0)) xv13) xv6) xv9
def AiO:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv13) xv6)) (.mul (4) xv10)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def AiP:_R:=.le (.mul (-6) (.k 64)) xv12
def AiQ:_R:=.le (.mul (0) (.k 64)) xv12
def AiR:_R:=.le (.sub xv3 xv4) (.mul (2) (.k 15))
def AiS:_R:=.le (.mul (4) (.add (.sub xv0 xv3) xv1)) (.mul (-2) (.k 64))
def AiT:_R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv12
def AiU:_R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40238834918133632) (.sub xv0 xv1)) (.mul (36755116199082240) xv1)) (.mul (-52259985089446144) xv2)) (.mul (11699148438212280) xv3)) (.mul (24490552836044200) (.sub xv4 xv5))) (.mul (-36189701274256480) xv6)) (.mul (-8420269020854536) (.sub xv7 xv5))) (.mul (1461076413078462) xv8)) (.mul (52259985089446144) xv6)) (.mul (536635443226304) xv9)) (.mul (781621189047008) xv10)) (.mul (-12983973540585944) xv11)) (.mul (1244574383026055) xv12)) (.mul (1334279334746954) xv13)) xk0
def AiV:_R:=.le (.add (.mul (2) xv11) xv14) (.add xv7 xv4)
def AiW:_R:=.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv11)) xv7) xv4)) xv15
def AiX:_R:=.le (.sub (.mul (4) xv11) (.mul (2) (.add xv4 xv0))) xv14
def AiY:_R:=.le xv14 (.k 64)
def AiZ:_R:=.le (.sub xv14 (.k 64)) xv12
def Ai0:_R:=.le xv14 (.mul (2) (.k 64))
def Ai1:_R:=.le xv14 (.mul (3) (.k 64))
def Ai2:_R:=.le (.mul (6) (.k 64)) xv13
def Ai3:_R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv15)) xv13
def Ai4:_R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv14)) xv13
def Ai5:_R:=.eq xv7 (.sub (.add (.mul (2) xv11) xv14) xv4)
def Ai6:_R:=.le (.add (.sub (.mul (4) xv5) (.mul (3) xv6)) xv7) (.sub (.mul (2) xv8) xv1)
def Ai7:_R:=.eq (.mul (4) (.add (.sub xv8 xv4) xv1)) (.mul (5) (.k 64))
def Ai8:_R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv11))) (.add (.mul (3) (.sub xv14 xv0)) xv6)
def Ai9:_R:=.le (.add xv5 xv7) xv6
def Aja:_R:=.le (.add xv5 xv7) xk1
def Ajb:_R:=.eq (.mul (4) (.add (.sub xv2 xv6) xv7)) (.mul (6) (.k 64))
def Ajc:_R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv2) (.mul (4) xv7)) xv8) xv0)) (.mul (4) xv1)) (.mul (10) xv9)) (.mul (48) xv4)) (.k 28)) xv10
def Ajd:_R:=.eq xv7 (.sub (.add (.mul (2) xv5) xv8) xv6)
def Aje:_R:=.eq xv6 (.sub (.add (.mul (2) xv7) xv4) xv8)
def Ajf:_R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv8 xv3)
def Ajg:_R:=.ge (.mul (2) (.sub (.mul (3) xv8) (.mul (2) xv7))) (.add (.mul (3) (.sub xv4 xv2)) xv3)
def Ajh:_R:=.eq (.mul (4) (.add (.sub xv1 xv8) xv6)) (.mul (6) (.k 64))
def Aji:_R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv14 xv15)
def Ajj:_R:=.le (.sub xv14 xv15) xv14
def Ajk:_R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv0 xv1)
def Ajl:_R:=.le xv2 (.k 44)
def Ajm:_R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv6))) (.add (.mul (3) (.sub xv0 xv3)) xv5)
def Ajn:_R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv2 xv5)
def Ajo:_R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv14 xv15)
def Ajp:_R:=.le (.add xv5 xv0) xv4
def Ajq:_R:=.le (.add (.k 44) xk1) xv3
def Ajr:_R:=.eq (.mul (4) (.add (.sub xv6 xv3) xv1)) (.mul (6) (.k 64))
def Ajs:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv14))) (.mul (2) xv9)
def Ajt:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv14))) (.mul (2) xv9)
def Aju:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def Ajv:_R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def Ajw:_R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv9
def Ajx:_R:=.le xv0 (.k 42)
def Ajy:_R:=.le xk0 (.sub (.add (.sub (.mul (2) xv0) xv6) xv4) xv2)
def Ajz:_R:=.le (.mul (0) (.k 64)) xv16
def AjA:_R:=.le (.mul (-6) (.k 64)) xv16
def AjB:_R:=.le xv2 (.sub xv0 (.mul (2) xv3))
def AjC:_R:=.le (.add (.neg xk1) xk1) xv2
def AjD:_R:=.le (.add (.add xv5 xv2) xv0) xk1
def AjE:_R:=.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (-2) (.k 64))
def AjF:_R:=.le (.sub xv1 xv4) (.mul (2) (.k 16))
def AjG:_R:=.le (.mul (2) (.add (.k 16) xk1)) (.sub xv4 xv6)
def AjH:_R:=.le (.sub xv13 (.k 64)) xv11
def AjI:_R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv17
def AjJ:_R:=.eq (.mul (4) (.add (.sub xv1 xv2) xv3)) (.mul (2) (.k 64))
def AjK:_R:=.le xv2 (.k 65)
def AjL:_R:=.le (.add (.k 65) xk1) xv4
def AjM:_R:=.le xv18 (.k 64)
def AjN:_R:=.le (.mul (-4) (.k 64)) xv17
def AjO:_R:=.le (.mul (4) (.sub (.sub (.add xv8 (.mul (2) xv13)) xv7) xv4)) xv18
def AjP:_R:=.le (.sub (.mul (4) xv13) (.mul (2) (.add xv4 xv0))) xv18
def AjQ:_R:=.le xv18 (.mul (2) (.k 64))
def AjR:_R:=.le (.mul (2) (.k 64)) xv15
def AjS:_R:=.le (.mul (1) (.k 64)) xv17
def AjT:_R:=.le xv18 (.mul (3) (.k 64))
def AjU:_R:=.le (.k 64) xv16
def AjV:_R:=.le (.mul (6) (.k 64)) xv17
def AjW:_R:=.le (.mul (4) (.k 64)) xv15
def AjX:_R:=.le (.mul (3) (.k 64)) xv16
def AjY:_R:=.le (.sub xv18 (.k 64)) xv15
def AjZ:_R:=.le (.sub xv18 (.mul (2) (.k 64))) xv16
def Aj0:_R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv18)) xv17
def Aj1:_R:=.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (2) (.k 64))
def Aj2:_R:=.le (.sub xv8 xv0) (.mul (2) (.k 31))
def Aj3:_R:=.eq (.mul (4) (.add (.sub xv3 xv6) xv4)) (.mul (2) (.k 64))
def Aj4:_R:=.le (.mul (2) (.add (.k 31) xk1)) (.sub xv6 xv5)
def Aj5:_R:=.le (.mul (-3) (.k 64)) xv17
def Aj6:_R:=.le xv7 (.k 77)
def Aj7:_R:=.le (.add (.k 77) xk1) xv7
def Aj8:_R:=.le (.mul (0) (.k 64)) xv17
def Aj9:_R:=.le xv7 (.k 257)
def Aka:_R:=.le (.add (.k 257) xk1) xv7
def Akb:_R:=.eq xv4 (.mul (3) (.k 64))
def Akc:_R:=.le (.sub xv6 xv0) (.mul (2) (.k 64))
private abbrev _I:=Int
def Akd:_I:=90240
def Ake:_I:=11712
def Akf:_I:=9187
def Akg:_I:=6650
def Akh:_I:=3186
def Aki:_I:=4851
def Akj:_I:=0x46bef0dff2f87
def Akk:_I:=0x4bd851dc75b4a
def Akl:_I:=0x530d75c975bbe
def Akm:_I:=0xc606c78bf1680
def Akn:_I:=0x27df361ae8b2ac43b5823ed138f9d80c
def Ako:_I:=0x6d690ee7eb58f0fb359032b7d67b0d40
def Akp:_I:=0x425934c81a85319a4bf3f84df9ea7281
def Akq:_I:=0x3011940a5b72ce89bea8b935a95669e1
def Akr:_I:=0x779da250ba1804cb2086bc73aaed8824
def Aks:_I:=0x1aafa712c44032a54e2275c911b5b60f
def Akt:_I:=0x613bb446827a9da4e56b507b3e59cbc
def Aku:_I:=0x13ef9b0d74595621dac11f689c7cec06
def Akv:_I:=0x8e537b0ec1566371a0b7c985b3c9205
def Akw:_I:=0x20693c1780d389e1a1ce702914c8994
def Akx:_I:=0x6a533af26c8720b48eb0a783429a402
def Aky:_I:=0xe6f7e05af5e5b7184369e9848868b017
def Akz:_I:=0x480e8be0d16617675b546dbf402f3de5
def AkA:_I:=0x4cfd4ac8fca1e7b2c1234dd6d822e55d
def AkB:_I:=0x5c10c3b3da12de2a4279cb0957a0c000
def AkC:_I:=0xd43cd29fd8e95
def AkD:_I:=0xe388f595611de
def AkE:_I:=0xf928615c6133a
def AkF:_I:=23424
def AkG:_I:=0x98855e0d641c0
def AkH:_I:=0xf408967bd360
def AkI:_I:=52013241
def AkJ:_I:=0x398a7a50684bcada698c1ee5d6c478000
def AkK:_I:=339711450
def AkL:_I:=38415446278
def AkM:_I:=89720300
def AkN:_I:=132483844
def AkO:_I:=440233434
def AkP:_I:=0x1483b2cb7c20ad2f1a0b09827837127c0
def AkQ:_I:=0xc70b9e584f8f94cee3dbe8e9edbf5783
def AkR:_I:=0x9034bc1f12586b9d3bfa2ba0fc033da3
def AkS:_I:=0x65a14e0593cadac453c77c7097ea880
def AkT:_I:=0x1bc144f5b272e09d44cb003ebfbfb3c0
def AkU:_I:=0x38c9e3482b1bff3bcd4eebc65f2d5280
def AkV:_I:=0x130e3ea10bb60904cfb567551c7bf980
def AkW:_I:=0x2521456a3d4380
def AkX:_I:=0x1fc26861be2f645d5a2e56e32f794a80
def AkY:_I:=8035141907594832
def AkZ:_I:=536635443226304
def Ak0:_I:=-5607964325684590
def Ak1:_I:=0x5b83386e6f440
def Ak2:_I:=461740962
def Ak3:_I:=14569483618
def Ak4:_I:=0xd82ba3a27432463611fd493dc08db9af
def Ak5:_I:=781621189047008
def Ak6:_I:=0x59b5ccc5c2a90644923d7a1bf9e21d40
def Ak7:_I:=30080
def Ak8:_I:=0x890bca153b1c160bb4dfb8796d3aa000
def Ak9:_I:=0x167dece27d733ae710e11cd273368000
def Ala:_I:=0x1cc53d283425e56d34c60f72eb623c000
def Alb:_I:=0x15d767a4ce94c5c29cc72eeca7e3508000
def Alc:_I:=0x7b842d75bfa2cbcb796ca89a98bd60000
def Ald:_I:=0x2230d4a8798bcb4e80bd0fd9730674240
def Ale:_I:=0xf057e433c93e08b0b94b9e0c4eb01165
def Alf:_I:=0xac9f6ef138e3608f3ca45cb1844d68000
def Alg:_I:=0x9406c51e6264adf16ee556a3fea9140
def Alh:_I:=-0x2fd8db7a2360d58c64afe2fd2b766193
def Ali:_I:=0x2530cafeabb1224d73abfc86e3a7a0200
def Alj:_I:=0x854a417f758a0
def Alk:_I:=0x14bbe07e88499f8037bc3d985e1943c85
def All:_I:=0x32d0a702c9e56d6229e3be384bf5440
def Alm:_I:=60160
def Aln:_I:=7253520718547824
def Alo:_I:=0x30f9bdaf149a0979ae3e235e3ff0ce000
def Alp:_I:=2091638546
def Alq:_I:=0x16848bb6416fe7504c8a624bc40ec3579
def Alr:_I:=137088
def Als:_I:=46848
def Alt:_I:=0x2ad3af26a278c6e3a885e9a5f22252000
def Alu:_I:=230870481
def Alv:_I:=10243196579
def Alw:_I:=0x61f37b5e293412f35c7c46bc7fe19c000
def Alx:_I:=113664
def Aly:_I:=0x4d4f1db1666250
def Alz:_I:=169855725
def AlA:_I:=1412215246
def AlB:_I:=0x124ff601bdb8a0b00bf18cbc4b21edf80
def AlC:_I:=8049531648394560
def AlD:_I:=19207723139
def AlE:_I:=44860150
def AlF:_I:=66241922
def AlG:_I:=220116717
def AlH:_I:=0x3cdcc5bd3569d6cc6deb6551a835a7ad2
def AlI:_I:=66816
def AlJ:_I:=203904
def AlK:_I:=43392
def AlL:_I:=0x477a80eabc47c0
def AlM:_I:=0x55a3c1c95dbaf0
def AlN:_I:=156039723
def AlO:_I:=509567175
def AlP:_I:=-1951525771
def AlQ:_I:=0x92ed390d3dce1c6d0aba6a1abfd26a000
def AlR:_I:=0x50756073dc82bb657b4f24b1b9f78c00
def AlS:_I:=53504
def AlT:_I:=0x1d693aa7e674680
def AlU:_I:=0xb9aa2df7394100
def AlV:_I:=1019134350
def AlW:_I:=0x19b235e3fb15442231e9f296c47afe000
def AlX:_I:=-0x8f8a926e6a2280a52e0fa8f7826324b9
def AlY:_I:=160512
def AlZ:_I:=104026482
def Al0:_I:=57623169417
def Al1:_I:=134580450
def Al2:_I:=198725766
def Al3:_I:=660350151
def Al4:_I:=179440600
def Al5:_I:=264967688
def Al6:_I:=76830892556
def Al7:_I:=880466868
def Al8:_I:=0x10d21665147fb12cdb6b86e53eda657c0
def Al9:_I:=0xf160215b9588323071ed6e152de6a400
def Ama:_I:=0x17bea9f41b024313478432eab95cef540
def Amb:_I:=0xc75c0e868b7d5d528b8b3a161ce1383c
def Amc:_I:=16768
def Amd:_I:=0x7215804db5eb60
def Ame:_I:=0x7a044b3de9b0
def Amf:_I:=341230145964552
def Amg:_I:=0xb1b857549cb8
def Amh:_I:=7284741809
def Ami:_I:=339711650
def Amj:_I:=4987415291
def Amk:_I:=679423300
def Aml:_I:=923481924
def Amm:_I:=679422900
def Amn:_I:=-0x1beb1688168ca44d43b44a8cbc17a49bc
def Amo:_I:=0x20de48190889e001e15f875dc1de8a4400
def Amp:_I:=0x9f3fc1b671a24329473c1264e7f75e400
def Amq:_I:=247296
def Amr:_I:=692611443
def Ams:_I:=1019134950
def Amt:_I:=208052964
def Amu:_I:=269160900
def Amv:_I:=397451532
def Amw:_I:=115246338834
def Amx:_I:=1320700302
def Amy:_I:=0x2e0861d9ed096f15213ce584abd06000
def Amz:_I:=-0x53c1439843a5ece7cb1cdfa63446edd34
def AmA:_I:=0x10fc76f9dfe44093013f94a38acae7b9200
def AmB:_I:=0x1d8faa7c2a8ef27f545df976516f268000
def AmC:_I:=0x5f4739253a8e2d180e8b04a98e6bdf80
def AmD:_I:=0x180f275ecef29867dc5b0853238ae7ad1
def AmE:_I:=0xa0eac0e7b90576caf69e496373ef1800
def AmF:_I:=0x36efe2053929e21023d4a634e165c9e80
def AmG:_I:=23824
def AmH:_I:=117120
def AmI:_I:=-0x3bc53dd4a2f04a
def AmJ:_I:=520132410
def AmK:_I:=1385222886
def AmL:_I:=2038269900
def AmM:_I:=312079446
def AmN:_I:=-20486393158
def AmO:_I:=0x914210972c94aed078ec5f0bc01e94000
def AmP:_I:=-0x8b9770a870bf3582528574bfac76370ac
def AmQ:_I:=0x8a19258dc71c4d3f63b6b08e03712000
def AmR:_I:=0x365b1652cc7401d66a650ed822894bea00
def AmS:_I:=0x15136c2aa58018222f4d463bae468040
def AmT:_I:=0x1968538164f2b6b114f1df1c25faa20
def AmU:_I:=0x2c7a16749c6aff1382396ef9c82eda19
def AmV:_I:=0xa20e2c758421b168290830cd67eafe4
def AmW:_I:=0x213a026bc1ea3a386c97345904d0340a
def AmX:_I:=0x8ac658cc7c3e631257f70139bebe82c0
def AmY:_I:=0x256142b93a27817f7a2a1ae4256a3a8b4
def AmZ:_I:=0x856e435dd540fd3a86ac4ced588c8e4b
def Am0:_I:=0x1e62a85608c6514387b18926837c0fac
def Am1:_I:=0x63ae074345beaea945c59d0b0e709c1e
def Am2:_I:=0x409f9cbdfb31af47f80e26c79840430
def Am3:_I:=0x2501b14798992b7c5bb955a8ffaa450
def Am4:_I:=0x1e2c042b72b106460e3dadc2a5bcd4800
def Am5:_I:=107008
def Am6:_I:=5337574950663584
def Am7:_I:=7305382065392310
def Am8:_I:=6222871915130275
def Am9:_I:=6671396673734770
def Ana:_I:=0x3917d6863e7ca0
def Anb:_I:=0xf2c2047d77bda0
def Anc:_I:=0x2fb9f171aa4960
def Ane:_I:=1358846600
def Anf:_I:=4183277092
def Ang:_I:=448601500
def Anh:_I:=662419220
def Ani:_I:=192077231390
def Anj:_I:=1698557250
def Ank:_I:=2201167170
def Anl:_I:=2996088797
def Anm:_I:=20916385460
def Ann:_I:=0x4379c6a77859b0b532a3567759a38000
def Ano:_I:=0x7314f4a0d09795b4d3183dcbad88f0000
def Anp:_I:=0x114324b1b8e389a7ec76d611c06e24000
def Anq:_I:=0x1a52f734e3077e5e59647165b3ee747076
def Anr:_I:=0x119f1e6fc0f165fa83416a4f0cc4cb6c00
def Ans:_I:=0x3bd45fa163081397a9e437f504932d9600
def Ant:_I:=0x19700f49d5198270435ff0db054f980000
def Anu:_I:=0x125d66c9b26476992f638048351ae57ad2
def Anv:_I:=0x2088b09129f50c128809b8b57129306c00
def Anw:_I:=0xaaefc3718af4c3b2ae110a78132ca40
def Anx:_I:=0x3f3a447ff08048668de7d2b30ad380c0
def Any:_I:=0x21a42cca28ff6259b6d70dca7db4caf80
def Anz:_I:=0xb36b998b85520c89247af437f3c43a80
def AnA:_I:=0x2e421d997ebf765b72a7ab133f94d640
def AnB:_I:=0x420f7093f3cdcf952b04a9606d1dfc61
def AnC:_I:=-16604
def AnD:_I:=0x5a8b2cac68cb40
def AnE:_I:=0xab478392bb75e0
def AnF:_I:=0x9a9e3b62ccc4a0
def AnG:_I:=0x338a13cb9996e0
def AnH:_I:=72535207185478240
def AnI:_I:=0xc80cd85bb70c20
def AnJ:_I:=0x3226a31cf05d70
def AnK:_I:=46907000712
def AnL:_I:=3397116500
def AnM:_I:=4569790873
def AnN:_I:=0xaf4c2b302d8a000a0752d1f409f836c00
def AnO:_I:=0x174188c3186179f0526c280b0ef4f0646d
def AnP:_I:=0x87062b7fc7a97fd32bd05875299714000
def AnQ:_I:=0x638581cc6136bdca66337330b912d910
def AnR:_I:=0x3a3e69b77c3764b1a21327cc6a5e2c000
def AnS:_I:=0x168ec1c22f67057e38502cca63a5fb680
def AnT:_I:=0x3f84d0c37c5ec8bab45cadc65ef29500
def AnU:_I:=0x784eb40ba77ac7f681ab998cbe1fe780
def AnV:_I:=0x1a6a2e8b08d6bf04778a9284a81916002
def AnW:_I:=114864
def AnX:_I:=0x26072ac491f920
def AnY:_I:=0x4aef28a4a19a0
def AnZ:_I:=0x7eac2a35c64b20
def An0:_I:=0x258268913252460
def An1:_I:=0x19e802dfff2d2e0
def An2:_I:=0x2d9b967a7e30240
def An3:_I:=0x29a73477d4bb20
def An4:_I:=0x471accbeae5956
def An5:_I:=9668261301912640
def An6:_I:=0x72a2801835a920
def An7:_I:=0x22cfe89e5abc300
def An8:_I:=0x7afeecdbeb61a0
def An9:_I:=16866810136
def Aoa:_I:=2824430492
def Aob:_I:=29138967236
def Aoc:_I:=6274915638
def Aod:_I:=67393418670
def Aoe:_I:=49393902734
def Aof:_I:=23453515356
def Aog:_I:=0x165e5b321d857924072c75999696978000
def Aoh:_I:=0x170430ecf684b78a909e72c255e83000
def Aoi:_I:=0x807b0d73e76a54aaf991bcf1d666f6000
def Aoj:_I:=0x66927df96ca361eb82372f8c59135c6c0
def Aok:_I:=0x3e33a17b98dcde80a734b8c91a4bcb58f
def Aol:_I:=0x2d107ac9b5bba1a122be2da24ec10342f
def Aom:_I:=0x774c910b481d30c026427333232328000
def Aon:_I:=0x53c1439843a5ece7cb1cdfa63446edd34
def Aoo:_I:=0x38b053b04ab289ba787a59ffa779e09bc
def Aop:_I:=0x15bb45a581ad9cb6b505ad354be74f080
def Aoq:_I:=0x3461f8048c947b13bbc198ab35df1080
def Aor:_I:=0x8502ddcc59f4234f0c24891ad11d3880
def Aos:_I:=0x848aebee477aa52c222cf1d8ea154a40
def Aot:_I:=0x23f73cced0f9224caa96f0232f5494100
def Aou:_I:=0x2fc8f13cb531f99819439d33ed8bfda40
def Aov:_I:=0x3780c1006969c2fd7f9d89432ec98e180
def Aow:_I:=0x32495c4869d1b51f6d1176ef143ab7800
def Aox:_I:=0x17da9e81425a7e2be31362cb9aea1f90
def Aoy:_I:=0x6086b2925f28a71a3f09489be7ee8a72
def Aoz:_I:=0xde266d29c3e60
def AoA:_I:=0x425301d1f3c8e9
def AoB:_I:=0x301207da5093aa
def AoC:_I:=80351419075948320
def AoD:_I:=0xfc64871d150d40
def AoE:_I:=0x47727a93a6fd00
def AoF:_I:=0x29fb116ac0c01a0
def AoG:_I:=0x1c8a01b8df8608e
def AoH:_I:=0xd18b0e2bf0d580
def AoI:_I:=8366554184
def AoJ:_I:=5648860984
def AoK:_I:=1560397230
def AoL:_I:=2308704810
def AoM:_I:=26957367948
def AoN:_I:=20486393158
def AoO:_I:=0x1fd98d247d2073d50e3f36e0fb3179400
def AoP:_I:=0x7b842d75bfa2cbcb796ca89a98bd6000
def AoQ:_I:=0x12a3f6a9c3448f9e05fa61fffd7d7e4000
def AoR:_I:=0x6aa5bbcbe18c5f9e2cc3d2fcc2548000
def AoS:_I:=0xe629e941a12f2b69a6307b975b11e000
def AoT:_I:=0x438da322c44fb5f0e59f26e34c2c4a06b
def AoU:_I:=0xa31142f8655c05833f2f2c88679be3be00
def AoV:_I:=0x3262e5354c5b2a44f5e93fbd500c35400
def AoW:_I:=0x2411298ef4a60ee061696c4870cbb1400
def AoX:_I:=0xcd9c4883e48ee107c494a18be549dc000
def AoY:_I:=0xcb429c0b2795b588a78ef8e12fd510
def AoZ:_I:=0x1a870ece672cf209e395f7a6c99524b80
def Ao0:_I:=0xf7585592a038596bea64f5197c051180
def Ao1:_I:=0x473bfddc5106c939d68c98c02c16cdfc0
def Ao2:_I:=0x482d761c6cd7c937951118f96aa0b7073
def Ao3:_I:=0xf9a81323f62f88b5c2acd31496939c0
def Ao4:_I:=0x1bbcd003597765fdc7efd71bffa7abec0
def Ao5:_I:=0xe582672195bc1825877d22063cd27f1b
def Ao6:_I:=0x1c991e82832f309bcbc8ded95a50be100
def Ao7:_I:=0x1add80ded38ec324d4fb300bee8ea4dc0
def Ao8:_I:=0x6c6abeb55709f34e1dbddbe8f26261c0
def Ao9:_I:=0x5211cf0286543aff5dd858f631e7d00c0
def Apa:_I:=0x3d4904b39941b1c8edf27ea596bc28e00
def Apb:_I:=0x562310f046a8b0c1345aebfe42a026cc0
def Apc:_I:=0xa92ebb200c2d18aeedb74f0f24b9e5100
def Apd:_I:=0xe46d7070e45cad38c325bce486b2cdc0
def Ape:_I:=5366354432263040
def Apf:_I:=67079430403288
def Apg:_I:=804953164839456
def Aph:_I:=0x4ddc9e6cde6022
def Api:_I:=0x8a2ab9fffb9ba0
def Apj:_I:=0xb611835e19ce38
def Apk:_I:=-0xf2c2047d77bda0
def Apl:_I:=0x324de8a2a5b95a
def Apm:_I:=0xafdc211b1417a
def Apn:_I:=0x7e5263ddd8a488
def Apo:_I:=13095625042
def App:_I:=1345804500
def Apq:_I:=1987257660
def Apr:_I:=140721002136
def Aps:_I:=576231694170
def Apt:_I:=10191349500
def Apu:_I:=5095671750
def Apv:_I:=6603501510
def Apw:_I:=-9263111596
def Apx:_I:=43708450854
def Apy:_I:=1951525771
def Apz:_I:=0x49442f315b13c1ab05058dae7752c8000
def ApA:_I:=0xa3fbb410414c7ea5732b6c5eebfef6200
def ApB:_I:=0x2b27dbbc4e38d823cf29172c61135a000
def ApC:_I:=0xb8218767b425bc5484f39612af41800
def ApD:_I:=0x564fb7789c71b0479e522e58c226b4000
def ApE:_I:=0x11fb46392097af6440fbc9a7d31d658000
def ApF:_I:=0x170430ecf684b78a909e72c255e830000
def ApG:_I:=0x18c222c9c52bf63504c05f8f22e205e00
def ApH:_I:=0x5ef372599408923167cb1eab5a7525e00
def ApI:_I:=0xd6226bc12c5be2724a9d903dbaab9a000
def ApJ:_I:=0x533b677c537721dfc4d906eab25776c00
def ApK:_I:=0xee70625264a91d016383c09c46a213c6
def ApL:_I:=0x18e16073184daf72998cdccc2e44b644
def ApM:_I:=0x747cd36ef86ec96344264f98d4bc58000
def ApN:_I:=0xa79bf862ae5d5a83a4abf3040d4014749
def ApO:_I:=0x4204d7db73cfab85720f2ccc38d3a4f54
def ApP:_I:=0x108135f6dcf3eae15c83cb330e34e93d50
def ApQ:_I:=0x575d9e933a53170a731cbbb29f8d42000
def ApR:_I:=0x7a036eaedea9f8b1771490032c495910
def ApS:_I:=0x2f13491bdced15403622a9de953d866a00
def ApT:_I:=0x5aa194e9183d213c830ea6820e4decf00
def ApU:_I:=-0x16848bb6416fe7504c8a624bc40ec3579
def ApV:_I:=-0xd82ba3a27432463611fd493dc08db9af
def ApW:_I:=-0x480e8be0d16617675b546dbf402f3de5
def ApX:_I:=0x2277a8e6d6b8cb213a218d5f957377580
def ApY:_I:=0x9d25e80da5bd713b3344ca01a19d3180
def ApZ:_I:=0x73e6c8c808f343ce701e467194d1a580
def Ap0:_I:=0x98111c6d65aa2c53dbd9f06fed993200
def Ap1:_I:=0x45163d22f443ef8e30aa3853f37c5740
def Ap2:_I:=0x933a69f8ec85edf21de2a18cbd34f180
def Ap3:_I:=0x9871f5085db048267dab3aa8e3dfcc0
def Ap4:_I:=0xf9616025567acf1271c074d44840308
def Ap5:_I:=0x3909850a463fc96ae338ddce944b795c0
def Ap6:_I:=0x1298657f55d89126b9d5fe4371d3d0100
def Ap7:_I:=0x7db47c1767912ae29a0c452e7332cf3
def Ap8:_I:=0x12b2ce799ed636139044dd144153d4b00
def Ap9:_I:=-0x13de67a51a0653ef38dd2e6ac4609bf9
def Aqa:_I:=0x2d99f1858ea827a70aa988551afb8d4ce
def Aqb:_I:=0x4f3e8ba11a843d0d669fb78df84b42006
def Aqc:_I:=0x1be4983f00c4d9ba16c0fd652abdb8180
def Aqd:_I:=-0x4f799e9468194fbce374b9ab11826fe4
def Aqe:_I:=0x27df1f10b690bd6db8d89346c9306d100
def Aqf:_I:=0x17d1ce494ea38b4603a2c12a639af7e00
def Aqg:_I:=0x67d68b1ef5ad7e63f66cbce9a890b6200
def Aqh:_I:=0x3e88c06d2a73c89361eefed8902cdff1b
def Aqi:_I:=0x5f0dcc259faa547fda2f59ea8fb1c5dc0
def Aqj:_I:=0x2fd461ed5eda7e8a51cb76b0ca50b0f40
def Aqk:_I:=0x38e37d08b060e0
def Aql:_I:=0xe4c80d14162a0
def Aqm:_I:=0x6413828d3f0d00
def Aqn:_I:=76457315673989568
def Aqo:_I:=0x80ac842fc1d240
def Aqp:_I:=0xd66f82c034d740
def Aqq:_I:=0x3de21e5bbb7080
def Aqr:_I:=0x2fc9f4730e93618
def Aqs:_I:=0x5823c91aaaf900
def Aqt:_I:=0x74764ad7eddf60
def Aqu:_I:=0x36d138bacd9680
def Aqv:_I:=97708617187513784
def Aqw:_I:=0xfedfc265a31208
def Aqx:_I:=0x28f0038e11861a
def Aqy:_I:=0xe34366aa4b12e
def Aqz:_I:=0x240d85e3bc6ebf8
def AqA:_I:=5141389603496792
def AqB:_I:=0x7961023ebbded0
def AqC:_I:=0x4d963568c2820
def AqD:_I:=0x3dc6c910889640
def AqE:_I:=0x585e3f7725b58a
def AqF:_I:=14569480618
def AqG:_I:=706107623
def AqH:_I:=9974821582
def AqI:_I:=9512902416
def AqJ:_I:=1816447819
def AqK:_I:=4987412291
def AqL:_I:=6286024544
def AqM:_I:=180420960
def AqN:_I:=11535227812
def AqO:_I:=2770445772
def AqP:_I:=538321800
def AqQ:_I:=794903064
def AqR:_I:=230492677668
def AqS:_I:=2641400604
def AqT:_I:=40972786316
def AqU:_I:=24763405206
def AqV:_I:=81085588028
def AqW:_I:=13478683734
def AqX:_I:=154843228996
def AqY:_I:=41911487248
def AqZ:_I:=100844681188
def Aq0:_I:=23023519054
def Aq1:_I:=14122152460
def Aq2:_I:=47337027014
def Aq3:_I:=-61459179474
def Aq4:_I:=13709372619
def Aq5:_I:=-461740962
def Aq6:_I:=-0x38b053b04ab289ba787a59ffa779e09bc
def Aq7:_I:=0x2242f2854ec70582ed37ee1e5b4ea800
def Aq8:_I:=0x2d2179f1db4268173ccd64702f2ec59c00
def Aq9:_I:=0x5a8753e313f74b52f17c63c037c0ec000
def Ara:_I:=0xb94644309f7431b13622fce7e51c10000
def Arb:_I:=0x18092baf7a8a32ff708b42c7e22258d200
def Arc:_I:=0x1a7d834817fdd87936d3027031b1475c00
def Ard:_I:=0xc1bcaecb3e507365f1ef2401e09e6a400
def Are:_I:=0x7096ba8f472f84917eb3eb7ad449d0b5d
def Arf:_I:=0xaaf4274a5fbaf88883b14f3f3f2044b40
def Arg:_I:=0x67ab6278a9701d8116ad33f9d67e52e99
def Arh:_I:=0x4b1b77502ee362b739e7a163d897056f9
def Ari:_I:=0x15a9ff20fe7b069626e2bef8e8532d8a1
def Arj:_I:=0x1203a2f8345985d9d6d51b6fd00bcf794
def Ark:_I:=0x1b5a43b9fad63c3ecd640cadf59ec3500
def Arl:_I:=0x10964d3206a14c6692fcfe137e7a9ca04
def Arm:_I:=0xc04650296dcb3a26faa2e4d6a559a784
def Arn:_I:=0x9b5dba9a3cc33fa087abdf7b93eed9400
def Aro:_I:=0x5f8ca76d77615b7f2abda4a2f1946bc00
def Arp:_I:=0xee992216903a61804c84e666464650000
def Arq:_I:=0xe8f9a6ddf0dd92c6884c9f31a978b0000
def Arr:_I:=0x120894c77a53077030b4b6243865d8a00
def Ars:_I:=-0x15d767a4ce94c5c29cc72eeca7e3508000
def Art:_I:=0x20fcd992abab807887f044da60fc74000
def Aru:_I:=0x418636ee6bbe5147d6558cc5f7a9f18000
def Arv:_I:=0xd32e01ed438170e67ea94b1b233d8500
def Arw:_I:=0x1a30fc02464a3d89dde0cc559aef8840
def Arx:_I:=0x281e626124236b41af8ef8a5da351440
def Ary:_I:=0x7f8e419f78612d333ddc0bd9ebec4000
def Arz:_I:=0x71d1dfbc1d2704fd3411623b41fa6400
def ArA:_I:=0x9b4f86952ad40dd082a70c18ababf3c0
def ArB:_I:=0xe9e27a9bfdb2c66e1c4971197c7a8c80
def ArC:_I:=-0x2f4b757ce3f76245c2d7267c8ecf8a93
def ArD:_I:=0x26ec68a25b518fc46a79ab544f69b9540
def ArE:_I:=0x19da0aa69556d8e20480e690e98b6af
def ArF:_I:=0x23acc83deb077e51a3532039e9a1ecb5
def ArG:_I:=-0x2530cafeabb1224d73abfc86e3a7a0200
def ArH:_I:=0x38119ffb99a9a3eadb666c517c2d52480
def ArI:_I:=0xe7b4081aa99815c20c1dd4d634dd2e40
def ArJ:_I:=0x2dee59aecb095b8ca26668d7379a4b40
def ArK:_I:=0x6c14ec5b5555fa4b6d22ac44962f4d40
def ArL:_I:=0x2d692b78d9354ac92bd5023f00e46d26
def ArM:_I:=0x8ddc8246ad4f6dc626e8e20e57731e80
def ArN:_I:=0x1f941f50236c9ce9954e4b97d73e7837
def ArO:_I:=0x318b946ef6da5bafe0437f0851d67d48c
def ArP:_I:=0x123b31cd3876fd8eeb041f171bb0d634
def ArQ:_I:=0x113ffe191b38fcc6e3016d7c4f1f1fc5b8
def ArR:_I:=-0x18d6018e6087e8eb07147a057578c2f74
def ArS:_I:=0x820b68f3ca98beff8fbb9c0a207c3e78
def ArT:_I:=0xa834dff2ccfcebc0923344f47487f6d80
def ArU:_I:=0x4b6e0a6c9eba8faf239a32669e5813400
def ArV:_I:=0x5b0036dd3bc7316ad2e36f0cc097c3980
def ArW:_I:=0x5b27f9021a52f3ca97149b738a742f04
def ArX:_I:=-0xeed1cb93a4b0adbd3c9aada110cf0439
def ArY:_I:=0x2394550bacd84e3a055d8f2d9ce761c40
def ArZ:_I:=0x6bb5cf6fb0af4e789029fb0f51c34889
def Ar0:_I:=0x9cfe69f551fc9086df248bc92dd28dd
def Ar1:_I:=0x94369727068c1b726c2559d560f1c700
def Ar2:_I:=0x9c4a8abec5f2515b6b271eae53f9cf60
def Ar3:_I:=0x17fdeadfd7790b3f0bc167d53173c7d00
def Ar4:_I:=0x13d64bf9a778f665ad63d12a1e19d9cf9
def Ar5:_I:=-0x77366dde9c25f79b552f16809a43a7d6
def Ar6:_I:=0xa811e95567896457020e2f17085592e2
def Ar7:_I:=0x2e5a21e6c59c426c567c4f99455131146
def Ar8:_I:=0x1b44053e11c3a90d9966756f1401518ff
def Ar9:_I:=0x19deb722cd6b80d7515465b3dc98c276b
def Asa:_I:=0x42ba5925dbcc40
def Asb:_I:=92556378970778688
def Asc:_I:=0xc4220dec52db0
def Asd:_I:=5351964691463312
def Ase:_I:=0x5f535ac85e9180
def Asf:_I:=0x3e2684877421c0
def Asg:_I:=5380744173062768
def Ash:_I:=0x437aefb3afa8a6
def Asi:_I:=0xa0e58221b42480
def Asj:_I:=0x1731af268962a10
def Ask:_I:=0x241971bd2fd560
def Asl:_I:=0x397b23b5f569db
def Asm:_I:=0x3d9fc2831fa2c2
def Asn:_I:=-72903536233899670
def Aso:_I:=0x2fa9ad642f48c0
def Asp:_I:=86338444798368
def Asq:_I:=0x665d6cdc72e240
def Asr:_I:=6039354567255712
def Ass:_I:=7405310995001344
def Ast:_I:=0x8ebb984f9c3790
def Asu:_I:=-5561300374099694
def Asv:_I:=0x49104433df8d6
def Asw:_I:=0x1bacedcd92ec9c0
def Asx:_I:=0x5e5b4f065818c0
def Asy:_I:=0x89f03c858ef7a0
def Asz:_I:=0x4668c68e0a78ba
def AsA:_I:=0x8878e444e5b86
def AsB:_I:=0xd16abd704b3f60
def AsC:_I:=0x2dd1e044b2a2a0
def AsD:_I:=0x7ad00aaa34924e
def AsE:_I:=0x6d80ba8232dfa0
def AsF:_I:=-0xf928615c6133a
def AsG:_I:=-27072110016
def AsH:_I:=228600838764
def AsI:_I:=384154462780
def AsJ:_I:=0x253305a2666db2caa39c2166068716c00
def AsK:_I:=0xe73744ba2d2f629d550773abf1486000
def AsL:_I:=0x5c10c3b3da12de2a4279cb0957a0c0000
def AsM:_I:=0x10f95fba93be5e1f8d4752b40a742c4000
def AsN:_I:=0x1407cbb18ac9acae9748859d3e5b8ca200
def AsO:_I:=0x17a07356914e695c3de1478b9bc7d42200
def AsP:_I:=0x8a497e2c46373a83414179c82783f8200
def AsQ:_I:=0x8a3bae0f796e1e9c978f052984e71e00
def AsR:_I:=-0x907573388595ec0ab308a699a33f0fd34
def AsS:_I:=0x68e9f2772e0a3e098bdf6b79ad720a000
def AsT:_I:=0x9286ee07f9641a9cd28cc2811e95fac00
def AsU:_I:=0xf2d0be8107bffc8b9faf1bcdbbe088000
def AsV:_I:=0x1593edde271c6c11e7948b963089ad0000
def AsW:_I:=0x3552dde5f0c62fcf1661e97e612a4000
def AsX:_I:=0xb0d70b5bb068fb9a8fce9218f9e7a0000
def AsY:_I:=0xc964ac196d0945fc716a6c246fafa4000
def AsZ:_I:=0xe8d6a58095d5cae470def0d9e0bcaec00
def As0:_I:=0x28e05b6a5f8f538cc1e1c80bffe4d4ae00
def As1:_I:=0x3dc216badfd165e5bcb6544d4c5eb0000
def As2:_I:=-0x1a2c651f9523da086f7905e3f0562a5204
def As3:_I:=0xa0e98c9c13770d536cefca3a944718c00
def As4:_I:=0x75c1b0dfc53e352f9dc6b30e3333bec00
def As5:_I:=0x7ac423b4af2173e9680b42394ce814000
def As6:_I:=0x9a6538d32f8b7ebe57c7d2c13eecb8000
def As7:_I:=0x6882bbd0f5f8867a6db6fbfdf73979c00
def As8:_I:=0x278f341747b41b762890553e03a7128000
def As9:_I:=0x5a52d1d70b6b9f7fce57de3c8aa6ea200
def Ata:_I:=0x93dd4c2773b76a5a37e3fd22616b62200
def Atb:_I:=0x1bb7560d96447eaa5ffb82190dfbae000
def Atc:_I:=-0x2b9f5334a33bc0b8b9c9b47be5e4f1335c
def Atd:_I:=0x54dedea4e2b7d69dc2649d843444dd4000
def Ate:_I:=0xddbab06cb223f552ffdc10c86fdd7000
def Atf:_I:=0xcaa8e9684cef21d2b0dd74a9e484de141
def Atg:_I:=0x18171285bb63efe00ecb536d58334e2000
def Ath:_I:=0x133b779ec45ea25c286a58ea50b3a15440
def Ati:_I:=0xba9ae472ca969b81f59e2a5b4ee3620ad
def Atj:_I:=0x8731705d2132e4e3683a88e6ec4309c8d
def Atk:_I:=0x39cdd12e8b4bd8a75541dceafc521800
def Atl:_I:=0x606d1fce764fc2f3761abd36aa30a0800
def Atm:_I:=0x2072eff2a59aa66ae5079cc2e48ac5800
def Atn:_I:=0x195ae13be5b1323c703a402817c752800
def Ato:_I:=0xe51c8dc9152ef435f7598382c4db6000
def Atp:_I:=0x4f9fe6f2d1190f4056929ad2df0e1f800
def Atq:_I:=0x86e0021002fdb74b7956253523186f400
def Atr:_I:=0x9531caec9450a68ed8cbbd6d4f6625400
def Ats:_I:=0xcd91af1fd8aa21118f4f94b623d7f000
def Att:_I:=0x79988c0b615c477e6a1e7932bc4fb8727
def Atu:_I:=0xb8a149275d2616a7ea63559639efa65c0
def Atv:_I:=0x6ff68911acc0c3b4602bb30395bba139b
def Atw:_I:=0x511da9d17a51bc8871bcb88a8dc1d2abb
def Atx:_I:=0x15a31cbf809b0f469bbb3c96d950275f
def Aty:_I:=0x348ec2804931a37f9718ade0f3d3282a00
def Atz:_I:=0x1a9c9380f9a4d0957ccf84077c518b8400
def AtA:_I:=0x475949e534afc2dd8b286f3aa97eba8400
def AtB:_I:=0xb6965137a03d846549c22ff4f8a0f7076
def AtC:_I:=0x7738312932548e80b1c1e04e235109e3
def AtD:_I:=0x189da5863645611f963659983134ac73fa
def AtE:_I:=0xd87de8e8df6b5e3ca830b79fedde8d943a
def AtF:_I:=0x165fa1303ee20347fe747ec7e693b961d0
def AtG:_I:=0x53557da987ef5062a7f40f71267f9e6034
def AtH:_I:=0xee70625264a91d016383c09c46a213c60
def AtI:_I:=0xfeb01952bb3dc4775fa256a0081099c9b
def AtJ:_I:=0xe009b59988339c2679a88ef9d76ecbacb
def AtK:_I:=0x2b46397f01361e8d3776792db2a04ebe
def AtL:_I:=0x2cb5126f72dfb57042a8b41d4d3e63b52
def AtM:_I:=0x14f45d11be1409e44f50ff29ea12a1b25
def AtN:_I:=0xa6dfb8a444c9f3a83a0f8f5624c88d400
def AtO:_I:=0x9827bf2ee248aa523857d90af158cc000
def AtP:_I:=0x3d8e41a29c73e927865f2c424d508664d2
def AtQ:_I:=0x9d86d91606a2ac0b8f54bf1485d09400
def AtR:_I:=0x1f33fdf6a4a9075dd48e65b7af6b1852e
def AtS:_I:=0x50b056ac7050894b700570aabf7378000
def AtT:_I:=0xaa7f1d65da91aa5573d747afba9809bc
def AtU:_I:=0x83d1b2c4046699f0212320445c4c1fd0c
def AtV:_I:=0x30282d5678fd23b0b38b4028e9b397f04
def AtW:_I:=0x54a3464a7b4e558e35e718b7d98adec00
def AtX:_I:=0x2f29c708bf6a887b1d338afb67b0bcea00
def AtY:_I:=0x8ca5a6b867064e8cf0089fa9c664b4000
def AtZ:_I:=0xdbcc8d94113b45010f10a90b65f858000
def At0:_I:=0x90fd2832a23f4b66ced9b53f380507076
def At1:_I:=0x7530c2d60c5a633a7cad587f68560c000
def At2:_I:=0x6e8667194e419d4099e11b4f9c30c40000
def At3:_I:=0x2056770a7d07c9a549c984d170703c01c00
def At4:_I:=0x2295dfd1a11abf91d1e8fe066ad3e8b1c00
def At5:_I:=0xb7c4e0df15fa1b4527cd729f3d668b8000
def At6:_I:=0x1828ebf894ca549aa31f474e7ff5ddb661a
def At7:_I:=0x32baa16b61c0ceaee0371399744cf39200
def At8:_I:=0xf4e0b46b67022f606736b0d73fb406000
def At9:_I:=-0x6edd58365911faa97fee086437eeb8000
def Aua:_I:=0x28e73e058cbc35fd3354eb28ddfc62cc
def Aub:_I:=-0x4015b3c2ee8c919fff001eb9d82d754400
def Auc:_I:=0x1ece7a7fddcf27fa58e083101bcec30400
def Aud:_I:=0x125da721a7b9c38da1574d4357fa4d4000
def Aue:_I:=0xdd18d873dafe53877c89b9127c9ec26400
def Auf:_I:=0x106f240c8444f000f0afc3aee0ef452200
def Aug:_I:=0x47f5d15fd2de1851f2d2f4ad26614aa200
def Auh:_I:=0x212852213113af2cfaf6bb64aedb6e0000
def Aui:_I:=0xad69738ba1e389f5ffc596c0f4f64800
def Auj:_I:=0x5dab1d0d7f5b3242fed548f8b477c7000
def Auk:_I:=0x95d29dce61a482c647cb2046f3859cce00
def Aul:_I:=0x1c82925a7cb1bb597272b71fc05e342000
def Aum:_I:=0x1a314bc5d1877777e38992632127a47076
def Aun:_I:=0x1f24b233d885458256ad7b8981dc114c00
def Auo:_I:=0x66c8d78fec551088c7a7ca5b11ebf800
def Aup:_I:=0x47fdee9c0b1ec1043edc962095d8fe000
def Auq:_I:=0xa4229477837b69f87f90a6e056c9e3c00
def Aur:_I:=0xa8f4f80a877f5e0557dffb6ebc7b4d000
def Aus:_I:=0x535c414b0f25d834698c429e7bf27dd34
def Aut:_I:=0xabcb6c4e4e2f8384aa7a6e05d9d0f2fe00
def Auu:_I:=0x18591eb1b4149e8ebe775487c8ae02200
def Auv:_I:=-0xd445b638033d49b62ec30c1681cada00
def Auw:_I:=-0x18a9d17e7c7878655734ce2fcb35dc99e6
def Aux:_I:=0x1ff7d58318fb4ff005b85d70f2fc81d34
def Auy:_I:=0x1728c88613ee863626c45f9cfca3820000
def Auz:_I:=0x6edd58365911faa97fee086437eeb8000
def AuA:_I:=-0x4059cc6194c5c4bc2a063067eff45c4c
def AuB:_I:=0x2e402d32d85bf32ab5a848a8880a1260
def AuC:_I:=0x852b6c58acf6195e6ed2ab8f6bba2820
def AuD:_I:=0xcf978361e70854178d3391c1a78931c0
def AuE:_I:=0x56eb3f25d49a2633b92a62e6e3b015c0
def AuF:_I:=0x242a53a55cb6e8856bbba9fe58c78c80
def AuG:_I:=0xc32343e70d68e2312766094ec5bd640
def AuH:_I:=0x51d15e2e98089a1a406f80a98ee15a80
def AuI:_I:=0x44432c356bac2d4268d8c41ccd9bb5c0
def AuJ:_I:=0x2fa39c929d47168c07458254c735efc0
def AuK:_I:=0x1572a09056fcd9022964b5ff2c466780
def AuL:_I:=0x13d9813d16dd9eba585cf64dfdabce900
def AuM:_I:=0x4854a74ab96dd10ad77753fcb18f1900
def AuN:_I:=0xcd9c958dcb9c4a13025bc08d8eb3c2c0
def AuO:_I:=0xef051fca9afb3307ec2cffdf09ee5040
def AuP:_I:=0x4a8c438bde80542674db13541f1440
def AuQ:_I:=0x785b27236c6a41c50eace9f18e9f3cc0
def AuR:_I:=0x19a09d9009f6dc74541506e081a44c60
def AuS:_I:=0x904e45179cc06705676dc0aa94cdaca0
def AuT:_I:=0xddb7b80296417cf7964fee38fa60c520
def AuU:_I:=0xaa5da9d88153fdb367ecc3531d87f780
def AuV:_I:=0x4d6972eaf98115f22ee22d8e65931880
def AuW:_I:=0x4ce5d9337154edca0f25c41fc6aaeb00
def AuX:_I:=0x30943a666264c773cd90d242bd424720
def AuY:_I:=0x629492da17fec68ddc2894a7e9cc9f0
def AuZ:_I:=0xac06c13b0ea64bc5c80e408a4c460c20
def Au0:_I:=0x48013068151959fe5742498b83d5fb60
def Au1:_I:=0x3e44112e83e1767f087c63e592404270
def Au2:_I:=0xf9d8beae182c8801a7b6d3756797a258
def Au3:_I:=0x10f33b54209f742c2330cb0cad442aa70
def Au4:_I:=0x91c4f3a7fd5368a67349b97f4277b4d8
def Au5:_I:=0x18ded215a29ee9a43f530b722d0e4240
def Au6:_I:=0xa1a1bca8f26fcf3aeb521f0cd54f2360
def Au7:_I:=0x11411b78eb497caf507eb2e639d9644b0
def Au8:_I:=0x1280d8a3cc4c95be2ddcaad47fd5228
def Au9:_I:=0x1afee93a60aa48c608f0377684abe6300
def Ava:_I:=0x1333de3935f6724d756233cfe269e4ac0
def Avb:_I:=0x7193c6905637fe779a9dd78cbe5aa500
def Avc:_I:=-0x26199972527d517e23e14d81e011722d
def Avd:_I:=0xb9087665fafdd96dca9eac4cfe53590
def Ave:_I:=0x7998f48ba6e2b896d5295e5fe44a2eb0
def Avf:_I:=0xec357cd3b06e0bc4f1c9dffe52f18d00
def Avg:_I:=0x761abe69d83705e278e4efff2978c680
def Avh:_I:=0x24e330d81ec267e7e39a36dde4d9af71
def Avi:_I:=0x2c4a0767b114a234ed55d9ffaf8d4a700
def Avj:_I:=0x3192433fe366cf9fa0f87789814238cc0
def Avk:_I:=0x82c9650a0f874fd30ac2d242ef6c54c0
def Avl:_I:=0x15ff6ddad1b89148dd91809e76c60f340
def Avm:_I:=0x279444ce71ccade05d29f1102e1ba2c0
def Avn:_I:=0x6ea992885c4737b7aacea499ae8d0e53
def Avo:_I:=0x12a89d5306223e2a0b619fd8abe40ef80
def Avp:_I:=0x349360894ae48b0fcb2af8e78032bf040
def Avq:_I:=0x1f809c5ca9a0cbcd8516d2017b029000
def Avr:_I:=0xefb8f7722dd242fab756df1d1d0bc000
def Avs:_I:=0x18cdedf7fd38fb435ea9ba91ebea8f180
def Avt:_I:=0x9c314c6f54de3356bdf70c6b9f22a840
def Avu:_I:=0xfb68f82ecf2255c534188a5ce6659e6
def Avv:_I:=0x99fa9591f943cf6582469badb045caba
def Avw:_I:=0x1791d744636b380a7ce24cf8b59986d9
def Avx:_I:=0xe63476e74770971dc959252df375984
def Avy:_I:=0xada326d19c26dc611ffa149209461a27
def Avz:_I:=0x4890956c8450f21e2150b91ecd1e844c0
def AvA:_I:=0x53c02e0b862b1be4c3da8d571ce091b40
def AvB:_I:=0x176558401d4067112c61d0041696ae640
def AvC:_I:=0x6f9260fc031366e85b03f594aaf6e0600
def AvD:_I:=0xc62e51bbdb696ebf810dfc214759f523
def AvE:_I:=0x1cca9cd917aacc8794fa7ba80efa6813
def AvF:_I:=0x138db4092370c9e66e5638965534ef335
def AvG:_I:=0x421859aa848914d4d6a09f6201ada110
def AvH:_I:=-0x78fe91969a9c5805cb744a190c709cc
def AvI:_I:=0x50d09514d693a00d7831fd839ea58b3b
def AvJ:_I:=0xcd591b42dc18d3fdaffe39ec5074ba9a
def AvK:_I:=0x1086166aa122453535a827d8806b68440
def AvL:_I:=0xdcb72be8e70bb3c474a2c82cd10f1bc0
def AvM:_I:=0x45aaa5b7b5e491914e80b99fb679af00
def AvN:_I:=0x4348ab4d68ad82b2424bca0110259c944
def AvO:_I:=0x81eb6e332a5136fda5eb935a8cbae30cf
def AvP:_I:=0xf02cdfa8e641c7cfbf3624119f636687
def AvQ:_I:=0x36b19567a964f8acc10c5d455312829c
def AvR:_I:=0xb36c737917240730b0ca1aad80644c36
def AvS:_I:=0xa9d74c96b253cfdbb63006083d032d94
def AvT:_I:=0x428edd2dacf2dee903a4b49a4aaf8e1b
def AvU:_I:=0x91885f8511b528727cd531e96d6cbaa4
def AvV:_I:=0x74adaf1d7c103f816ed7b2469bb60d84
def AvW:_I:=0x2243d27f1ff98c0a2ffbedfbccf6b5aa5
def AvX:_I:=0x3077b58e7c654375fa0a9d15b2303240
def AvY:_I:=0x1e962d3be631ebd24f9a4e1f12f37c2c0
def AvZ:_I:=0x1bca3c57513a4525744700d8022d55500
def Av0:_I:=0x1027e72f7ecc6bd1fe0389b1e61010c0
def Av1:_I:=0x1bd37558e89f497417db8d4c98be645b0
def Av2:_I:=0xc3061abdc4b5051480a5c1693d2d7440
def Av3:_I:=0x39f364640479a1e7380f2338ca68d2c0
def Av4:_I:=0xfa313ad0c53f922cfd1313604eb8d170
def Av5:_I:=0xdfa01482ea31dfd90d1c0ffd41d525e0
def Av6:_I:=0x1573cb1e4cb412086eccb1b3e9e1f3b40
def Av7:_I:=0x1a40901a2d4479c7627d2275170040980
def Av8:_I:=0x1bc27d6a9799c7ec443e4ef52f915ce09
def Av9:_I:=0xb7d384cf23d990b1360847531d127c80
def Awa:_I:=0x1ec6580b6c44643607c0a7f560b39571b
def Awb:_I:=0x8f8a926e6a2280a52e0fa8f7826324b9
def Awc:_I:=0xeed1cb93a4b0adbd3c9aada110cf0439
private abbrev _L:=List FQ.C
@[reducible] def Awd:_L:=[⟨[Ft,Gr],[1,1]⟩]
theorem Awe:FQ.allOk 1 Awd=true:=by decide +kernel
@[reducible] def Awf:_L:=[⟨[AC,CD,BI],[1,1,1]⟩,⟨[AgW,AgX,AgY],[1,2,1]⟩,⟨[AaW,P2,Uo],[1,2,1]⟩,⟨[NU,Fs,Pu],[1,1,1]⟩,⟨[AhV,P2,AhW],[1,1,1]⟩]
theorem Awg:FQ.allOk 2 Awf=true:=by decide +kernel
@[reducible] def Awh:_L:=[⟨[BI,AjB,BT,AjC,CD],[1,1,2,1,1]⟩]
theorem Awi:FQ.allOk 4 Awh=true:=by decide +kernel
@[reducible] def Awj:_L:=[⟨[Agn,Iz,Ago,Agp,Agq,M7],[1,4,-4,8,4,8]⟩,⟨[AjE,Bs,Hz,Kw,AjF],[1,-4,4,4,4]⟩,⟨[IH,AjJ,H3,A7,IF,AjK],[12,1,6,-6,2,10]⟩]
theorem Awk:FQ.allOk 5 Awj=true:=by decide +kernel
@[reducible] def Awl:_L:=[⟨[Mx,AfT,Ay,LN,AfU],[4,4,4,4,1]⟩,⟨[Mx,Aw,Ts,Af1,Af2],[4,4,4,4,1]⟩,⟨[AJ,El,Bs,Af3,M6,PR,Af4],[10,-6,-6,2,12,10,1]⟩,⟨[Fs,Agw,EF,Agx,A8],[-5,1,1,1,1]⟩,⟨[Agy,Agz,A8,AgA,Bs],[1,1,-5,1,1]⟩,⟨[AJ,Ao,Bg,Aw,Er,AgO,AgP],[5,3,3,3,1,-4,6]⟩,⟨[Wp,XG,AgZ,Ax,A8,Ag0,Ag1],[1,1,3,1,-1,1,-1]⟩,⟨[Dm,Ag9,Ab,M4,Eb,DL,Aha],[-6,10,-6,2,10,12,1]⟩,⟨[Fs,Ahd,DK,AO,Wq,Ahe,Ry],[-6,-6,2,10,12,10,1]⟩,⟨[An,BY,Av,Ahf,SI,AO,AbO],[3,3,3,1,-4,5,6]⟩,⟨[EE,Cf,Ahg,PS,Ahh,AO,Ao],[3,3,-4,6,1,5,3]⟩,⟨[An,AV,Av,LD,SI,AO,AbO],[3,3,3,1,-4,5,6]⟩,⟨[AJ,P3,Ab,Ahl,M7,Ahm,Ahn],[2,1,-2,2,4,2,1]⟩,⟨[BA,Aw,M7,Ao,Ah4,EE,KE],[1,3,4,3,1,2,6]⟩,⟨[Mx,AiR,Ay,LN,AiS],[4,4,4,4,1]⟩,⟨[BA,II,Ax,Ao,EE,LJ,KE],[1,4,3,3,2,1,6]⟩,⟨[Dt,Ajx,Ay,VE,Av,VF,Gb],[1,6,3,2,3,1,4]⟩,⟨[An,Fg,Tr,AaF,LO,BT,Px],[2,1,2,1,2,2,1]⟩,⟨[An,Ao,Dx,AjD,CS,AL,LO],[7,1,1,3,1,2,3]⟩,⟨[An,AV,BX,CQ,Akb,C4,Adi],[3,2,1,1,-4,3,6]⟩]
theorem Awm:FQ.allOk 6 Awl=true:=by decide +kernel
@[reducible] def Awn:_L:=[⟨[Bc,KA,Agt,Av,Bo,An,Agu,Agv],[4,12,4,4,12,28,12,-1]⟩,⟨[An,BX,XI,Tk,PQ,Ad2,XS,EM],[3,3,3,1,3,8,2,4]⟩,⟨[Dt,Ay,Ah9,VE,Gb,Aia,Pv,Eb],[1,3,3,3,4,3,6,5]⟩,⟨[BA,LF,Qs,Ao,M7,XK,Aib,Acc],[3,1,8,3,4,3,2,3]⟩,⟨[IH,Ah0,VC,G6,S4,Aii,Acc,Ax],[4,6,3,5,1,3,3,3]⟩,⟨[Dt,Gb,Ay,Aip,Aiq,Air,Ah9,VF],[1,4,3,2,3,8,3,3]⟩,⟨[Ajk,Ajl,Pu,VD,Ajm,Ax,EM,Ajn],[3,8,3,3,1,3,4,2]⟩,⟨[An,ZW,Fu,KF,Ajp,Fo,Ajq,Ajr],[20,4,16,20,20,12,4,-5]⟩,⟨[Dt,VE,Ajy,Ajx,Ay,Gb,Ah5,Av],[1,3,1,9,3,6,-1,5]⟩,⟨[An,AV,Av,Bc,FP,Mm,Aj3,Aj4],[14,4,2,2,2,6,1,2]⟩,⟨[AJ,BY,CO,Qv,Akb,Ab,A8,Akc],[3,1,-1,1,-2,-5,-1,3]⟩]
theorem Awo:FQ.allOk 7 Awn=true:=by decide +kernel
@[reducible] def Awp:_L:=[⟨[Dt,Ad3,Hq,Eb,AfV,Bo,Lw,AfW],[4,12,8,14,6,6,12,-3]⟩,⟨[Dm,Fo,QB,Af9,Hq,FK,Aga,Agb,Agc],[36,126,3,11,28,8,14,3,-6]⟩,⟨[Agd,Vu,Bt,Age,HA,Av,BY,Agf],[12,4,12,4,8,12,8,-3]⟩,⟨[EE,AhE,AhF,AhG,AhH,M9,Ay,AhI,Ao],[8,-2,2,1,6,4,2,1,16]⟩,⟨[Sh,AhL,Ax,Ay,VN,AhM,M9,AhN,AhO],[-2,1,2,16,8,6,4,2,1]⟩,⟨[An,A4,Ls,Hx,AhX,QD,AhY,AhZ],[12,8,12,8,12,12,4,-3]⟩,⟨[IH,Ah0,VC,Ah1,Ax,Ah2,MW,Ah3,G6],[8,12,6,6,12,2,9,9,10]⟩,⟨[Dt,Ay,Ah5,Ah6,Ah7,VF,Ah8],[1,3,2,1,2,3,1]⟩,⟨[Agy,Agz,Aie,Ay,Aif,Aig,Aih],[2,3,2,3,1,1,1]⟩,⟨[Agd,El,Tj,Fu,Ai9,Bi,Aja,QL],[12,12,4,8,4,12,8,-3]⟩,⟨[An,AV,Av,Bc,M8,Mm,Lu,Aj3,Cg],[14,6,2,2,2,5,-1,1,1]⟩]
theorem Awq:FQ.allOk 8 Awp=true:=by decide +kernel
@[reducible] def Awr:_L:=[⟨[An,El,Af5,Iz,Af6,AdS,Af7,Ay,M6,Af8],[2,-6,2,6,6,16,6,14,12,1]⟩,⟨[Ag2,SB,P2,Ay,Ax,Ve,Bi,Ag3,VN,Ag4],[10,-6,10,14,6,2,2,12,6,1]⟩,⟨[Ag6,Ag7,SW,F8,Ag8,Ax,Av,Ga,VB,P2],[10,2,-6,6,1,2,14,12,6,10]⟩,⟨[An,El,Af5,Wq,Iz,VN,Ahb,Ay,Ec,Ahc],[2,-6,2,12,6,6,10,14,10,1]⟩,⟨[An,Ahq,Ahr,Ahs,Hx,Aht,Ahu,KK,Ahv,Ahw],[3,2,1,4,4,1,1,4,3,-1]⟩,⟨[BA,LF,Aib,CP,QD,Fw,Aic,Ao,Aid,Lh],[3,1,2,4,4,4,1,3,1,-1]⟩,⟨[Dm,Ax,Aij,KF,Hq,Aik,Ail,Aim,Ain,Aio],[4,3,1,4,4,3,2,1,1,-1]⟩,⟨[AJ,El,Ai6,Iz,Ay,Bi,M6,PR,VN,Ai7],[10,-6,2,6,14,2,12,10,6,1]⟩,⟨[An,Acx,Ib,Qw,Aje,SY,Ajf,AbW,Ajg,Ajh],[3,4,3,1,4,4,2,1,1,-1]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Bz,M9,Bv,Aj1,Aj2],[10,14,6,6,2,2,12,-6,1,10]⟩]
theorem Aws:FQ.allOk 9 Awr=true:=by decide +kernel
@[reducible] def Awt:_L:=[⟨[AJ,Agg,Agh,BT,Fw,Agi,Agj,Agk,Bi,Agl,Agm],[20,16,220,192,40,4,20,4,40,40,15]⟩]
theorem Awu:FQ.allOk 10 Awt=true:=by decide +kernel
@[reducible] def Awv:_L:=[⟨[AJ,Agg,Agh,AdH,HA,Ajb,Ajc,Ajd,P5,AB,Kk,BT],[20,16,220,192,40,15,4,20,4,40,40,192]⟩]
theorem Aww:FQ.allOk 11 Awv=true:=by decide +kernel
@[reducible] def Awx:_L:=[⟨[Agr,Aa,AQ,Ak,Ad,AA,Bn,AB,Av,Ap,Aq,Ar,As],[1,-66416,Ake,Akd,Ake,Akf,Akd,Ake,AlI,Akg,Akh,Aki,929]⟩,⟨[Agr,Aa,AQ,Ak,Ad,AA,Bn,AB,Av,Aq,Ar,NF,Ags],[1,-66416,Ake,Akd,Ake,Akf,Akd,Ake,AlI,Akh,Aki,929,Akg]⟩,⟨[Agr,Av,AB,AA,Bn,Ak,Ad,AQ,Ap,Pc,WJ,IQ,Ee],[1,AlI,Ake,Akf,Akd,Akd,Ake,Ake,Akg,Akh,Aki,929,AnC]⟩,⟨[Agr,Ags,Av,AB,AA,Bn,Ak,Ad,AQ,Pc,WJ,NF,Ee],[1,Akg,AlI,Ake,Akf,Akd,Akd,Ake,Ake,Akh,Aki,929,AnC]⟩,⟨[Agr,Av,AB,Ad,AA,Bn,Ak,AQ,Ap,Pc,WJ,NF,Dh],[1,AlI,Ake,Ake,Akf,Akd,Akd,Ake,Akg,Akh,Aki,929,AnC]⟩,⟨[Agr,Av,AB,Ad,AA,Bn,Ak,AQ,Ap,Pc,WJ,NF,EZ],[1,AlI,Ake,Ake,Akf,Akd,Akd,Ake,Akg,Akh,Aki,929,16604]⟩,⟨[Agr,Af,I1,AL,AA,Bn,Jg,Ae,Av,Ap,Pc,DX,IQ,La],[1,Alm,83584,Akd,Akf,Ak7,Ake,Ak7,133632,Akg,Akh,Aki,929,-9084]⟩,⟨[Agr,A0,I1,An,AA,Bn,BT,Jg,Ae,Ap,Pc,DX,IQ,Gw],[1,AkF,AkF,157056,Akf,Akd,AlI,Ake,Akd,Akg,Akh,Aki,929,5956]⟩,⟨[Agr,AK,Gs,I1,A3,AA,Bn,Af,An,AdN,Ap,Pc,DX,IQ],[1,41792,Ake,Alx,18768,Akf,66416,AmG,AmG,66416,Akg,Akh,Aki,929]⟩,⟨[Agr,Gs,Ae,I1,An,AA,Bn,A0,Ab,Ap,Pc,DX,IQ,Gw],[1,Ake,Akd,AkF,Akd,Akf,Akd,Akd,-133632,Akg,Akh,Aki,929,5956]⟩,⟨[Agr,Af,I1,AdN,AA,A0,Bn,An,Gs,Ap,Pc,DX,IQ,Gw],[1,21696,Alx,68544,Akf,25152,68544,21696,Ake,Akg,Akh,Aki,929,532]⟩,⟨[Agr,Af,Ae,TJ,AA,Ao,AL,Gs,Ap,Pc,DX,IQ,Av,La],[1,98048,Alx,121472,Akf,7808,AlJ,Ake,Akg,Akh,Aki,929,368768,-18556]⟩,⟨[Agr,Ae,I1,An,AA,Bn,BT,AK,Gs,Ap,Pc,DX,IQ,Gw],[1,Akd,AkF,180480,Akf,Akd,Akd,Als,Ake,Akg,Akh,Aki,929,5956]⟩,⟨[Agr,AP,I1,F4,AA,Bn,MH,Ai,Ap,Pc,DX,IQ,AW,Gw],[1,Akd,AkF,Ake,Akf,Akd,Akd,Alr,Akg,Akh,Aki,929,Alx,5956]⟩,⟨[Agr,Ags,Af,I1,AL,AA,Bn,Jg,Ae,Av,Pc,WJ,NF,La],[1,Akg,Alm,83584,Akd,Akf,Ak7,Ake,Ak7,133632,Akh,Aki,929,-9084]⟩,⟨[Agr,Ags,I1,An,AA,Bn,BT,Jg,Ae,A0,Pc,WJ,NF,Gw],[1,Akg,AkF,157056,Akf,Akd,AlI,Ake,Akd,AkF,Akh,Aki,929,5956]⟩,⟨[Agr,Ags,AK,Gs,I1,A3,AA,Bn,Af,An,AdN,Pc,WJ,NF],[1,Akg,41792,Ake,Alx,18768,Akf,66416,AmG,AmG,66416,Akh,Aki,929]⟩,⟨[Agr,Ags,Ae,I1,An,AA,Bn,A0,Ab,Gs,Pc,WJ,NF,Gw],[1,Akg,Akd,AkF,Akd,Akf,Akd,Akd,-133632,Ake,Akh,Aki,929,5956]⟩,⟨[Agr,Ags,Af,I1,AdN,AA,A0,Bn,An,Gs,Pc,WJ,NF,Gw],[1,Akg,21696,Alx,68544,Akf,25152,68544,21696,Ake,Akh,Aki,929,532]⟩,⟨[Agr,Ags,Af,Ae,TJ,AA,Ao,AL,Gs,Pc,WJ,NF,Av,La],[1,Akg,98048,Alx,121472,Akf,7808,AlJ,Ake,Akh,Aki,929,368768,-18556]⟩,⟨[Agr,Ags,I1,An,AA,Bn,BT,AK,Gs,Ae,Pc,WJ,NF,Gw],[1,Akg,AkF,180480,Akf,Akd,Akd,Als,Ake,Akd,Akh,Aki,929,5956]⟩,⟨[Agr,Ags,AP,I1,F4,AA,Bn,MH,Ai,Pc,WJ,NF,AW,Gw],[1,Akg,Akd,AkF,Ake,Akf,Akd,Akd,Alr,Akh,Aki,929,Alx,5956]⟩,⟨[Agr,AP,Ae,Am,AA,Bn,Av,A0,Gs,Ap,Pc,WJ,Ahx,E0],[1,Akd,AkF,AkF,Akf,Akd,AlI,Akd,Ake,Akg,Akh,Aki,929,11812]⟩]
theorem Awy:FQ.allOk 14 Awx=true:=by decide +kernel
@[reducible] def Awz:_L:=[⟨[Agr,An,Af,Ae,H6,AA,Bn,BZ,AP,Gs,Ap,Pc,DX,IQ,Gw],[1,Als,Ak7,Amc,Am5,Akf,Alm,AlS,96896,Ake,Akg,Akh,Aki,929,25188]⟩,⟨[Agr,Ags,Af,Ae,H6,AA,Bn,BZ,AP,Gs,An,Pc,WJ,NF,Gw],[1,Akg,Ak7,Amc,Am5,Akf,Alm,AlS,96896,Ake,Als,Akh,Aki,929,25188]⟩,⟨[Agr,Af,Ae,H6,AA,Bn,BZ,AP,Gs,Ap,Pc,DX,IQ,An,Gw],[1,Ak7,Amc,Am5,Akf,Alm,AlS,96896,Ake,Akg,Akh,Aki,929,Als,25188]⟩,⟨[Agr,AP,Af,H6,AA,BZ,An,Bn,Gs,Ap,Pc,DX,IQ,Ae,Gw],[1,96896,Ak7,Am5,Akf,AlS,Als,Alm,Ake,Akg,Akh,Aki,929,Amc,25188]⟩,⟨[Agr,An,Af,BZ,H6,AA,Bn,Ae,Gs,Ap,Pc,DX,IQ,AP,Gw],[1,Als,Ak7,AlS,Am5,Akf,Alm,Amc,Ake,Akg,Akh,Aki,929,96896,25188]⟩,⟨[Agr,Ags,Af,Ae,H6,AA,Bn,BZ,AP,Gs,Pc,WJ,NF,An,Gw],[1,Akg,Ak7,Amc,Am5,Akf,Alm,AlS,96896,Ake,Akh,Aki,929,Als,25188]⟩,⟨[Agr,Ags,Af,H6,AA,BZ,An,Bn,Gs,AP,Pc,WJ,NF,Ae,Gw],[1,Akg,Ak7,Am5,Akf,AlS,Als,Alm,Ake,96896,Akh,Aki,929,Amc,25188]⟩,⟨[Agr,Ags,Af,BZ,H6,AA,Bn,Ae,Gs,An,Pc,WJ,NF,AP,Gw],[1,Akg,Ak7,AlS,Am5,Akf,Alm,Amc,Ake,Als,Akh,Aki,929,96896,25188]⟩,⟨[Ahy,An,GH,Ah,A3,Af,AA,Bn,Ag,Gs,Aq,DX,EN,U0,Ags],[1,18368,47248,AkF,18768,AmG,Akf,66416,18368,Ake,Akg,Akh,Aki,929,53264]⟩,⟨[Ahy,Af,Ee,An,Ey,GV,Bn,Ah,AA,Gs,Aq,DX,As,DP,Az],[1,Ak7,-1564,Als,12272,41232,Alm,Amc,Akf,Ake,Akg,Akh,Aki,929,18928]⟩,⟨[Ahy,Af,Ee,An,GV,Ah,Bn,AhA,Az,Gs,Aq,DX,EN,DP,AhB],[1,Ak7,-1564,Als,AlS,Amc,Alm,Akf,6656,Ake,Akg,Akh,Aki,929,21459]⟩,⟨[Ahy,Af,Ah,Ey,GV,Bn,Az,An,AA,Gs,Aq,Ar,EN,DP,EW],[1,Ak7,Amc,12272,41232,Alm,18928,Als,Akf,Ake,Akg,Akh,Aki,929,1564]⟩,⟨[Ahy,AT,Bp,Ah,AP,GV,Bn,AhA,An,Gs,Aq,DX,EN,DP,EZ],[2,111512,17242,205208,141118,64090,163238,18374,333962,AkF,13300,6372,9702,1858,24587]⟩,⟨[Ahy,AT,Bp,Ah,AP,GV,Bn,Gs,AhA,An,Aq,DX,EN,DP,Js],[2,111512,17242,205208,141118,64090,163238,AkF,18374,333962,13300,6372,9702,1858,24587]⟩,⟨[Ahy,AT,Bp,Ah,AP,GV,Bn,AhA,An,Gs,Aq,DX,EN,DP,DT],[2,111512,17242,205208,141118,64090,163238,18374,333962,AkF,13300,6372,9702,1858,24587]⟩,⟨[Ahy,Ac,AhD,Af,AhA,AhK,Ao,NZ,Adh,Gs,Aq,Ah,Os,I8,Av],[1,-89840,Aki,Alx,Akf,32045,AkF,Alr,250752,Ake,Akg,AlY,929,Akh,478080]⟩,⟨[Ahy,Af,Ac,Ab,AhD,AhK,Bn,An,Ah,Gs,Aq,AhA,Os,I8,NZ],[1,Ak7,-6256,-60160,Aki,32045,Alm,Am5,76928,Ake,Akg,Akf,929,Akh,AlS]⟩,⟨[Ahy,Av,Ac,AhD,Af,F4,AhA,AhK,Ao,Adh,I8,NZ,Aq,Ah,Os,AO],[1,478080,-89840,Aki,Alx,Ake,Akf,32045,AkF,250752,Akh,Alr,Akg,AlY,929,AkF]⟩,⟨[Ahy,Bn,Ax,AQ,A3,Ah,AhK,Af,An,Gs,Aq,YT,AhA,ON,AhP],[1,66416,28880,18368,18768,41792,32045,AmG,65616,Ake,Akg,Aki,Akf,Akh,929]⟩,⟨[Ahy,XW,AhA,KA,AhK,Bn,BU,Af,Av,Gs,Aq,DX,EN,ER,Di],[1,68544,Akf,45120,32045,45120,91968,45120,AlK,Ake,Akg,Akh,Aki,929,-5324]⟩,⟨[Ahy,AhA,H0,An,AhK,Bn,HY,AK,Di,Gs,Aq,DX,EN,ER,Ah],[1,Akf,AkF,Alx,32045,Akd,Akd,Alx,5956,Ake,Akg,Akh,Aki,929,AkF]⟩,⟨[Ahy,EU,Ah,AhK,AhA,Bn,An,Az,Gs,Aq,DX,As,DO,Af,Dk],[1,AlS,Amc,32045,Akf,Alm,Als,Alm,Ake,Akg,Akh,Aki,929,Ak7,-1564]⟩,⟨[Ahy,AhA,OV,ET,AhK,Bn,BU,F4,AO,Aq,Ar,EN,DP,AK,Dl],[1,Akf,18048,41472,104237,Akd,100992,Ake,AkF,Akg,Akh,Aki,929,Alr,AnC]⟩,⟨[Ahy,Az,An,Dl,AhK,Bn,AK,Jg,FN,Aq,Ar,EN,DP,ET,AhA],[1,Als,Akd,5956,32045,Akd,Alr,Ake,Akd,Akg,Akh,Aki,929,AkF,Akf]⟩,⟨[Ahy,Ah,G8,AhA,FM,AhK,Bn,OV,Gs,Aq,Ar,EN,DP,AK,Dl],[1,99200,99200,Akf,61312,183597,Akd,37888,Ake,Akg,Akh,Aki,929,37888,-41404]⟩,⟨[Ahy,FM,OV,AK,AhA,AhK,Bn,G8,Gs,Aq,Ar,EN,DP,Ah,Dl],[1,61312,37888,37888,Akf,183597,Akd,99200,Ake,Akg,Akh,Aki,929,99200,-41404]⟩]
theorem AwA:FQ.allOk 15 Awz=true:=by decide +kernel
@[reducible] def AwB:_L:=[⟨[Agr,Kl,AP,TJ,CL,AA,Bn,AK,An,Gs,Ap,Pc,DX,IQ,J8,La],[1,Akd,Alx,AlJ,Akd,Akf,Akd,Alr,Akd,Ake,Akg,Akh,Aki,929,Akd,-39164]⟩,⟨[Agr,Ags,AP,TJ,CL,AA,Bn,AK,An,Gs,Kl,Pc,WJ,NF,J8,La],[1,Akg,Alx,AlJ,Akd,Akf,Akd,Alr,Akd,Ake,Akd,Akh,Aki,929,Akd,-39164]⟩,⟨[Ahy,AG,Ahz,Az,Af,Au,AA,Bn,An,Av,Gs,Aq,DX,EN,U0,Ags],[5,18932,AlY,AmH,AlJ,AlY,45935,Amq,AlK,130176,58560,33250,15930,24255,4645,AnW]⟩,⟨[Ahy,Af,Ac,AaK,AA,Bn,Ah,Av,Gs,Aq,Qb,E5,DO,Abi,Ags],[1,Ak7,-6256,26752,Akf,Alm,AkF,6656,Ake,Akg,23566,Aki,929,Akh,65776]⟩,⟨[Ahy,Af,Ac,AaK,AA,Bn,Ah,Av,Gs,Aq,Qe,Ags,ER,Abl,I8],[1,Ak7,-6256,26752,Akf,Alm,AkF,6656,Ake,Akg,21901,65776,929,Aki,Akh]⟩,⟨[Ahy,Ux,Ac,AP,Abi,AcV,AA,Bn,AhJ,Gs,Aq,Ags,AaK,Os,Abl,Ag],[1,Akd,AmG,180480,Akh,105627,Akf,Akd,AlJ,Ake,Akg,413424,Alx,929,Aki,Alr]⟩,⟨[Ahy,Tv,Ac,Az,AK,AcV,AA,Bn,An,Gs,Aq,Ags,AaK,Os,Abl,Abi],[1,Akd,AmG,AkF,Alr,3675,Akf,Akd,AlI,Ake,Akg,5616,Ake,929,Aki,Akh]⟩,⟨[Ahy,Ac,AP,AhJ,Bn,AcV,AA,Abi,Ux,Ai,Gs,Aq,Ags,AaK,Os,Abl,AW],[1,AmG,AlK,AlI,Akd,37083,Akf,Akh,Akd,Alr,Ake,Akg,139248,45120,929,Aki,Alr]⟩,⟨[Ahy,Tv,Ac,Az,F4,AcV,AA,Bn,Ai,An,Aq,Ags,AaK,Os,Abl,Abi,AW],[1,Akd,AmG,AkF,Ake,3675,Akf,Akd,Alr,AlI,Akg,5616,Ake,929,Aki,Akh,Alx]⟩,⟨[Ahy,Af,Ac,AaK,Ah,Bn,AhA,Av,Gs,Aq,Abl,AhR,AhS,Abi,AhB],[1,Ak7,-6256,26752,AkF,Alm,Akf,6656,Ake,Akg,Aki,929,16857,Akh,7535]⟩,⟨[Ahy,Af,OQ,An,AhR,Ac,Bn,Az,Av,Gs,Aq,ZN,HE,AF,Abl,AhB],[1,Ak7,Akh,Ak7,929,-6256,Alm,AkF,Akd,Ake,Akg,6709,-9187,AlS,Aki,7535]⟩,⟨[Ahy,Af,OQ,An,Ja,AhR,Bn,Az,Av,Gs,Aq,ZN,Ac,AF,Abl,AhT],[3,Akd,9558,Akd,Akf,2787,180480,70272,270720,35136,19950,20127,-18768,AlY,14553,-13418]⟩,⟨[Ahy,Af,OQ,An,DS,AhR,Bn,Az,Av,Gs,Aq,ZN,Ac,AF,Abl,AhA],[1,Ak7,Akh,Ak7,7535,929,Alm,AkF,Akd,Ake,Akg,6709,-6256,AlS,Aki,1652]⟩,⟨[Ahy,Aj,Av,Gs,CX,Af,AA,Ah,Au,Ags,AhU,Aq,Ar,EN,DP,Dh],[1,67968,180480,Ake,22272,45696,Akf,45696,AkF,50160,-45696,Akg,Akh,Aki,929,17380]⟩,⟨[Ahy,Ah,AhU,Av,Au,Af,AA,AP,KC,Ags,Gs,Aq,DX,EN,ER,Di],[1,Akd,-180480,314112,180480,Akd,Akf,AlI,Amq,319728,Ake,Akg,Akh,Aki,929,28516]⟩,⟨[Ahy,Ab,Af,Ags,An,AA,Bn,A6,Di,AhU,Gs,Aq,DX,EN,ER,Ah],[5,-247296,AlJ,AnW,AlY,45935,Amq,-160512,18932,-160512,58560,33250,15930,24255,4645,AmH]⟩,⟨[Ahy,Af,F4,Az,An,AA,Bn,Di,BD,Ags,AhU,Av,Aq,DX,EN,ER,Ai],[5,AlJ,58560,AmH,AlK,45935,Amq,18932,AlY,AnW,-160512,Amq,33250,15930,24255,4645,AmH]⟩,⟨[Ahy,Av,AhU,Bn,Af,Az,An,AA,Be,Os,AB,Ay,Aq,Ar,E5,Ags,Dj],[5,290688,-160512,Amq,AlJ,AmH,AlK,45935,AlY,4645,58560,364416,33250,15930,24255,AnW,18932]⟩,⟨[Ahy,CX,AhU,FM,GR,AA,Gs,Ags,Av,Aq,DX,As,DO,Dk],[1,45120,-45120,Als,68544,Akf,Ake,49008,AlK,Akg,Akh,Aki,929,5956]⟩,⟨[Ahy,P0,Be,F4,AhU,AhK,Az,Ai,FN,An,AhA,Aq,Ar,EN,DP,Bn,Dl],[1,68544,Ake,80256,-11712,8621,AkF,125376,101952,Akd,Akf,Akg,Akh,Aki,929,Akd,8884]⟩,⟨[Ahy,AhU,AhA,AK,FL,Te,AhK,Bn,Jg,GQ,Aq,Ar,EN,DP,Dl],[1,Akd,Akf,Alr,76928,Ak7,92205,Akd,Ake,AlS,Akg,Akh,Aki,929,AnC]⟩,⟨[Ahy,AhA,Ah,Jg,AhU,AhK,Bn,ET,G8,AK,Aq,Ar,EN,DP,Te,Dl],[1,Akf,115392,Ake,205632,169133,Akd,AkF,115392,21696,Akg,Akh,Aki,929,68544,-45452]⟩,⟨[Ahy,AhU,FL,C9,AhA,AhK,Bn,AK,Gs,Aq,Ar,EN,DP,GQ,Dl],[1,45120,182208,45120,Akf,122285,Akd,91968,Ake,Akg,Akh,Aki,929,Alx,AnC]⟩,⟨[Ahy,BC,AK,Az,ET,AhK,Bn,AhA,AhU,Gs,Aq,Ar,EN,DP,An,Dl],[1,45120,Alr,Als,68544,122285,Akd,Akf,45120,Ake,Akg,Akh,Aki,929,Akd,AnC]⟩,⟨[Ahy,AhU,Ab,ET,AhK,Bn,An,AhA,Ah,Gs,Aq,Ar,EN,DP,A6,Dl],[1,Akd,-90240,AlJ,212525,Akd,317568,Akf,227328,Ake,Akg,Akh,Aki,929,Akd,AnC]⟩,⟨[Ahy,Au,GD,AP,An,AA,Bn,FN,AK,Gs,Aq,Ar,EN,DP,AhU,Dl],[1,2808,17808,12192,125856,Akf,Akd,128664,154896,Ake,Akg,Akh,Aki,929,-20616,15562]⟩,⟨[Ahy,Az,FN,DZ,An,AA,Bn,AK,Ags,Gs,Aq,Ar,EN,DP,Dl,AhU],[1,Als,Alr,AkF,Akd,Akf,Akd,Alr,5616,Ake,Akg,Akh,Aki,929,17668,-23424]⟩,⟨[Ahy,AhU,FN,Ah,AK,Dl,AA,Bn,DZ,Gs,Aq,Ar,EN,DP,An,Ags],[1,-23424,Alr,Als,Akd,17668,Akf,Akd,AkF,Ake,Akg,Akh,Aki,929,Alr,5616]⟩,⟨[Ahy,An,Te,AhU,Ah,AhK,Bn,Az,AhA,AS,Gs,Aq,DX,EN,DP,DT],[1,AlK,22272,AlI,AlK,76589,Akd,2304,Akf,AkF,Ake,Akg,Akh,Aki,929,16604]⟩,⟨[Ahy,DU,AhU,Te,An,Ah,AhK,Bn,Az,AhA,AS,Gs,Aq,DX,EN,DP],[1,16604,AlI,22272,AlK,AlK,76589,Akd,2304,Akf,AkF,Ake,Akg,Akh,Aki,929]⟩,⟨[Ahy,An,AhU,Az,HE,Au,Te,Bn,Ah,Af,Gs,Aq,DX,EN,Gh,Ais],[3,27444,-28152,76436,-27561,84948,18932,171096,12768,99624,35136,19950,9558,14553,2787,-35897]⟩,⟨[Ahy,An,Ja,Az,Au,Te,AhU,Bn,Ah,Af,Gs,Aq,DX,EN,Gh,AhT],[3,27444,Akf,76436,84948,18932,-28152,171096,12768,99624,35136,19950,9558,14553,2787,-26710]⟩]
theorem AwC:FQ.allOk 16 AwB=true:=by decide +kernel
@[reducible] def AwD:_L:=[⟨[Ahy,An,AhU,Az,Au,DS,Te,Bn,Ah,Af,Gs,Aq,DX,EN,Gh,Ait],[3,27444,-28152,76436,84948,27561,18932,171096,12768,99624,35136,19950,9558,14553,2787,8336]⟩]
theorem AwE:FQ.allOk 16 AwD=true:=by decide +kernel
@[reducible] def AwF:_L:=[⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,Mq],[2,Ak2,AkM,AkN,3917343080,9356080682,Anf,Ak3,AkL,1220685780,Alp,AkK,2983720982,8934565762,AlP,AkO,AlA,AkI]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,MB],[4,Aml,Al4,Al5,18237334360,25300505224,AqL,Aob,Al6,14086980,Anf,Amm,1459627744,22030190804,-3903051542,Al7,Aoa,17337747]⟩,⟨[AfX,Aq,Ag,Bn,Af,As,Ar,A2,Iv,Ae,Ak,Aa,At,Au,Bh,A5,H8,FW],[3,Amr,2440665509,20037777608,AqJ,Al0,AlN,3137457819,AlO,10705123545,AqI,9188993686,Al1,Al2,Al3,2118322869,14144458214,7072229107]⟩,⟨[AfX,Aq,Pd,Ge,Az,Av,Ag,Ax,Bn,As,KH,A2,KI,Ak,Ee,AfY,A5,Mr],[2,Ak2,AkM,AkN,2217603118,12239461640,13380066484,2102747452,Ak3,AkL,AqM,Alp,AkK,Apo,AlP,AkO,AlA,AkI]⟩,⟨[AfX,Aq,Pd,Ge,Ag,Ax,Bn,As,Ap,A2,Iv,Ae,Ad,Ak,Ee,AfY,JZ,Ec],[2,Ak2,AkM,AkN,4446470407,9013242122,Ak3,AkL,360250564,319172736,AkK,4592115837,1772465810,6854036122,AlP,AkO,AkI,4161059280]⟩,⟨[AfX,Aq,Pd,Ge,Ag,Ax,Bn,As,A2,Iv,Ae,Ad,Ak,Ee,AfY,A5,J1,Ec],[2,Ak2,AkM,AkN,4966602817,9533374532,Ak3,AkL,1879569966,AkK,5112248247,212068580,7894300942,AlP,AkO,1200146666,AkI,3640926870]⟩,⟨[AfX,Aq,Pd,Ge,AP,Bn,Af,As,Ap,HN,KI,Ae,E0,AgG,AK,AN,H8,FW],[3,Amr,Al1,Al2,4445353391,16464520210,5389705217,Al0,Ams,AlN,AlO,15616632847,5085201950,Al3,2261931447,Aoc,22039475920,11352541409]⟩,⟨[Ahy,Ac,Az,Af,Au,AhC,AA,Bn,An,Av,Gs,Aq,Abv,E5,DO,PI,Ags],[5,75728,AmH,AlJ,AlY,40128,45935,Amq,AlK,130176,58560,33250,24198,57,4645,15930,AnW]⟩,⟨[Ahy,Ac,Az,Af,Au,AhC,AA,Bn,An,Av,Gs,Aq,D9,Ags,ER,Abv,I8],[5,75728,AmH,AlJ,AlY,40128,45935,Amq,AlK,130176,58560,33250,15873,AnW,4645,24255,15930]⟩,⟨[Ahy,Ac,Az,Af,Au,AhD,AA,Bn,An,Av,Gs,Aq,Ags,AhC,Os,Abv,PI],[5,75728,AmH,AlJ,AlY,57,45935,Amq,AlK,130176,58560,33250,AnW,40128,4645,24198,15930]⟩,⟨[Ahy,Ac,Az,Af,Au,AhC,Av,Bn,An,AhA,Gs,Aq,Abv,E5,AhQ,PI,AhB],[5,75728,AmH,AlJ,AlY,40128,130176,Amq,AlK,45935,58560,33250,14908,9347,4645,15930,160799]⟩,⟨[AfX,Aq,Av,Bn,Af,As,Ar,FS,KI,Ae,Ad,GJ,Aa,At,Au,Bh,AZ,Fa],[2,Ak2,7655371078,11244541824,3324941794,AkL,AlZ,339708850,AkK,6649882788,6828801186,2600,924310144,AkM,AkN,AkO,5926149215,5246725915]⟩,⟨[AfX,Aq,Az,Av,Ax,Af,As,Ar,Iv,Ae,Ad,Aa,At,Au,Bh,Ci,G9],[1,Alu,8536246254,31974868046,8330561282,Amh,AlD,AkI,Alz,AqF,AqG,-5160113240,AlE,AlF,AlG,Ami,An9]⟩,⟨[AfX,Aq,An,Bn,As,Ar,AQ,Ay,Iv,Ad,Aa,At,Au,Bh,Ci,Fo,Ez],[1,Alu,Ae3,Amh,AlD,AkI,166444460,11733579808,Alz,6572897527,2124628569,AlE,AlF,AlG,Ami,4987414891,Amj]⟩,⟨[AfX,Aq,Ag,Bn,Af,As,Ar,Iv,Aa,At,Au,Bh,Ci,CS,AN,AK,Bo],[3,Amr,AqH,An9,Amj,Al0,AlN,AlO,1386470416,Al1,Al2,Al3,Ams,Alv,4236645738,AqI,20218025961]⟩,⟨[AfX,Aq,Av,Bn,As,Ar,Iv,Ae,Ak,Aa,At,Au,Bh,Ci,CS,AN,BU],[1,Alu,AqJ,Amh,AlD,AkI,Alz,AqK,Amj,-2862786722,AlE,AlF,AlG,Ami,1751927096,AlA,3235485595]⟩,⟨[AfX,Aq,Av,Bn,Af,As,Ar,KI,Ae,Ad,GJ,Aa,At,Au,Bh,Ci,AW,F8],[1,Alu,3657831114,5622270912,1662470897,AlD,AkI,Alz,3324941394,3414400593,1300,462155072,AlE,AlF,AlG,Ami,5416585940,169854425]⟩,⟨[AfX,Aq,Az,Av,Ax,Af,As,Ar,A2,KI,Ae,Aa,At,Au,Bh,A5,Ha,G9],[1,Alu,7830138631,30562652800,9376380355,Amh,AlD,AkI,1045819273,Alz,AqF,-5499824690,AlE,AlF,AlG,AqG,Alz,17036665861]⟩,⟨[AfX,Aq,An,Bn,As,Ar,Ap,AQ,Ay,Iv,Ad,Aa,At,Au,Bh,Fo,Ez],[1,Alu,Ae3,Amh,AlD,AkI,Ami,166444460,11054156508,Alz,6572897527,2124628569,AlE,AlF,AlG,4987414891,Amj]⟩,⟨[AfX,Aq,AP,Bn,As,Ar,A2,KI,Ak,Aa,At,Au,Bh,A5,Ha,CS,AK,PZ],[1,Alu,6739338987,Amh,AlD,AkI,1045819273,AqK,Ae3,-7850199013,AlE,AlF,AlG,AqG,AqK,11726751678,13145789054,4817556566]⟩,⟨[AfX,Aq,Ag,Bn,Af,As,Ar,A2,Aa,At,Au,Bh,A5,CS,AK,NW,Bo],[3,Amr,AqH,An9,Amj,Al0,AlN,3137457819,1386470416,Al1,Al2,Al3,2118322869,Alv,AqI,AlO,20218025961]⟩,⟨[AfX,Aq,Av,Bn,As,Ar,A2,Ae,Ak,Aa,At,Au,Bh,A5,CS,NW,BU],[1,Alu,AqJ,Amh,AlD,AkI,1045819273,AqK,Amj,-2862786722,AlE,AlF,AlG,AqG,1751927096,Alz,3235485595]⟩,⟨[AfX,Aq,An,Bn,As,Ar,Ap,Iv,Aa,At,Au,Bh,Ha,Ab,FC,AN,A9,AE],[1,Alu,Ae3,Amh,AlD,AkI,Ami,Alz,-7850202013,AlE,AlF,AlG,Amj,13145795054,Amj,Alp,6739341987,11726757678]⟩,⟨[AfX,Aq,Bn,Af,As,Ar,A2,Iv,Ae,Ak,A0,Aa,At,Au,Bh,A5,H8,FW],[3,Amr,20037777608,AqJ,Al0,AlN,3137457819,AlO,13145789054,7072236907,2440665509,11629659195,Al1,Al2,Al3,2118322869,14144458214,7072229107]⟩,⟨[AfX,Aq,Bn,Af,As,Ar,A2,KI,Ae,Ak,Aa,At,Au,Bh,A5,H8,FW,JZ],[147,33937960707,889186699161,181670346762,2823535301433,726346709,153735433131,24968791575,741018059698,232366213096,895824679863,6594442050,9737562534,32357157399,103797820581,0xfe2eb9e8a1,419945215844,3459799859]⟩,⟨[AfX,Aq,Av,Bn,Af,As,A2,KI,Ae,Ak,Aa,At,Au,Bh,A5,H8,FW,J1],[8,1846963848,3847141169,46920969395,11356965077,153661785112,AoI,1358845800,42163300859,10711170217,52552407828,358881200,529935376,1760933736,AoJ,61062890010,23929014165,Amt]⟩,⟨[AfX,Aq,Bn,Af,Ar,Ap,AQ,Ay,Iv,Ae,Ad,Ak,Aa,At,Au,AhD,Ajz],[1,Alu,5622270912,1662470897,AkI,Ami,1828915557,1079326326,Alz,3324941394,1585482436,2600,462155072,AlE,AlF,AlD,AlG]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Bn,As,Ar,AO,A2,KI,Ae,GJ,AR,Ee,AfY,To],[2,Ak2,AkM,AkN,73623691952,88528236632,Ak3,AkL,AlZ,Aoa,Amk,AkK,11387045428,2431349996,30211793142,-5614670453,AkO,Alp]⟩,⟨[AfX,Aq,Pd,Ge,Az,Ax,Bn,As,FS,Iv,Ae,Ad,Ak,AR,Ee,AfY,AZ,Aaw],[2,Ak2,AkM,AkN,5538748468,632017031,Ak3,AkL,AmJ,AkK,11223142366,791307521,6482850145,9733569357,-2471658181,AkO,263317372,AlZ]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,FS,Iv,Ad,Ak,AR,Ee,AfY,JE,H5],[54,12467005974,2422448100,3577063788,437599904348,421736943978,8116559517,393376057686,0xf17ef42ba2,14043575070,9172209150,30313203387,325532955721,40727168273,-54804237127,11886302718,596526688,Ams]⟩,⟨[AfX,Aq,Pd,Ge,Ag,Bn,As,KH,Ap,Ay,Ai,KI,Ae,Ad,Ee,AfY,JE,Ha],[4,Aml,Al4,Al5,8516074144,Aob,Al6,22391032724,Ane,15375963424,11170468520,Amm,20324588464,AqL,-9583976713,Al7,69350988,24110720444]⟩,⟨[AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,A2,Iv,Ae,Ak,Ee,AfY,A5,J2,Ec],[2,Ak2,AkM,AkN,13076652797,12059040680,2463589372,Ak3,AkL,Alp,AkK,13199645524,Apo,AlP,AkO,AlA,AkI,AmJ]⟩]
theorem AwG:FQ.allOk 17 AwF=true:=by decide +kernel
@[reducible] def AwH:_L:=[⟨[AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,A2,Iv,Ae,Ak,Ee,AfY,A5,FW,Mp],[2,Ak2,AkM,AkN,14376983822,10498643450,1683390757,Ak3,AkL,Alp,AkK,13719777934,AqN,AlP,AkO,AlA,780198615,AkI]⟩,⟨[AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,MB],[4,Aml,Al4,Al5,25300505224,18237334360,AqL,Aob,Al6,14086980,Anf,Amm,26760132968,22030190804,-3903051542,Al7,Aoa,17337747]⟩,⟨[AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,A2,Iv,KI,Ae,Ak,Ee,AfY,A5,My],[8,1846963848,358881200,529935376,52653366128,39914044160,11241377248,58277934472,153661785112,AoI,665335920,693509880,54185601856,45447401368,-7806103084,1760933736,AoJ,17337747]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,Iv,Ae,Ak,Ee,AfY,A5,J3,Ec],[2,Ak2,AkM,AkN,2696657300,6835063877,6624648652,Ak3,AkL,Alp,AkK,4284052007,8934565762,AlP,AkO,AlA,AkI,AoK]⟩,⟨[AfX,Aq,Pd,Ge,Az,Ax,Bn,As,KH,A2,KI,Ae,Ak,AR,Ee,AfY,A5,Mr],[2,Ak2,AkM,AkN,9477938782,2102747452,Ak3,AkL,AqM,Alp,AkK,13380066484,6975894222,6119730820,AlP,AkO,AlA,AkI]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,VP],[2,Ak2,AkM,AkN,9118667180,12476875142,3143012272,Ak3,AkL,AqM,Alp,AkK,903191342,11015095402,AlP,AkO,AlA,AkI]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ae,Ak,Ee,AfY,A5,J3,Mp],[2,Ak2,AkM,AkN,7579400420,11005740292,3776381832,Ak3,AkL,Alp,AkK,1740956632,10562146802,AlP,AkO,AlA,31668478,20344763]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ae,Ak,Ee,AfY,A5,J3,My],[32,7387855392,1435524800,2119741504,145684122320,198471083972,52284204112,233111737888,614647140448,33466216736,5435383200,13613972012,177132254032,-31224412336,7043734944,22595443936,99800388,61034289]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,Iv,Ae,Ak,Ee,AfY,A5,FW,J0],[2,Ak2,AkM,AkN,10498643450,12036387977,1683390757,Ak3,AkL,Alp,AkK,1683389957,AqN,AlP,AkO,AlA,780198615,AkI]⟩,⟨[AfX,Aq,Pd,Ge,Az,Ax,Bn,As,Ap,A2,Iv,Ae,Ad,Ak,Ee,AfY,JZ,Ec],[2,Ak2,AkM,AkN,4446470407,9013242122,Ak3,AkL,360250564,319172736,AkK,9038586244,1772465810,6854036122,AlP,AkO,AkI,4161059280]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ae,Ak,Ee,AfY,A5,JZ,Ms],[22,5079150582,986923300,1457322284,98574274060,138322463722,34573134992,160264319798,422569909058,23008024006,3736825950,6958158922,121250571302,-21466783481,4842567774,15534367706,190010868,382134783]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Bn,As,Ap,Ay,KI,Ad,Ak,AR,Ee,AfY,JZ,Mz],[184,42480168504,8254267600,12188513648,982517835888,1228970108768,1340392492856,3534221057576,62506943600,193452765584,31253453400,289157129024,797029879504,230961618040,-179540370932,40501475928,199600776,382134783]⟩,⟨[AfX,Aq,Pd,Ge,Az,Ax,Bn,As,Ap,Ay,Iv,Ae,Ad,Ee,AfY,FW,J1,Ec],[2,Ak2,AkM,AkN,1019452346,9533374532,Ak3,AkL,Amk,19923762894,AkK,2184550122,12053519993,AlP,AkO,3947150471,AkI,AqN]⟩,⟨[AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,Mr],[2,Ak2,AkM,AkN,15597669602,12239461640,2102747452,Ak3,AkL,AqM,Alp,AkK,13380066484,Apo,AlP,AkO,AlA,AkI]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ae,Ak,Ee,AfY,A5,J1,Ms],[10,AoL,Ang,Anh,47397545500,64212560080,15715061360,72847418090,Ani,10458192730,Anj,2687772340,55977581810,-9757628855,Ank,7061076230,95005434,165060771]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ad,Ak,Ee,AfY,A5,J1,Mz],[80,18469638480,3588812000,5299353760,428787152280,535202659360,100917096740,582779344720,1536617851120,58862147700,13588458000,24803394140,447820654480,-78061030840,17609337360,31685215700,99800388,165060771]⟩,⟨[AfX,Aq,Pd,Ge,Az,Bn,HN,Iv,KI,JI,Ae,Ad,Ak,GJ,AR,Ee,AhD,Ajz],[12,AqO,AqP,AqQ,48764948296,87416901708,114591417,555081996,1483186704,169855825,101295380798,13568966226,14658113699,1597778121,53561760055,-10516101250,AqR,AqS]⟩,⟨[AfX,Aq,Pd,Ge,Az,Bn,As,HN,Iv,KI,JI,Ae,Ad,Ak,GJ,AR,EW,AjA],[12,AqO,AqP,AqQ,48764948296,87416901708,AqR,114591417,555081996,1483186704,169855825,101295380798,13568966226,14658113699,1597778121,53561760055,10516101250,AqS]⟩,⟨[AfX,Aq,Pd,An,Bn,Af,As,Ar,A2,AM,Iv,Ae,A0,Am,La,AgI,AgJ],[4,Aml,Al4,10400,27651073190,1487894046,Al6,Amt,Ane,AoJ,Amm,AoM,9837118042,8495602430,3876555665,Al5,Al7]⟩,⟨[AfX,Aq,Pd,Ge,An,Bn,Af,Ar,A2,AM,Iv,Ae,A0,Am,La,AhD,Ajz],[4,Aml,Al4,Al5,10400,27651073190,1487894046,Amt,Ane,AoJ,Amm,AoM,9837118042,8495602430,3876555665,Al6,Al7]⟩,⟨[AfX,Aq,Pd,Ge,AP,Av,Bn,Af,As,Ar,Ap,Iv,Ae,Am,AgG,AN,Zn],[12,AqO,AqP,AqQ,31200,2921176652,67467240544,19949661164,AqR,624158892,4076539800,2038268700,80872072644,AqT,AqS,25099662552,8988266391]⟩,⟨[AfX,Aq,Pd,Ge,An,A3,Bn,As,Ar,Iv,AgG,NZ,AK,AN,Z4,Ci,CM],[2,Ak2,AkM,AkN,5200,800,Ak3,AkL,AlZ,AkK,AkO,13478683974,26291590108,Aoa,1871626595,Amk,9974829782]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Af,As,Ar,Iv,AgG,NZ,AN,Ci,Dw,Bo,G9],[1,Alu,AlE,AlF,30562652800,AqF,Amh,AlD,AkI,Alz,AlG,Anl,AlA,Ami,6040580108,3743253190,10826230028]⟩,⟨[AfX,Aq,Pd,Ge,Bn,Af,As,Ar,Iv,E0,AgG,AK,AN,Ci,Dw,Bo,Ez],[4,Aml,Al4,Al5,29138961236,Ae0,Al6,Amt,Amm,Anl,Al7,52583156216,AoJ,Ane,7007714384,AoM,26957357548]⟩,⟨[AfX,Aq,Pd,Ge,AP,Av,Bn,Af,As,Ar,Ae,E0,AgG,AN,Ci,Dw,NW],[4,Aml,Al4,Al5,10400,28288916428,15660282462,13478684774,Al6,Amt,26957357548,Anl,Al7,AoJ,Ane,AoN,Amm]⟩,⟨[AfX,Aq,Pd,Ge,An,A3,Bn,As,Ar,Ap,Iv,AgG,NZ,AK,AN,Z4,CM],[2,Ak2,AkM,AkN,5200,800,Ak3,AkL,AlZ,Amk,AkK,AkO,13478683974,26291590108,Anf,1871626595,9974829782]⟩,⟨[AfX,Aq,Pd,Ge,Av,Ag,Af,As,Ar,Ap,KI,Ae,AgG,NZ,AN,Ha,Dw,G9],[1,Alu,AlE,AlF,30562652800,10826227428,Amh,AlD,AkI,Ami,Alz,3743253190,AlG,Anl,Alp,Alz,6380291558,10656374303]⟩,⟨[AfX,Aq,Pd,Ge,Bn,Af,As,Ar,Ap,E0,AgG,AK,AN,Dw,Ez,NW,Bo],[4,Aml,Al4,Al5,29138961236,Ae0,Al6,Amt,Ane,Anl,Al7,52583156216,AoI,7007714384,26957357548,Amm,AoM]⟩,⟨[AfX,Aq,Pd,Ge,AP,An,Bn,As,Ar,Ap,E0,AgG,AK,AN,Dw,NW,BT],[4,Aml,Al4,Al5,AoM,12000,Aob,Al6,Amt,Ane,Anl,Al7,52583180216,AoI,7007708384,Amm,26957369548]⟩,⟨[AfX,Aq,Pd,Ge,AP,Bn,Af,As,Ap,KI,Ae,E0,AgG,AK,AN,H8,FW,J3],[6,AmK,Amu,Amv,12791699857,33553199312,10155251542,Amw,AmL,AlV,26864153450,10170403900,Amx,11389610706,12549831276,49072222976,22705082818,AlN]⟩,⟨[AfX,Aq,Pd,Ge,AP,Bn,Af,As,Ap,KI,Ae,E0,AgG,AK,AN,H8,FW,JZ],[12,AqO,AqP,AqQ,23502870074,66066133804,21350767904,AqR,4076539800,2038268700,55808836540,22161271235,AqS,16537632492,25099662552,103345770052,40208841536,AmM]⟩,⟨[AfX,Aq,Pd,Ge,AP,Bn,Af,As,Ap,KI,Ae,E0,AgG,AK,AN,H8,FW,J1],[6,AmK,Amu,Amv,10711170217,32512934492,11195516362,Amw,AmL,AlV,28944683090,11210668720,Amx,5148021786,12549831276,51152752616,20624553178,AlN]⟩]
theorem AwI:FQ.allOk 17 AwH=true:=by decide +kernel
@[reducible] def AwJ:_L:=[⟨[AfX,Aq,Pd,Ge,AP,Bn,As,AM,KI,Ae,E0,AgG,NZ,AK,AW,AZ,F8,Aaw],[4,Aml,Al4,Al5,624169292,Aob,Al6,32432839004,Amm,22446284732,2284426521,Al7,2846649104,30136895484,26146814460,526634744,1719687720,Amt]⟩,⟨[AfX,Aq,Pd,Ge,An,Bn,As,Ar,Ap,Iv,E0,AgG,Ab,EJ,AN,A9,Bi],[4,Aml,Al4,Al5,12000,Aob,Al6,Amt,Ane,Amm,Anl,Al7,52583180216,13478684774,AoI,AoM,AoN]⟩,⟨[AfX,Aq,Pd,Ge,Ag,Bn,As,Ar,Ap,Iv,A0,AgG,Ab,AN,A9,Dg,AjG],[1,Alu,AlE,AlF,3743250590,Amh,AlD,AkI,Ami,Alz,3743253590,AlG,1916037284,Alp,3743253190,1244161701,Anl]⟩]
theorem AwK:FQ.allOk 17 AwJ=true:=by decide +kernel
@[reducible] def AwL:_L:=[⟨[AgH,Aq,AgI,AgJ,Ag,Bn,At,A2,KI,Ah,HG,HD,AgK,DT,AgL,A5,JC,GF,JK],[6,AmK,Amu,Amv,65898247484,Apx,Amw,Aoc,AlV,10512083040,21642600186,58078295322,39311818566,7414974543,Amx,4236645738,9429036816,2464439800,AmM]⟩,⟨[AgH,AgI,AgJ,Ag,Bn,At,A2,KI,Ah,HG,HD,AgM,Hv,AgN,AK,Gl,A5,JC,JK],[2,AkM,AkN,22787562428,Ak3,AkL,Alp,AkK,1039587880,7214200062,19359431774,12642198560,Aq5,AkO,2464439800,2471658181,AlA,3143012272,AlZ]⟩,⟨[AgH,Av,Ag,Af,At,Ar,Ap,KI,Ah,HG,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,JC],[3,96836242947,39229516088,21854225427,Al0,AlN,Ams,AlO,9627210313,1716094849,-22471289343,-47405884711,Alu,Al3,8780022672,Al1,Al2,Aoc,28129141065]⟩,⟨[Ahy,OQ,Az,AhR,Bh,ZI,Av,Bn,An,AhA,Gs,Aq,ZN,Af,AbB,PN,Ac,AhB],[5,57,AmH,4645,AlY,40128,130176,Amq,AlK,45935,58560,33250,9290,AlJ,24255,15873,75728,198187]⟩,⟨[AgH,AgI,AgJ,AP,Ag,A3,Bn,Af,At,Ar,Ap,Ai,AM,Iv,AjH,AhD,AjI,JF],[1,AlE,AlF,6739341867,6739339387,593100505,6040580108,1244161701,AlD,AkI,Ami,1429808863,661829683,Alz,Alu,4602109964,AlG,Anl]⟩,⟨[AgH,AgI,AgJ,AP,Av,Ag,AA,Bn,Af,At,Ar,Ap,FS,Iv,AjH,AhD,AG,AjI,H4],[30,App,Apq,202180256010,48705720248,Apr,40542794014,148181708202,70360546068,Aps,AoK,Apt,Anm,Apu,6926114430,81216330048,7105871109,Apv,61459179474]⟩,⟨[AgH,AgI,AgJ,AP,An,Ag,Bn,Af,At,Ar,Ap,Ai,Iv,AjH,P7,Ey,Ow,AgL],[3,Al1,Al2,14145031912,3237986778,13212808360,An9,Amj,Al0,AlN,Ams,Aoc,AlO,Amr,4170202890,6072993689,346617604,Al3]⟩,⟨[AgH,AgJ,AP,Av,Bn,Af,At,Ar,AO,A2,FS,KI,AjH,AhD,Ah,Dh,Au,AgL,JF],[3,Al2,40436043762,1239861338,An9,Amj,Al0,AlN,2707944213,Ams,AlO,AlO,Amr,16316190268,20218018161,346617604,Al1,Al3,Alv]⟩,⟨[AgH,AgJ,AP,AA,Bn,At,Ar,A2,FS,Iv,AjH,Bp,Ey,AT,Dh,Au,AgL,H4,AK],[6,Amv,38264882406,1345772398,43708444854,Amw,AmM,AmL,Aoa,AlV,AmK,Ae0,2171162796,34094670636,-4294177083,Amu,Amx,4170202890,76050315832]⟩,⟨[AgH,Aq,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Dh,Au,AgL,Ab,AN,AjL,AgK],[3,Amr,Al2,20218025601,AqH,An9,Amj,Al0,AlN,Ams,AlO,346617604,Al1,Al3,AqI,Aoc,Alv,4862814333]⟩,⟨[AgH,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Dh,Au,AgL,H4,Ab,FC,AN,AgM,Hv],[10,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AnM,Ang,Ank,AoN,Apw,AmN,Anm,AsG,-2308704810]⟩,⟨[AgH,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Dh,Au,AgL,H4,Ab,FC,AN,AgQ,Jb],[10,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AnM,Ang,Ank,AoN,Apw,AmN,Anm,-26302541746,769568270]⟩,⟨[AgH,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Dh,Au,AgL,H4,Ab,FC,AN,Gy,E2],[10,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AnM,Ang,Ank,AoN,Apw,AmN,Anm,AqU,AoL]⟩,⟨[AgH,AgI,AgJ,AP,An,Ag,Bn,At,Ap,HN,Ai,FS,Iv,AjH,P7,Ey,AT,EZ,AgL],[2,AkM,AkN,13067044248,19091551038,22316365980,Ak3,AkL,Amk,AlZ,3871197646,AlZ,AkK,Ak2,2780135260,307613004,11223148366,1639446325,AkO]⟩,⟨[AgH,Aq,AP,Bn,Af,At,Ar,Ap,AQ,Iv,Ac,AgK,AjW,AjX,AjV,AK,AN,KG],[1,Alu,2480,7284740309,1500,AlD,AkI,Ami,6739339387,Alz,-2862783722,1620938111,AlE,AlF,AlG,13145789054,Alp,4987410791]⟩,⟨[AgH,Aq,AP,Av,Ag,Bn,Af,At,Ar,Ap,Iv,Ac,AgK,AjW,AjX,AjV,AN,LQ],[2,Ak2,AqW,14144458214,13478678774,7830141231,6739342387,AkL,AlZ,Amk,AkK,7753111330,3241876222,AkM,AkN,AkO,Anf,Alv]⟩,⟨[AgH,Aq,AP,Ag,Bn,At,AM,A1,KI,Ac,AgK,AjW,AjX,AjV,AK,AW,AZ,F8,Aaw],[1,Alu,6479275662,6323233459,Amh,AlD,8108209751,711662276,Alz,3164893389,1620938111,AlE,AlF,AlG,6822561595,7960028167,131658686,429921930,AkI]⟩,⟨[AgH,Aq,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Bk,AgK,AjW,AjX,AjV,Ab,AN,BE],[3,Amr,9974829022,10668056790,17560045344,4294180083,Al0,AlN,Ams,AlO,693235208,4862814333,Al1,Al2,Al3,8819667208,Aoc,Alv]⟩,⟨[AgH,Aq,AgI,AgJ,AP,Av,Ag,Bn,Af,At,Ar,A2,FS,Iv,AhD,Ii,HD,Di,Aj5],[30,6926114430,App,Apq,AqX,AqY,Apr,AqZ,Aq0,Aps,AoK,Apt,Aq1,Apu,74290215618,Aq2,Aq3,Aq4,Apv]⟩,⟨[AgH,Aq,AP,Av,Ag,Bn,At,Ar,Ap,Iv,AhD,Ii,HD,Dj,Au,AgR,AgN,AN,Aj6],[3,Amr,13478683214,998660160,13478675774,8375540653,Al0,AlN,Ams,AlO,8615870441,6739342387,-6739342387,1222581152,Al1,Al2,Al3,Aoc,1483561099]⟩,⟨[AgH,Aq,AP,Av,Ag,Bn,Af,At,Ar,Ap,KI,HD,AgK,Dj,Au,AgR,AgN,AN,Aj7],[2,Ak2,AqW,15163592564,13818390224,7660285506,6909198112,AkL,AlZ,Amk,AkK,AkK,3921299122,2023205695,AkM,AkN,AkO,Anf,11092475204]⟩,⟨[AgH,Aq,AP,Av,Ag,Bn,Af,At,Ar,AO,KI,AhD,HD,Dj,Au,AgR,AgN,AZ,F8],[10,AoL,Aod,9263111596,AnK,Aoe,Aof,Ani,AmJ,Anm,Anj,AqU,AmN,AnM,Ang,Anh,Ank,AnL,22184950408]⟩,⟨[AgH,Aq,AgI,AP,Av,Ag,Bn,Af,At,Ar,Ap,Iv,AhD,Ii,HD,Dk,Bh,Aj8,AN],[10,AoL,Ang,46907025512,9263111596,AnK,28907509576,2967122198,Ani,AmJ,AnL,Anj,AqU,AoN,AmN,AnM,Anh,Ank,Anm]⟩,⟨[AgH,Aq,AgI,AP,Av,Ag,Bn,Af,At,Ar,AO,KI,AhD,HD,Dk,Bh,Aj8,AZ,F8],[10,AoL,Ang,Aod,9263111596,AnK,Aoe,Aof,Ani,AmJ,Anm,Anj,AqU,AmN,AnM,Anh,Ank,AnL,22184950408]⟩,⟨[AgH,Aq,AgJ,AP,Ag,Bn,At,HN,A2,Ai,FS,KI,HG,HD,AS,AgK,Dl,Au,Aj8],[6,AmK,Amv,31173798026,44158663552,Apx,Amw,AmM,AmL,2035329204,2145987424,AlV,8950173730,26035747562,7633697536,25996428870,-4918338975,Amu,Amx]⟩,⟨[AgH,Aq,AgI,AgJ,AP,Ag,Bn,At,Ai,KI,HG,HD,AS,Jt,AgK,DT,AgL,AZ,Aaw],[4,Aml,Al4,Al5,17774727068,20726597012,Aob,Al6,AqL,Amm,7929145338,25507123734,6392639665,106615121,26207879044,4943316362,Al7,526634744,Amt]⟩,⟨[AgH,Aq,AgI,AgJ,AP,Ag,Bn,At,A2,Iv,HD,AgK,DT,AgL,A5,FY,JS,IY,AK],[2,Ak2,AkM,AkN,11015094362,2184550122,Ak3,AkL,Alp,AkK,6287746316,15817368854,Apy,AkO,AlA,5767613906,AkI,8231203278,24107039986]⟩,⟨[AgH,Aq,AgI,AgJ,AP,Ag,Bn,At,Ap,Iv,HD,AS,AgK,DT,AgL,JS,Ab,FC,AN],[2,Ak2,AkM,AkN,AqW,10695898454,Ak3,AkL,Amk,AkK,3544011890,8511348332,10329900002,Apy,AkO,AkI,-18449701674,3023879480,Anf]⟩,⟨[AgH,Aq,AgI,AgJ,AP,AA,Bn,At,A2,Iv,HG,HD,AgK,DT,AgL,A5,AX,JT,AK],[2,Ak2,AkM,AkN,32430567113,711662276,Ak3,AkL,Alp,AkK,4775806576,Apo,10329900002,Apy,AkO,AlA,7215720105,AkI,34547575033]⟩,⟨[AgH,Aq,AgI,AgJ,AP,Ag,Bn,At,HN,A2,Ai,FS,KI,HG,HD,AS,AgK,AgL,DU],[6,AmK,Amu,Amv,31173798026,44158663552,Apx,Amw,AmM,AmL,2035329204,2145987424,AlV,8950173730,26035747562,7633697536,25996428870,Amx,4918338975]⟩,⟨[AgH,AgI,AgJ,AP,Av,Ag,Bn,Af,At,Ar,A2,FS,Iv,Ii,HD,AgM,Hv,AgN,Gv],[30,App,Apq,AqX,AqY,Apr,AqZ,Aq0,Aps,AoK,Apt,Aq1,Apu,Aq2,Aq3,-81216330048,-6926114430,Apv,Aq4]⟩,⟨[AgH,AgJ,AP,Av,Ag,Bn,Af,At,Ar,A2,FS,Iv,Ii,HD,AgM,Hv,AgN,Fp,Au],[30,Apq,AqX,AqY,Apr,AqZ,Aq0,Aps,AoK,Apt,Aq1,Apu,Aq2,Aq3,-81216330048,-6926114430,Apv,Aq4,App]⟩]
theorem AwM:FQ.allOk 18 AwL=true:=by decide +kernel
@[reducible] def AwN:_L:=[⟨[AgH,AgI,AgJ,AP,Ag,Bn,At,Ar,FS,Iv,HG,HD,AS,AgM,Hv,AgN,AK,Gl,H5],[54,2422448100,3577063788,244256363980,359625063292,393376057686,0xf17ef42ba2,1789580064,34252377328,9172209150,114572422088,314560563686,15907959028,245895091040,-12467005974,11886302718,252363656184,48838970247,Ams]⟩,⟨[AgH,AgI,AgJ,AP,Av,Ag,Bn,At,A2,Iv,HD,AS,AgM,Hv,AgN,Gl,A5,GG,JS],[2,AkM,AkN,7430924774,12401942714,13719777934,Ak3,AkL,Alp,AkK,3544011890,5487468852,9868159040,Aq5,AkO,Apy,AlA,3023879480,AkI]⟩,⟨[AgH,AgI,AgJ,AP,AA,Bn,At,A2,Iv,HG,HD,AgM,Hv,AgN,AK,Gl,A5,AX,JT],[2,AkM,AkN,32430567113,711662276,Ak3,AkL,Alp,AkK,4775806576,Apo,9868159040,Aq5,AkO,34547575033,Apy,AlA,7215720105,AkI]⟩,⟨[AgH,AgI,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,HD,AgM,Hv,AgN,Ab,FC,AN,Gv],[10,Ang,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AmN,AsG,-2308704810,Ank,Apw,AmN,Anm,AnM]⟩,⟨[AgH,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,HD,AgM,Hv,AgN,Ab,FC,AN,Fp,Au],[10,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AmN,AsG,-2308704810,Ank,Apw,AmN,Anm,AnM,Ang]⟩,⟨[AgH,AgI,AgJ,AP,Ag,Bn,At,Ap,HN,Iv,HD,AS,AgM,Hv,AgN,Ab,FC,AN,Gl],[2,AkM,AkN,13374657252,11736163274,Ak3,AkL,Amk,AlZ,AkK,2711800034,8511348332,8203735328,Aq5,AkO,-19489966494,2607773552,Anf,1639446325]⟩,⟨[AgH,AgI,AgJ,AP,Av,Ag,Bn,Af,At,Ar,A2,FS,Iv,Ii,HD,AgQ,Jb,AgN,Gu],[30,App,Apq,AqX,AqY,Apr,AqZ,Aq0,Aps,AoK,Apt,Aq1,Apu,Aq2,Aq3,-78907625238,AoL,Apv,Aq4]⟩,⟨[AgH,Bn,Af,At,Ar,KI,Ah,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,Ci,I0,AK,PZ],[7,46005773852,4987418811,134454061973,364092687,19949650604,9974816622,19949650604,50168472407,538697789,1540817019,-2516167358,314021050,463693454,9885506722,2377981550,57150209691,62096073512,18760660529]⟩,⟨[AgH,AP,Bn,Af,At,Ar,AgQ,Jb,AgN,Fq,Au,AgR,AN,Ci,I0,AK,NW,Aj9],[2,4960,AqF,Ae3,AkL,AlZ,2934048914,153913654,AkO,-1431391861,AkM,AkN,Aoa,Amk,13478678774,26291578108,AkK,AqH]⟩,⟨[AgH,AP,Av,Ag,Bn,Af,At,Ar,KI,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,Ci,Aka],[2,AqW,15163592564,13818390224,7660285506,6909198112,AkL,AlZ,AkK,AkK,3613471814,153913654,AkO,2023205695,AkM,AkN,Aoa,Amk,11092475204]⟩,⟨[AgH,Bn,Af,At,Ar,Ap,KI,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,FY,I0,AK,PZ],[4,29138961236,Ae0,Al6,Amt,Ane,9974826542,14962234853,35792567534,307827308,Al7,-2862783722,Al4,Al5,AoI,4987408311,31944775779,52583156216,9295403642]⟩,⟨[AgH,Ag,Bn,At,Ar,Ap,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,FY,GG,I0,AK,NW],[6,19949641084,Apx,Amw,AmM,AmL,14962245873,38726638488,Ak2,Amx,-4294180083,Amu,Amv,12549831276,4987416331,9974829542,25473808449,48950299698,AlV]⟩,⟨[AgH,An,Bn,At,Ap,Iv,Ah,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,JS,Ab,FC,N6],[2,9870811140,Ak3,AkL,Amk,AkK,12055361262,12055360222,27044769358,153913654,AkO,AlP,AkM,AkN,Anf,AkI,14236228846,AqN,25534044996]⟩,⟨[AgH,AP,AA,At,Ar,Ap,Iv,HG,Ii,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,AK,A4],[18,83285148632,7239148044,345739016502,936238338,6114809700,3057403050,20966613334,17056391640,38604300318,19748587526,AmK,3962100906,-4354344429,807482700,1192354596,37649493828,168398744412,97012569282]⟩,⟨[AgH,AP,Ag,Bn,Af,At,AO,Ai,KI,HD,AgQ,Jb,AgN,Fq,Au,AgR,AZ,Aaw,TD],[3,19437826986,7866659938,14175937606,7678287821,Al0,3856944468,857573940,AlO,1289765790,6980604951,Alu,Al3,131656639,Al1,Al2,394976058,AlN,12392806229]⟩,⟨[AgH,AgI,AgJ,AP,Ag,Bn,At,HN,A2,Ai,FS,KI,HG,HD,AS,AgQ,Jb,AgN,Gm],[6,Amu,Amv,31173798026,44158663552,Apx,Amw,AmM,AmL,2035329204,2145987424,AlV,8950173730,26035747562,7633697536,25072946946,Ak2,Amx,4918338975]⟩,⟨[AgH,AgI,AgJ,AP,Ag,Bn,Af,At,Ar,A2,FS,Iv,HG,Ii,HD,AS,Gy,E2,AgN],[21,942063150,1391080362,112803377292,102695850220,104786371440,11925314613,403362185919,1092278061,7133944650,9885506722,3566970225,10588855947,18133945968,3747115151,10810824217,821493155,4848280101,4622451057]⟩]
theorem AwO:FQ.allOk 18 AwN=true:=by decide +kernel
@[reducible] def AwP:_L:=[⟨[AgH,Aq,AP,Av,Bn,Af,At,Ar,Ap,Ay,FS,Iv,AhD,Ah,Ac,Au,AgR,AjM,AjN,AjO],[20,4617409620,AsH,59499009508,98787805468,46907030712,AsI,1040264820,6794233000,AqV,AqT,3397114500,49526810412,93814001424,36558326984,897203000,1324838440,Alv,4402334340,Alv]⟩,⟨[AgH,Aq,AP,Av,Bn,Af,At,Ar,AO,A2,FS,KI,AhD,Ah,Ac,Au,AgR,AjM,AjN,AjP],[6,AmK,80872087524,2479722676,33733620272,9974830582,Amw,AmM,5415888426,AmL,AlV,AlV,31247157650,40436036322,2772940832,Amu,Amv,Alv,Amx,Alv]⟩,⟨[AgH,Aq,AP,Av,Bn,Af,At,Ar,Ap,Ay,FS,Iv,AhD,Ah,Ac,AjQ,AjR,Bh,AjS,AjO],[20,4617409620,AsH,59499009508,98787805468,46907030712,AsI,1040264820,6794233000,AqV,AqT,3397114500,49526810412,93814001424,36558326984,Alv,897203000,1324838440,4402334340,Alv]⟩,⟨[AgH,Aq,AP,Av,Bn,Af,At,Ar,AO,A2,FS,KI,AhD,Ah,Ac,AjQ,AjR,Bh,AjS,AjP],[6,AmK,80872087524,2479722676,33733620272,9974830582,Amw,AmM,5415888426,AmL,AlV,AlV,31247157650,40436036322,2772940832,Alv,Amu,Amv,Amx,Alv]⟩,⟨[AgH,Aq,AP,Av,Bn,Af,At,Ar,Ap,Ay,FS,Iv,AhD,Ah,Ac,AjT,AjR,AjU,AjV,AjO],[20,4617409620,AsH,59499009508,98787805468,46907030712,AsI,1040264820,6794233000,AqV,AqT,3397114500,49526810412,93814001424,36558326984,Alv,897203000,1324838440,4402334340,Alv]⟩,⟨[AgH,Aq,AP,Av,Bn,Af,At,Ar,AO,A2,FS,KI,AhD,Ah,Ac,AjT,AjR,AjU,AjV,AjP],[6,AmK,80872087524,2479722676,33733620272,9974830582,Amw,AmM,5415888426,AmL,AlV,AlV,31247157650,40436036322,2772940832,Alv,Amu,Amv,Amx,Alv]⟩,⟨[AgH,AP,Av,Ag,AA,Bn,Af,At,Ar,Ap,FS,Iv,AjH,Ac,AgR,AjY,AjZ,EX,Aj0,AjO],[60,404360512020,97411440496,281442004272,AqV,296363416404,140721092136,1152463388340,3120794460,20382699000,41832770920,10191343500,13852228860,109674980952,2350540623,2691609000,1623974697,162432660096,13207003020,30729589737]⟩,⟨[AgH,AP,Bn,Af,At,Ar,AQ,A2,Ai,FS,KI,AjH,Ah,Ac,AF,AjY,AjZ,EX,Aj0,AjP],[3,28059365672,An9,Amj,Al0,AlN,5441494547,Ams,2707944213,AlO,AlO,Amr,13282834618,1386470416,1493688996,Al1,Al2,2445823182,Al3,1654006518]⟩]
theorem AwQ:FQ.allOk 19 AwP=true:=by decide +kernel
@[reducible] def AwR:_L:=[⟨[AgB,Aa,AQ,Ak,Ad,AA,Bn,An,AB,Ap,Av,Aq,Ar],[1,-0x29905042d58eb8,AkY,AlL,AkY,Akl,Akm,0x3b1a1471fd3140,AkZ,Ak5,0xe62aa647dcb20,Akj,Akk]⟩,⟨[AgB,Ae,Am,AA,Bn,An,AM,AB,Ai,A2,Pc,WJ,A0,Gw],[3,0x181b70652f04d20,AnE,AkE,AkW,0x187bdc0162c6b00,0x89673f1ad3a9c0,Ak1,4845531771247328,Alj,AkC,AkD,0x4d0843a5612d80,0x414185629be83e]⟩,⟨[AgB,Ae,Am,AA,Bn,An,AM,AB,Ai,A2,Pc,AiQ,A0,Gw],[3,0x181b70652f04d20,AnE,AkE,AkW,0x187bdc0162c6b00,0x89673f1ad3a9c0,Ak1,4845531771247328,Alj,AkC,AkD,0x4d0843a5612d80,0x414185629be83e]⟩,⟨[AgB,NZ,AK,AA,Bn,Af,An,AB,AM,A2,Pc,AiT,AP,E0],[3,0xbf37f0b1de26c0,0x1dd3cd56920ff80,AkE,4838780135183008,5612376021971168,0xc53eaa751a44a0,Ak1,AnF,Alj,AkC,AkD,0xc27f15a1122660,909269755907248]⟩,⟨[AgB,A2,Ae,Am,An,AA,Bn,A0,AB,Ai,Pc,AiT,Ab,E0],[1,Ak5,0x80925770fac460,Ana,0x8294955cb97900,Akl,Akm,AlL,AkZ,AnG,Akj,Akk,-0x89673f1ad3a9c0,4788358874264096]⟩]
theorem AwS:WidePrice73.allOkay73 13 AwR=true:=by decide +kernel
@[reducible] def AwT:_L:=[⟨[AgB,AgC,Ax,Az,AA,Bn,Ad,Ak,Ap,Av,Pc,AgD,AcL,Ee],[1,AkH,AkY,Asg,Akl,Akm,AkY,AnD,Ak5,0x348401e7d6d220,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,AgE,Ax,AgF,Az,AA,Bn,Ad,Ak,Ap,Av,Pc,AgD,Ag,Ee],[1,AkH,0x97b3f8172bad0,AkG,Asg,Akl,Akm,AkY,AnD,Ak5,0x3e0c57c8ad13e0,Akj,Akk,AkG,Ak0]⟩,⟨[AfZ,An,Ak,Ad,AA,Aa,AB,Ap,Ay,Aq,Ar,As],[1,AoO,Ann,Ano,Akz,0x3689a807665047fc4471398bd2a5d910,AkB,Ak8,Ano,Ako,Akp,Akq]⟩,⟨[AfZ,Ae,Am,Ag,AA,An,A0,AB,Ai,A2,JA,IN,Ch,Jk],[1,Aom,Ano,0xce9dcd82fdde7b62371c1a7b80d1c000,Akz,0x30fb06672483f69684db2df028d8cd400,Ann,AkB,Alw,Ak8,Ako,Akp,Akq,Ari]⟩,⟨[AgB,Av,Ae,Aiu,AR,AA,Bn,Aiv,Ag,AB,A5,A2,Pc,AgD,Ee],[1,0x3d6bc41dd090530,0x64066c2ddb8610,AkY,0x164f1b189f4b6e0,Akl,Akm,AkY,0x42c6003a666c020,AkZ,Aln,AkY,Akj,Akk,-0x437bea96f3e04e]⟩,⟨[AgB,Aiw,AgF,Ae,Ad,Ag,AA,Bn,AdF,Ap,Ay,Pc,AgD,An,Ee],[3,AkZ,84506847322384128,73774138457858048,Amd,Asa,AkE,AkW,Asb,Alj,Aqk,AkC,AkD,0xf3088462b79c80,-0x8471ca465ca99a]⟩,⟨[AgB,Aix,Ad,Av,Ak,AA,Bn,AR,Ax,A2,Pc,AgD,AcL,Ee],[1,AkH,Aln,0x2ae17f48398280,0x6209229ac2d810,Akl,Akm,8623888808213040,Asc,Ak5,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,Aiy,Ak,AgF,AA,Bn,AR,Ag,Az,A5,A2,Pc,AgD,Ax,Ee],[1,AkH,0x619941ec07c160,AkG,Akl,Akm,8746899603067104,AkG,4697765959189952,Aln,AkY,Akj,Akk,Am6,Ak0]⟩,⟨[AgB,Aiz,Av,Ak,AA,Bn,Ap,AgF,AgE,Ad,Ax,Pc,AgD,Az,Ee],[1,Ame,0xe62aa647dcb20,AlL,Akl,Akm,Ak5,Ape,Ame,AkY,Asd,Akj,Akk,0xd165f6386f0,Ak0]⟩,⟨[AgB,AiA,A5,Av,Ad,VG,AA,Bn,Ak,Az,A2,Pc,AgD,Ag,Ee],[1,AkH,574357159818480,AlL,6679163558729344,Aql,Akl,Akm,Aqm,0x2ae58273c427e0,0x4d1414fcea7d0,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,AiB,Ag,Ap,AA,Bn,Az,Ak,Av,Ad,Ay,Pc,AgD,AgF,Ee],[3,Ame,AlC,Alj,AkE,AkW,Ase,Aqn,0xf3088462b79c80,Amd,Aqk,AkC,AkD,Ape,AmI]⟩,⟨[AgB,AiC,Ap,Ag,AgF,Ad,AA,Bn,Az,Ak,Ay,Pc,AgD,Av,Ee],[3,Apf,Alj,AlC,AkG,Amd,AkE,AkW,0x7264068a0b1500,81823670106252608,Aqk,AkC,AkD,79140492890121088,AmI]⟩,⟨[AgB,A2,Az,Ak,AA,Bn,Ad,AiD,Ax,Av,Pc,AgD,AcL,Ee],[1,Ak5,0x4988e408c32210,Aqo,Akl,Akm,Aln,AkH,Asc,0x682842723776e0,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,Aiy,Ak,Ax,Ae,AA,Bn,Az,A5,Av,A2,Pc,AgD,AgF,Ee],[1,AkH,Aqo,Am6,AkG,Akl,Akm,0x394c3003cc9860,Aln,Asf,AkY,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,AgC,Az,Ax,AA,Bn,Ad,Ak,Ap,Av,Pc,AgD,AcL,Ee],[1,AkH,Asg,AkY,Akl,Akm,AkY,AnD,Ak5,0x348401e7d6d220,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,AgF,AgE,A5,Ax,AA,Bn,Az,Ak,Av,A2,Pc,AgD,Ae,Ee],[1,AkG,AkH,Aln,AnX,Akl,Akm,28779481599456,AnD,0x4f481426e9740,AkY,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,AiE,AiF,Av,AA,Bn,A5,Ak,Ad,A2,Pc,AgD,Ax,Ee],[1,Ame,Ame,5361942770343456,Akl,Akm,0xdf4cb4b880720,AnD,0xbd03e9a44c450,4709949869029888,Akj,Akk,0x23bf420b237690,Ak0]⟩,⟨[AgB,AiG,Ax,Az,Ak,AA,Bn,Ad,AiE,Ap,Av,Pc,AgD,AcL,Ee],[13,AkZ,99090490366469776,0xe0ae04fbb8e350,0x472efed3df94b40,Ash,Asi,Asj,AkH,Ask,0x25e7169bf369da0,Asl,Asm,0x68dbb0a934d340,Asn]⟩,⟨[AgB,AiB,Ak,Ag,AA,Bn,Av,AgF,Az,Ad,A2,Pc,AgD,Ax,Ee],[3,Ame,Aqn,AlC,AkE,AkW,0xa97bbf2a188a60,Ape,0x3a8cf82c0f0870,Aly,Alj,AkC,AkD,0x24c6629c4f8910,AmI]⟩,⟨[AgB,AiH,Ax,AiE,Az,AA,Bn,Ad,Ak,Ap,Av,Pc,AgD,AcL,Ee],[7,Ame,0xb4c2c3142e30b0,AkH,0x810c23f7052830,0x2455e388238232,0x56a2f74d399d80,0xc7d36ed5dab430,0x279ce38b6dd8ec0,5471348323329056,0x16f9c0d56dfbee0,8712020681182385,9339955343228678,Aso,-0x8b76e59ad18602]⟩,⟨[AgB,AiC,Az,AgF,Ak,AA,Bn,A5,Ag,Av,A2,Pc,AgD,Ax,Ee],[3,Apf,Asp,AkG,81823670106252608,AkE,AkW,Aly,AlC,0x34fedb4aa4ccc0,AlM,AkC,AkD,Amd,AmI]⟩,⟨[AgB,Ax,Ak,Az,VG,An,AA,Bn,AiI,AiD,A5,A2,Pc,AgD,Ee],[1,0x5cef3593dfda0,Asq,Asr,0xd278ba9a77800,Ass,Akl,Akm,0x23d76d342531c0,AkH,Aln,AkY,Akj,Akk,Ak0]⟩,⟨[AgB,AgC,AiI,Av,Ax,AA,Bn,Az,Ad,A2,Pc,AgD,Ak,Ee],[1,AkH,AkG,0x2ef63f2d31ec60,Asc,Akl,Akm,4599122984015760,Aln,Ak5,Akj,Akk,AnD,Ak0]⟩,⟨[AgB,AiE,AiF,Ax,AA,Bn,Az,Av,Ad,A2,Pc,AgD,Ak,Ee],[1,Ame,Ame,6133585880510320,Akl,Akm,0xdf4cb4b880720,0x2ef63f2d31ec60,Aln,Ak5,Akj,Akk,AnD,Ak0]⟩,⟨[AgB,AiG,AiI,Ad,Av,AA,Bn,AiE,Az,Ap,AQ,Pc,AgD,Ak,Ee],[13,AkZ,0x68dbb0a934d340,Asj,0x25e7169bf369da0,Ash,Asi,AkH,0x16f00ea5038e360,Ask,0x8e52e554800010,Asl,Asm,0x472efed3df94b40,Asn]⟩,⟨[AgB,AiH,AiI,An,Av,VG,AA,Bn,A5,Ad,A2,Pc,AgD,Ak,Ee],[3,Apf,0x55cb04e7884fc0,0x39320345058a80,6694708054570048,0x26215783590700,AkE,AkW,381482871389680,0x4bf428ca5ce460,0x9af98ff00d690,AkC,AkD,Aqp,AmI]⟩,⟨[AgB,AiJ,A5,Ae,Ax,Ak,AA,Bn,VG,Av,AQ,A2,Pc,AgD,Ee],[1,AkH,Aln,AkG,AkG,Aqm,Akl,Akm,Aql,6761090341608128,0xe3254127a54c0,AkY,Akj,Akk,Ak0]⟩,⟨[AgB,AR,A2,Az,AA,Bn,AiD,Ax,A5,Ak,Pc,AgD,AcL,Ee],[1,Ass,AkY,Asr,Akl,Akm,AkH,AnX,Aln,Asq,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,AgF,Aiy,Av,Ax,AA,Bn,Az,Ag,A5,A2,Pc,AgD,Ak,Ee],[1,AkG,AkH,Asf,Am6,Akl,Akm,0x2fc3da22f656a0,AkG,Aln,AkY,Akj,Akk,Aqo,Ak0]⟩,⟨[AgB,AiK,AiF,Av,AR,AA,Bn,Ak,Ax,A5,A2,Pc,AgD,Ag,Ee],[11,Apg,0x7a044b3de9b00,0x4752613751d200,0x358dc487280240,0x391940fa80f12a,0x8824a93035f780,0x3faafd5e80ac780,0x1a24ed67245b460,79788727904026064,88386560983543152,0x30a34599f70acd,0x3424b84790ec2e,0x4c42af06b20e00,-0xdb288d61001bba]⟩,⟨[AgB,AiG,Ax,Az,Ak,AA,Bn,Ad,AiK,Ap,Av,Pc,AgD,AcL,Ee],[25,0x3d02259ef4d80,0x2b6994dcc609250,0x1c6131e88796090,0x88b54adcf89cb40,0x81c5080ac7f58e,87092967976284800,0x2c9a9f98e0d15d0,AkH,0x456c021d0d37e0,0x4885ed196966920,0x6e8a585deba42f,0x7681ffe877ea3a,0xe4c80d14162a00,-0x1f2165896a327be]⟩,⟨[AgB,AiB,AQ,Av,Ax,AA,Bn,Ak,AgF,A5,A2,Pc,AgD,Ag,Ee],[3,Ame,5280015987464672,0xedd83c74bc5c0,Ase,AkE,AkW,Aqn,Ape,Aly,AlM,AkC,AkD,AlC,AmI]⟩]
theorem AwU:WidePrice73.allOkay73 14 AwT=true:=by decide +kernel
@[reducible] def AwV:_L:=[⟨[AgB,AiH,Ax,Az,Ak,AA,Bn,Ad,AiK,Ap,Av,Pc,AgD,AcL,Ee],[13,AkH,99090490366469776,73974440074013264,0x4991144c1525240,Ash,Asi,Asj,AkH,Ask,0x2aab418c5e8aba0,Asl,Asm,0x7264068a0b1500,Asn]⟩,⟨[AgB,AiC,AR,Av,Ax,AA,Bn,Ak,AgF,A5,A2,Pc,AgD,Ag,Ee],[3,Apf,Asp,0x3461ced1fa7980,Amd,AkE,AkW,81737331661454240,AkG,Aly,AlM,AkC,AkD,AlC,AmI]⟩,⟨[AgB,AiK,Ak,Ae,AiL,AA,Bn,An,AE,Ai,A2,Pc,AgD,Sz,Ee],[1,AkH,0xe487da5b6bd40,0x6d85aedad8e640,557761588058960,Akl,Akm,0xb9c85de18af440,0xbe8c88d1f61520,0x2d983bd39f84f0,Ak5,Akj,Akk,0x4e3df704056950,Ak0]⟩,⟨[AgB,A2,Az,AA,Bn,Ax,AiD,AR,A5,Ak,Pc,AgD,AcL,Ee],[1,AkY,Asr,Akl,Akm,AnX,AkH,Ass,Aln,Asq,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,AgF,Aiy,Ak,Ae,AA,Bn,Av,Ax,A5,A2,Pc,AgD,Az,Ee],[1,AkG,AkH,Aqo,AkG,Akl,Akm,Asf,Am6,Aln,AkY,Akj,Akk,0x394c3003cc9860,Ak0]⟩,⟨[AgB,AiM,AiF,Av,AR,AA,Bn,Ak,Ax,A5,A2,Pc,AgD,Ag,Ee],[5,402476582419728,939112025646032,0x391df36b504fa0,8864223360424720,Am7,Aqq,0x1d4e395ed9fa5f0,0xbe23d5d6d9dda0,0x80d9317cfff930,Ast,Am8,Am9,Aso,-0x639e11b7ba3b26]⟩,⟨[AgB,AiG,Ak,Az,Ax,AA,Bn,Ad,AiM,Ap,Av,Pc,AgD,AcL,Ee],[19,Apg,0x67f224d86c18b40,95526196247863792,0x21e6275fb519ff0,0x629ffbdf3bcf1a,0xeb280cf62eab80,0x21e6275fb519ff0,AkH,0x34c2b9ed1e86a0,0x373681daae68360,0x5402be09f08705,0x5a10e135cbc67e,0xb51e5fafe6e140,-0x17a8bdced5d472a]⟩,⟨[AgB,AiB,Ax,Av,AQ,AA,Bn,Ak,AgF,A5,A2,Pc,AgD,Ag,Ee],[3,Ame,Ase,0xedd83c74bc5c0,5280015987464672,AkE,AkW,Aqn,Ape,Aly,AlM,AkC,AkD,AlC,AmI]⟩,⟨[AgB,AiH,Ak,Az,Ax,AA,Bn,Ad,AiM,Ap,Av,Pc,AgD,AcL,Ee],[5,0x5b83386e6f44,0x1c4b7df5e0bf840,0x61f6e01d85c4a0,Ast,Am7,Aqq,Ast,Ame,Aoz,73909212542016160,Am8,Am9,Aso,-0x639e11b7ba3b26]⟩,⟨[AgB,AiC,Ax,Ag,AR,AA,Bn,Ak,AgF,A5,A2,Pc,AgD,Av,Ee],[3,Apf,Amd,AlC,Asp,AkE,AkW,81737331661454240,AkG,Aly,AlM,AkC,AkD,0x3461ced1fa7980,AmI]⟩,⟨[AgB,AiN,Av,Ad,Ag,AA,Bn,Ak,AiO,AiL,AR,Pc,AgD,Ax,Ee],[1,Amf,0x442709e8cf04d8,5080730472876104,382061103601336,Akl,Akm,0x69d67f27a7a278,Amg,AnY,6147782877239496,Akj,Akk,5716526813220312,Asu]⟩,⟨[AgB,BH,AgF,Ae,Ad,A5,AA,Bn,AdF,Ai,Az,Pc,AiP,An,Dh],[3,AkZ,Asb,0x16ad63837547c20,Aqk,0x256cf81f404960,AkE,AkW,Asb,0x5061579cf68520,9573099533275104,AkC,AkD,0x823e08c94f04a0,-0x8471ca465ca99a]⟩,⟨[AgB,Aix,Ak,Av,Ag,AA,Bn,AR,Ax,A5,A2,Pc,AiP,AgF,Dh],[1,AkH,0x7bce2c808fa380,0x3469d5290fc440,AkG,Akl,Akm,0x4de57af322ec0,Am6,Aln,AkY,Akj,Akk,AkG,Ak0]⟩,⟨[AgB,AiE,Ad,Av,Ak,AA,Bn,An,AP,Ap,Ay,Pc,AiP,AgF,Dh],[1,AkH,Ana,9386708594540736,0x3469d5290fc440,Akl,Akm,AkG,Aql,Ak5,Ana,Akj,Akk,AlC,Ak0]⟩,⟨[AgB,AiJ,A5,Ae,Ax,Ak,AA,Bn,VG,Av,AQ,A2,Pc,AiP,Dh],[1,AkH,Aln,AkG,AkG,Aqm,Akl,Akm,Aql,6761090341608128,0xe3254127a54c0,AkY,Akj,Akk,Ak0]⟩,⟨[AgB,AiK,Ak,Ae,Ad,Az,AA,Bn,AgF,Ap,Ay,Pc,AiP,An,Dh],[1,AkH,0xe487da5b6bd40,0x510add22a7d440,AnX,0x98c590c60e720,Akl,Akm,0x4c42af06b20e00,Ak5,Am6,Akj,Akk,0x510add22a7d440,Ak0]⟩,⟨[AgB,AiM,Ak,Ae,Ad,AP,AA,Bn,AgF,Ap,Ay,Pc,AiP,An,Dh],[1,AkH,9386708594540736,0x2ae9859f4ecd40,AnX,0x98452b54b9c60,Akl,Akm,Asa,Ak5,Am6,Akj,Akk,9395531918379904,Ak0]⟩,⟨[AgB,AiN,AR,Ax,Ag,Ad,AA,Bn,Ak,AiO,Av,AiL,Pc,AiP,Dh],[1,Amf,6147782877239496,5716526813220312,382061103601336,5080730472876104,Akl,Akm,0x69d67f27a7a278,Amg,0x442709e8cf04d8,AnY,Akj,Akk,Asu]⟩,⟨[AgB,BH,AR,Ae,Aiu,AiN,AA,Bn,Ak,Av,Ax,Ad,Pc,AiP,EZ],[3,97702648630876,0x573737a18ca394,0x627c60fe09c5e8,0x4ad9f03e8092c,0x4ad9f03e8092c,AkE,AkW,0xc2d41b81a2ecf4,0x6a97e3ba5aff00,0x355fc07fa574e0,0x57b8eacf5b9118,AkC,AkD,0x2c0013ee974cfa]⟩,⟨[AiU,An,Bm,Ah,AM,Af,AA,Bn,AB,Ai,A2,DX,Mc,AP,DM],[1,0x82f013ac999360,0x440bf2b707c880,0x80edd5c0dadec0,0x269e2c58606420,0xaf41c30c94be0,Akl,400567037184672,AkZ,0xcebe7733932c0,Ak5,Akj,Akk,0x47d5ff3a9c6220,0x59f70a8366af28]⟩,⟨[AiU,Af,Ee,An,AA,Ao,Ah,Bm,AB,Ai,A2,DX,NF,Az,DM],[3,AlL,Asv,Aqs,AkE,An5,Aqt,Anb,Ak1,AnF,Alj,AkC,AkD,Aqu,Aqv]⟩,⟨[AiU,AB,Af,Ah,Ey,BJ,Ao,Ai,An,AA,A2,Ar,NF,AO,Bp],[1,AkZ,0xba61f9aeed5b0,0x61f902c9bad070,8935884493709860,0x2e20daeaa8e1d8,0x867bba8abb0dc,0x4908aa7d35320,0xa97383b4771830,Akl,Ak5,Akj,Akk,0x2ef98923c643c0,0x92208867bf1ac]⟩,⟨[AiU,A1,AQ,AH,Ah,Do,Ao,Af,An,AB,Ac,A2,D2,Ai2,ON],[27,0x2b7c80b3c9974d0,0x58f6439088a08a0,0x41a5e424122d30,0xb94e7d931212d80,0x451505ffbd924be,0xb1d74f3c52cbe0,0x20002bff87a2b60,0x10670b66b66349f0,0x3379cfbe1e9640,0xa4649974b6fe18,0x4af9c4d7b21da0,0x8c26b6c3f6ad0a,0x7ffd0a2406a0ce,0x77623679ea033d]⟩,⟨[AiU,AB,Av,Af,AN,KA,H0,Do,Ao,BU,D2,A2,DX,IQ,Di],[3,Ak1,0xed57d70367b00,0x8ef501d5788f80,AnF,Aqp,88449686363702624,AsD,0x69d3bc6b3b4c00,AnE,AkE,Alj,AkC,AkD,-0xd4d9bf771191a]⟩,⟨[AiU,D2,H0,An,AN,AB,Do,Bn,HY,AK,Di,A2,DX,IQ,Ah],[1,Akl,Ana,0xbbac6be2f7f5a0,AnG,AkZ,Aqx,Akm,AlL,0x80925770fac460,0x77a8c29f9ae42,Ak5,Akj,Akk,Ana]⟩,⟨[AiU,EU,Ah,Do,D2,Ao,AB,Az,An,Af,A2,DX,NO,AN,Dk],[3,Anb,76302285432071168,AsD,AkE,An5,Ak1,0x8ef501d5788f80,0x1e58408faef7b40,AlL,Alj,AkC,AkD,AnF,Asv]⟩,⟨[AiU,L0,AB,AZ,Af,Az,Do,Ai,D2,An,Ao,AW,DX,NO,Dk],[3,Anb,Ak1,Alj,AlL,AnE,AsD,76302285432071168,AkE,Aqp,An5,0x63cd02a7ff2e20,AkC,AkD,Asv]⟩]
theorem AwW:WidePrice73.allOkay73 14 AwV=true:=by decide +kernel
@[reducible] def AwX:_L:=[⟨[AfZ,B4,Az,Ak,AA,Ag,CG,A5,A2,JA,IN,Nu,Av,Ed],[1,Amy,AsY,AsX,Akz,AnN,Ala,Alo,AkJ,Ako,Akp,Akq,AsZ,Amn]⟩,⟨[AfZ,Ag,AR,Ad,Cn,Bd,AA,Ak,D0,Av,AgS,JA,IN,Nu,Ed],[1,AsJ,0x102ef2669d55510d6daf68b0a46741c000,0x4356de23000dccebb5be05258da0000,0x21ab6f118006e675dadf0292c6d0000,0x1ca391b922a5de86beeb3070589b6c000,Akz,0x5a43fd04f0f73d8605c6a5bb12334c000,AkB,0x84c1d0b20c7c676f8fb32f0885e0ac00,AsK,Ako,Akp,Akq,Aq6]⟩,⟨[AfZ,Ay,Az,Av,Ag,AA,Bd,Ed,Ak,BR,JA,IN,Nu,Ad,AgT],[1,0x677130bb43d5330914ee2567efce08000,0x33c96e152aaa9cf7c5648235414a6c000,0x1396550bdf4a64d496b0982820d6956c00,0xd79380cedcf2413c84681ac8204e8ac00,Akz,AkB,-0xaa7f1d65da91aa5573d747afba9809bc,Apz,AkB,Ako,Akp,Akq,AsL,Ak8]⟩,⟨[AfZ,Cm,AR,Ag,Cn,Av,AA,D0,Ak,Ad,Bd,JA,IN,Nu,Ed],[1,0x13449b0f83c3f2e271c09ef8fec60800,0x6661ba8bc6bcfb66feb97f63306b1b000,0xb218b383d9f692e2836cabe2cd8f31400,0x75b6594e2e981fb60831a9ff25113000,0xa60dd29a279c1b14fc5448872e536c400,Akz,Aq7,0x57db69a3007ebf29b78e91dbf25a8b000,0xeb6cb29c5d303f6c106353fe4a226000,0x1569d793513c6371d442f4d2f91129000,Ako,Akp,Akq,-0x209a91dce5fd9a1f6a4993486902569bc]⟩,⟨[AfZ,Cm,CG,Ae,Ax,Ag,AA,CL,A5,A2,JA,IN,Nu,Ad,Ed],[3,AkB,AsM,AsN,ApA,AsO,Ak4,Aog,AsP,ApA,AkP,AkQ,AkR,AsQ,AsR]⟩,⟨[AfZ,Cx,Ad,Av,Ag,AA,AR,BZ,Ap,Ay,JA,IN,Nu,BK,Ed],[1,Amy,AsS,0x1ca23bcad91e1d8b1d58611b22a63ac00,0x72f1f343758fcdd2bbaa8f73e4cceec00,Akz,AmO,0xfca7d6241ea26650b7119869ce486000,Ak8,0x5ebef04d8b7ce65e44a69927ad5b24000,Ako,Akp,Akq,0x3c5a37ecb7fa32374ba84280252b48000,Amn]⟩,⟨[AfZ,B4,Ak,Ag,AA,AR,Az,A5,A2,JA,IN,Nu,CG,Ed],[1,Amy,0x3c6bb89b657e1628575f19ac098948a00,AnN,Akz,0x746b52c04aeae572386f786cf05e57600,0x54f95959221e608a38faf3b77f514ca00,Alo,AkJ,Ako,Akp,Akq,Ala,Amn]⟩,⟨[AfZ,CY,Ax,Ag,AA,Ad,CG,B3,A5,A2,JA,IN,Nu,Az,Ed],[5,AoP,0xcea696bbaa87c1fb8ea350c03a8974e00,Aq8,Alq,0xeb7305a98e7eb306d8e11c7e36399b200,AoQ,AoR,0x96daec1d8837c598e559459097a6ae00,0x34415de87afc433d36db7dfefb9cbce00,Ald,Alk,Ale,0x4682c5cc342530ac312fc43a514b57200,AmP]⟩,⟨[AfZ,B2,Ag,Ad,Av,AA,BZ,Az,A5,A2,JA,IN,Nu,Ak,Ed],[1,Amy,AnN,AoS,AsT,Akz,ApB,0x81779334eaaa886b6d7b4585233a0e000,0x22971f1afa8716c313db1ba4ca3fb0000,ApB,Ako,Akp,Akq,Aq9,Amn]⟩,⟨[AfZ,Cc,Ag,CG,Ax,AA,Az,Ak,Ad,A2,JA,IN,Nu,Av,Ed],[3,Aoh,Amo,AkJ,AlW,Ak4,0x106022dae0e65b221ddd2a7e66d5b5a000,Ara,AlQ,AlW,AkP,AkQ,AkR,0x1da8015c8927377d9b22490ae94f2a8400,Amz]⟩,⟨[AfZ,Ca,Ag,CG,Ak,Av,AA,Az,Ap,JA,IN,Nu,Ad,Ed],[3,ApC,Amo,Ala,AsU,0x280f97631593595d2e910b3a7cb7194400,Ak4,AsV,AlW,AkP,AkQ,AkR,Alf,Amz]⟩,⟨[AfZ,Cy,Ax,Az,Ag,AA,Ad,B7,Ap,Ay,JA,IN,Nu,BK,Ed],[5,0xb0d70b5bb068fb9a8fce9218f9e7a000,0x2af598155af7116ad8c19b2aefb07b2e00,0x6df56ec99b10f9e20642099e266167200,0x1228909c2a5ee100db53b5f47282ad5c00,Alq,0x1e48e1b06cc16c99b52abc24b1854c5200,AsW,Alt,0x189b36ee98537a6ae85de4f9bccfcda400,Ald,Alk,Ale,0x16ce6fffba140b5a33ba083ddd14cb4000,AmP]⟩,⟨[AfZ,B4,Ak,Az,AA,Ag,CG,A5,A2,JA,IN,Nu,Av,Ed],[1,Amy,AsX,AsY,Akz,AnN,Ala,Alo,AkJ,Ako,Akp,Akq,AsZ,Amn]⟩,⟨[AfZ,Cy,B6,Az,Ax,AA,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[5,AoP,AoR,0x1aa3f41252db4f2e73490cc8ae8f63200,As0,Alq,Arb,Arc,Alt,Ard,Ald,Alk,Ale,AoQ,AmP]⟩,⟨[AfZ,CG,B3,Ax,Av,AA,Ag,Ak,A5,A2,JA,IN,Nu,Az,Ed],[1,Ala,Amy,AkJ,0x3c37368f5cf26a55343a94285c6f46c00,Akz,AnN,As1,Alo,AkJ,Ako,Akp,Akq,Ala,Amn]⟩,⟨[AfZ,Cy,B5,Ak,AA,A5,Ag,Az,Av,A2,JA,IN,Nu,Ax,Ed],[1,Aoh,Aoh,As1,Akz,Alo,AsT,0x1593edde271c6c11e7948b963089ad000,0x1f71f96728cc84e7ff7484b5710d0ac00,AkJ,Ako,Akp,Akq,ApD,Amn]⟩,⟨[AfZ,Cd,Ax,Az,Ag,AA,Ad,Cy,Ap,Ay,JA,IN,Nu,BK,Ed],[15,AsW,0x74615c3e2c76c10c0105dec7304b8a8a00,0x713fa6e6af0dcb6cc7d85849086891600,0x53a3032e3ec90527d238ad8e74ab231400,AoT,0x460646637436db203ac1f538b69b63f600,0x1728c88613ee863626c45f9cfca382000,Aoi,0x2028e77024df99e6ef9d30827a8666ec00,Aoj,Aok,Aol,0x33c16aa752fe331de42f7fc218e12dc000,As2]⟩,⟨[AfZ,Cc,Ak,Ag,AA,Av,CG,Az,A5,A2,JA,IN,Nu,Ax,Ed],[3,Aoh,Ara,Amo,Ak4,0xb4a5a3ae16d73eff9cafbc79154dd4400,AkJ,Ano,AlQ,Alf,AkP,AkQ,AkR,Alf,Amz]⟩,⟨[AfZ,Cb,Ax,Cy,Az,AA,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[5,0x79e1fb32265748b4c57215b3273c000,0x27afa676622f7956fdf42ad5c002beae00,0x8ac06cdc046db4e2121aeb50fda4e000,0x15e120425d5be657639297efaf070b200,Alq,Arb,Arc,Alt,Ard,Ald,Alk,Ale,0x117341b5c5e4b568420cc4c9bd9b684000,AmP]⟩,⟨[AfZ,Ca,Ak,CG,Az,AA,A5,Ag,Av,A2,JA,IN,Nu,Ax,Ed],[3,ApC,AsU,Ala,Alf,Ak4,AlQ,Amo,0x127ba984ee76ed4b46fc7fa44c2d6c4400,Alf,AkP,AkQ,AkR,Alf,Amz]⟩,⟨[AfZ,Cv,Ag,Ae,Av,AA,Ak,BZ,A5,A2,JA,IN,Nu,Ax,Ed],[1,Amy,As3,AoS,As4,Akz,Aq9,ApB,Alo,AkJ,Ako,Akp,Akq,AoS,Amn]⟩,⟨[AfZ,Cu,Ax,Az,AA,Ad,B7,Ag,Ay,Ap,JA,IN,Nu,BK,Ed],[5,0x75e4b23d2045fd11b5346165fbefc000,0x3678ed7d531de7219373b8ade54ae4ee00,0x182457088deb5030386f4cde52cdb51200,Alq,0x2531482201a5866dbec8cdd9ab48589200,0x7045370480e92e57f0fc1a315f222000,0x8f2b2af63d9693b792b9e587ad3f25c00,0x266c03d1c21bae12fb9a0863b055e62400,Alt,Ald,Alk,Ale,0x293a2bd9471efae4f80a3775cc72414000,AmP]⟩,⟨[AfZ,B6,Ag,DA,Az,AA,Ax,Ad,Ap,Ay,JA,IN,Nu,BK,Ed],[5,AoR,Arc,AoP,0xdba27b1a4e49ad9c6102d43a3d3749200,Alq,As0,Arb,Alt,Ard,Ald,Alk,Ale,AoQ,AmP]⟩,⟨[AfZ,B3,Ag,CY,Az,AA,Ax,Ad,Ap,Av,JA,IN,Nu,CG,Ed],[5,AoR,Aq8,AoP,As5,Alq,As6,ApE,Alt,As7,Ald,Alk,Ale,AoQ,AmP]⟩,⟨[AfZ,Cu,B5,Az,Ax,AA,Ak,Ag,AR,A5,A2,JA,IN,Nu,Ed],[11,AmQ,ApF,0x110fe5837c7e68920b4fd158f52aae6e00,As8,0x318a002a8ff630170eca0b737c207a8d7,0x1874f29af6d02f02e4bbc87a0acc0e4e00,0x731f62399587c5026b23cd723ab83a6400,0x20631b999d22b9c1a76499348f6628b200,0x21abb2685e29e683a7cab850cbf58da000,As8,0x4b383a3f71cd25acb4d322de6374991c0,0x2d9d5449923b921a1437bab59bd12eb8b,0x210c15c71edeedfeb313ff54e46b68cab,-0x13319f7d8f80b0f51e8bf340c150412b14]⟩,⟨[AfZ,Cd,Ax,Az,Ag,AA,Ad,Cu,Ap,Ay,JA,IN,Nu,BK,Ed],[5,0x1c114dc1203a4b95fc3f068c57c88800,0x2a697e145744daa72110a3dd9792ba7e00,0x8cae082f04b6eda327cd54992cc0ab200,0x1caedd5b2e826660ee87eef3288cf1fc00,Alq,0x16f07ea5ef47ec0b94b0cc8666b4838200,0x3dc216badfd165e5bcb6544d4c5eb000,Alt,0x9ea70d99d60794ea76a05bd272e3c0400,Ald,Alk,Ale,0x17af5b4092fa8ba73a62d35e1594ec4000,AmP]⟩,⟨[AfZ,Cc,Ax,Az,Ag,AA,Ak,CG,AR,A5,A2,JA,IN,Nu,Ed],[3,Aoh,Alf,ApG,Amo,Ak4,ApH,AkJ,As9,AlQ,Alf,AkP,AkQ,AkR,Amz]⟩,⟨[AfZ,Cb,Ax,Cu,Az,AA,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[65,0xa867d286c15dc583e97a274a0eb33000,0x244f5a70a1e7c9634dde2cb28b708f7d600,0x3cb42fa041efff22e7ebc6f36ef822000,0x6deab28006cb854520ecfbb686a535ca00,0x124bb184152aebf13e306fdd8f4bfeb725,0x1387737e9390496f8b71264267bbe82aa00,0x1585faaa937e3fe27c8b71fb286009fac00,0x22cbfe4f64022198f8eccdd6d4bbe2a000,0x9d694e0522a15dc2d4924d418680b65400,0x1bc7acc8e2c1952fc8999ce0ad753e5d40,0x10d8a666cebbd1982d48f20bcc748712c1,0xc347696a1382670f968d7069ffef0e221,0x149d5270657e6a28b2415f8e4bd24a98000,-0x716b0b88db9b5b79e30c6edbbc200cb8bc]⟩,⟨[AfZ,Ca,Ax,CG,Az,AA,Ak,Ag,AR,A5,A2,JA,IN,Nu,Ed],[3,ApC,Alf,Ala,ApG,Ak4,ApH,Amo,Ata,AlQ,Alf,AkP,AkQ,AkR,Amz]⟩,⟨[AfZ,Cw,Ax,Az,AA,Ap,B7,Ad,Ay,Ag,JA,IN,Nu,BK,Ed],[25,0x2c35c2d6ec1a3ee6a3f3a4863e79e8000,0x130992c2f5668a6dab8ceee075d5a072600,0x562bb2f2dd240fccea1627cebd354c1a00,Are,ApI,Atb,0xac259bc6de736c7ca6afe1d664e3a25a00,0xa47a795276f9ff0ec389e31e8aa14db400,0x3f2939468049fdb4222a46f2558131cc00,Arf,Arg,Arh,0xd2bdca34c6dda25b8947211afa12a3c000,Atc]⟩,⟨[AfZ,Cw,B6,Az,Ax,AA,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[15,0xf7085aeb7f459796f2d95135317ac000,Atb,0x110ea633ef4004bf94794edcb9a560f600,0x97940ce6b7982269f61acfa83b7ae08a00,AoT,0x481b830e6f9e98fe51a1c857a6670a7600,0x4f7889d847f9896ba47907509513d61400,Aoi,0x245360c61baf15a31d5cd6c05a1db3ec00,Aoj,Aok,Aol,Atd,As2]⟩,⟨[AfZ,B3,Az,CY,Ax,AA,Ad,Ag,Ap,Av,JA,IN,Nu,CG,Ed],[5,AoR,As5,AoP,As6,Alq,ApE,Aq8,Alt,As7,Ald,Alk,Ale,AoQ,AmP]⟩]
theorem AwY:WidePrice73.allOkay73 15 AwX=true:=by decide +kernel
@[reducible] def AwZ:_L:=[⟨[AfZ,Cw,B5,AR,Ax,AA,Ak,Ag,A5,A2,JA,IN,Nu,Az,Ed],[1,0xdcf508e2d82d48656c5780e338b5000,0x2039114bbf869a8eca776d7678451000,0x3ae0d86fe29f1a97cee359871999df600,AkJ,Akz,0x1fa67b73315830bb22990a391e270ca00,AnN,Alo,AkJ,Ako,Akp,Akq,0x115d09a10df885633029829ca2f73fa00,Amn]⟩,⟨[AfZ,Cd,Ag,Az,Ax,AA,Ad,Cw,Ap,Ay,JA,IN,Nu,BK,Ed],[45,Ate,0xffbc335155d76b6d6968474167f8cefc00,0x3bd53d800cb575d3fb6a853e014ec94200,0x1acc0460769e8307e2854a5013554ae7e00,Atf,0xcfa93e470fe66365b6e6c05f1ed6790200,0x2e51910c27dd0c6c4d88bf39f94704000,Atg,0x5ba78c89d52271bedc1952f1659bcf0400,Ath,Ati,Atj,0xed4a06262a3cb4aecb30a73cf4114b0000,-0x4e852f5ebf6b8e194e6b11abd1027ef60c]⟩,⟨[AfZ,Cc,Ag,AR,Ax,AA,Ak,CG,A5,A2,JA,IN,Nu,Az,Ed],[3,Aoh,Amo,As9,Alf,Ak4,ApH,AkJ,AlQ,Alf,AkP,AkQ,AkR,ApG,Amz]⟩,⟨[AfZ,Cb,Az,Cw,Ax,AA,Ad,Ag,Ap,Ay,JA,IN,Nu,BK,Ed],[25,0x376eac1b2c88fd54bff704321bf75c00,0x1ddf4c2743e8ee82d71f478bd8ce12aa00,0x1e5a17d020f7ff9173f5e379b77c11000,0xfca16ad5dca8395b44d75a18632220e600,Are,0x782dda6d64b2fefd32b84de76aabbc1a00,0x8473906877f53a5e121f0c30f87664cc00,ApI,0x3c8af69f8379240fdb9abb409631813400,Arf,Arg,Arh,0x8d737312cf3265b199525bdc571d70c000,Atc]⟩,⟨[AfZ,Ca,AR,CG,Ax,AA,Ak,Ag,A5,A2,JA,IN,Nu,Az,Ed],[3,ApC,Ata,Ala,Alf,Ak4,ApH,Amo,AlQ,Alf,AkP,AkQ,AkR,ApG,Amz]⟩,⟨[AfZ,BR,AR,Ax,Ad,Bd,AA,Ak,D0,Av,Ag,JA,IN,Xj,Ef],[1,Atk,Atl,Atm,Atn,Ato,Akz,Atp,Aq7,Atq,Atr,Ako,Akp,Akq,-0x1bc96b19050c9d66cdd96b8a2950d49bc]⟩,⟨[AfZ,Mg,AR,Ae,Cn,Ax,AA,Av,Ag,Cm,JA,IN,Xj,Ad,Ef],[27,Ats,0x885649b8538bf11e6cd81d7ee679868000,0x595f316df16fd11d5e0874defc0999d000,0x308cd733d7fff328490e3a11ed35c54000,0x403d86b9f3b52a557cc8de78eb337b000,Att,0xe83a7017019d5781590fc4680090c23400,0x16751fc370206e3960787c7dd03ad29c400,0x2f810fc480d1bc4767bd847175e097000,Atu,Atv,Atw,0x5d15d5fc10c493ab3a4fe63c4bb852d000,-0x24483983dd071d1169a192519744ee46d4]⟩,⟨[AfZ,Cm,CG,Ae,Ax,Ag,AA,CL,A5,A2,JA,IN,Xj,Ad,Ef],[3,AkB,AsM,AsN,ApA,AsO,Ak4,Aog,AsP,ApA,AkP,AkQ,AkR,AsQ,AsR]⟩,⟨[AfZ,Cx,Ak,Av,Ag,AA,AR,CG,A5,A2,JA,IN,Xj,Ef],[1,Amy,AsS,0x58fc73b791184fc26900a39b47d182c00,AnN,Akz,0x47ed18e4825ebd9103ef269f4c7596000,Ala,Alo,AkJ,Ako,Akp,Akq,Amn]⟩,⟨[AfZ,Cy,Ad,Ae,Cm,AA,Av,Ag,Ap,Ax,JA,IN,Xj,CG,Ef],[45,0x59796cc87615e4901cb1d6665a5a5e000,0xa1d5780225552a8648da16e66c08918000,0x8966fb4302f71fb0be49ed9dab5f77a000,0x1aa96ef2f86317e78b30f4bf309520000,Atf,0x53c861a95338b20df034d332189c227c00,0x125c526417b3b6f89776c7fc73ad148dc00,Atg,0x6fd7c7fa939b5db423de4bfff0f0f58000,Ath,Ati,Atj,0x8ec4d3f4148c2625234f8c8cabdda24000,-0x46303cb2d1cc96a0f2ebc53011d3e4f60c]⟩,⟨[AfZ,Cv,Ag,Ae,Av,AA,Ak,BZ,A5,A2,JA,IN,Xj,Ax,Ef],[1,Amy,As3,AoS,As4,Akz,Aq9,ApB,Alo,AkJ,Ako,Akp,Akq,AoS,Amn]⟩,⟨[AfZ,Cu,Cm,Ae,Av,AA,Ad,Ag,Ax,A2,JA,IN,Xj,CG,Ef],[25,0x1dd32442d2074c3009909cccc8c8ca000,0x1c114dc1203a4b95fc3f068c57c888000,0x5bca069ed4c86df039b5d9b0c8d1430000,0x5820aa1b7f56836ea75fb8db30b0fd0c00,Are,0x4c8638619030aece2041174343e841e000,0xd81977fccb87f03aa4b758a3addd134c00,ApI,ApI,Arf,Arg,Arh,0x7acf7c690bedd6139357f9dc599ff28000,-0x22d9eae849298919daf602700a7646b35c]⟩,⟨[AfZ,Cw,Cm,Ae,Av,AA,Ad,Ag,Ax,A2,JA,IN,Xj,CG,Ef],[15,0x165e5b321d857924072c7599969697800,Ate,0x369b8434a7968b2c2f46d9c3abc0d1d800,0x3a77fcdd06fbad24ffd1591d1c763db400,AoT,0x2dea21d4235068e2135a41285bf1c12000,0x87b7c4f53ffb0b9cf19295089ab3d49c00,Aoi,Aoi,Aoj,Aok,Aol,Atd,-0x15d7bfad75a9263dd079b9900626d72204]⟩,⟨[AfZ,BR,AR,Ax,Ad,Bd,AA,Ak,D0,Av,Ag,JA,IN,Wy,EY],[1,Atk,Atl,Atm,Atn,Ato,Akz,Atp,Aq7,Atq,Atr,Ako,Akp,Akq,0x1bc96b19050c9d66cdd96b8a2950d49bc]⟩,⟨[AfZ,Cm,Ax,Ae,Cn,AR,AA,Av,Ag,A2,JA,IN,Wy,Ad,EY],[3,AkB,AlW,0xb6333cec666390663346e00bbe34d2000,ApD,Ara,Ak4,0x16ae2b3d128e0254e20d521e9112ea4400,0x25aa06b0df78f808ebda820daa627ee400,AlW,AkP,AkQ,AkR,AlQ,0x36fc06700f80077a9656d03348e4b1d34]⟩,⟨[AgU,EB,Av,A5,AP,Ah,Em,Fb,AM,A2,DV,DN,UC,Zm],[3,AkB,Atz,0x8c99ce6d8a85b3dc0dfb19ff8f6b16000,0xea6a8cdd9a0bc860ca579bc3111a9e4200,AtA,AtB,Ak4,Aog,0x1c32dec3be7eaabedc2e5c085074f4000,AkP,AkQ,AkR,AtC]⟩,⟨[AgU,Av,Bm,AP,EB,A2,Ag,AA,ZZ,EK,Aeu,A5,DV,DN,UC],[3,Atz,Aog,AoU,AkB,0xcf25b854aaaa73df159208d50529b0000,AtA,Ak4,0x5205e9b5e2f09ba81195b86178254d61d,0x207b25ad1e92e7bb83aacaea9fe291d5db,Aog,0x13f8ca7fe76b17cfc475ec6cc441fd2000,AkP,AkQ,AkR]⟩,⟨[AgU,TO,Ag,AP,A3,AK,Em,U8,Fb,AM,A2,DV,DN,UC,Zm],[1,AkB,ApJ,AmR,0x155915ad1ee91dccc9c62c76a3418c000,Arn,AlH,Ano,Akz,Alw,Ak8,Ako,Akp,Akq,Ari]⟩,⟨[AgU,A3,Bm,AP,ZZ,AK,AA,Ag,EK,A5,A2,DV,DN,UC,TO],[1,Ann,Ano,AmR,0x71b3e0735aaded70de3507a030f0e75f,Arn,Akz,ApJ,0xa4cc3ac65eaef326c28fcf69bed944749,Alo,AkJ,Ako,Akp,Akq,AkB]⟩,⟨[AgU,Af,Ed,Ag,An,AA,Ao,AP,Bm,AB,Ai,A2,DV,DN,Nb,EK],[1,Ak9,ApL,AnP,AoV,Akz,Ak9,AmR,ApM,AkB,Alw,Ak8,Ako,Akp,Akq,ApN]⟩,⟨[AgU,AB,Af,Ah,AP,Ex,BJ,Ao,Fb,An,Ai,A2,DV,DN,AaI,Gq],[1,AkB,Ak9,AnP,0x3b51782facbe4aaa2fbe65bb025a5224d2,0x37a00db1c304f296d63aea472c86b052e,AlH,Ak9,Akz,AtN,Alw,Ak8,Ako,Akp,Akq,0x77535babfa0abc2aa26d4ed4cdbe875f]⟩,⟨[AgU,Af,AQ,AL,AK,Ac,Em,Ao,AP,AB,A5,A2,Je,Fb,Jn,Aab],[3,AoW,0x17d500771666ccffedab225ab796681400,Aro,0x23b86c007de16e8ff5fe902110fa42b000,-0xd3084ce2ae6303f1b159147d87df08d0,AtB,AoW,0x8b3c42814ef5388351840a2db0057baa00,Anp,AlQ,Alf,AkQ,Ak4,AkP,AkR]⟩,⟨[AgU,Ac,AQ,AK,AP,Em,A5,AB,Al,A2,Je,Fb,Jn,BT,Aab],[1,ApR,0x4f03cb11dbf186d471aed1833cbd3ec00,Arp,AtX,AlH,0x1ef128e79a4702097d896d3a078af5600,AkB,AoW,0x2781e588edf8c36a38d768c19e5e9f600,Akp,Akz,Ako,Ann,Akq]⟩,⟨[AgU,Af,AQ,AP,AK,Ac,Em,Ao,AN,AB,Al,Je,Fb,Jn,AZ,Aab],[1,Ak9,AtW,ApS,Arq,AnQ,AlH,Ak9,ApJ,AkB,AoO,Akp,Akz,Ako,Ak8,Akq]⟩,⟨[AgU,AW,AP,F2,Em,Ai,Ag,AB,Jh,Je,Fb,Jn,AM,Ac,Aab],[1,0x3da1dba68b14c7b87e59ce2689a775400,AmR,Ano,AlH,Arn,ApJ,AkB,Ak8,Akp,Akz,Ako,Ann,ApR,Akq]⟩,⟨[AgU,BE,AP,A2,Em,Ac,Ab,AB,Ai,An,Je,Fb,Jn,Ev,Aab],[1,Ano,AtX,Ak8,AlH,ApR,AtY,AkB,Alw,AoW,Akp,Akz,Ako,Ann,Akq]⟩,⟨[AgU,N1,Fb,AP,An,Eg,Em,Ao,AK,AB,Af,A2,DV,DN,EP,AO],[1,ApM,Akz,ApS,AoO,ApL,AlH,Ak9,Arq,AkB,Ak9,Ak8,Ako,Akp,Akq,Alw]⟩,⟨[AgU,Fb,AP,AN,AK,Em,N0,An,Ao,AB,Af,A2,DV,As,EQ,Ei],[1,Akz,ApS,Alw,Arq,AlH,ApM,AoO,Ak9,AkB,Ak9,Ak8,Ako,Akp,Akq,ApL]⟩,⟨[AgU,Af,Ag,AP,Em,DQ,Fb,Ao,An,Ai,A2,DV,As,EQ,AB,Ei],[1,Ak9,AnP,ApS,AlH,ApM,Akz,Ak9,AtN,Alw,Ak8,Ako,Akp,Akq,AkB,ApL]⟩,⟨[Af0,Aa,AQ,Ak,Ad,AA,An,AB,Ap,Ay,Aq,Ar,As,At],[1,AuA,AuB,AkU,AuC,AkA,AuD,AkS,Alg,AuE,Akn,Akv,Akw,Akx]⟩,⟨[Af0,Aa,AQ,Ak,Ad,AA,An,AB,Ap,Ay,Ar,As,DP,DM],[1,AuA,AuB,AkU,AuC,AkA,AuD,AkS,Alg,AuE,Akv,Akw,Akx,Akn]⟩,⟨[Af0,BH,AR,Ae,AA,Ak,Ag,Ax,A5,A2,Aq,DX,IR,DP,Dh],[3,AkS,0x1610b1ead81c4d7f8accb0169f7e2fcc0,0x1fe3106bb27824933e00fcb6b99802e40,Aky,0xc66f6fbfe9c7da1af54dd48f5f5478c0,0xe8aff78a155a96339e1e17786943c000,ApY,Au9,Ava,Akr,Aks,Akt,Aku,-0x6fc82a0cabf31c47d3e1521452e9da39]⟩]
theorem Aw0:WidePrice73.allOkay73 15 AwZ=true:=by decide +kernel
@[reducible] def Aw1:_L:=[⟨[Af0,A5,I1,AK,AA,Ao,Af,An,AB,A2,Aq,DX,Ch,Gh,AP,La],[3,Al9,Ali,Ap5,Aky,AkU,AkU,ArD,AkV,Al8,Akr,Aks,Akt,Aku,Avb,Avc]⟩,⟨[Af0,AZ,AN,I1,AK,AA,Ao,Af,An,AB,Aq,DX,Ch,Gh,AP,La],[3,AkT,Any,Ali,Ap5,Aky,AkU,AkU,ArD,AkV,Akr,Aks,Akt,Aku,Avb,Avc]⟩,⟨[Af0,Bi,Ae,A2,An,AA,Ao,Af,AB,Ai,Aq,DX,Ch,Gh,Ab,Gw],[1,Ap6,Avf,Alg,0x9246a84039ed4d70e19d8d88dd3dbdc0,AkA,Avg,Avg,AkS,AmE,Akn,Akv,Akw,Akx,-0x1e9a098211a2b68e553b8bab2d6f4c9c0,Avh]⟩,⟨[Af0,Ai,Ae,An,AA,A0,G5,AB,Ab,A2,Aq,DX,Ch,Gh,Gw],[1,AmE,Avf,Ao4,AkA,AkU,Anz,AkS,-0x13634fe9594d95c5c2f3dc67ae3308f40,Alg,Akn,Akv,Akw,Akx,Avh]⟩,⟨[Af0,DM,Ae,Am,AA,An,AM,AB,Ai,A2,DX,Ch,DP,A0,Gw],[3,Akr,Avi,Any,Aky,Avj,Avk,AkV,Avl,AkT,Aks,Akt,Aku,Avm,Avn]⟩,⟨[Af0,Ae,Am,AA,An,AM,AB,Ai,A2,Aq,DX,Ch,U0,A0,E0],[3,Avi,Any,Aky,Avj,Avk,AkV,Avl,AkT,Akr,Aks,Akt,Aku,Avm,Avn]⟩,⟨[AiU,AG,AiV,Ah,Af,At,AA,Ao,Az,An,AB,Bd,A2,DX,Mc,DM],[15,0x491b4ad04361a8,0x2d8460d786738e0,AnZ,An0,AlT,Aph,An1,An2,AlT,AlC,AnH,An3,AoA,An4,Aqr]⟩,⟨[AiU,Af,Ee,Av,Az,An,AA,Ao,Bd,AiV,AB,Ap,Ay,DX,NF,DM],[5,AnI,AoB,An6,AoC,An6,Am7,Api,Anb,Anb,AkG,Aoz,Asw,Am8,Am9,Aqw]⟩,⟨[AiU,AT,BR,Ah,AP,Ey,BJ,Bn,Bd,D2,An,Ai,A2,DX,NF,EZ],[1,Asx,AkZ,Asy,Asz,AsA,Aqx,Akm,AkZ,Akl,AsB,AsC,Ak5,Akj,Akk,Aqy]⟩,⟨[AiU,AT,BR,Ah,Bd,AP,Ey,BJ,Bn,A2,D2,Ai,An,DX,NF,Js],[1,Asx,AkZ,Asy,AkZ,Asz,AsA,Aqx,Akm,Ak5,Akl,AsC,AsB,Akj,Akk,Aqy]⟩,⟨[AiU,AT,BR,Ah,Bd,AP,Ey,BJ,Bn,Ai,D2,An,A2,DX,NF,DT],[1,Asx,AkZ,Asy,AkZ,Asz,AsA,Aqx,Akm,AsC,Akl,AsB,Ak5,Akj,Akk,Aqy]⟩,⟨[AiU,Af,Ac,An,AiX,AA,Ao,Ah,AB,Ai,A2,AiY,IQ,AiZ,Az,DM],[3,AlL,AqA,Aqs,AqB,AkE,An5,Aqt,Ak1,AnF,Alj,0x6c1d3514be503b,AkD,AkC,Aqu,Aqv]⟩,⟨[AiU,Af,Ac,An,AiX,AA,Ao,Ah,AB,Ai,A2,Ai0,DM,NO,Az,I8],[3,AlL,AqA,Aqs,AqB,AkE,An5,Aqt,Ak1,AnF,Alj,AqB,Aqv,AkD,Aqu,AkC]⟩,⟨[AiU,Af,Ac,An,Ai1,AA,Ao,Ah,AB,Ai,A2,DM,AiX,NO,AiZ,Az],[3,AlL,AqA,Aqs,0x6c1d3514be503b,AkE,An5,Aqt,Ak1,AnF,Alj,Aqv,AqB,AkD,AkC,Aqu]⟩,⟨[AiU,Af,Ac,An,AiX,Ah,Ao,Az,D2,AB,A2,Ai4,AF,AiZ,A1,DR],[3,AlL,AqA,0xa0b8f56ab9c6f2,0x29b4ebdca9b251,0x6b0268153eb6a4,An5,0x40451b7d7cbf3c,AkE,Ak1,Alj,AkD,0x52090f12bdf6ae,AkC,Aly,0x2c03a4c87236f6]⟩,⟨[AiU,Aj,Av,A2,Bd,Ah,Af,AA,Ao,At,DM,Ai5,AB,Ar,NF,Dh],[3,AnI,0x1d2066ee7857a40,Alj,AnG,AnE,AnI,AkE,0xa2eb92f179c8a0,0x86201a2b9faa20,0xe8f1cb2e77dc78,-0xb9aa2df7394100,Ak1,AkC,AkD,0x44da2ffbbb5b06]⟩,⟨[AiU,Ah,Ai5,Av,At,Af,AA,Ao,KC,DM,AB,Bd,A2,DX,IQ,Di],[3,AnE,-0x181b70652f04d20,0x1d2066ee7857a40,94062062385673792,AnI,AkE,0xa2eb92f179c8a0,0x19019b0b76e1840,0x2790b7be5e5f4b8,Ak1,AnG,Alj,AkC,AkD,0x44da2ffbbb5b06]⟩,⟨[AiU,Ab,Af,DM,AN,An,AB,AA,Ao,Bq,Di,Ai5,A2,DX,IQ,Ah],[5,-0x9d57ac39f65aa0,AnI,Aqw,AnH,0x19019b0b76e1840,AkG,Am7,Api,Apk,AoB,Apk,Aoz,Am8,Am9,AoC]⟩,⟨[AiU,AB,Af,AZ,Az,An,AA,Ao,Di,EI,DM,Ai5,Av,DX,IQ,Ai],[5,AkG,AnI,Aoz,AoC,An6,Am7,Api,AoB,Anb,Aqw,Apk,0x9d57ac39f65aa0,Am8,Am9,AoC]⟩,⟨[AiU,Av,Ai5,Ao,Af,Az,An,AA,Bd,AB,DM,Ap,Ay,Ar,EN,Dj],[5,An6,Apk,Api,AnI,AoC,An6,Am7,Anb,AkG,Aqw,Aoz,Asw,Am8,Am9,AoB]⟩,⟨[AiU,FM,Ai5,AB,AN,Mn,AA,Ao,AK,GR,DM,A2,DX,NO,Dk],[1,0x722fad0c7cf940,-0x23bd40755e23e0,AkZ,AnG,0x23bd40755e23e0,Akl,0x3b1a1471fd3140,0x2ab52c21c0b180,0x5cd516fb9ca080,7135443918480872,Ak5,Akj,Akk,0x77a8c29f9ae42]⟩,⟨[AiU,AK,D2,G8,FL,Ai8,Do,Bn,Pz,D0,Ai5,GQ,AN,Ar,Nn,Dl],[1,AlU,Akl,0x2dc19c3737a200,0xb2af466f5ef680,0x4a07ef43b83f00,0xd0108dd72e879a,Akm,AqC,AkZ,0xe7a023abfefec0,0x8ca81baaccfd60,Anc,Akj,Akk,-0x28e526e02fcfae]⟩,⟨[AiU,Pz,An,GQ,Dl,AK,AA,Bn,At,D0,Ai5,FN,Bd,Ar,Nn,FL],[3,0xe8c2a03a47860,0x29a4769617a3700,0xc7e085353e3b20,0x4454f8386f24b7,0x1fd4498740179a0,AkE,AkW,0x32105890d5cea4,Ak1,-0x4531485ffd52c4,0x272ccdebe536904,Anc,AkC,AkD,0x7661717df3f678]⟩,⟨[AiU,G8,J6,D2,GQ,Ai5,Ai8,Do,A4,AK,D0,AN,Ar,Nn,FL,Dl],[3,0xae661a0fe42980,0xe8c2a03a47860,AkE,0x1b258bf79260ea0,0x2dc01b06e3a3fc0,0xea783a43e7d380,0x288f2827709c3ce,AkW,An7,Ak1,0x8f2dd454fedc20,AkC,AkD,0x2246e3fc6dbfa00,-0x83f7c5fb1ebfea]⟩,⟨[AiU,FL,J6,Bw,AK,Ai5,Ai8,Do,D2,Bn,D0,Ah,AN,Ar,Nn,Dl],[1,AnX,AqC,0xab292e7a476960,0x3c429bb42979a0,0xb9de8774c75cc0,0x3ac765dbfb0900,0xb18f7b07b41b9a,Akl,0xb7899af3067fe0,AkZ,0x7d6792430fc760,Anc,Akj,Akk,-8291141541816110]⟩,⟨[AiU,FN,J6,AP,Ai5,An,AA,Bn,Bd,D0,DM,Ay,Ar,Nn,GQ,Dl],[1,0x16a005f8b2a5c00,AqC,75062579764644480,-0xb021d81662ff40,0xde17cdcb28bd00,Akl,Akm,AlU,AkZ,86169642206043304,0x1fd4498740179a0,Akj,Akk,93816040795965664,0x3d0b581068afd2]⟩,⟨[AiU,AU,D2,Ah,Ai5,HZ,AK,Do,A4,Dl,D0,BR,FL,Ar,Nn,AN],[1,0xc8799967205148,Akl,AqD,AnY,An8,0x7be364e6b0aac0,Apl,Akm,Apm,Amg,Amf,Anc,Akj,Akk,AnJ]⟩,⟨[AiU,Ag,D2,Ah,Ai5,HZ,Bn,Do,Dl,Bw,D0,BR,FL,Ar,Nn,AN],[1,0x7be364e6b0aac0,Akl,AqD,AnY,An8,91300139751242760,Apl,Apm,87816421032191368,Amg,Amf,Anc,Akj,Akk,AnJ]⟩,⟨[AiU,D2,Ji,Ai5,An,AK,Do,Bn,AN,FL,BR,FN,Ar,Nn,GQ,Dl],[1,Akl,Ak5,AkZ,AlL,AlU,0x2cc025e800d39a,Akm,AnG,0x70479bdf855280,AkZ,0x5c733dd9607200,Akj,Akk,0x3affe7b3362360,0x8e8990bb36b52]⟩,⟨[AiU,HV,Ji,Ah,AU,Do,A4,Ag,Ai8,FL,Ai5,AN,Ar,Nn,D2,Dl],[3,Ak1,Alj,Anb,0x3036e0ca5e09a40,74807526300656078,AkW,88449686363702624,AlL,AnE,Aqp,AnF,AkC,AkD,AkE,-8774361328659210]⟩,⟨[AiU,HV,Bw,Bn,Ai5,D2,Do,Dl,Ag,D0,Ah,HZ,AN,Ar,Nn,FL],[1,Amf,98394555557092480,0x169f1c02c8f3300,977026486308760,Akl,0x2fe136f75fa54a,0xa14ff7176f9f4,0x7d19bdbc53b4c8,Amg,0x3c90703ae58c38,0x6da91bade9f348,AnJ,Akj,Akk,AnJ]⟩,⟨[AiU,FM,Ai5,Bl,D2,G8,Do,Bn,Av,D0,BR,AN,Ar,Nn,Ah,Dl],[3,93246288042137320,0xe0cd79ede4ce0,0xbc192cee613ac8,AkE,0x23b811a14240108,0x3874e6da176172e,AkW,0x4882b28b07550,586215891785256,0x3a30a80e91e18,0x9673e956d11850,AkC,AkD,0x23186b50e5c3850,-0xca2631f4e5c50c]⟩]
theorem Aw2:WidePrice73.allOkay73 15 Aw1=true:=by decide +kernel
@[reducible] def Aw3:_L:=[⟨[AiU,FN,Uy,An,ET,AN,Ai5,Do,Bn,Az,BR,AK,Ar,Nn,D2,Dl],[1,0x5c733dd9607200,Ak5,AlL,0x3547b42c4f2f20,Ana,AkZ,0x2cc025e800d39a,Akm,0x70479bdf855280,AkZ,AlU,Akj,Akk,Akl,0x8e8990bb36b52]⟩,⟨[AiU,Ai5,D2,Bl,BR,FM,Do,Bn,BU,D0,AK,AO,Ar,Nn,G8,Dl],[5,6591283161366560,Am7,Apn,0x60fbc2c2f3228,0x16cf41b162c1368,0x2f4cf1aa49f30e2,Aqq,0x23186b50e5c3850,977026486308760,0x3a052e5d41e4500,0xfac12f90b1d330,Am8,Am9,4680977643359880,-0x66f2327cd88648]⟩,⟨[AiU,BR,An,Dl,D2,Do,Bn,Ai,D0,GR,FN,AW,Ar,Nn,FM,Ai5],[1,Amf,Apn,Apm,Akl,Apl,Akm,AlU,Amg,AqD,An8,0x87838ada48e390,Akj,Akk,AsE,AnY]⟩,⟨[AiU,BR,An,Dl,Az,Ai5,EU,Bn,Ai,D0,FN,Do,AW,Ar,Nn,D2],[1,Amf,Apn,Apm,AsE,AnY,Anc,Akm,AlU,Amg,An8,Apl,0x87838ada48e390,Akj,Akk,Akl]⟩,⟨[AiU,Ai5,GQ,G8,Ag,FL,Do,Bn,D2,Eu,Pn,A5,A2,Ar,Nn,Dl],[3,89015101288528384,0x323c50a3aa0e9e0,0x1a20e03e7b09cc0,0xf0bfc691b90900,0x50b4b51214f19c0,0x2f34d91521a064e,AkW,AkE,Ak1,89015101288528384,Aly,AlM,AkC,AkD,-0x87afbd2c0c523a]⟩,⟨[AiU,Ajs,GQ,An,Bd,AP,DM,AA,Bn,FN,Ai5,Ap,Ay,Ar,Nn,Dl],[1,AkH,93816040795965664,AnD,AlU,77745756980776000,86169642206043304,Akl,Akm,80428934196907520,-0xb021d81662ff40,Ak5,0x1f3e6b35f6d4660,Akj,Akk,0x3383022f926e12]⟩,⟨[AiU,Ajs,Az,An,ET,Do,Bn,D2,Ai5,Ah,A5,A2,Ar,Nn,BK,Dl],[1,AkH,0x6d9bd86e154ec0,77745756980776000,0xee2e2fdf101320,73227149774693274,Akm,Akl,0x6d9bd86e154ec0,AlU,Aln,AkY,Akj,Akk,Aqm,Ak0]⟩,⟨[AiU,Ajt,VS,AeC,AK,Ah,Do,Bn,D2,ET,A5,A2,Ar,Nn,Ai5,Dl],[31,0x7a6221349b3920,0xb7faac04b7eb100,AlU,0x1237803488ed26c0,0x4441b5c6701b840,0x25841086e73d15a6,0x17fad229f23b980,0xa0ea1436541c02,0x8d9e32270ef51e0,0x31edc32d3cca290,0x374f17d20c88bb0,0x8911f2b1e6c159,0x92f31e9b240df6,0x1047800c598eec40,-0x609f3ba14074d52]⟩,⟨[AiU,VS,Ai5,AK,ET,Do,Bn,MU,TN,An,A5,A2,Ar,Nn,D2,Dl],[1,0x40492bb87d6230,0x73155323ee590,AlU,0x73155323ee590,0x3752adf28f513a,Akm,Ana,AkZ,0x8294955cb97900,Aln,AkY,Akj,Akk,Akl,-0xa641410b563ae]⟩,⟨[AiU,Aju,D2,VS,Ai5,ET,Do,Bn,AK,Aaq,A5,A2,Ar,Nn,An,Dl],[3,Apg,AkE,0xf53c451eaf0940,0xb2b645766158c0,74365211809971936,0x1e03c9596f743ce,AkW,0x28c1d8b307c38c0,0x25ecfe05caeb40,Aly,AlM,AkC,AkD,0x1cddf889adb4d40,AmI]⟩,⟨[AiU,Ajv,DM,Aaq,AP,An,AA,Bn,FN,AK,A5,A2,Ar,Nn,Ai5,Dl],[1,AkH,0xadccedcce8ce8,Am6,Am6,0xa69982358cbd80,Akl,Akm,0xb021d81662ff40,0xdfb158bbcb3a20,Aln,AkY,Akj,Akk,-8020752166795104,6786237642644066]⟩,⟨[AiU,Ajw,Ai8,An,Ai5,Pk,Do,Bn,D2,Ah,Az,A5,A2,Ar,Nn,Dl],[3,Ak1,AoD,AoE,AoF,Amd,AoG,AkW,AkE,An7,AoH,Aly,AlM,AkC,AkD,-0x585e3f7725b58a]⟩,⟨[AiU,Ajw,D2,Az,Pk,Ah,Ai5,Do,Bn,An,Ai8,A5,A2,Ar,Nn,Dl],[3,Ak1,AkE,AoH,Amd,An7,AoF,AoG,AkW,AoE,AoD,Aly,AlM,AkC,AkD,-0x585e3f7725b58a]⟩,⟨[AiU,Ajs,Ab,AS,An,Ah,Ai5,Do,Bn,D2,Ai,A2,Ar,Nn,Bq,Dl],[1,AkH,-0xf08aa6d95eec00,0x4f64ba9fb00660,0x443e4892f74180,Ana,8504850457643104,0x655e3f2adc16da,Akm,Akl,AnG,Ak5,Akj,Akk,5821673241511584,Ak0]⟩,⟨[AiU,BR,D2,AK,FL,GQ,Do,Bn,PB,D0,Ai8,Ai5,Bd,DX,NF,DT],[321,75611944084952544,0x6823e0b19ca093e,0xd42895f214a49ca0,0x9f52d27936aa4fe0,0x908a6bedb03e0880,0x9bf068f20774e59a,0xf84e803679b3680,0x1e212e915e6f8a0,96648033190691040,0x413216e6df12a9a0,0xb6b1e80c2fe332c0,0x14a5cdb0ea25e460,0x58b56c08cfa9847,0x5f1a3ea56f977ca,0x1c8a5f39ed1431ae]⟩,⟨[AiU,Ai8,FL,AK,BR,Do,Bn,GQ,D0,D2,Bd,Ai5,DX,NF,Ag,DT],[9,0x1a32369b0b28250,0x44fc22596da2e50,0x57802fa14b87288,0xae91f82bb5a48,0x3de1c2e6b96582a,0x6f63d03eb7ca80,0x3cf207b457fca90,0x63f7b11f98278,0x2eb792415239ae,0x9673e956d11850,0x47d1cda97e15540,0x27cb677df8abbf,0x2aa9ae0c02359a,0x7884ba4579be28,0xb1d1c24f964e5e]⟩,⟨[AiU,Av,D2,Ai5,Ah,BR,Do,Bn,ET,D0,Qt,AN,DX,NF,Ai8,DT],[1,0x29c01bbaff60b4,Akl,0x1666ba01a5b5fdc,0xe36a49b238a1b4,Amf,80538157332905346,Akm,Anc,Amg,0xe6bdc0b425e49c,AnJ,Akj,Akk,0x75e98f3005c214,0x4d716952531015]⟩,⟨[AiU,BR,An,K8,Ai5,Do,Bn,AK,D0,Az,H1,AN,DX,NF,ET,D2],[1,Amf,Apn,Apm,AnY,Apl,Akm,AlU,Amg,AsE,An8,AnJ,Akj,Akk,Anc,Akl]⟩,⟨[AiU,Av,D2,Ai5,BR,Ai8,Do,Bn,D0,Qt,ET,AO,DX,NF,Ah,DT],[1,0x29c01bbaff60b4,Akl,0x1666ba01a5b5fdc,Amf,0x75e98f3005c214,80538157332905346,Akm,Amg,0xe6bdc0b425e49c,Anc,AnJ,Akj,Akk,0xe36a49b238a1b4,0x4d716952531015]⟩,⟨[AiU,BR,An,K8,Ai5,Do,Bn,Ai,D0,H1,Bd,AW,DX,NF,Az,D2],[1,Amf,Apn,4772981048248998,-5398628643048208,725639841411066,Akm,0xa1cd353e641c50,Amg,0x92dbe594c08650,6716885275321520,0xb73d7c4bf32cf0,Akj,Akk,AqD,Akl]⟩,⟨[AiU,Ajs,AS,FL,Ai5,Ah,Pn,Do,Bn,D2,A5,A2,DX,NF,GQ,DT],[7,0x6ac3c1d62c7a0,0xfc302d9f86f180,0x3fb7318a21c18c0,81881229069451520,Asa,0xe02c321e9934c0,0x3645d2f6b64acb6,0x56a2f74d399d80,0x2455e388238232,0xb4634548999010,0xc7d36ed5dab430,8712020681182385,9339955343228678,0x30d44e8c30c05a0,0x8b76e59ad18602]⟩,⟨[AiU,Ajs,VS,An,Ah,Pn,Do,Bn,D2,Ai5,A5,A2,DX,NF,ET,DT],[1,AkH,7713031580898224,0xd04cf9225373d0,0xa30762cc1f0e30,6371442972832464,0xa01431dcfd169a,Akm,Akl,0x3b92172775c840,Aln,AkY,Akj,Akk,0x5810ec0b317fa0,5607964325684590]⟩,⟨[AiU,Ajv,D2,At,Ai8,Do,Bn,An,AX,AK,A5,A2,DX,NF,Ai5,DT],[3,Apg,AkE,8006362425995376,0x93b019920aced0,85597794128381070,AkW,0x4f57a4404c7f70,0x4431323393ba90,0x2aa61bf5e450810,Aly,AlM,AkC,AkD,0x182058c8f4576c0,0x3bc53dd4a2f04a]⟩,⟨[AiU,Ajw,An,D2,Ai5,Pk,Do,Bn,Az,Ai8,A5,A2,DX,NF,Ah,DT],[3,Ak1,AoE,AkE,AoF,Amd,AoG,AkW,AoH,AoD,Aly,AlM,AkC,AkD,An7,AqE]⟩,⟨[AiU,Ajw,Az,D2,Pk,Ai5,Do,Bn,An,Ai8,A5,A2,DX,NF,Ah,DT],[3,Ak1,AoH,AkE,Amd,AoF,AoG,AkW,AoE,AoD,Aly,AlM,AkC,AkD,An7,AqE]⟩,⟨[AiU,DU,BR,Ai5,Ai8,An,Ah,Do,Bn,D2,AS,Bd,A2,DX,NF,Ai],[3,0x2a9ca33fee138a,Ak1,0xdfee3c2fc7d320,0x59853f7de7ce00,0x994109fac72e40,75018538444273696,0xd497851225008e,AkW,AkE,0x3b23b0e3407720,0x3259b5d0d68b20,Alj,AkC,AkD,0x39119f0492340]⟩,⟨[AiU,An,Ai5,Az,Ba,At,Gv,Ao,Ah,Af,AB,Bd,A2,DX,EN,Dp],[15,AlT,-0x2d8460d786738e0,An2,-0x4ddc9e6cde6022,AlT,0x9036178ef1bafe,An1,AnZ,An0,AlC,AnH,An3,AoA,An4,-0x34a7be59dc7963a]⟩,⟨[AiU,Af,An,Bd,Ba,Ai5,Az,Ao,AB,Dp,Av,Ap,Ay,Ar,EN,Fp],[5,AnI,An6,Anb,-7305382065392310,Apk,AoC,Api,AkG,-79046052171734206,An6,Aoz,Asw,Am8,Am9,AoB]⟩,⟨[AiU,Mg,Ba,BR,AK,Ai8,AS,Bn,Ah,Ai5,Az,Dp,Bd,DX,EN,Gl],[27,0x42a520bfbac50,-0x8c26b6c3f6ad0a,0x2f4f7db222e9f0,0x6eb53d77b842230,0x39caede759127e0,0x195552881504f60,94060405414387584,0x460563bacae5810,0x9263b8f692a9be0,0x585ff5adf873c30,0x82b0c04f7e9bcfe,0x1f3f423e5962340,0x77623679ea033d,0x7ffd0a2406a0ce,0x1a0d44d9f3c125a]⟩,⟨[AiU,Ajs,AK,Az,Ba,Ai8,Ai5,VS,Bn,Dp,At,A5,A2,DX,EN,Gl],[1,AkH,AlU,0x443e4892f74180,-0x530d75c975bbe,8495257297109952,0x5a93e64155cfe0,5356761271729888,Akm,0x655e3f2adc16da,8030345327328256,Aln,AkY,Akj,Akk,5607964325684590]⟩,⟨[AiU,Ajv,Ba,Dp,At,Ai5,Bn,An,AX,Ai8,A5,A2,DX,EN,AK,Gl],[3,Apg,AsF,85597794128381070,8006362425995376,0x182058c8f4576c0,AkW,0x4f57a4404c7f70,0x4431323393ba90,0x93b019920aced0,Aly,AlM,AkC,AkD,0x2aa61bf5e450810,0x3bc53dd4a2f04a]⟩,⟨[AiU,Ajw,Ai8,An,Ai5,Ah,Pk,Bn,Ba,Dp,Az,A5,A2,DX,EN,Gl],[3,Ak1,AoD,AoE,AoF,An7,Amd,AkW,AsF,AoG,AoH,Aly,AlM,AkC,AkD,AqE]⟩]
theorem Aw4:WidePrice73.allOkay73 15 Aw3=true:=by decide +kernel
@[reducible] def Aw5:_L:=[⟨[AiU,Ajw,Ba,Dp,Az,Ai5,An,Bn,Ah,Pk,Ai8,A5,A2,DX,EN,Gl],[3,Ak1,AsF,AoG,AoH,AoF,AoE,AkW,An7,Amd,AoD,Aly,AlM,AkC,AkD,AqE]⟩,⟨[AiU,Gl,BR,An,Ba,Ai5,Bn,Ah,Dp,AS,Ai,A2,DX,EN,Bq,Ab],[1,Aqy,AkZ,0x3315adfe4264c0,-0x530d75c975bbe,0xef69466a81260,Akm,0x3affe7b3362360,0x46dd2c5b61aada,0x4f64ba9fb00660,AnG,Ak5,Akj,Akk,0xd0e8339b06ba0,-0xf272b8065692c0]⟩,⟨[AiU,An,Bj,Az,Gu,At,Ai5,Ao,Ah,Af,AB,Bd,A2,DX,EN,Dq],[15,AlT,Am7,An2,0x9036178ef1bafe,AlT,-0x2d8460d786738e0,An1,AnZ,An0,AlC,AnH,An3,AoA,An4,-0x33087b0ced2cb84]⟩,⟨[AiU,AB,Bj,An,Bd,Az,Ai5,AS,Ao,Av,At,Ap,Af,Ar,EN,Dq],[3,Ak1,Akl,0x91b18c9f0784f0,Ana,AnE,-0x44bdf6212d5250,0x60240fb4a12754,7097566500164244,0x860b6d0418af40,0xba61f9aeed5b0,Alj,0x3e587864405614,AkC,AkD,-0x97b0a3b8eb694]⟩,⟨[AiU,Gm,Dq,An,Ai8,Ai5,Ah,BR,Bn,D2,AS,Bd,A2,DX,EN,Ai],[3,0x2a9ca33fee138a,0xd497851225008e,0x994109fac72e40,0x59853f7de7ce00,0xdfee3c2fc7d320,75018538444273696,Ak1,AkW,AkE,0x3b23b0e3407720,0x3259b5d0d68b20,Alj,AkC,AkD,0x39119f0492340]⟩,⟨[AiU,Bd,Ai5,Az,An,DS,Ai8,Ao,Ah,Af,AB,Ap,Ay,DX,EN,D2],[3,0x74cffdfb7de5fa,7712084405245188,8036197676844244,81183742913377788,0xeabe198261252,AoB,7097566500164244,0xbeccaa592c84b6,0x3e587864405614,Ak1,Alj,0xb328765fbe3c0e,AkC,AkD,0xe6a47da000e8]⟩]
theorem Aw6:WidePrice73.allOkay73 15 Aw5=true:=by decide +kernel
@[reducible] def Aw7:_L:=[⟨[Af0,C3,Ax,Az,Ak,AA,Ad,An,Ap,Av,Aq,DX,IQ,Gh,CI,Ee],[3,AmT,AuN,AuO,AnS,Aky,Al8,AuP,AkT,AuQ,Akr,Aks,Akt,Aku,AnT,AlX]⟩,⟨[Af0,CH,DD,Av,Ax,AA,Az,Ag,A5,A2,Aq,DX,IQ,Gh,Ak,Ee],[1,AkX,All,AuM,Aoq,AkA,0xa9eee2a7a6b74379bb82c78b1671f900,AmS,AlR,Ak6,Akn,Akv,Akw,Akx,Ao0,Alh]⟩,⟨[Af0,DB,CH,Ax,Az,AA,Ad,Ak,Ap,Av,Aq,DX,IQ,Gh,Ag,Ee],[1,All,AkX,Arw,Ap1,AkA,Ak6,AnU,Alg,0x3d31ce8bc9a38363dedc3ee1887b9480,Akn,Akv,Akw,Akx,AmS,Alh]⟩,⟨[AgU,Fb,Bb,AP,A3,Ag,Bm,Be,Av,U8,AM,A2,DV,DN,UC,Zm],[4,Arj,ApF,0xd7fc163c6267bbe1008a543464c6aca800,0xd8d8e568a884ac8e8210d590ed94f0a5c,0x4ce91120adc147d9b1b879745dfbd2b000,0x79b98b7a6ad3ad98dbd6caa3506b4f5a4,ApF,0x12b30ba9d91afaf247a12706f1c8c1b000,0xf6898354fd77cb102e1061820e17b0a5c,0x142c15ab1c142252dc015c2aafdcde0000,0x2242f2854ec70582ed37ee1e5b4ea8000,Ark,Arl,Arm,0x383999a55f372ef26495493acd31e251b]⟩,⟨[AgU,Av,Bm,AP,A3,Bb,AA,Be,Ag,ZZ,A5,A2,DV,DN,UC,EK],[1,0x4acc2ea7646bebc91e849c1bc72306c00,AsL,0x35ff058f1899eef84022950d1931ab2a00,Apz,AkB,Akz,AkB,0x133a44482b7051f66c6e1e5d177ef4ac00,Atx,0x28582b56382844a5b802b8555fb9bc000,0x30e8e7f78bda06067350b3dcf68d66000,Ako,Akp,Akq,0x76c3d8ec71a58411a152e9e51308e4749]⟩,⟨[AgU,AeD,Ag,A3,AM,AP,Em,Av,Bb,Fb,Be,A2,DV,DN,UC,Zm],[1,ApF,0x4b547b89c453d1582cf05616c8e4e9ac00,0x151d2b6675c89f97e0e48d666c07a20000,0xba3c3e58cc262abbe2a1863bdbae8000,Aty,AlH,0x3e373d3ade928996fb7468a79336a86c00,Ala,Akz,Ala,Ak8,Ako,Akp,Akq,Ari]⟩,⟨[AgU,A6,Bm,AP,A5,Bb,AA,Ab,Ag,EK,AM,A2,DV,DN,UC,EB],[2,-0x7738312932548e80b1c1e04e235109e3,0x7738312932548e80b1c1e04e235109e30,0x6c3ef4746fb5af1e54185bcff6ef46ca1d,0x3106cc843ecec277c6a95d37bd09004ae,AtC,0x901d17c1a2cc2eceb6a8db7e805e7bca,-0xbd79a91f1f05c014a696aebca7705301a,0x29aabed4c3f7a83153fa07b8933fcf301a,0x6bb5055bdfa8ac7b9c4268410e30dcaf2,0xb2fd0981f7101a3ff3a3f63f349dcb0e8,0x21b39aa7a549ae4f53ac7964a4b8193c6,0xdad21dcfd6b1e1f66b20656facf61a80,0x84b26990350a633497e7f09bf3d4e502,0x60232814b6e59d137d51726b52acd3c2,Atx]⟩,⟨[AgU,Av,Ba,AP,A3,Ag,Bm,Bb,Be,En,A5,A2,DV,DN,UC,EB],[4,AtD,-0x1203a2f8345985d9d6d51b6fd00bcf794,AtE,AtF,AtG,AtH,ApK,ApK,-0xe96dadaff3aaded10f59ebf1ec6d88d78,AtI,AtJ,Ark,Arl,Arm,AtK]⟩,⟨[AgU,Av,Bj,AP,A3,Ag,Bm,Bb,Be,Eo,A5,A2,DV,DN,UC,EB],[12,0x49d8f092a2d0235ec2a30cc8939e055bee,Arj,0x28979baba9e421ab5f89226dfc99ba8bcae,0x431ee390bca609d7fb5d7c57b3bb2c2570,0xfa0078fc97cdf127f7dc2e53737edb209c,0x2cb5126f72dfb57042a8b41d4d3e63b520,AtL,AtL,-0x2aa456617a6a716995738a865f53ccb0d4,0x2fc104bf831b94d661ee703e01831cd5d1,0x2a01d20cc989ad4736cf9aced864c63061,0x520ecb2df082b4bc682c2609e0dc49f00,0x31c2e79613e3e533b8f6fa3a7b6fd5e0c,0x240d2f07c4961ae74efe8ae83f00cf68c,0x81d2ac7d03a25ba7a6636b8917e0ec3a]⟩,⟨[AgU,Av,AP,A3,Ag,E1,Bm,Bb,Be,Gx,A5,A2,DV,DN,UC,EB],[4,AtD,AtE,AtF,AtG,Arj,AtH,ApK,ApK,0xd76a0ab7bf5158f73884d0821c61b95e4,AtI,AtJ,Ark,Arl,Arm,AtK]⟩,⟨[AgU,AG,BV,AP,Af,An,AA,Ao,Ag,Be,AB,Ap,Ay,DV,DN,UC,EK],[5,AtM,Alb,AmA,Alc,Amp,Alq,Alc,Alb,Alb,Ala,Alt,AmB,Ald,Alk,Ale,AnO]⟩,⟨[AgU,AP,Bm,CV,AM,Av,Bb,AA,Be,Ag,AB,Au,DV,DN,UC,EK],[27,0x5af9d620f65abd9925138f8fdbf519946fb,0x923b7a1eb5be6c75867a891020317363ec,Ats,0x97058005a8759625f59257c5546523543c,0x5cc2e6496af61caa3af80f1983a69b89af,0x7fa20408b5505658fa309e6567630b705,Att,0xbb763fb7db130657faf26e66bae80c3ec,0x1e3adebd400a770cd3c692cffae8ec1c5c3,0xee12b44cd24de7d3d07eeeefa3eb98fb,0x4694b0acdf27a567c070e7797ae7a319,Atu,Atv,Atw,0xb628ddcd6b4479fa2cd5ef9348c3604c8b]⟩,⟨[AgU,AP,BV,Af,AG,AK,AZ,AA,Ao,Be,Ag,AB,Ay,DV,DN,UC,EK],[5,AmA,Alb,Alc,AtM,Amp,Alt,Alq,Alc,Alb,0xbe36b89677aa19008536dc65963da9c00,Ala,AmB,Ald,Alk,Ale,AnO]⟩,⟨[AgU,Af,Ed,AP,Ag,An,AA,Ao,Be,BV,AB,Ap,Ay,DV,DN,Nb,EK],[5,Alc,ApO,AmA,Alb,Amp,Alq,Alc,Alb,Alb,Ala,Alt,AmB,Ald,Alk,Ale,AnO]⟩,⟨[AgU,AT,Bb,Ah,AP,An,Ex,BJ,A2,Fb,Ai,Be,DV,DN,Gg,Jr],[1,Apz,AkB,AtO,AtP,AtQ,AtR,AlH,Ak8,Akz,AtS,AkB,Ako,Akp,Akq,AtT]⟩,⟨[AgU,AT,Bb,Ah,AP,An,Ex,BJ,Ai,Fb,Be,A2,DV,DN,Nb,E3],[1,Apz,AkB,AtO,AtP,AtQ,AtR,AlH,AtS,Akz,AkB,Ak8,Ako,Akp,Akq,AtT]⟩,⟨[AgU,Af,Ac,Ag,An,Co,AA,Ao,AP,AB,Ai,A2,AcP,DW,W3,Abh,EK],[1,Ak9,AnQ,AnP,AoV,AnR,Akz,Ak9,AmR,AkB,Alw,Ak8,0x3367d8c8fd81d5a1eeba24a0ecf67b2c0,Akp,Akq,Ako,ApN]⟩,⟨[AgU,Af,Ac,Ag,An,Co,AA,Ao,AP,AB,Ai,A2,Yt,AcR,EK,Abk,I7],[1,Ak9,AnQ,AnP,AoV,AnR,Akz,Ak9,AmR,AkB,Alw,Ak8,Akq,0x3618d66afa8f1197fd53e8478abf84d7f,ApN,Akp,Ako]⟩,⟨[AgU,Af,Ac,Ag,An,AcU,AA,Ao,AP,AB,Ai,A2,EK,Co,Abk,Abh,Aab],[1,Ak9,AnQ,AnP,AoV,0x2f42457c7bd9828849fae51c0d57d403f,Akz,Ak9,AmR,AkB,Alw,Ak8,ApN,AnR,Akp,Ako,Akq]⟩,⟨[AgU,Af,Ac,Ag,AK,Co,Em,Ao,AP,AB,A2,Je,Fb,Jn,AcX,AO,Aab],[1,Ak9,AnQ,AtW,0x94566093758f3d3852658679cfedd1400,AnR,AlH,Ak9,AmR,AkB,Ak8,Akp,Akz,Ako,AnR,Alw,Akq]⟩,⟨[AgU,AW,AP,MH,J5,Em,Ai,Ag,BF,Je,Fb,Jn,BD,Ac,Aab],[1,0x72f4b98c7bdaf78794bbb7a4ead1b5400,Aty,Alb,AsK,AlH,0xc9661c7429ccaeb5a8e8c5003fbf39400,AsJ,AkB,Akp,Akz,Ako,Ala,0x7ab52b8bbe82353fea8986cbe04d85910,Akq]⟩,⟨[AgU,Af,Ac,Ag,Co,Em,Ao,An,AP,AB,Ai,A2,Je,Fb,Jn,AcX,Aab],[1,Ak9,AnQ,AnP,AnR,AlH,Ak9,AoV,AmR,AkB,Alw,Ak8,Akp,Akz,Ako,AnR,Akq]⟩,⟨[AgU,Af,Ac,Ag,Co,AP,Ao,Fb,AB,Ai,A2,UQ,AF,Abk,Abh,Al,EV],[1,Ak9,AnQ,0x1532d9f54a6cc49d44b7367733ed23f64,0x13ff6ffcf18368e32bd7e56a6cc68bd64,0x358a3de0ce2b9b6baab0a4afed30339164,Ak9,Akz,AkB,0x54e5f43e44adac476135a4392a5016764,Ak8,Akq,0x3f706c5530e190f0f12fe240a59dbac9c,Akp,Ako,0xd0d871fe48666abfb46a28355918589c,0x1320fa3690a3ccc0417430580ae487abe]⟩,⟨[AgU,Aj,Be,Ay,Ap,CX,AP,AA,Ao,Ag,EK,BN,AB,Ar,DN,Xo,Ef],[15,Amp,0x285fd5960ffdc3d45ead39baeb5357ec00,0xd3bdb6b6c6b2f239620f341cf49a6c400,Aoi,0x1b23fa2aa39294b0c88c46791c09b12800,0x3143254af573986df735f9830ea01c18e00,AoT,0x3647f4554725296191188cf23813625000,0x4abfd1b488eea4d0c6de44608667ce7400,0x49bfcbedd8c87c4b990c5efd4c45005547,-0x4383cfc0b390588527398034075d091400,ApD,Aoj,Aok,Aol,0xe5e814b6d88f7665646cbd45a5ac681fc]⟩,⟨[AgU,AP,BN,AB,AN,Eg,Em,Ao,AK,Fb,CX,Be,A2,DV,DN,EP,Ag5],[1,0x30e3e6145fc43607b8e4db13000a30fe00,-0x16d542c0bff6f01cf5e4dbcedefe8cf00,AkB,0x3880924720cbcdc4c3dcc486377eba200,0x55c4bd1fc2e02fbfd3ef26f3d640d8c4,0xf32403bb57bf6928221adb3ea388dcd2,Arr,0xbcb7002a98c6e63b0d90f96112aefe200,Akz,0x9044a63bd2983b8185a5b121c32ec500,0xdd0f85d02cd6c64dd8a80bcc2cba0a00,Ak8,Ako,Akp,Akq,0x4e6eb9830dd33932ffa8e1400bbec2700]⟩,⟨[AgU,Ab,BN,An,AP,Eg,Em,N1,AB,Ai,A2,DV,DN,EP,A6,Fb],[1,AtY,Ann,AoW,0x2ea2d37b7079d519b2ce444e78fd75ea00,0xda26a01d99411ff111c4e62f4a97644,0x454bfe9224750ce3143fd020936a17ad2,Alc,AkB,Alw,Ak8,Ako,Akp,Akq,Ann,Akz]⟩,⟨[AgU,Ao,BN,Af,Ag,An,AA,AP,AB,EK,Be,Ap,Ay,Ar,DW,Gf,Eh],[5,Alc,Ars,Alc,Alb,Amp,Alq,AmA,Ala,AnO,Alb,Alt,AmB,Ald,Alk,Ale,ApO]⟩,⟨[AgU,Bb,Fb,Be,AK,BN,Em,Aa6,BF,AP,BP,Ar,DN,Gg,Ag,Ej],[15,0x3281269a400a59b0c84e83dc2a38000,AoT,0x1b05899f577389accdabc21cb3b6a64000,0xa14f163f77c040e2e1c637321f65b6ec00,0x147078f344bf7775a1d52d45241d30f8000,0x112f258152de2d75fef690830d17832324e,0xd7f9cbd4215c430cbc95c261c18afa000,0x561d36520231a5eded89dfd4e5fc7c000,0x2a75f15e0bd70c2e34a11eff33071d9f600,0x6d0aefed3307d42cfc9253dc0ff80e8000,Aoj,Aok,Aol,0x235af0165802f0d8984a9eb10ec58dd400,-0x350c0de1f8e75bf1f88e8d1dbeed269204]⟩,⟨[AgU,BN,Ag,Av,Fb,Au,Em,AP,BP,YZ,Be,Bb,Ar,DN,Gg,Ej],[3,AtZ,0x310d3a7fa5df310f4f0ef00e6645cc0400,0xa6fbbd14d677ff6767dc9470116b6c400,Ak4,0x3968cee156cbc3f3f3b13fe343fda8000,At0,0x9a88479c954bf9dcbe0397f41962cefe00,Aom,AlW,Alw,Anp,AkP,AkQ,AkR,-0x1ff7d58318fb4ff005b85d70f2fc81d34]⟩,⟨[AgU,Cr,C9,Ag,Av,BN,Em,Fb,AP,A5,A2,Ar,DN,Gg,QH,Ej],[5,At1,At2,At3,At4,At5,At6,Alq,At7,At8,ApE,Ald,Alk,Ale,AoX,-0x48fa4db3be7899aa9296c9c7b26e7830ac]⟩,⟨[AgU,Ag,Be,C9,AK,BN,AA,EK,HQ,AP,Ap,Ay,Ar,DN,Gg,Ej],[3,0x8ad4de3ea1536af5ce9d0c5bdf17ac400,0xea6185ac18b4c674f95ab0fed0ac18000,Alc,0xdb10d4e33704274aa42a4d3d8a51cbc00,At9,Ak4,0x19a1a4faeaa34c8a54fa0c3f9b339d5db,Anp,0x93a0bd49ad67ac09d0019775148437be00,AlW,Aog,AkP,AkQ,AkR,Aua]⟩,⟨[AgU,Cr,Ab,Fb,BN,AS,Ag,Em,AP,Ai,A2,Ar,DN,Gg,A6,Ej],[3,AmQ,Aub,Ak4,Aom,Arp,Auc,Anq,AoU,Aud,AlW,AkP,AkQ,AkR,Art,Amz]⟩]
theorem Aw8:WidePrice73.allOkay73 16 Aw7=true:=by decide +kernel
@[reducible] def Aw9:_L:=[⟨[AgU,Cs,Fb,BP,Em,AP,AX,AK,A5,A2,Ar,DN,Gg,BN,Ej],[3,AmQ,Ak4,AoX,Anq,Aue,Auf,Aug,AlQ,Alf,AkP,AkQ,AkR,Auh,Amz]⟩,⟨[AgU,Cq,Av,AP,BN,BP,Em,DZ,Fb,A5,A2,Ar,DN,Gg,Ah,Ej],[1,AkB,Anr,Ans,Ant,AmO,Anu,AkJ,Akz,Alo,AkJ,Ako,Akp,Akq,Anv,Aq6]⟩,⟨[AgU,Cq,AP,Fb,DZ,BN,Em,Av,BP,A5,A2,Ar,DN,Gg,Ah,Ej],[1,AkB,Ans,Akz,AkJ,Ant,Anu,Anr,AmO,Alo,AkJ,Ako,Akp,Akq,Anv,Aq6]⟩,⟨[AgU,Bb,Fb,Be,AP,BN,Em,Ag,BF,AS,Av,BP,DV,DN,NG,E3],[3,Aui,Ak4,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Auq,Aur,AkP,AkQ,AkR,Aus]⟩,⟨[AgU,Cr,BN,Ag,Av,C9,Em,Fb,AP,A5,A2,DV,DN,NG,AS,E3],[3,AmQ,Aom,Amo,0x2998716ef15d5e034caac8db3413998400,Art,Anq,Ak4,0x9ef1a7c60fe695742e3123ed1b7c553e00,AlQ,Alf,AkP,AkQ,AkR,AoX,Aon]⟩,⟨[AgU,Cs,Ag,Fb,Bl,AS,Em,AP,A5,BP,A2,DV,DN,NG,BN,E3],[3,AmQ,Amo,Ak4,ApT,ApT,Anq,Aut,AlQ,Auu,Alf,AkP,AkQ,AkR,Auv,Aon]⟩,⟨[AgU,Cq,Av,AP,BN,BP,Em,DZ,Fb,A5,A2,DV,DN,NG,Ah,E3],[1,AkB,Anr,Ans,Ant,AmO,Anu,AkJ,Akz,Alo,AkJ,Ako,Akp,Akq,Anv,Aoo]⟩,⟨[AgU,Cq,Av,Fb,DZ,AP,Em,BN,BP,A5,A2,DV,DN,NG,Ah,E3],[1,AkB,Anr,Akz,AkJ,Ans,Anu,Ant,AmO,Alo,AkJ,Ako,Akp,Akq,Anv,Aoo]⟩,⟨[AgU,Bb,Fb,Be,AP,BN,Em,Ag,BF,AS,Av,BP,DV,DN,Nb,E4],[3,Aui,Ak4,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Auq,Aur,AkP,AkQ,AkR,Aus]⟩,⟨[AgU,Cr,BN,Ag,BC,Au,C9,Em,Fb,AP,Be,A2,DV,DN,Nb,E4],[3,AmQ,Aom,0x1f0aa1e90c93a15c01be2b682b42d82c00,0x756b55c1d1f965b2df553072a7827ec00,0x6ba8cd25bb5ace1468185acf656840000,0x792dcc54be40fbcd6d2fb5f39ec3d1400,Anq,Ak4,0x9b423ec9eab37c64bf7e88d11e3b918200,Alw,AlW,AkP,AkQ,AkR,Aon]⟩,⟨[AgU,Cs,AP,Fb,Bl,Ag,Em,AS,A5,BP,A2,DV,DN,Nb,BN,E4],[3,AmQ,Aut,Ak4,ApT,Amo,Anq,ApT,AlQ,Auu,Alf,AkP,AkQ,AkR,Auv,Aon]⟩,⟨[AgU,Cq,BP,AP,BN,DZ,Em,Av,Fb,A5,A2,DV,DN,Nb,Ah,E4],[1,AkB,AmO,Ans,Ant,AkJ,Anu,Anr,Akz,Alo,AkJ,Ako,Akp,Akq,Anv,Aoo]⟩,⟨[AgU,Cq,Av,Fb,DZ,AP,Em,BN,BP,A5,A2,DV,DN,Nb,Ah,E4],[1,AkB,Anr,Akz,AkJ,Ans,Anu,Ant,AmO,Alo,AkJ,Ako,Akp,Akq,Anv,Aoo]⟩,⟨[AgU,Be,BN,Ag,Ba,An,OC,Ao,AP,Af,AB,Ap,Ay,DV,DN,Gf,En],[5,Alb,Ars,Alb,ApU,Amp,ApO,Alc,AmA,Alc,Ala,Alt,AmB,Ald,Alk,Ale,Auw]⟩,⟨[AgU,Af,An,Be,Ba,BN,Ag,Ao,AB,En,AP,Ap,Ay,Ar,DN,Gf,KQ],[5,Alc,Amp,Alb,ApU,Ars,Alb,Alc,Ala,Auw,AmA,Alt,AmB,Ald,Alk,Ale,ApO]⟩,⟨[AgU,Ag,Ba,BN,AK,En,BP,BF,N4,AP,AN,DV,DN,Gf,AcG,NQ],[3,0x1949596e96d768184c8235d9516e90400,ApV,Aru,0x2b2820cd519d7bc68990c7d5981645fc00,0x3e4983a72436dd26db5c04b55a293f7076,0x140b13d24b52676bc97acdf5792d2cc000,Anp,Alf,0x7ed73cbf7cb44d0a0804f5e24a07753e00,Alf,AkP,AkQ,AkR,0x2b5a5ce2e878e27d7ff165b03d3d92000,0xaa10fb10e0179d2f696f0dfef66da1d34]⟩,⟨[AgU,En,Ba,AK,Ah,T7,N4,NQ,AN,Bb,BN,DV,DN,Gf,AP,BP],[3,0x16022e0874ce9bf45e46bbe143d2eb7076,ApV,0x56540888d2bbea7344cd38ec325573c00,0x275775dbaddf33a0da0c17a46a07d7c400,AlW,0x136b8947effffadcea05b0d3f87be88000,Aux,AsV,Anp,AtZ,AkP,AkQ,AkR,0xb1b0cb11a5d5dc702a6046e7df03650200,0x438322f61d7293c860ddf0fde1d8bc000]⟩,⟨[AgU,Bb,Ba,BN,Ag,En,Bl,BF,AP,AK,AO,DV,DN,Gf,IZ,NQ],[5,0x1210515e8b87b3b44aa495096ed9a7800,ApU,0x4798ec4ed69eac50dd4bf918dd848e000,0x2a2600a500ef494795eaeba09af7a2c400,0x4466eace290a61661950fec0f77d98a61a,0xa1bb3de4b615e2f06d37bfd15cf10a000,0xab4ebc9a89e31b8ea217a697c8894800,0xd1f75655c85a7a9f8b5c028352dec79200,0x2069da020c22f53081fe9c5f5afe563c00,0x1d45791437cc7fb4efa2a6cdb8656e3000,Ald,Alk,Ale,0x251f22c6b1bce76d6d219029a05949e000,0x8aef177d193f1302053f19b2ce94270ac]⟩,⟨[AgU,Cr,AP,Ag,Ba,BN,C9,Av,En,A5,A2,DV,DN,Gf,AeO,NQ],[5,At1,At7,At3,ApU,At5,At2,At4,At6,At8,ApE,Ald,Alk,Ale,AoX,0x48fa4db3be7899aa9296c9c7b26e7830ac]⟩,⟨[AgU,AP,BN,AK,Ba,L4,Ady,En,C9,N4,A5,A2,DV,DN,Gf,NQ],[1,0x2bc82b23587af7161411a8d49d1da44c00,Arr,0xdc908d4f15e75a101bd030420de077600,ApW,AkB,AoO,0x60edef4c2a0fe5accf54d19a190158ed2,Arr,0x851d89684aea9d2503ccf3efe5eec8a00,Alo,AkJ,Ako,Akp,Akq,0x71c3ca901aedbd5527e08d20f81c6ebc]⟩,⟨[AgU,Cr,BN,Ag,Ba,Au,AK,Up,AP,En,A5,A2,DV,DN,Gf,N4],[1,Amy,ApR,0x54c4d74d1992b4b715d66e33d2374ac00,ApW,0x1525063d463b45e21d54c672b89da66f0,0x99d44ac976a7acc936ae7832740f05400,0x6fac5a205a3291350ed12a32f05e926f0,0x35670f756eb6ade50776e5b81c30b937e0,0x4c1d3393113f15e29ccdf7520dbed2cf2,Alo,AkJ,Ako,Akp,Akq,0xf406dd5dbd53f162ee2920065892b220]⟩,⟨[AgU,Cr,AP,AS,Ba,BN,Ab,Ag,En,Ai,A2,DV,DN,Gf,A6,NQ],[3,AmQ,AoU,Arp,ApV,Aom,Aub,Auc,Anq,Aud,AlW,AkP,AkQ,AkR,Art,Aon]⟩,⟨[AgU,Cs,Ba,En,BP,AP,AX,AK,A5,A2,DV,DN,Gf,BN,NQ],[3,AmQ,ApV,Anq,AoX,Aue,Auf,Aug,AlQ,Alf,AkP,AkQ,AkR,Auh,Aon]⟩,⟨[AgU,Cq,Av,AP,BN,BP,DZ,Ba,En,A5,A2,DV,DN,Gf,Ah,NQ],[1,AkB,Anr,Ans,Ant,AmO,AkJ,ApW,Anu,Alo,AkJ,Ako,Akp,Akq,Anv,Aoo]⟩,⟨[AgU,Cq,Ba,En,DZ,BN,AP,Av,BP,A5,A2,DV,DN,Gf,Ah,NQ],[1,AkB,ApW,Anu,AkJ,Ant,Ans,Anr,AmO,Alo,AkJ,Ako,Akp,Akq,Anv,Aoo]⟩,⟨[AgU,Be,Bj,Ag,OA,An,BN,Ao,AP,Af,AB,Ap,Ay,DV,DN,Gf,Eo],[15,Aru,Alq,Aru,0xc60e87925b6f0290562d8664aa7aeedfc,0x1ddbf452354e6c97bd5b4372eb7e61ac00,-0x418636ee6bbe5147d6558cc5f7a9f18000,Auy,0x32f564ed9facc1b903bebdeaa060b72b600,Auy,ApD,Aoi,0x58aeff747facd77dfd19ec62f44d738000,Aoj,Aok,Aol,-0x48952bc011526abb00d5c46aa560a99839]⟩,⟨[AgU,AB,Bj,An,Be,Ag,BN,AS,AP,Eo,Ap,A2,Ar,DW,Gf,Q6],[3,Anp,Akz,Aro,Auz,Auz,At9,Alc,AoU,-0x22a3767704d00f77406499f78339851a5,0x135ecb4447ccdb91352aa27b9413aa000,0x6536a9fb3486890fcbf501b306754000,AkP,AkQ,AkR,Aua]⟩,⟨[AgU,NT,Eo,Av,Ag,AP,BN,Bb,Be,Fb,AS,BP,A2,DV,DN,Gf],[3,Aux,At0,0x238d9653e360a5b1311b553a6ed5b04400,0x2d76ad91907274d00fd3dc103205f18400,0x9e1ed48aaab8b61bfd3eabf24da2a97e00,0x68faefd163a3bd1927ae2944ddfd08000,Anp,Alw,Ak4,0x72d19dc2ad9787e7e7627fc687fb50000,0x3de3c229f1516ccc3291334fdf2580000,AlW,AkP,AkQ,AkR]⟩,⟨[AgU,Be,BN,Ag,AS,E1,An,AP,Bb,AB,Ap,A2,DV,DN,Gf,Gx],[1,0x231bc9b732e49bc8a05382d956d89ffc2,-0x22aeb6672417fb38a7caa0663f33544a0,0x1b706e16288151a926b396c1ad394d75e,0x2c033a924d351d03a15f7332d08d18a38,Akz,0x6490661052ad216ce2a23e77073bb808,0x3654451dcb8737cd6adc80b0f10ef72ede,0x6d13500ecca08ff888e27317a54bb22,0x553f8eb2ed48d52ab9eba3d7dd4c04de,0x3aff0e3b7bce033423f20e7c25421fa3,0x4e0cbbd9bf4e12d790eda9fd47f8805d,Ako,Akp,Akq,0x3ffbe5305afbe2e6bf4949ee22e0d089]⟩,⟨[Af0,Av,Ae,Da,AR,AA,Es,Ag,AB,A5,A2,Aq,DX,IQ,Gh,Ee],[1,0xcc60742941b3788388adcc245bba2c2c0,0x927fb00dedc505805f8c65e2590f6fc0,Ak6,0x3b9e3e301c5b63de983b5b0de22027700,AkA,Ak6,0xdaf7231c7dd96b3eca3938b0ef8624840,AkS,AlR,Ak6,Akn,Akv,Akw,Akx,-0xc3820ca3ea837db82efc8051efc15193]⟩,⟨[Af0,D1,CH,Ae,Ad,Ag,AA,Df,Ap,Ay,Aq,DX,IQ,Gh,An,Ee],[3,AkS,0x1c833554830fe84fb938dd14fc8cb9600,0x14929b3c13840f3862ad475c30ae66c00,Aop,0x732d7553a27809409d3f6f96399c92c0,Aky,ApX,AkT,ApY,Akr,Aks,Akt,Aku,0xbe8e724a751c5a301d1609531cd7bf00,-0xf9a6cda806d648ccbc678792a8b7b799]⟩,⟨[Af0,CC,Ad,Az,Ak,AA,AR,An,Ap,Ay,Aq,DX,IQ,Gh,CI,Ee],[1,All,ApZ,0x1636f5fc4eb2361519d39ac3f2bdd60,0x69d0ef3a8d4e39292631a7c7658f1fa0,AkA,0x8d87665812ea2042c4334d521675f1e0,Anw,Alg,Aoq,Akn,Akv,Akw,Akx,AkX,Alh]⟩]
theorem Axa:WidePrice73.allOkay73 16 Aw9=true:=by decide +kernel
@[reducible] def Axb:_L:=[⟨[Af0,DD,Ak,Ag,AA,AR,Ax,Az,A5,A2,Aq,DX,IQ,Gh,CH,Ee],[1,All,Arv,AmS,AkA,AuF,Aoq,0x85c48f024a005af44fc71d8cbdaa6c80,AlR,Ak6,Akn,Akv,Akw,Akx,AkX,Alh]⟩,⟨[Af0,DC,Ap,Ak,AA,Ax,CH,DB,Ad,Ay,Aq,DX,IQ,Gh,Az,Ee],[1,0x10dc5688846679b4f2a4382fbe9ecd0,Alg,0x4e27dbb65c7a97b223110d156192e700,AkA,0x192cc10832dbdb08865b026cd9c39220,0x34d5d48c63af7c7f897b9d1eddbfcac0,0x21f4507a457ef3ad373f86088d56770,0x6fcd73ea7b9780e819108a40695493a0,0x2c2f4e4971dcf5470da62048dee4ecc0,Akn,Akv,Akw,Akx,0x31070bf2623239ed58e2bc010661cd20,Alh]⟩,⟨[Af0,CZ,A5,Av,Ad,B0,AA,Ak,Az,A2,Aq,DX,IQ,Gh,Ag,Ee],[1,All,AuG,AuH,AuI,AuJ,AkA,Ap0,0x8eead5b7d7d543a415d086fe55a1cf40,AuK,Akn,Akv,Akw,Akx,AmS,Alh]⟩,⟨[Af0,DF,Ag,Ap,AA,Az,Ak,Av,Ad,Ay,Aq,DX,IQ,Gh,CH,Ee],[3,AmT,Anx,AkT,Aky,AuL,AnS,0x154bb53b102a7fb66cfd986a63b0fef00,Aop,ApY,Akr,Aks,Akt,Aku,AnT,AlX]⟩,⟨[Af0,DE,Ag,CH,Ak,Av,AA,Az,Ap,Ax,Aq,DX,IQ,Gh,Ad,Ee],[3,AoY,Anx,AkX,AoZ,0x1369f0d2a55a81ba1054e18315757e780,Aky,0x12e89f08e1759fbc2a089ada568e0e540,AkT,0x4e92f406d2deb89d99a26500d0ce98c0,Akr,Aks,Akt,Aku,Al8,AlX]⟩,⟨[Af0,An,Ax,Az,Ak,AA,Ad,C0,Ap,Av,Aq,DX,IQ,Gh,CI,Ee],[1,Anw,Arw,0x103a4af6d696049be4dc041a710541640,Ao0,AkA,Ak6,All,Alg,0xe6acd4ab993fc571cca501f8f70cd340,Akn,Akv,Akw,Akx,AkX,Alh]⟩,⟨[Af0,DD,Ak,Ax,Ae,AA,Av,CH,A5,A2,Aq,DX,IQ,Gh,Az,Ee],[1,All,Ao0,Aoq,AmS,AkA,AuM,AkX,AlR,Ak6,Akn,Akv,Akw,Akx,0xbf024ed24c375b9bead00dc6c4b87940,Alh]⟩,⟨[Af0,An,B9,Az,Ax,AA,Ad,Ak,Ap,Av,Aq,DX,IQ,Gh,CI,Ee],[1,Anw,All,Ap1,Ak6,AkA,Ak6,AnU,Alg,Arx,Akn,Akv,Akw,Akx,AkX,Alh]⟩,⟨[Af0,CH,DB,Ax,Az,AA,Ad,Ak,A5,A2,Aq,DX,IQ,Gh,Ae,Ee],[1,AkX,All,AkU,0x3b90c207b4f245fe70895f1edd850d40,AkA,0x3b1ce57fddd74492a2cf5aab35a45300,AnU,0x15587af3feab76d2d87fca0684533900,0x1e98e745e4d1c1b1ef6e1f70c43dca40,Akn,Akv,Akw,Akx,AmS,Alh]⟩,⟨[Af0,Dd,B8,Az,An,AA,A5,Ak,Ad,A2,Aq,DX,IQ,Gh,Ax,Ee],[1,AmT,AmT,0x291671d9f2a660d6025726483a837a80,Anw,AkA,0xacec4deabeb6ac1c0d926e8ad2ff8e0,AnU,0x45a69b95309750a3ba75fdc90cc79320,0x140f31309211b5a0d7c77c52ed1a8a20,Akn,Akv,Akw,Akx,0x4e029594968b57880fd69f8bb7835ce0,Alh]⟩,⟨[Af0,DF,Ak,Ag,AA,Av,CH,Az,Ad,A2,Aq,DX,IQ,Gh,Ax,Ee],[3,AmT,AnS,Anx,Aky,0x8012e1b7f804c8f112febc2719f35600,AnT,0xd343dad4e888526aa761ffa04a2e9c80,Al9,AkT,Akr,Aks,Akt,Aku,0x6a5438fc8551993ade6d653f908e4c80,AlX]⟩,⟨[Af0,C2,Ak,CH,Az,AA,A5,Ag,Ad,A2,Aq,DX,IQ,Gh,Ax,Ee],[3,AoY,AoZ,AkX,Ap2,Aky,Ary,Anx,Arz,ArA,Akr,Aks,Akt,Aku,ArB,AlX]⟩,⟨[Af0,CA,A5,Ae,Ad,B0,AA,Ak,Av,A2,Aq,DX,IQ,Gh,Az,Ee],[1,All,AuG,AmS,AuI,AuJ,AkA,Ap0,AuH,AuK,Akn,Akv,Akw,Akx,AmS,Alh]⟩,⟨[Af0,An,AR,A2,Az,AA,C0,Ax,A5,Ak,Aq,DX,IQ,Gh,CI,Ee],[1,Anw,AuR,Ak6,AuS,AkA,All,ApZ,AlR,AuT,Akn,Akv,Akw,Akx,AkX,Alh]⟩,⟨[Af0,B9,Ax,An,Az,AA,Ad,Ak,Ap,Av,Aq,DX,IQ,Gh,CI,Ee],[1,All,Ak6,Anw,Ap1,AkA,Ak6,AnU,Alg,Arx,Akn,Akv,Akw,Akx,AkX,Alh]⟩,⟨[Af0,Cz,B8,Az,Ad,AA,Ak,Ax,A5,A2,Aq,DX,IQ,Gh,Ag,Ee],[11,Ap3,0x1968538164f2b6b114f1df1c25faa200,0x2e4fac45117c1e41c536476a2e26cf800,0x1bbce3603340be5ee34bbb096997b2cc0,0x34ee236a2daf4f4ae4c84583b497fdaff,0x62974ff8e23c1ba8263d25025a7294680,0x33f1c6a952e6803f09c91564acb86efc0,0x1b93ceef74592276e17aae30c6427d740,0x21f01967c29375f0413e88e9d233c1500,0x1b6975327ffad66e8cc98b2fd72bc4884,0x61d9649a24eb645e1e7e5a8beb9a4637,0x1648595028916ecb1f3ded1c3e49e95c,0x49193886aa9ce67c2219732a3dca0c16,0x888e6cafe1f2dc5ff9c6ffe6ee9ba340,-0x20e516e3f85292d08538ec0e0de163151]⟩,⟨[Af0,DF,Ad,Az,Ax,AA,Ak,CH,A5,A2,Aq,DX,IQ,Gh,Ag,Ee],[3,AmT,0xb156b07f9985cdb7e86e1001a0ecf900,Ap2,AuU,Aky,AnS,AnT,0x400970dbfc026478897f5e138cf9ab00,0x5bcab5d1ae754515ce4a5e524cb95ec0,Akr,Aks,Akt,Aku,Anx,AlX]⟩,⟨[Af0,C2,Ad,Az,Ax,AA,Ak,CH,A5,A2,Aq,DX,IQ,Gh,Ag,Ee],[3,AoY,Arz,Ap2,ArB,Aky,AoZ,AkX,Ary,ArA,Akr,Aks,Akt,Aku,Anx,AlX]⟩,⟨[Af0,CH,A5,An,AQ,A2,AA,AK,C0,Ax,Dg,Aq,DX,IQ,Gh,Ee],[1,AkX,AlR,0xe244e967fab84149bb17aeddcdbe9140,AuV,Ak6,AkA,0x1bb6f70052c82f9ef2c9fdc71f4c18a40,All,0xde50daac334bbe8d774460364c510980,Ao0,Akn,Akv,Akw,Akx,Alh]⟩,⟨[Af0,AQ,B9,Az,CH,AA,Dg,An,AK,A1,A2,Aq,DX,IQ,Gh,Ee],[1,0x9bc01c5fd3eb505f767abb4c98fa0100,All,0xed1d8b15e0b71b2933bdff7d4745380,AkX,AkA,AnU,0x12c5e76d2577f46ed70f2e9f55e1db40,Ama,AlR,Alg,Akn,Akv,Akw,Akx,Alh]⟩,⟨[Af0,Ax,B8,AQ,Dg,AA,Be,An,AK,Ap,Ay,Aq,DX,IQ,Gh,Ee],[1,AmC,All,AuV,Ao0,AkA,AmC,0x82fdb042c02a1431ac8caa343f52b1c0,0x11ca3661c7596041c69b82a02076315c0,Alg,0x6a6a11e42a587abf072619c4b77f6400,Akn,Akv,Akw,Akx,Alh]⟩,⟨[Af0,C3,Az,An,Dg,AA,CH,AQ,AK,A1,A2,Aq,DX,IQ,Gh,Ee],[3,AmT,0x4c37f275d851b97513e1f6caacd64500,0x3851b6477067dd4c852d8bde01a591c0,AnS,Aky,AnT,0x1d340551f7bc1f11e637031e5caee0300,Ao1,Al9,AkT,Akr,Aks,Akt,Aku,AlX]⟩,⟨[Af0,C2,Az,An,Dg,AA,CH,AQ,AK,A1,A2,Aq,DX,IQ,Gh,Ee],[3,AoY,0x8bbcc33954b0822fc83ea4910bc8da00,0x77d6870aecc6a607398a39a4609826c0,AoZ,Aky,AkX,0x212c525e2f820b9d917ccdfac29e09800,Ao1,Al9,AkT,Akr,Aks,Akt,Aku,AlX]⟩,⟨[Af0,Cz,D1,Ae,Be,AA,An,AE,Ai,A2,Aq,DX,IQ,Gh,A6,Ee],[75,0x89dea39b5ae32c84e886357e55cddd60,0x42e2478125002d7a27e38ec65ed53640,0x4133e6fa7630ccb0b78413ca2ac594ece0,0x85786b0d656609e744624f046c7f8d90,0x168e34e8e2036ee15e9557cdf15239323f,0x5fbdb53ce2271b46f4649eec3a35d2a4a0,0x70493eb291173b5c3b801556fd1d197d00,0x2d945d42bb0467afc073389315b18d5f50,0x2b5dfbbfe6d37ef5bb7d30620b9b88dc0,0xbae64d9e22c5877d62d28674bb1324b84,0x29b2750d52a44f224a15d80a2babec777,0x97ed49ae2bdf9651a677adc0916c4e5c,0x1f26624505cb9694e5cdc113748330c96,0x27afc95b08a161494797fda8dfae568dd0,-0xcb61ce742a45dacbeb815b64be18486d1]⟩,⟨[Af0,An,Ak,A2,Ax,AA,C0,AR,A5,Az,Aq,DX,IQ,Gh,CI,Ee],[1,Anw,AuT,Ak6,ApZ,AkA,All,AuR,AlR,AuS,Akn,Akv,Akw,Akx,AkX,Alh]⟩,⟨[Af0,An,B9,Ax,Az,AA,Ad,Ak,Ap,Av,Aq,DX,IQ,Gh,CI,Ee],[1,Anw,All,Ak6,Ap1,AkA,Ak6,AnU,Alg,Arx,Akn,Akv,Akw,Akx,AkX,Alh]⟩,⟨[Af0,CB,B8,Az,Ad,AA,Ak,Ax,A5,A2,Aq,DX,IQ,Gh,Ag,Ee],[5,0x4c38fa842ed824133ed59d5471efe60,0xb1da4889c2a2fed7929d19c509da6e0,0x127aa808ef754eb7cab4316d24682f320,0x88c471969e47610a6b2512e81ed72a80,AmD,0x2f8558e22fc52dda34b41b22fa3fdfa00,0x1babd7a518e78f1fdc5724d4fc9411100,0x1098670acb04647f0fd66a49082fe9180,0x137c88e462f05be4c700e4fa3c29367c0,Amb,AmU,AmV,AmW,0x69611cd53b8078aaec825f2a67608140,-0xef3c4962b0e42bbdf76f6ef1d94fe7df]⟩,⟨[Af0,C3,Ak,Az,Ax,AA,Ad,An,Ap,Av,Aq,DX,IQ,Gh,CI,Ee],[3,AmT,AnS,AuO,AuN,Aky,Al8,AuP,AkT,AuQ,Akr,Aks,Akt,Aku,AnT,AlX]⟩,⟨[Af0,DF,Ax,AQ,AK,AA,Ak,CH,A5,A2,Aq,DX,IQ,Gh,Ag,Ee],[3,AmT,AuL,0x1e1c4686acffdfc5ca8b6e74e3b80780,0x162ad60ff330b9b6fd0dc200341d9f200,Aky,AnS,AnT,Al9,Al8,Akr,Aks,Akt,Aku,Anx,AlX]⟩,⟨[Af0,C2,Ax,Ag,Ad,AA,Ak,CH,A5,A2,Aq,DX,IQ,Gh,Az,Ee],[3,AoY,ArB,Anx,Arz,Aky,AoZ,AkX,Ary,ArA,Akr,Aks,Akt,Aku,Ap2,AlX]⟩,⟨[Af0,CB,D1,Ae,Be,AA,An,AE,Ai,A2,Aq,DX,IQ,Gh,A6,Ee],[15,0x2277a8e6d6b8cb213a218d5f95737758,0x8c7f7c7d9b43247336d4df8cbd6faf0,0xcfee42cfde451bd800709d72cf5b30798,0x14f312dc34c268a8b73033f97cca886c,Ao2,0x13a452777ba3ab08111c78ad14c85a09b8,0x189c87188a70322aec55504dc5903c8e80,0x92ee814ff390abbea4db5b0e754a2cebc,AmX,AmY,AmZ,Am0,Am1,0x8fdf3bd4529bb019298f54a8868c4766c,-0x2a1cd0540d22787d5e52bc6f990bcd0ed]⟩,⟨[Af0,Bb,Av,Ad,A1,AA,Ak,BF,Be,AR,Aq,DX,IQ,Gh,Ax,Ee],[1,Am2,AuW,AuX,AuY,AkA,AuZ,Am3,Ao3,Au0,Akn,Akv,Akw,Akx,Au1,ArC]⟩]
theorem Axc:WidePrice73.allOkay73 16 Axb=true:=by decide +kernel
@[reducible] def Axd:_L:=[⟨[Af0,DM,AR,Ae,Da,Bb,AA,Ak,Ag,Ax,Ad,BH,DX,IQ,DP,Ee],[3,Akr,Au2,Au3,Ap4,Ap4,Aky,Au4,Au5,Au6,Au7,Au8,Aks,Akt,Aku,-0x5b000cb43a138b064a669dad4ce480d9]⟩,⟨[Af0,Bb,AR,Ax,A1,Ad,AA,Ak,BF,Av,Be,Aq,DX,IR,DP,Dh],[1,Am2,Au0,Au1,AuY,AuX,AkA,AuZ,Am3,AuW,Ao3,Akn,Akv,Akw,Akx,ArC]⟩,⟨[Af0,BH,AR,Ae,Da,Bb,AA,Ak,Ag,Ax,Ad,Aq,DX,IJ,DP,EZ],[3,Au8,Au2,Au3,Ap4,Ap4,Aky,Au4,Au5,Au6,Au7,Akr,Aks,Akt,Aku,0x5b000cb43a138b064a669dad4ce480d9]⟩,⟨[Af0,AP,BF,I1,An,AA,MH,AB,Be,AK,Aq,DX,Ch,Gh,AO,Gw],[1,0x5b7b797b4a2b9800634cac14cedcf330,Am3,0x85297bf20692962db1d34924b42f6440,0xb3d63e6c3495737a48689182e7c97e00,AkA,0xc3903c14a75a624e2545ed001debd540,Am2,Avd,0x1705a17db5074539d9b9943e6c5e9bfb0,Akn,Akv,Akw,Akx,Ave,0x398d1db9d1dc25c77256494b7cdd661]⟩,⟨[Ahi,EB,Ah,Ag,A2,PU,AA,Bm,DM,A5,AM,Ar,E5,L5,U1,Zo],[3,AkS,Avo,Avp,Avq,Avr,Aky,Avs,0x14d4377831b7d992e0a5046b2b816b3ce,Avt,ApX,Akr,Aks,Akt,Aku,Ap7]⟩,⟨[Ahi,PU,Bm,Ah,EB,A2,Ag,AA,Z5,DM,Aev,A5,Ar,E5,L5,U1],[3,Avr,0x3b4596ded3f1c66498cb47f1815e06700,Avo,AkS,Ava,Avp,Aky,0x82035bd9e46a19d6bee5712b6e9ab06d,0x59c38945df296fd554e81f2a566859ece,ApX,Au9,Akr,Aks,Akt,Aku]⟩,⟨[Ahi,A3,Bm,AP,Z5,PU,AA,Ag,DM,A5,A2,Ar,E5,L5,U1,TY],[1,AkU,0x24b8222a3972c854c0576c06d3d582700,0xe4aaef8c8c886c39bc80d7fd55cfb200,0x7f7b58ac2921b3a6584863018175f2f,0x19816891811da78c2e0fbcc354993ec80,AkA,Ama,0x3fd862d72ffcdc58371f5d256e39c939a,AlR,Ak6,Akn,Akv,Akw,Akx,AkS]⟩,⟨[Ahi,D2,I0,AP,A5,Ah,Do,EB,An,AM,A2,Ar,E5,L5,U1,Zo],[3,Aky,ApY,0x1bc572914dab8fcc6c813e5594482fec0,Avt,Ao1,Ao5,AkS,Avs,ApX,Avq,Akr,Aks,Akt,Aku,Ap7]⟩,⟨[Ahi,Af,Ee,An,AA,Ao,Ah,Bm,AB,Ai,A2,Ar,E5,IK,Gj,Az,DM],[3,AkU,Ap9,Ao6,Aky,AkU,Ao7,Ali,AkV,Am4,AkT,Akr,Aks,Akt,Aku,Ao8,Aqa]⟩,⟨[Ahi,D2,Ee,AK,An,Ah,Ahk,Do,Ao,Af,AB,AN,A2,Ar,E5,IK,Gj],[3,Aky,Ap9,AvB,Avz,Any,Ali,Ao5,AkU,AkU,AkV,Am4,AkT,Akr,Aks,Akt,Aku]⟩,⟨[Ahi,AB,Af,Bm,Ah,An,AA,Ao,DM,Ai,A2,Ar,As,Pr,Gj,Az,EW],[3,AkV,AkU,Ali,Ao7,Ao6,Aky,AkU,Aqa,Am4,AkT,Akr,Aks,Akt,Aku,Ao8,0x26199972527d517e23e14d81e011722d]⟩,⟨[Ahi,Af,Ac,Do,Ao,An,Ah,AB,Ai,A2,Ar,D2,YU,EX,NZ,Ab,O5],[3,AkU,Aqd,Ao5,AkU,0x6dc1606b3002146b94fcb5a5b0c6246c0,0x46d4f7c8d4b084a72a830a51615c6b180,AkV,Am4,AkT,Akr,Aky,Aku,Aks,Ali,-0x2bf776ea0121c1825587da4572cdc63c0,Akt]⟩,⟨[Ahi,Ac,AQ,Al,Ah,Do,AH,Af,An,AB,Ao,A2,Ar,D2,Gy,O5,XA],[27,-0x2cb469337a8e3cda3ff1a87039d95ef04,0x315f8aae7290410649969863603036e40,0x10f8c258708393876802b1bd7d3a378800,0x26fb14350ebc3eea4375130599f2ed21c0,0x81195a02e439cd951c3663238236677f3,AvL,AvM,0x2be74cb7f1968c415756d1a789642dd900,0xab8033a96966512b4d60a1fe005bc580,AvM,0xf9cb6ca34609e5876b230234bdbd51c0,AvN,AvO,AvP,AvQ,AvR]⟩,⟨[Ahi,EU,Ah,Do,D2,Ao,AB,AN,An,Az,A2,Ar,E5,ER,Ge,Af,Dk],[3,Ali,Ap5,Ao5,Aky,AkU,AkV,Am4,0x5ff5edaca191592f4db28922e3b532b00,AvL,AkT,Akr,Aks,Akt,Aku,AkU,Ap9]⟩,⟨[Ahi,L0,AB,AZ,Af,Az,Do,Ai,D2,An,Ao,AW,Ar,E5,ER,Ge,Dk],[3,Ali,AkV,AkT,AkU,Any,Ao5,Ap5,Aky,ArD,AkU,AvB,Akr,Aks,Akt,Aku,Ap9]⟩,⟨[AiU,Ac,Az,Af,At,AiW,AA,Ao,Ah,An,AB,Bd,A2,Qb,IQ,Abi,DM],[15,Aqz,An2,An0,AlT,Apj,Aph,An1,AnZ,AlT,AlC,AnH,An3,0x73be818c26054f,An4,AoA,Aqr]⟩,⟨[AiU,Ac,Az,Af,At,AiW,AA,Ao,Ah,An,AB,Bd,A2,Qe,DM,NO,I8],[15,Aqz,An2,An0,AlT,Apj,Aph,An1,AnZ,AlT,AlC,AnH,An3,Apj,Aqr,An4,AoA]⟩,⟨[AiU,Ac,Az,Af,At,AcV,AA,Ao,Ah,An,AB,Bd,A2,DM,AiW,NO,Abi],[15,Aqz,An2,An0,AlT,0x73be818c26054f,Aph,An1,AnZ,AlT,AlC,AnH,An3,Aqr,Apj,An4,AoA]⟩,⟨[AiU,Ac,Az,Af,At,AiW,An,Ao,Ah,D2,AB,Bd,A2,Ai3,Ar,Abi,DR],[15,Aqz,An2,An0,AlT,Apj,AlT,An1,AnZ,Aph,AlC,AnH,An3,An4,7449294109322589,0x27dbe9e0bd1b8c,0x34a7be59dc7963a]⟩,⟨[AiU,Av,D2,Aji,Bl,Ah,Ai8,Do,Bn,Ajj,D0,Pz,AN,Ar,Nn,G8,Dl],[5,95250991113823856,Am7,86375738598600176,0x1a798b7c9e97e40,0x4f2b92b65f62b70,0x5666ddcebb7710,0x6117779b30fbb42,Aqq,86375738598600176,AkG,6824602919291040,0xeea1b738536ee0,Am8,Am9,0x4a4a2f1a9aaa780,-0x1bc707b86542dc6]⟩,⟨[AiU,BR,An,J8,Az,Kl,Ai5,Do,Bn,Ah,D0,Dl,AN,Ar,Nn,ET,D2],[1,Amf,87816421032191368,An8,0xa9d46642d061e0,An8,0x7faddf66357b40,83399891220200602,Akm,AlU,Amg,Asu,AnJ,Akj,Akk,82674251378789536,Akl]⟩,⟨[AiU,AcK,An,Dl,Ajj,Ai5,Do,Bn,AK,D0,Ajo,FN,AN,Ar,Nn,Az,D2],[1,AqC,0xde17cdcb28bd00,5455441340178102,Asd,-0x97b3f8172bad0,6185322176843898,Akm,AlU,AkZ,Asd,0xc359c6f63a1790,AnX,Akj,Akk,0x42a02c6714be60,Akl]⟩]
theorem Axe:WidePrice73.allOkay73 16 Axd=true:=by decide +kernel
@[reducible] def Axf:_L:=[⟨[AgU,Ac,Ag,Af,An,Cj,AA,Ao,AP,Be,AB,Ap,Ay,Ko,DW,W3,Ka,EK],[5,ApP,Alb,Alc,Amp,ApQ,Alq,Alc,AmA,Alb,Ala,Alt,AmB,0x352cc9eac0c74bbbf25fabd92c86cddc0,Alk,Ale,Ald,AnO]⟩,⟨[AgU,Ac,Ag,Af,An,Cj,AA,Ao,AP,Be,AB,Ap,Ay,Yt,GZ,EK,Kb,I7],[5,ApP,Alb,Alc,Amp,ApQ,Alq,Alc,AmA,Alb,Ala,Alt,AmB,Ale,0x42a1be14b209778a3b607e1a4173fe37b,AnO,Alk,Ald]⟩,⟨[AgU,Ac,Ag,Af,An,AcU,AA,Ao,AP,Bf,AB,Ap,Ay,EK,AgV,Abk,Abh,Aab],[5,ApP,Alb,Alc,Amp,0x2070e96c387dac3bbaa36e40ce6d8a13b,Alq,Alc,AmA,Alb,Ala,Alt,AmB,AnO,ApQ,Alk,Ald,Ale]⟩,⟨[AgU,Ac,Ag,Af,An,Cj,AA,Ao,AP,Be,AB,Ap,Ay,AF,EK,Kb,Ka,Aab],[3,0x6a8a2a2e552954e0b3ebbb1c0ae648938,AtU,AtV,Aro,0x20f46cb10119a67c0848c811171307f43,Ak4,AtV,AoU,AtU,Anp,AlW,0x32363a699b6d0cb1ea20a76a0c498f724,0x81c3a5b0e1f6b0eeea8db90339b6284ec,0x438a5a16414c8b1797643bffe3ee6cff3,AkQ,AkP,AkR]⟩,⟨[AgU,Ac,Ag,Af,An,Cj,Be,Ao,AP,Fb,AB,Ap,Ay,UR,DW,Kb,Ka,EV],[5,ApP,Alb,Alc,Amp,ApQ,Alb,Alc,AmA,Alq,Ala,Alt,AmB,Ale,0xc9f915d7d3df565681abf618053792f4,0x81c4f210b0baa1acfa17e36ddc5ca991,Ald,0x18a9d17e7c7878655734ce2fcb35dc99e6]⟩,⟨[Ahi,A3,Bm,Av,BS,PU,AA,Bf,Ag,Z5,A5,A2,Ar,E5,L5,U1,DM],[1,Aor,0x153c8f475feee100d7940811acb0c7b80,AkX,AkS,0xb9c5ae6bde8eba3569b76bfefd42e300,AkA,AkS,0x19552f2c31516e7e58d350dc7bbc99740,ArE,0x46ee412356a7b6e3137471072bb98f40,0x502ead753cce01c22a62c6716ba42080,Akn,Akv,Akw,Akx,0x20e13d117cf50db06598953b1ff053c9a]⟩,⟨[Ahi,Bf,D2,Ai,Do,Ah,AP,BS,An,Z5,AM,A2,Ar,E5,L5,U1,I0],[1,AkS,AkA,0x8d9a47a535b4a771ac458f38655e600,0x4c80cd0b31e95d61d7d460acbef0d509,0x16cb6e5e7038c391118425df105fa66c0,0x18edf171049e29039f01dcd63aedeb40,AkS,Ap8,ArE,Aor,Alg,Akn,Akv,Akw,Akx,0x9a03460a205f55d80f89151bcdc99880]⟩,⟨[Ahi,A3,Dp,Ba,An,BS,Bm,Ah,Bf,Ag,EB,A5,A2,Ar,E5,L5,U1],[4,0x26199972527d517e23e14d81e011722d0,-0x267de7c553b430ea0e6ec576080006c9c,-0x133f52b23f2879ecb048d375b608b9574,0x1f6f3298fb42162836a7063b539646e26,Avu,0x1ccf0d84101744214231eed09bde1e060,0x2dd64f5b1023a5780e52d59859d7743e6,Avu,0x3028ef7d2d16447f4a89dd882eb5e3734,0x33b4154d2aadb1c40901cd21d316d5e,0x18b35527bbea562db013da66d9e0f7a2b,0x162a8e3cf973a03b14f744863e1177e5b,0x9f7cd86ba2cab10ed608fb44e3e76030,0x2394dec3b05598dc682df2616cf24814,0x81a4f05e034e27868739c0a45322650,0x1a94cebc9b21c82d23ac29e0d0a69008]⟩,⟨[Ahi,An,Bj,Ai,AP,Ah,Bm,BS,Bf,EB,AM,A5,Ar,E5,L5,U1,Dq],[6,0x25cd875a08443ac848e6b00913472de60,Avv,0x959448b709ee6740913d94fea1a3c6d9,0x3ee422b05302804ae6baf2fc5bf698bf5,0x83a599b8eb37f87efc373360e2b9c71ce,0x2b3694461822e631e34ae638e9cd2d090,Avw,Avw,0x4d8e1ff3c0048aa60d82b3b2bca240d,0x3926662b7bbbfa3d35d1f442d01a2b438,0x3cd2a6023b210ebe8aae0d0e9b73f9b8,0xef3b44a174300996410d78e755db1048,0x355f4e258880654a9c44eb92236b6c1e,0xc277688d04f53b49cad6a0f67cb3978,Akn,-0x301d324eddfa0c68bd81be7630fbad830]⟩,⟨[Ahi,An,Ai,AP,Ah,DS,Bm,BS,Bf,EB,AM,A5,Ar,E5,L5,U1,E2],[2,0xc99d7c8ad6c1398184ce5585bc264a20,0x31dc183d034f77c03069dc54e08becf3,0x14f6b63ac6562ac3a23e50fec95232ea7,0x2be1dde84e67fd7fa967bbcaf63ded09a,Avv,0xe6786c2080ba210a118f7684def0f030,Ap7,Ap7,ArE,0x130cccb9293ea8bf11f0a6c0f008b9168,0x1446375613b5af94d8e4af04de7bfde8,0x4fbe6c35d16558876b047da271f3b018,0x11ca6f61d82acc6e3416f930b679240a,0x40d2782f01a713c3439ce0522991328,0xd4a675e4d90e41691d614f068534804,0x99f4a898a45db7eaf12f90028fba6b94]⟩,⟨[Ahi,AG,CT,Ah,Af,An,AA,Ao,Az,Bf,AB,Ap,Ay,Ar,E5,L5,U1,DM],[5,ArF,Ali,Aos,AlB,Aot,AmD,AlB,Aou,Ali,AkX,AnA,Aov,Amb,AmU,AmV,AmW,AnV]⟩,⟨[Ahi,Ah,Bm,C8,Af,AP,AA,Ao,Bf,AB,An,A3,Ar,E5,L5,U1,AM,DM],[1,0x136ccfa217e982dd62942fa9b490c59a0,0x938cc3607b099f9f8e68db779366bdc4,Am3,Avx,0x77d0d92f999643b6281e1b9e8562e990,AkA,Avx,Avd,Am2,0x15716752d382401b0e342b0a69d6f19dc,0x1ecd713da3128d61ba5bd7a79bfb9a04,Akn,Akv,Akw,Akx,Ave,0x8d9b6eecc787fa2a83da086b8fb9c122]⟩,⟨[Ahi,Ah,CT,Az,AG,Af,AZ,AA,Ao,Bf,AB,An,Ay,Ar,E5,L5,U1,DM],[5,Aos,Ali,Aou,ArF,AlB,AnA,AmD,AlB,Ali,AkX,Aot,Aov,Amb,AmU,AmV,AmW,AnV]⟩,⟨[Ahi,Av,Ee,Ah,Af,Bh,AA,Ao,Bf,CT,AB,Ap,Ahj,Ar,E5,IK,Gj,DM],[3,0x54922893f62b51df925180bdcf78f0540,Avy,Any,Ao4,0x3d59dbd3cbfbd1558f0909db4de240a40,Aky,Ao4,Anz,Avz,AkV,AkT,AvA,Akr,Aks,Akt,Aku,0x745986613fe7c74865f30184ede955a4e]⟩,⟨[Ahi,Bf,Ee,Ba,An,CT,Ah,Ao,Af,Az,AB,Ap,Ay,Ar,E5,IK,Gj,Dp],[5,Ali,AnB,-0x180f275ecef29867dc5b0853238ae7ad1,Aot,Ali,Aos,AlB,AlB,Aou,AkX,AnA,Aov,Amb,AmU,AmV,AmW,-0x327955e9d7c9576c53e59ad7cba3fdad3]⟩,⟨[Ahi,Bj,Az,Af,Bh,CT,Ee,Ao,Ah,An,AB,Bf,A2,Ar,E5,IK,Gj,Dq],[15,AmD,Ao9,AmF,Apa,AvC,AvD,AmF,Apb,Apc,AmC,Aow,AmX,AmY,AmZ,Am0,Am1,-0x7f5cda5eb8696ddd1f55c8343f61115a8]⟩,⟨[Ahi,Ee,Az,Af,Bh,DS,CT,Ao,Ah,An,AB,Bf,A2,Ar,E5,IK,Gj,E2],[15,AvD,Ao9,AmF,Apa,Ao2,AvC,AmF,Apb,Apc,AmC,Aow,AmX,AmY,AmZ,Am0,Am1,Aqb]⟩,⟨[Ahi,DM,Ee,Ab,An,Af,AA,Ao,Br,CT,AB,AN,A2,Ar,E5,IK,Gj,Ah],[5,AnV,AnB,-0xa98263e0980d74aa597a0ad09e45d840,AvA,AlB,AmD,AlB,ArG,Ali,AkX,Aow,AnA,Amb,AmU,AmV,AmW,ArH]⟩,⟨[Ahi,DM,Ee,Az,DJ,AZ,Af,AA,Ao,Ai,CT,AB,An,Ar,E5,IK,Gj,Av],[5,AnV,AnB,ArH,Ali,AnA,AlB,AmD,AlB,ArH,Ali,AkX,0x1bae8e0fec8177f9e8742105a0b33f6c0,Amb,AmU,AmV,AmW,0xa98263e0980d74aa597a0ad09e45d840]⟩,⟨[Ahi,AB,Af,CT,Ah,Az,An,AA,Ao,Bf,DM,Ap,Ay,Ar,As,Pr,Gj,Dh],[5,AkX,AlB,Ali,Aos,Aou,Aot,AmD,AlB,Ali,AnV,AnA,Aov,Amb,AmU,AmV,AmW,ArF]⟩,⟨[Ahi,AT,BS,Ah,Ey,BJ,Bf,D2,An,Ai,A2,Ar,E5,Pr,Gj,AA,EZ],[1,Aor,AkS,ArI,ArJ,ArK,AkS,ArL,Ap8,ArM,Alg,Akn,Akv,Akw,Akx,ArN,0x22de581d7fd27661e35130afc2e004cf]⟩,⟨[Ahi,AT,BS,Ah,Bf,Ey,BJ,A2,D2,Ai,An,Ar,E5,Gh,Gj,AA,Js],[1,Aor,AkS,ArI,AkS,ArJ,ArK,Alg,ArL,ArM,Ap8,Akn,Akv,Akw,Akx,ArN,AvE]⟩,⟨[Ahi,AT,BS,Ah,Bf,Ey,BJ,Ai,D2,An,A2,Ar,E5,IK,Gj,AA,DT],[1,Aor,AkS,ArI,AkS,ArJ,ArK,ArM,ArL,Ap8,Alg,Akn,Akv,Akw,Akx,ArN,AvE]⟩,⟨[Ahi,Af,Ac,An,BG,AA,Ao,Ah,AB,Ai,A2,Ar,D8,Nw,Ge,GO,Az,DM],[3,AkU,Aqd,Ao6,Ap6,Aky,AkU,Ao7,AkV,Am4,AkT,Akr,0x10ed6b0e29948dfc64f3d6e6e0b874af1,Akt,Aku,Aks,Ao8,Aqa]⟩,⟨[Ahi,Af,Ac,An,BG,AA,Ao,Ah,AB,Ai,A2,Ar,I9,D9,DM,Gk,Az,EX],[3,AkU,Aqd,Ao6,Ap6,Aky,AkU,Ao7,AkV,Am4,AkT,Akr,Akt,Ap6,Aqa,Aku,Ao8,Aks]⟩,⟨[Ahi,Ac,Ah,Af,Fj,AA,Ao,GO,Adh,AB,Ai,A2,Ar,DM,BG,YU,Av,O5],[1,-0x49a842c3ee32da553357e4039274aadc,Anz,AvG,0x71dcc1ea18d82a77e3824d349f7c5bc3,AkA,AvG,Akv,0x8d7f29b7627f3f42b692f25fa5db90b0,AkS,AmE,Alg,Akn,0x15189ce97e52afda75d3f78b053cffcba,0x7ac1f99b04ed90aefd8dc9ccfab8edc8,Akx,0xe0cd21dba057a572fd588c77d89ae180,Akw]⟩,⟨[Ahi,Tv,Ac,Az,AK,Fj,AA,An,AB,A5,A2,Ar,DM,BG,YU,GO,O5],[1,AkU,AvH,Anz,Ama,AvI,AkA,0x54f5cd1e8cd246ca3607895012f249c0,AkS,AlR,Ak6,Akn,AvJ,Ak6,Akx,Akv,Akw]⟩,⟨[Ahi,Ac,AK,Ci,Ah,Fj,AA,Tv,An,AB,Ar,DM,BG,YU,GO,AO,O5],[1,AvH,0xc87f05b62ad224ab53c83a73a20abac0,Alg,Anz,AvI,AkA,AkU,AvK,AkS,Akn,AvJ,Ak6,Akx,Akv,AmE,Akw]⟩,⟨[Ahi,Aj,Av,A2,Bf,Ah,Af,AA,Ao,Bh,DM,BO,AB,Ar,As,IS,Gj,Dh],[3,0x29e01705c3158df261ed46ab8e7048da0,0x536a1b09b9668883af73b610877b9e2c0,AkT,AmE,Any,Ao4,Aky,Ao4,0x14a1d25845ab0cbf0ff98ddd076f49f20,0x20995855b9bcab63a218742dd108c3f0e,-0x1eb07e66c13b642bbf6372733eae3b720,AkV,Akr,Aks,Akt,Aku,Avy]⟩,⟨[Ahi,Ah,BO,Af,Az,An,AA,Ao,Bf,DM,AB,Ap,Ay,Ar,E5,DP,Gk,Di],[5,Aos,ArG,AlB,Aou,Aot,AmD,AlB,Ali,AnV,AkX,AnA,Aov,Amb,AmU,AmV,AmW,AnB]⟩,⟨[Ahi,Ah,BO,Ao,Af,Az,An,AA,Bf,AB,YU,Ap,Ay,Ar,As,EO,DM,Dj],[5,Aos,ArG,AlB,AlB,Aou,Aot,AmD,Ali,AkX,AmW,AnA,Aov,Amb,AmU,AmV,AnV,AnB]⟩,⟨[Ahi,FM,BO,AB,Bh,B1,AA,Ao,AK,GR,DM,Bf,A2,Ar,E5,ER,Ge,Dk],[3,0x2701cb8f7ec274ca39b33c75ddd85c140,-0x1a87d7d26277dbdc823b8d71ef192b210,AkV,0x4149af3ee0dd087ea938af95789ab6e0,0xc6490cff8d9b3e7e83e1de260508e330,Aky,0x18c9219ff1b367cfd07c3bc4c0a11c660,0xb9b0e8df20fa22d862a3ca07395a3b00,0x2e08bd9a21d916419f152bacde05592b0,0x18480b2cfc359ac527c8aa2b31dea34ee,AmE,AkT,Akr,Aks,Akt,Aku,0x32e12d3697394bb2226c4ac50e8d2c5f]⟩]
theorem Axg:WidePrice73.allOkay73 17 Axf=true:=by decide +kernel
@[reducible] def Axh:_L:=[⟨[Ahi,Pz,D2,AK,FL,BQ,Do,An,C8,BO,GQ,AN,Ar,As,Gh,Gj,Dl],[3,AvX,Aky,Ao1,0x56b62bf9b3c836d5d79a35c2f91910580,0x196245f7b57254f3ead4ca78969638600,0x4d0599862b92310d2ff2c7a6c2c714a1b,AvY,AkV,0x521b457973ffe1ad41670fb45ca967180,0x40fae654321a9a1f2294888dad31c1500,AvZ,Akr,Aks,Akt,Aku,ArX]⟩,⟨[Ahi,G8,J6,D2,GQ,BO,BQ,Do,AK,C8,AN,Ar,As,Gh,Gj,FL,Dl],[3,AvY,AvX,Aky,0x4b2cf568298093653d1d4d42b382eab40,0x70b172b55a31cd7f91015dd36f9ce3440,ArY,0x6169b7ae1a5e239965045110cf696769b,Ao1,AkV,AvZ,Akr,Aks,Akt,Aku,0x60e83b0dab2e301bf222fa77ff6a39bc0,-0x1692a80833d785d067b03e61d5c9cf4e9]⟩,⟨[Ahi,FN,J6,AP,BO,An,AA,Bf,C8,DM,Ay,Ar,As,Gh,Gj,GQ,Dl],[1,0x3120efebd07498073258fd634ff327b40,Av0,0x1b0c073ce13d3adb401becbca738ec000,-0x15c2836dff1f4ccd71e14d7c86655aac0,ArY,AkA,Ama,AkS,0x21ed255ebb55e5499a332010d35979b1a,0x3df89469e09e0782afca4322d607b18c0,Akn,Akv,Akw,Akx,0x283ee75bb57551e9a806816e596cc4500,0x74e87bd3604226330a85bbace4dcf2bd]⟩,⟨[Ahi,AU,D2,Ah,BO,HZ,AK,Do,Dl,C8,BS,FL,Ar,As,Gh,Gj,AN],[1,Av1,AkA,Av2,Ao3,Apd,0xb8e48483eb6f2c1ff79d6d4258a18100,ArZ,Ar0,Am3,Am2,Ar1,Akn,Akv,Akw,Akx,Ar2]⟩,⟨[Ahi,D2,Ji,FL,BO,AI,AK,Do,AN,GQ,BS,BQ,Ar,As,Gh,Gj,Dl],[1,AkA,Alg,0x18ab5613006f9e7f19b5c211a2093fc80,Aor,0x3b2fe96cbcec2a2bceb814e5e73e7340,Ama,0xada57cbe8f87b1d19192b11d57028609,AmE,0xe3fdf165342136c1015a1c703fcd1300,AkS,0x2a3842f955927c8b97a2b071428a3000,Akn,Akv,Akw,Akx,-0x1cca9cd917aacc8794fa7ba80efa6813]⟩,⟨[Ahi,HV,Ji,Ah,AU,Do,Ag,BQ,FL,BO,AN,Ar,As,Gh,Gj,D2,Dl],[3,AkV,AkT,Ali,0x6e28667eac5858fe410644147b8087500,0x157162db1ebf4169d221af992fb2d241b,0x220b32dda555a6ec62e09c39486f2ddc0,AkU,Any,AuU,Am4,Akr,Aks,Akt,Aku,Aky,-0x304359492f94538d1f84a44df3f74539]⟩,⟨[Ahi,Av,D2,BS,BO,Do,ET,C8,Ah,G8,AN,Ar,As,Gh,Gj,BQ,Dl],[1,0x1040908fde35d48ac697703e27ebc4c58,AkA,Am2,0x389bf6442982404993af8131facad4cc8,0x2bd23bc254130012c7a0829ae3e9b5539,Ar1,Am3,0x27ff3a83f938179e0e1ba328e148b4198,0x295b7729f74645ed51ba78909dc914548,Ar2,Akn,Akv,Akw,Akx,0x128b6f65ac8405959f4ef174f766c0658,-0xd4b95224c11079fb09c108bf05f3dbe5]⟩,⟨[Ahi,FN,Uy,ET,An,AN,BO,Do,Az,BS,AK,Ar,As,Gh,Gj,D2,Dl],[1,0x7ea8c8ec00b775a2c6e81153c79e9000,Alg,0xa6b76fcad2d8b1309a0204a9e0c6e980,0x4378df7f43cb4b76f82ffc6de0601cc0,Anz,AkS,0x5934f6cbe462b8ba624d503ad1ee2609,0x1607d1e36b1676b6603b970a8de09cc80,AkS,Ama,Akn,Akv,Akw,Akx,AkA,0x2df9561e88310e11cbf88ace2ed3bed]⟩,⟨[Ahi,Av,D2,Bl,BO,Do,BS,C8,Ah,G8,AO,Ar,As,Gh,Gj,FM,Dl],[3,0x14fc11d91519baa23149961cc0de80860,Aky,Av1,0x2ecf8396be28e9a214806793dc3bad40,0x837fec48939e0486fa761445424e2f05b,0xc1ded639f1950dd7e82a7456c8c0c90,0x6f0513d6c9cb8275132c00fafefecf0,0x5c380fb5662083dc07d62edcecf54e820,0x604cc5a7604b0ec9d2b2af1422766f330,0x1d4dfa03c51d6f41241755c0afbed6e20,Akr,Aks,Akt,Aku,0x379db1b039d98e998c228e249aebb9ab0,-0x20f1577142d1261f893502fc636485c85]⟩,⟨[Ahi,BS,An,Dl,D2,Do,Ai,C8,GR,FN,AW,Ar,As,Gh,Gj,FM,BO],[1,Am2,Av4,Ar0,AkA,ArZ,Ama,Am3,Av2,Apd,Av5,Akn,Akv,Akw,Akx,Av6,Ao3]⟩,⟨[Ahi,BS,An,Dl,Az,BO,EU,Ai,C8,FN,Do,AW,Ar,As,Gh,Gj,D2],[1,Am2,Av4,Ar0,Av6,Ao3,Ar1,Ama,Am3,Apd,ArZ,Av5,Akn,Akv,Akw,Akx,AkA]⟩,⟨[Ahi,Dc,BO,FL,Cl,Ah,D2,Do,AK,A5,A2,Ar,As,Gh,Gj,GQ,Dl],[1,All,0x6bcaf69871047a87481b4f1b2645e380,0x1f658a0cd01447ab32f12dd15beb52ac0,0x4c088e36b2d51629edecf837f6cc9900,AmS,AkA,0x12416ba3c13f25270680afee30b7c9c09,0x11acea4e057cf02e85b08f037f0bbdc00,AlR,Ak6,Akn,Akv,Akw,Akx,0x1366949ce457c20bad1079e6c3316ec40,Alh]⟩,⟨[Ahi,Dc,Az,An,ET,Do,D2,BO,Ah,A5,A2,Ar,As,Gh,Gj,CJ,Dl],[1,All,0xdb89fbeca97577cad409ecddcdf94ec0,0x1fee84f84704e456624cfd8dfd521a700,Av7,Av8,AkA,Av9,Ama,AlR,Ak6,Akn,Akv,Akw,Akx,Ap0,Alh]⟩,⟨[Ahi,JO,Ce,AK,AeC,Ah,Do,D2,ET,A5,A2,Ar,As,Gh,Gj,BO,Dl],[31,0x1379c4ce08e643632d1bc32fbf71f7ca0,0x15b261c406f4112119384e43463e16cc20,0x1ae5901ab52a57281c1d0f7ce968ff4440,0x1aa5012964e6f64894125e4ddc7e891c0,0x131bd92e3f2a0acd3e731329ddbb106e80,0x4d00925df41338cd03f6083726e9cd20d7,0x952ac0e56979b0ea563466d042c39c643,0x1314335a60f92c69bc407dda5d74642520,0x9be36ae07b3d4b149ee95718584f9f400,0xadd03cbf29277c24db571c96342618ac0,0x4d4078d422da2dc32fac59b55e6412974,0x113c1be6c969760ac276416730c55ae9b,0x3ecbe46d8999db25297ff94f9844a8ec,0xce014235b245cf5dd476448e510adc3e,0x21de7cc4cc83fb3f1569a8411de551aa60,-0xe1ed2f0b9d0e6d2ae7709f4fd2ae0a98d]⟩,⟨[Ahi,Ce,BO,AK,Az,AA,DI,TN,An,A5,A2,Ar,As,Gh,Gj,D2,Dl],[1,0x61aa755e9e8359003fb2ee96e60a4a80,-0x28e09216736759c4726402d086dcf800,Ama,0x51c1242ce6ceb388e4c805a10db9f000,0x5405721b4e556270cf3a4f44ec91af7,0x8a8b077511eab2c4b216f1676ce74280,AkS,AvK,AlR,Ak6,Akn,Akv,Akw,Akx,0x47bcf3a747bc918bb42fa8e28959ca66,-0x101673186531712f0a818c19fbfd1713]⟩,⟨[Ahi,JP,D2,Ce,BO,ET,Do,AK,E7,A5,A2,Ar,As,Gh,Gj,An,Dl],[3,Ap3,Aky,0x20b6c0cf7a6c492d55e6023516cfbab00,0x14360e3c9530d6f95d851ed5172d1aa80,0x23fce04fc33590de91a21bbfca2dabb80,0x36c442eb43bd6f7513820fca92275d41b,0x59b1240189eb1e3f4fd62c6ac4a02bfc0,0x68c3f0091928f627778331566bbe2100,Al9,Al8,Akr,Aks,Akt,Aku,0x3d79dd56f5d08dd442ed873efcf23d540,AlX]⟩,⟨[Ahi,Dc,BO,Ab,ET,Do,An,D2,Ah,Ai,A2,Ar,As,Gh,Gj,Br,Dl],[1,All,Av9,-0x17c74bcd4627aee95caa8364141e866c0,Av7,Av8,0x2da724b7119c3bd30f8d9c5bda31af5c0,AkA,0x257749b2e5999a8ff4c4d1b8963c84400,AmE,Alg,Akn,Akv,Akw,Akx,Ap0,Alh]⟩,⟨[Ahi,Ct,DM,E7,AP,An,AA,FN,AK,A5,A2,Ar,As,Gh,Gj,BO,Dl],[1,All,0xecaa8f866fc79cd92e83099339cfb9a,Aoq,Aoq,0x16acb41d2d2109bce8cc9371768f5fcc0,AkA,Ar3,0x1efd16809b9177502e861751d2aa09ac0,AlR,Ak6,Akn,Akv,Akw,Akx,-0x542460664ac3df7115efef8e65585b00,0x301ed0053a83576fca55bc579a58bdad]⟩,⟨[Ahi,Db,BQ,Av,BO,C7,Do,D2,Ah,Az,A5,A2,Ar,As,Gh,Gj,Dl],[3,AkV,Aqe,Aqf,Aqg,Aop,Aqh,Aky,Aqi,Aqj,Al9,Al8,Akr,Aks,Akt,Aku,ArX]⟩,⟨[Ahi,Db,D2,Az,C7,Ah,BO,Do,Av,BQ,A5,A2,Ar,As,Gh,Gj,Dl],[3,AkV,Aky,Aqj,Aop,Aqi,Aqg,Aqh,Aqf,Aqe,Al9,Al8,Akr,Aks,Akt,Aku,ArX]⟩,⟨[Ahi,Dy,Bf,Az,AS,Ah,Do,BQ,D2,BO,BS,An,Ar,E5,NH,Gj,DT],[27,0xde0a27ad939704ea265801f5fdfd9e0,0x62086484e3122fa76d5aaeae452513840,0xb1bcd6e3aec458ee3934c0971ee290a40,0x4e54725f110c938bd7fb4a72711596100,0xe5c1bebdb1f89531bda986498351d2180,0x8e7a9604fd9a6037541e9b4b659ec07f3,0x5a88d6aca2ddb7d22bdf609a7edb8d340,AvO,0xbbc24b5a526bb8f573b2dd48ef6b46e80,0x9d9f912e902ce0dcaafb21dea07beba0,0x1491fc4d7f9933207f85bc3dca0d7b120,AvN,AvP,AvQ,AvR,0x378639ebc48cf14c1c9970bb49367c901]⟩,⟨[Ahi,Dc,BO,An,Ce,Az,Do,D2,Av,A5,A2,Ar,E5,NH,Gj,AS,DT],[3,Ap3,0x83718cca9745159d7a46aea7e7336c00,0x91a62cac8ed88a4498f8149a6bb9840,AuF,0x1f61878fd333f3d1601b532a982852300,Awa,Aky,0x18bbada30cdd63c25879069499b851440,Al9,Al8,Akr,Aks,Akt,Aku,Ar3,Awb]⟩,⟨[Ahi,Ct,An,D2,Bl,AS,Do,Ah,A5,BQ,A2,Ar,E5,NH,Gj,BO,DT],[3,Ap3,0x140a4697d87106b8a2e2eaaa00c68fc40,Aky,0x4f760076ddc09d3bff2d7bff1024d6f0,0xec9be884837e0e7732724600b1c20870,Awa,Ar3,Al9,0x43ccc5021652083d8a76bb5355559da0,Al8,Akr,Aks,Akt,Aku,0x6c1f15e10867eba090d92d507194f960,Awb]⟩,⟨[Ahi,Db,Av,D2,BO,C7,Do,Az,BQ,A5,A2,Ar,E5,NH,Gj,Ah,DT],[3,AkV,Aqf,Aky,Aqg,Aop,Aqh,Aqj,Aqe,Al9,Al8,Akr,Aks,Akt,Aku,Aqi,Awc]⟩,⟨[Ahi,Db,Az,D2,C7,BO,Do,Av,BQ,A5,A2,Ar,E5,NH,Gj,Ah,DT],[3,AkV,Aqj,Aky,Aop,Aqg,Aqh,Aqf,Aqe,Al9,Al8,Akr,Aks,Akt,Aku,Aqi,Awc]⟩,⟨[Ahi,DU,BS,Ah,BQ,Av,BO,Do,Az,D2,AS,Bf,A2,Ar,E5,IK,Gj],[3,0x565fd68b47006596beef72f82cef3839,AkV,0x1527a7d2defc9f54e62c6881529aa71c0,0x78dc1a08e6e43b3d2384560d5ac6be80,0x48e89694b25f706b73c13250c606dc00,0xdcb7cbd4075d43f143a42019b8e11d00,0xbb8196a608e5b31380b40a044379bf1b,0x153b2a81e92c6748efde411f528e4f5c0,Aky,0xb250cd91067f25fbe0c97b36ba768c80,AmE,AkT,Akr,Aks,Akt,Aku]⟩,⟨[Ahi,Bf,BO,Az,Ba,An,BQ,Ao,Ah,Af,AB,Ap,Ay,Ar,E5,EO,Gi,Dp],[3,Ar4,Ar5,Ar6,-0xe6f7e05af5e5b7184369e9848868b017,Ar7,AnB,Aoy,Ar8,Aoy,AkV,AkT,Ar9,Akr,Aks,Akt,Aku,-0x1112836eb71c71565cef3b07cac2cc215]⟩,⟨[Ahi,Bf,Bj,Az,An,BQ,BO,Ao,Ah,Af,AB,Ap,Ay,Ar,E5,EO,Gi,Dq],[3,Ar4,AkA,Ar6,Ar7,AnB,Ar5,Aoy,Ar8,Aoy,AkV,AkT,Ar9,Akr,Aks,Akt,Aku,-0xc42aec2275252db30dd062a5d409dcb8]⟩,⟨[Ahi,Bf,BO,Az,An,DS,BQ,Ao,Ah,Af,AB,Ap,Ay,Ar,E5,EO,Gi,E2],[3,Ar4,Ar5,Ar6,Ar7,Aky,AnB,Aoy,Ar8,Aoy,AkV,AkT,Ar9,Akr,Aks,Akt,Aku,0x2a3056907be15e4d8b89c6f823c411fe]⟩]
theorem Axi:WidePrice73.allOkay73 17 Axh=true:=by decide +kernel
@[reducible] def Axj:_L:=[⟨[Ahi,Ac,Az,Af,Bh,Ck,AA,Ao,Ah,An,AB,Bf,A2,Ar,Fk,Nw,Ge,GP,DM],[15,ArO,Ao9,AmF,Apa,Aqc,Ao2,AmF,Apb,Apc,AmC,Aow,AmX,AmY,AvF,Am0,Am1,AmZ,Aqb]⟩,⟨[Ahi,Ac,Az,Af,Bh,Ck,AA,Ao,Ah,An,AB,Bf,A2,Ar,I9,Fl,DM,Gk,EX],[15,ArO,Ao9,AmF,Apa,Aqc,Ao2,AmF,Apb,Apc,AmC,Aow,AmX,AmY,Am0,Aqc,Aqb,Am1,AmZ]⟩,⟨[Ahi,Ac,Az,Af,Bh,Fm,AA,Ao,Ah,An,AB,Bf,A2,Ar,DM,Ck,YU,GP,O5],[15,ArO,Ao9,AmF,Apa,AvF,Ao2,AmF,Apb,Apc,AmC,Aow,AmX,AmY,Aqb,Aqc,Am1,AmZ,Am0]⟩,⟨[Ahi,Dy,Ac,Az,AZ,Fm,AA,Ai,An,GP,Fa,Bf,Ar,D2,Cp,YU,Tv,O5],[1,AkS,0x7779b86d8f13cbf50c0216eb2d1e2034,Arv,0x3aaf482a31a9efd296eeb46bc4faaaa0,0x114bc4515a34d752c3d54fbd3fb2f63b,0x1c4322fde73f98c59faed0a9accd4bf7,0x15c2836dff1f4ccd71e14d7c86655aac0,0xd3ff6ea5858fd83f9ec0e4dcd0d773c0,Akv,0xa3c4539e91c7db105e40cb002ff7f260,AkX,Akn,0x30ba27cb15624eed21747d2d2b559966,Arw,Akx,0x1b5e6c7dd1554b39c077afe6c98dcd080,Akw]⟩,⟨[Ahi,Af,Ac,An,BG,Ah,Ao,D2,AB,Ai,A2,Ar,L8,US,G0,GO,Cp,Az,DR],[3,AkU,Aqd,Ao6,0x1174b2628251214dcb25bc520018c2acc,Ao7,AkU,Aky,AkV,Am4,AkT,Akr,Akt,Aku,0xd4bc48fa781f35f3aeb71085b6dc9cb1,Aks,ArP,Ao8,0x6da5d4c9ffeb59ba33262cbf5caf1221]⟩,⟨[Ahi,Af,C6,An,US,Ac,Ao,AH,Ah,AB,A1,A2,Ar,GA,Ba,AF,L8,Cp,DR],[15,Aox,AmZ,ArQ,Am1,ArR,Aox,ArS,ArT,AmC,ArU,AmX,AmY,Amb,-0x482d761c6cd7c937951118f96aa0b7073,ArV,Am0,ArW,AvW]⟩,⟨[Ahi,Af,C6,An,Bj,US,Ao,AH,Ah,AB,A1,A2,Ar,GA,Ac,AF,L8,Cp,Dq],[15,Aox,AmZ,ArQ,AmD,Am1,Aox,ArS,ArT,AmC,ArU,AmX,AmY,Amb,ArR,ArV,Am0,ArW,-0xa34ab205106f3a253a0e5a8a96bcdfd4]⟩,⟨[Ahi,Af,C6,An,DS,US,Ao,AH,Ah,AB,A1,A2,Ar,GA,Ac,AF,L8,Cp,D2],[15,Aox,AmZ,ArQ,AvW,Am1,Aox,ArS,ArT,AmC,ArU,AmX,AmY,Amb,ArR,ArV,Am0,ArW,0x25e9a39d4cde3d2d65152afd9daa015ce]⟩,⟨[Ahi,BS,An,Fd,Az,Fh,BO,Do,Ah,C8,Dl,AN,Ar,As,Gh,Gj,ET,D2],[1,Am2,0x2761bda127563c3617556420be487c6b0,Apd,0x1a42cf384e3d649c3fad3665c15b5e180,Apd,0xf407f1a323bfa5c41f508a15d01c0780,0x23490b0517968a8ea167574d85f28e409,Ama,Am3,ArC,Ar2,Akn,Akv,Akw,Akx,0x25d117808cf4575e3f270d39e6e576280,AkA]⟩,⟨[Ahi,AcK,An,Dl,Fe,BO,Do,AK,C8,Go,FN,AN,Ar,As,Gh,Gj,Az,D2],[1,Av0,ArY,0x246aad1bf557825fba78b8d032036a1d,Av3,-0x1a30fc02464a3d89dde0cc559aef8840,0x181ed506a554e24e1c12c8018911c489,Ama,AkS,Av3,0x1d017c3df5b9ef125e55bcac233cc58c0,ApZ,Akn,Akv,Akw,Akx,Arv,AkA]⟩]
theorem Axk:WidePrice73.allOkay73 18 Axj=true:=by decide +kernel
@[reducible] def Axl:_L:=[⟨[Ahi,Ac,Az,Af,Bh,Ck,An,Ao,Ah,D2,AB,Bf,A2,Ar,L9,Ax,UT,GP,Gz,DR],[3,0x92a13408a6565182ee4d7ad8aa294644,0xeecae22001de4837d405b22981db9e10,AvS,0xb23d7b03dca1fb14c40505622592793c,AvT,0x2471638bcad8967ca866290fdb68b1574,AvS,0x12b77ea828e17dd63996b2a7e59711170,Aky,AkV,AmE,AkT,Akr,Akt,0x1dc9a16216fb11b7ae5a4524e54cba9c,Aku,Aks,ArP,0x1c0ce10b59592cb99edc97b84f630a35d]⟩,⟨[Ahi,D2,Ac,BG,Az,OP,Af,Ao,Ap,Ah,Ax,EH,Ar,Aho,An,AB,AbF,Ahp,FR,DR],[3,Aky,0x620359e5651902b07b97d29b0afc6064,ArP,0xa010067d4bb040511c770c82c356f4d0,AvT,AvU,AvU,AkT,0x17a32c6254445e54a50f9d02517f5bab0,0x72dddf1fc9265ba7f7182b90bbdb4ce4,0x56cfdb2b2e796f1aea17de3136f9fdec,Akr,Akt,0x2ba4777f9d4a56acf13f974d2ac716b1c,AkV,Aks,Aku,Anz,0x177e14980b3b6d55e41b8ff28876d4a8d]⟩,⟨[Ahi,D2,Ac,An,BG,Az,OP,Af,Ao,Ax,Ah,Ap,EH,Ar,AB,US,AbF,L9,FR,DR],[3,Aky,0x284df91639cf30ce5f9cd355678f0624,0x358fa42338bb06bfce0ebb2d22dde234c,Akn,0x2ca544def51c9c8ce4810df77c7c4050,0x2cead8dffcb73034392694e02d668c43,AvV,AvV,0xd7db488a54e78af3a80f6a4a99daaad4,0x1ed9d87c39ad9890e88efceb05ed06f30,AkT,0x3fc9f46d8ab447c01f5f48c1d5f68c,Akr,AkV,Aku,Aks,Akt,Anz,0x121513849f2c81a8b17c080401249432d]⟩]
theorem Axm:WidePrice73.allOkay73 19 Axl=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.Pay73J12
open ProximityPrize.SubmissionBinaryLower.Pay73J12
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10 → q10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → q11
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → q18
open ProximityPrize.SubmissionBinaryLower.FQ renaming f19 → q19
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4 → q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f13 → w13
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f14 → w14
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f15 → w15
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f16 → w16
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f17 → w17
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f18 → w18
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f19 → w19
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
theorem G512Pay73Mainx202a0n0:Rules53 .g 512 ⟨767061116796159753166884978858762376192,767061116796159753166884978858762376192,-5074422012891973206351012654388183629824,-72493064473079804611273789548431530256,2609704070919066407786780116742523345168,-2537211006445986603175506327194091814912,-162183637296003175207287000156858833168,0,95779944919382529220560647667468680677,-15959112464788040669449856064092603247104,122376021681153161628974655829283225600,182165449416802277739130844820161601536,-1390179875820469027086367707110522337463,0,145431345038978479748049061434757942592,88192232681353571641913000534601265793,63894215461475948344550189988096403937⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hv.2
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have d:=h.q.hr
  have u0:=h.q.he.1
  have u1:=h.q.hv.1
  have u3:=h.limit
  have u4:=h.pay.pole.1
  have u5:=hz.hw
  have u9:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·exact w14 AwU 2 J h.q.hi erz ezr n o h.pay.pos u4 un f0 s0 b1
  ·rcases h.noGPay with s|⟨s,a0⟩|s;exact q8 AfM 13 h.so u5 az s h.b0 u1 m u0 o;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;rcases splitGap53 h.modT (by decide) (258) with l|l;exact w15 AwY 1 J m u5 ezr az av n erz j0 u1 l t x f0 o;exact w15 AwY 2 J un u0 u1 m n av o erz u9 t x f0 ezr l;rcases h.zeros60 with ⟨j,j0⟩|⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩;rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;exact w15 AwY 3 J s u5 m az u1 n i0 erz ezr av t x f0 o;exact w15 AwY 4 J s u3 ez d m n j0 j ut t x f0 ezr o;rcases h.zero67plus with l|l|l|l|⟨l,i0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l j0;exact w15 AwY 5 J l0 ezr u1 m n u5 o0 u4 un t x f0 l o;exact w15 AwY 6 J l erz m n u5 u0 j ut t x f0 u3 o;exact w15 AwY 7 J l d m n ezr u3 i0 j ut t x f0 u0 o;exact w15 AwY 8 J l m ezr u1 n o0 u0 j ut t x f0 erz o;exact w15 AwY 9 J l m u3 d n u0 erz ezr ut t x f0 u1 o;exact w15 AwY 10 J l m u3 erz u1 n u0 u4 t x f0 ezr o;rcases h.alignedZero73 j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with y|y;exact w15 AwY 11 J l0 d u0 m n ezr l u4 un t x f0 y o;exact w15 AwY 12 J y erz u0 n m u3 j ut t x f0 u1 o;rcases alignedPay with y|⟨y,k0⟩;exact w15 AwY 13 J l0 i0 u0 d n ezr m u4 un t x f0 y o;exact w15 AwY 14 J u3 k0 d u1 n m erz j ut t x f0 u0 o;exact w15 AwY 15 J l0 l erz n j m u0 u1 ut t x f0 d o;rcases alignedPay with y|y;exact w15 AwY 16 J l d u0 m n ezr l0 u4 un t x f0 y o;exact w15 AwY 17 J y erz m n u1 u3 u0 j ut t x f0 d o;rcases alignedPay with y|y;exact w15 AwY 18 J l d l0 u0 n ezr m u4 un t x f0 y o;exact w15 AwY 19 J y erz u3 u0 n j m u1 ut t x f0 d o;exact w15 AwY 20 J l0 m ez u1 n erz o0 j ut t x f0 d o;rcases h.alignedZero73 j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with y|y;exact w15 AwY 21 J l0 d u0 n ezr l m un u4 t x f0 y o;exact w15 AwY 0 J y u0 erz n m u3 j ut t x f0 u1 o;rcases alignedPay with y|⟨y,k0⟩;exact w15 AwY 22 J i0 m l u0 n d ezr u4 un t x f0 y o;exact w15 AwY 23 J k0 m y u0 n d ezr u4 u1 t x f0 u3 o;exact w15 AwY 24 J l0 l u0 d n erz m u5 j ut t x f0 o;rcases alignedPay with y|y;exact w15 AwY 25 J l d u0 m n ezr l0 u4 un t x f0 y o;exact w15 AwY 26 J y d u0 m n erz u3 u5 j ut t x f0 o;rcases alignedPay with y|y;exact w15 AwY 27 J l d l0 u0 n ezr m u4 un t x f0 y o;exact w15 AwY 28 J y d u3 u0 n erz m u5 j ut t x f0 o;rcases h.alignedZero73 j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with y|y;exact w15 AwY 29 J l0 d u0 n u4 l ezr un m t x f0 y o;exact w15 AwY 0 J y u0 erz n m u3 j ut t x f0 u1 o;rcases alignedPay with y|⟨y,k0⟩;exact w15 AwY 30 J l0 i0 u0 d n ezr m u4 un t x f0 y o;exact w15 AwY 31 J k0 u0 y d n ezr m u4 u1 t x f0 u3 o;exact w15 Aw0 0 J l0 l u5 d n erz m j ut t x f0 u0 o;rcases alignedPay with y|y;exact w15 Aw0 1 J l m u0 d n ezr l0 u4 un t x f0 y o;exact w15 Aw0 2 J y m u5 d n erz u3 j ut t x f0 u0 o;rcases alignedPay with y|y;exact w15 Aw0 3 J l u0 l0 d n ezr m u4 un t x f0 y o;exact w15 Aw0 4 J y u5 u3 d n erz m j ut t x f0 u0 o
  ·rcases h.noGPay with s|⟨s,a0⟩|s;exact q8 AfM 14 h.so u5 az s h.b0 u1 m u0 o;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;exact w15 Aw0 5 J u9 u5 d ezr av n erz j0 u1 m t x f0 o;rcases h.zeros60 with ⟨j,j0⟩|⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩;exact w15 Aw0 6 J j0 u5 ez az d n u1 m s t x f0 ezr o;exact w15 Aw0 7 J s u3 ez d m n j0 j ut t x f0 ezr o;exact w15 Aw0 8 J l0 erz u1 m n u5 u3 j ut t x f0 o;exact w15 Aw0 9 J l0 ezr ez s n u1 m u4 d t x f0 u3 o;exact w15 Aw0 10 J l0 m ez u1 n erz o0 j ut t x f0 d o;exact w15 Aw0 11 J l0 s ez u1 n ezr m d ut t x f0 u3 o;exact w15 Aw0 12 J l0 s ez u1 n ezr m d ut t x f0 u3 o
  ·rcases h.noGPay with s|⟨s,a0⟩|s;exact q8 AfM 15 h.so u5 az s h.b0 u1 m u0 o;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;exact w15 Aw0 13 J u9 u5 d ezr av n erz j0 u1 m t x f0 o;exact w15 Aw0 14 J s d ez az u5 n u1 m ut t x f0 ezr o
  ·exact w14 AwU 3 J ez kwz m n h.q.hi kz h.pay.pos uv ut t x f0 o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.q.hL
  have t:=h.q.hX
  have x:=h.q.hv.2
  have u0:=h.q.hv.1
  have u1:=h.pay.floor
  have u4:=h.q.hK
  have u5:=h.q.hc
  have u6:=h.q.hi
  have u7:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩;rcases h.fix with s|⟨s,a0,h0⟩;rcases hf with j|j;rcases step53 p (20429) with l|l;rcases step53 w (-5126) with y|y;exact q7 AfI 14 u0 h.q.ha u1 l ie x u4 y;rcases splitMultiple53 hb0 (by decide) (-49) with d0|d0;exact w16 Aw8 3 J cm u1 m u4 x j av u0 y uk ut n t f0 d0;exact w16 Aw8 4 J u0 j m u4 u1 u5 av x d0 s ut n t f0 hg;rcases h.bucket hg with y|⟨y,k0⟩|⟨y,k0⟩|⟨y,k0⟩;rcases step53 w (-5126) with d0|d0;rcases step53 p (20433) with e0|e0;rcases splitMultiple53 hb0 (by decide) (-49) with d|d;exact w16 Aw8 5 J e0 x u4 uk m y u0 u1 cm av ut n t f0 d;exact q8 AfM 16 u0 lf ut x d d0 s e0;rcases splitMultiple53 hb0 (by decide) (-49) with d|d;exact w15 Aw0 15 J lf u0 s m ie y cm uk ut n t f0 d;exact w15 Aw0 16 J u0 j m lf ut x u5 d hg d0 s n t f0;rcases h.vCases with e0|⟨e0,a1,l1,t1,p1,b2⟩;rcases splitMultiple53 hb0 (by decide) (-49) with d|d;exact w15 Aw0 17 J l x m u4 e0 y d0 cm uk ut n t f0 d;exact w15 Aw0 18 J u4 j m d e0 u5 x hg s ut n t f0 l;exact w16 Aw8 6 J a1 j m s u1 u5 e0 x hg uk ut n t f0 lf;exact w16 Aw8 7 J u0 k0 m u4 x j u1 av y s ut n t f0 lf;exact w16 Aw8 8 J u0 k0 m u4 x j u1 av y s ut n t f0 lf;exact w16 Aw8 9 J u0 m u4 x k0 j u1 av y s ut n t f0 lf;exact w16 Aw8 10 J o j m h.so u6 u5 h.b0 x av u7 h.pay.pole.1 un n t f0 hg;rcases hf with j|j;exact w16 Aw8 11 J m j h0 uk u0 u1 u5 av x u7 h.q.ha n t f0 hg;exact w16 Aw8 12 J m j h.so o a0 s u5 h.b0 av x u7 un n t f0 hg;rcases hf with s|s;exact w15 Aw0 19 J h.so o x u6 u5 h.b0 m s u7 uv ut n t f0 hg;exact w16 Aw8 13 J h.so o m x u6 u5 h.b0 av s u7 h.pay.pole.1 un n t f0 hg;exact w15 Aw0 20 J u7 h.so ie m her gr h.b0 cm u6 uv ut n t s0 o;exact w16 Aw8 14 J hw u1 ie m u6 her gr ut cm uv av n t s0 o;exact w16 Aw8 15 J hw u1 ie m u6 her gr uv cm av ut n t f0 o
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have o:=h.q.hv.2
  have d:=h.q.hi
  have u2:=h.q.hc
  have u3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with s|s;exact w17 Axg 0 J hk o h.so d s u2 h.b0 m av n u3 un wax0 hX wax1 lmu hg;exact w16 Aw8 16 J h.so hk o d s u2 h.b0 m n uv ut wax0 hX wax1 lmu hg
   ·rcases nu with s|s;exact w17 Axg 1 J hk o h.so d s u2 h.b0 m av n u3 un wax3 wax0 hg xmu wax1;exact w16 Aw8 17 J h.so hk o d s u2 h.b0 m n uv ut wax3 wax0 hg xmu wax1
   ·rcases nu with s|s;exact w17 Axg 2 J hk o h.so d wax0 u2 h.b0 m av n u3 un hg s xmu lmu wax3;exact w16 Aw8 18 J h.so hk o d wax0 u2 h.b0 m n uv ut hg s xmu lmu wax3
   ·rcases nu with s|s
    ·exact w17 Axg 3 J hk o h.so d s u2 h.b0 m av n u3 un rv hg xmu lmu wax2
    ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
     ·rcases nearDiv53 nuq with l|⟨l,i0⟩;exact w16 Aw8 19 J h.so hk o j s g0x0 h.b0 m n ut wax1 cm wax0 l um wax2;rcases h.cash67 with c0|⟨c0,k0⟩;rcases step53 k (0) with x|x;exact w15 Aw0 21 J h.so re x j hk g0x0 h.b0 m n c0 ut wax1 cm wax0 wax2;exact w15 Aw0 22 J hk re j m g0x0 c0 n ue ut wax1 cm wax0 x wax2;rcases h.uCases with x|⟨x,p0,x0,y0,f1⟩;exact w15 Aw0 23 J h.so re m j hk g0x0 h.b0 x n ue wax1 cm wax0 c0 wax2;rcases step53 T (7) with e0|e0;rcases splitGap53 h.modT (by decide) (1) with g0|g0;exact w16 Aw8 20 J x m f1 g0 g0x0 uv o k0 wax1 cm wax0 x0 hk wax2;exact q2 Awg 1 e0 x g0;rcases splitGap53 h.modT (by decide) (1) with g0|g0;exact q2 Awg 2 g0 um e0;exact w15 Aw0 24 J x m y0 g0x0 uv o n g0 wax1 cm wax0 uk hk wax2
     ·have vr:=hv j
      rcases nearDiv53 nuq with l|⟨l,i0⟩;exact w16 Aw8 21 J h.so hk o s g0x0 h.b0 d m n uv ut wax1 cm wax0 l wax2;rcases splitGap53 h.q.hp (by decide) (0) with c0|c0;exact q2 Afy 8 vr m c0;rcases step53 k (2) with x|x;exact q6 Awm 6 l0 c0 x d j ie hk;exact w15 Aw0 25 J c0 m ut g0x0 hk j n uv d wax1 cm wax0 x wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s|s;exact w17 Axg 4 J hk o h.so d s av h.b0 m cm n u3 un y hX xmu lmu g0x0;exact w16 Aw8 22 J h.so hk o s m h.b0 cm n uv ut y rv xmu lmu ue g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=high.eq
  have t:=h.q.hX
  have x:=h.q.hv.2
  have o:=h.q.hL
  have u1:=h.q.hv.1
  have u5:=h.pay.pos
  have u6:=h.q.hi
  have u7:=high.w2
  have u9:=h.q.ha
  have v2:=h.pay.pole.1
  have v3:=h.pay.floor
  have v5:=h.q.hp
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
   ·exact q8 AfM 17 hw n h.b0 x u1 h.so u9 wax0 hg
   ·exact q8 AfM 18 u1 u9 x wax0 h.b0 hw h.so n hg
   ·exact w16 Aw8 23 J hw av un v2 la m h.q.hc h.b0 x hg n u5 wax1 t wax2 wax0
   ·rcases splitGap53 v5 (by decide) (230) with s|s;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;rcases splitGap53 v5 (by decide) (229) with l|l;exact q9 Aws 1 l n m u1 u9 h.so h.b0 hg x wax0;rcases h.uCases with c0|⟨c0,k0,t0,r0,j1⟩;exact w16 Aw8 24 J m n u5 c0 wax0 g0x0 h.b0 j cm la av ut o t wax1 l;exact q9 Aws 2 s h.so n t0 wax0 h.b0 u1 hg x m;exact q6 Awm 7 n s j0 l0 m hg wax0;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;exact w15 Aw0 26 J s cm m u6 wax0 g0x0 h.b0 j u5 h.so ut o t wax1 um;exact w16 Aw8 25 J j n u6 m wax0 g0x0 s u5 uv ut o t wax1 j0 cm
   ·exact w16 Aw8 26 J h.b0 n h.so x u6 h.q.hc m u5 hg av v2 un wax1 wax2 wax3 wax0
   ·rcases splitGap53 v5 (by decide) (179) with s|s;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;rcases splitGap53 v5 (by decide) (178) with l|l;exact q9 AfO 15 x u1 h.so m u9 n h.b0 hg l wax0;rcases h.uCases with c0|⟨c0,k0,t0,r0,j1⟩;exact w15 Aw0 27 J cm m c0 j g0x0 l u6 h.b0 u5 h.so ut o wax1 wax2 wax0;exact q9 Aws 3 h.b0 n h.so hg t0 x s u1 m wax0;exact q6 Awm 8 j0 n l0 m hg s wax0;exact w15 Aw0 28 J h.so x m g0x0 s cm h.b0 u6 uv ut o wax1 wax2 u5 wax0
   ·rcases h.mains60 high with ⟨s,d⟩|⟨s,d,h0,n0⟩|⟨s,d,h0,n0⟩|⟨s,d,h0,n0,i1⟩|⟨s,d,h0,n0,i1⟩;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;rcases splitGap53 h.modT (by decide) (174) with l|l;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;exact w16 Aw8 27 J v3 cm av c0 n g0x0 l j0 m lm wax1 t wax2 x wax0;exact q1 Afw 0 s j1;exact w16 Aw8 28 J n x u1 cm u9 g0x0 m lm l av v3 wax1 t wax2 wax0;rcases step53 p (1653) with j|j;exact w16 Aw8 29 J n0 h0 x u1 n g0x0 cm m s ut wax1 t wax2 j wax0;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;exact w16 Aw8 30 J x av h0 l n h.q.hc hg j m v2 un wax1 t wax2 wax0;exact w16 Aw8 31 J n0 l cm n u7 x g0x0 m uv ut wax1 t wax2 i0 wax0;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;exact w16 Axa 0 J n0 cm lm g0x0 m d j s ut wax1 t wax2 n wax0;exact q6 AfG 1 u6 h0 u7 m j j0;exact w16 Axa 1 J n0 u1 m n lm g0x0 d cm s ut wax1 t wax2 ie wax0;exact w16 Axa 2 J n0 m cm d n g0x0 u1 lm s ut wax1 t wax2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s,d⟩|⟨s,d,h0,n0⟩|⟨s,d,h0,n0⟩|⟨s,d,h0,n0,i1⟩|⟨s,d,h0,n0,i1⟩;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;exact w16 Axa 3 J v3 cm av m n g0x0 x j0 u7 u1 lm o t y7 wax0;exact w16 Axa 4 J n0 n x u1 h0 g0x0 cm m s ut o t y7 u7 wax0;exact w16 Axa 5 J n0 x cm high.w5 u7 g0x0 m s lm ut o t y7 n wax0;exact w16 Axa 6 J n0 u1 m n lm g0x0 d cm s ut o t y7 ie wax0;exact w16 Axa 7 J n0 u1 cm d m g0x0 n lm s ut o t y7 ie wax0
    ·rcases h.mains60 high with ⟨s,d⟩|⟨s,d,h0,n0⟩|⟨s,d,h0,n0⟩|⟨s,d,h0,n0,i1⟩|⟨s,d,h0,n0,i1⟩;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;exact w16 Axa 8 J v3 cm av m n g0x0 x j0 u7 u1 lm o t wax1 ge8;exact w16 Axa 9 J n0 n x d u9 h0 g0x0 cm m av ut o t wax1 ge8;exact w16 Axa 10 J n0 m cm high.w5 x g0x0 u7 s lm ut o t wax1 n ge8;exact w16 Axa 11 J n0 lm m n d g0x0 u1 cm s ut o t wax1 ie ge8;exact w16 Axa 12 J n0 u1 cm d m g0x0 n lm s ut o t wax1 ie ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with s|⟨s,d⟩|s;exact w16 Axa 13 J av n x g0x1 u6 s h.b0 m h.so u5 v2 un o t y g0x0;exact w16 Axa 14 J h.so u6 av g0x1 n x h.b0 u5 g0x0 m v2 un d t y s;rcases h.mains60 high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;rcases splitGap53 v5 (by decide) (340) with c0|c0;exact q6 Awm 9 u9 x u1 lm g0x0 m c0;rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩;rcases h.uCases with e0|⟨e0,a1,l1,t1,p1⟩;rcases step53 T (355) with g0|g0;exact w16 Axa 15 J x g0x1 n d0 g0x0 lm i0 c0 m e0 o t y g0 s;exact w16 Axa 16 J g0x0 g0x1 d0 ie g0 c0 s e0 v3 n o t y m lm;rcases splitGap53 v5 (by decide) (341) with g0|g0;exact q6 Awm 10 x l1 g0x0 g0 lm m u1;exact w16 Axa 17 J v3 g0x1 n x g0x0 high.w5 i0 m d0 um o t y g0 s;exact q1 Afw 1 f1 j;rcases splitGap53 v5 (by decide) (340) with l|l;exact q6 Awm 11 u1 x u9 lm g0x0 m l;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;rcases step53 p (798) with d0|d0;exact w16 Axa 18 J l0 m x g0x1 n o0 u1 g0x0 j ut o t y d0 s;rcases step53 k (725) with e0|e0;exact w16 Axa 19 J m n c0 g0x1 d0 e0 g0x0 o0 l j ut o t y s;exact w16 Axa 20 J l0 n x g0x1 u9 c0 e0 m g0x0 j ut o t y l;exact w16 Axa 21 J l0 m u7 g0x1 n c0 x g0x0 uv ut o t y k0 s;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;exact w16 Axa 22 J l0 g0x1 g0x0 lm m j0 l j ut o t y n s;exact q6 AfG 18 o0 u6 u7 m l i0;exact w16 Axa 23 J l0 u1 m n lm j0 g0x1 g0x0 j ut o t y ie s;exact w16 Axa 24 J l0 g0x1 g0x0 j0 n m u1 lm j ut o t y ie s
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with s|⟨s,d,h0⟩|s;exact w16 Axa 25 J av g0x1 x s u6 n h.b0 m h.so u5 v2 un o t y g0x0;exact w16 Axa 26 J u5 g0x1 u6 av x n u7 m g0x0 v2 ut d h0 y s;exact w16 Axa 27 J s g0x0 u1 x m n v3 av cm u7 lm ut o t y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 Axa 28 J av n x u7 g0x1 u6 m v3 u5 v2 ut o t y g0x0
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
theorem G64Pay73auxx426a0n1SB:MixRules62 .aux 64 ⟨351421925962677513622203242999396598848,351421925962677513622203242999396598848,-504995637974850924960315395794441008448,85536851493377993244059939293229243468,228438679035900041090188639170128064692,-313975530529278034334248578463357308160,10051822236107772325841085279683152332,0,102336495606992044503218396440750646621,552466031801285847750278302913168525184,8443098114895627523117787107796363392,12297555949956674870628081222225137984,-204026596065463531211889619968017545830,52998871417132332735975898406987618316,11823989496632938320438924557281956357,0,2692606615122327343354908413491186068⟩ 8833145236188722122662649734497936386:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have d:=h.q.hr
  have u3:=h.q.he.1
  have u4:=h.q.hi
  have u5:=h.q.hv.1
  have u6:=h.q.hv.2
  have u7:=h.limit
  have u9:=h.pay.pole.1
  have v1:=h.pay.pos
  have v2:=hz.hw
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·have mixZ:=pickZero73_0 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,h0,n0⟩|⟨s,m,h0,n0,i1⟩;exact w15 Aw0 29 J o re erz ezr n u4 v1 u9 un h.cz f0 b1 n0;exact w15 Aw0 30 J o re erz ezr n u4 v1 u9 un f0 b1 i1 n0
  ·have mixZ:=pickZero73_1 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩|⟨s,m,h0⟩
   ·rcases h.fix with j|⟨j,j0,o0⟩
    ·rcases h.noGPay with l|⟨l,i0⟩|l
     ·exact w16 Axa 29 J u5 ez az v2 n l u6 v1 j ut h.cz t f0 m o
     ·exact q1 Afw 0 l j
     ·rcases h.zeros60 with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·exact q1 Afw 0 c0 j
      ·exact w16 Axa 30 J l u7 ez ezr u6 n k0 u9 un h.cz t f0 m u4 o
      ·rcases h.zero67plus with x|x|x|x|⟨x,p0⟩|x|x|x;exact q1 Afw 0 x j;exact q3 AfA 1 x k0;exact w16 Axa 31 J r0 ezr u3 erz n v2 u4 u9 un h.cz t f0 m x o;exact w16 Axc 0 J x erz u6 n v2 d u3 j ut h.cz t f0 m u7 o;exact w16 Axc 1 J x u9 erz n d u7 p0 ezr un h.cz t f0 m u3 o;exact w16 Axc 2 J x j u5 ezr t0 n erz u3 ut h.cz t f0 m u6 o;exact w16 Axc 3 J x u6 u9 n u3 erz u5 ezr un h.cz t f0 m u7 o;exact w16 Axc 4 J x u6 u7 erz u5 n u3 u9 d h.cz t f0 m ezr o
      ·rcases h.alignedZero73 c0 k0 with ⟨x,alignedPay⟩|⟨⟨x,p0⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with y|y;exact w16 Axc 5 J u4 d u3 erz n ezr x u9 u5 h.cz t f0 m y o;exact w16 Axc 6 J y erz d ez n u5 u7 j ut h.cz t f0 m u3 o;rcases alignedPay with y|⟨y,a1⟩;exact w16 Axc 7 J u4 p0 u3 d n ezr erz u9 u5 h.cz t f0 m y o;exact w16 Axc 8 J u7 a1 d u3 n ezr erz j ut h.cz t f0 m ez o;exact w16 Axc 9 J r0 x u3 u4 n j erz ezr ut h.cz t f0 m d o;rcases alignedPay with y|y;exact w16 Aw8 0 J x d u3 erz n ezr u4 u9 u5 h.cz t f0 m y o;exact w16 Axc 10 J y erz u6 n u5 u7 u3 ezr ut h.cz t f0 m d o;exact w16 Axc 11 J x erz u7 u3 n j u6 ezr ut h.cz t f0 m d o
      ·exact w16 Axc 12 J r0 j ez ezr t0 n erz u5 ut h.cz t f0 m u3 o
      ·rcases h.vCases with x|⟨x,p0,x0,y0,f1,m1⟩
       ·rcases h.neg hz with y|⟨y,a1⟩;rcases h.alignedZero73 c0 k0 with ⟨g0,alignedPay⟩|⟨⟨g0,g1⟩,alignedPay⟩|⟨g0,alignedPay⟩|⟨g0,alignedPay⟩|⟨g0,alignedPay⟩;rcases alignedPay with m0|m0;exact w16 Axc 13 J u4 v2 ut u3 n g0 d j erz h.cz t f0 m m0 o;exact w16 Aw8 1 J u7 m0 u5 d n u3 u6 j ut h.cz t f0 m erz o;rcases alignedPay with m0|⟨m0,u1⟩;exact w16 Axc 14 J g1 d u4 u3 n ezr erz u9 u5 h.cz t f0 m m0 o;exact w16 Aw8 2 J u1 u7 d u3 n ezr erz u9 u5 h.cz t f0 m u6 o;exact w16 Axc 15 J r0 g0 u3 ezr n erz d j ut h.cz t f0 m u6 o;rcases alignedPay with m0|m0;exact w16 Aw8 0 J g0 d u3 erz n ezr u4 u9 u5 h.cz t f0 m m0 o;exact w16 Axc 16 J m0 ezr u3 d n erz u7 j ut h.cz t f0 m u6 o;exact w16 Axc 17 J g0 ezr u3 d n erz u7 j ut h.cz t f0 m u6 o;rcases h.zero67 with g0|g0|g0|⟨g0,g1⟩|g0|g0|g0;exact q1 Afw 1 j g0;exact q3 AfA 1 g0 k0;exact w16 Axc 18 J u7 j u4 re ut n x g0 d y h.cz t f0 m o;exact w16 Axc 19 J re g1 u3 u7 n y u4 x ur ut h.cz t f0 m o;exact w16 Axc 20 J d g0 re y n av u4 x u9 un h.cz t f0 m o;exact w16 Axc 21 J g0 u3 u4 y n u7 re x ur ut h.cz t f0 m o;exact w16 Axc 22 J g0 u3 u4 y n u7 re x ur ut h.cz t f0 m o
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 Axc 23 J r0 l ez av n u4 vr uv ut h.cz t f0 m p0 o
      ·rcases h.vCases with x|⟨x,p0,x0,y0,f1,m1⟩
       ·rcases h.alignedZero73 c0 k0 with ⟨y,alignedPay⟩|⟨⟨y,a1⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with g0|g0;exact w16 Axc 24 J u4 erz ut d n y v2 j u3 h.cz t f0 m g0 o;exact w16 Aw8 1 J u7 g0 u5 d n u3 u6 j ut h.cz t f0 m erz o;rcases alignedPay with g0|⟨g0,g1⟩;exact w16 Axc 25 J u4 a1 d u3 n ezr erz u9 u5 h.cz t f0 m g0 o;exact w16 Aw8 2 J g1 u7 d u3 n ezr erz u9 u5 h.cz t f0 m u6 o;exact w16 Axc 26 J r0 y u3 ezr n erz d j ut h.cz t f0 m u6 o;rcases alignedPay with g0|g0;exact w16 Axc 27 J y erz u3 d n ezr u4 u9 u5 h.cz t f0 m g0 o;exact w16 Axc 28 J g0 d re x n erz u7 j ut h.cz t f0 m u6 o;exact w16 Axc 29 J y d u6 ezr n erz u7 j ut h.cz t f0 m u3 o
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 Axc 30 J r0 l ez av n u4 vr uv ut h.cz t f0 m p0 o
    ·rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;exact w16 Axc 31 J v8 u5 ezr ur n erz i0 av v2 h.cz t f0 m d o
   ·exact w16 Axe 0 J m v2 ez az v8 n erz u6 d ezr rb t f0 h0 o
  ·have mixZ:=pickZero73_2 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·rcases h.fix with j|⟨j,j0,o0⟩;exact w15 Aw0 31 J rb v2 ez n erz u6 d j ut h.cz t f0 m o;rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;exact w16 Axe 1 J v8 v2 d ur ezr n erz i0 u5 av h.cz t f0 m o
  ·have mixZ:=pickZero73_3 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·exact w16 Axe 2 J rb v2 ez az v8 n erz u6 d ezr h.cz t f0 m o
  ·have mixZ:=pickZero73_4 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,h0⟩|⟨s,m,h0⟩|⟨s,m⟩
   ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases h.fix with l|⟨l,i0,u0⟩;rcases splitGap53 h.q.hp (by decide) (7) with c0|c0;exact q6 Awm 0 kwz c0 u5 ez o;exact w15 Aw2 0 J l c0 j n h.b0 h.so u4 v1 ut h.cz t f0 h0 h.q.he.2 s;rcases h.cash67 with c0|⟨c0,k0⟩;exact q1 Afw 1 c0 l;rcases h.uCases with x|⟨x,p0,x0,y0,f1⟩;rcases splitGap53 h.q.hp (by decide) (7) with y|y;exact q6 Awm 1 kwz u5 ez y o;exact w15 Aw2 1 J l x y j n h.b0 h.so u4 v1 h.cz t f0 h0 h.q.he.2 s;rcases splitGap53 h.q.hp (by decide) (7) with y|y;exact q6 Awm 1 kwz u5 ez y o;exact w16 Axe 3 J h.q.he.2 k0 y u4 n f1 v1 av j h.cz t f0 h0 um o
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,i0⟩;exact w15 Aw2 2 J l ez ut u4 n h.b0 h.so v1 uv h.cz t f0 h0 j o;exact w15 Aw2 3 J uv ez u4 n kz i0 v1 j ut h.cz t f0 h0 o
   ·exact w15 Aw2 4 J m ez kwz n u4 uk v1 uv ut t f0 h0 kz o
   ·exact w15 Aw2 5 J ez kwz n u4 uk v1 uv ut h.cz t f0 m kz s
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have x:=h.q.hi
  have d:=h.q.hc
  have u1:=h.pay.pos
  have u3:=h.pay.floor
  have u5:=h.q.he.1
  have u6:=h.q.he.2
  have u7:=h.q.hv.2
  have u9:=h.q.hK
  have v0:=h.q.hv.1
  have v1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·obtain ⟨s,m⟩:=jointFarLeft73 mix o
   rcases h.cash67 with j|⟨j,j0⟩;rcases hf with l|l;rcases splitGap53 h.q.hp (by decide) (63) with c0|c0;rcases step53 p (2509) with y|y;rcases splitMultiple53 hb0 (by decide) (-49) with t|t;exact q8 AfM 4 u3 u6 u9 h.q.ha v0 c0 u7 y t;exact w17 Axg 5 J u9 l v0 u3 c0 d av u7 t j ut h.cz n f0 m hg;rcases step53 w (-646) with t|t;rcases splitMultiple53 hb0 (by decide) (-49) with g0|g0;exact w16 Axe 4 J lf ie u7 ut c0 d l hg j uk h.cz n f0 m g0;exact w16 Axe 5 J c0 l ie lf ut u7 d g0 hg t j h.cz n f0 m;rcases splitMultiple53 hb0 (by decide) (-49) with g0|g0;exact q6 AfG 22 u6 v0 c0 t u9 u7 g0;exact w16 Axe 6 J u9 l u6 g0 c0 d u7 hg j ut h.cz n f0 m y;rcases h.bucket hg with y|⟨y,p0⟩|⟨y,p0⟩|⟨y,p0⟩;rcases splitMultiple53 hb0 (by decide) (-49) with t|t;exact w16 Axe 7 J cm c0 u6 j ie y lf x uk ut h.cz n f0 m t;exact w17 Axg 6 J av cm uv y ie u6 u3 x t uk ut h.cz n f0 m c0;exact w17 Axg 7 J u9 y p0 x u3 l ie av u7 lf j ut h.cz n f0 m;exact w17 Axg 8 J x p0 uv u6 ie l u3 av lf uk j h.cz n f0 m y;exact w17 Axg 9 J x uv u6 ie p0 l u3 av lf uk j h.cz n f0 m y;exact w17 Axg 10 J o l ie h.so x d h.b0 u5 av u1 v1 un h.cz n f0 m hg;rcases hf with l|l;exact w17 Axg 11 J ie l j0 h.so u6 d h.b0 av u1 x u9 h.cz n f0 m uk hg;exact w17 Axg 12 J ie l u5 o h.so j d h.b0 av u1 x un h.cz n f0 m hg
  ·obtain ⟨s,m,h0⟩:=jointFarOne73 mix o (by decide)
   rcases hf with j|j;exact w16 Axe 8 J h.so o x d h.b0 ie j u1 uv ut h.cz n f0 h0 u5 hg;rcases step53 r (70) with l|l;exact w17 Axg 13 J v0 o ie h.so h.q.ha d h.b0 av j u1 v1 l h.cz n f0 h0 hg;rcases h.uCases with c0|⟨c0,k0,t0,r0,j1⟩;rcases h.vCases with y|⟨y,p0,x0,y0,f1,m1⟩;rcases h.bucket hg with t|⟨t,a1⟩|⟨t,a1⟩|⟨t,a1⟩;exact w16 Axe 9 J cm o y x ie l t h.b0 h.so u1 c0 ut h.cz n f0 h0;exact w17 Axg 14 J av o a1 x j ie h.b0 h.so u5 u1 v1 un h.cz n f0 h0 t;exact w17 Axg 15 J a1 u5 h.so h.q.ha j o h.b0 ie x u1 av ut h.cz n f0 h0 t;exact w17 Axg 16 J o u5 h.so h.q.ha a1 j h.b0 ie x u1 av ut h.cz n f0 h0 t;exact w17 Axg 17 J hg o y x h.so d h.b0 p0 j u1 c0 ut h.cz n f0 h0 ie;exact w17 Axg 18 J hg o u5 t0 k0 h.so d h.b0 uv j u1 x h.cz n f0 h0 v0
  ·rcases jointFarTwo73 mix o hp (by decide) with ⟨s,m,h0⟩|⟨s,m⟩;rcases hf with j|j;exact w16 Axe 10 J u1 h.so j ie x d h.b0 hg uv ut h.cz m s0 h0 u5 o;exact w17 Axg 19 J u1 h.so j ie u5 x d h.b0 av hg v1 un h.cz m s0 h0 s;exact w17 Axg 20 J hw u3 ie her gr av cm x uv ut h.cz n s0 m d s
  ·obtain ⟨s,m⟩:=jointFarRest73 mix o (by decide) (by decide)
   exact w17 Axg 21 J hw u3 ie av her gr ut cm uv x h.cz n s0 m d o
  ·obtain ⟨s,m⟩:=jointFarRest73 mix o (by decide) (by decide)
   exact w17 Axg 22 J hw u3 ie av her gr uv cm x ut h.cz n f0 m d o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.pay.pos
  have o:=h.q.he.1
  have u0:=h.q.hc
  have u3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨s,a0⟩:=mixCell
    rcases nu with j|j;exact w18 Axk 0 J hk o h.so u3 j u0 h.b0 ie m n av ut h.cz s wax1 a0 lmu hg;exact w17 Axg 23 J h.so hk m j u0 h.b0 ie n uv ut h.cz s wax1 a0 lmu o hg
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j;exact w18 Axk 1 J hk o h.so u3 j u0 h.b0 ie m n av ut h.cz wax3 s hg n0 wax1;exact w17 Axg 24 J h.so hk m j u0 h.b0 ie n uv ut h.cz wax3 s hg n0 o wax1
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j
    ·exact w18 Axk 2 J hk o h.so u3 s u0 h.b0 ie m n av ut h.cz hg j n0 lmu wax3
    ·have l:=j
     rcases step53 k (10) with x|x
     ·exact w17 Axg 25 J hk ie h.so wax0 u0 h.b0 lmu x n uv ut h.cz hg j n0 h.q.hv.1 wax3
     ·rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩
      ·rcases h.fix with d|⟨d,a1,l1⟩;exact w17 Axg 26 J x hk o d0 wax0 u0 m n d ut h.cz hg j n0 lmu wax3;rcases h.cash67 with g0|⟨g0,g1⟩;exact q1 Afw 0 d g0;rcases splitGap53 h.modT (by decide) (0) with m0|m0;exact w18 Axk 3 J l1 hk o d wax0 u0 uv m lmu m0 av h.cz cm j n0 x wax3;exact w17 Axg 27 J hk d0 m0 ie wax0 u0 x m n h.cz hg j n0 lmu um wax3
      ·have vr:=hv d0
       rcases splitGap53 h.q.hp (by decide) (15) with d|d;exact q6 Awm 12 h.q.he.2 wax0 d0 d hg h.q.hv.2 l;exact w16 Axe 11 J h.so hk g0x0 h.b0 m ie n uv ut h.cz cm n0 wax1 d d0 wax3
   ·obtain ⟨s,a0,h0⟩:=mixCell
    exact w16 Axe 12 J hk re ue ie g0x0 h.q.hs h.so m n h.b0 ut h.cz cm wax0 wax2 h0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with s|s;rcases nu with j|j;exact w19 Axm 0 J hk o h.so u3 s m h.b0 ie cm n av ut h.cz y h.q.hr y2 lmu2 j g0x0;exact w19 Axm 1 J cm hk j o s h.so h.b0 h.pay.pole.1 ie h.q.hr u3 h.cz y m n lmu2 y2 av g0x0;rcases nu with j|j;exact w19 Axm 2 J cm hk m s o j h.so h.b0 h.q.hr ie h.pay.pole.1 u3 h.cz n y2 lmu y av g0x0;rcases nearDiv53 nuq2 with l|⟨l,i0⟩;exact w18 Axk 4 J h.so hk m s ie h.b0 cm n uv ut h.cz y y2 l lmu2 j o g0x0;rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;exact q1 Awe 0 x g0x0;exact w18 Axk 5 J h.so l m y2 hk h.b0 h.q.hs ie n ur ut h.cz i0 k0 rv y j g0x0;exact w18 Axk 6 J h.so l m k0 y2 h.b0 h.q.hs ie n ur ut h.cz i0 hk rv y j x;exact w18 Axk 7 J h.so l m k0 y2 h.b0 h.q.hs ie n ur ut h.cz i0 hk rv y j cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u2:=h.q.hi
  have u3:=h.q.hv.1
  have u5:=h.q.he.1
  have u8:=h.q.hL
  have u9:=h.q.hv.2
  have v1:=h.pay.floor
  have v2:=h.pay.pos
  have v3:=h.q.he.2
  have v5:=h.q.ha
  have v6:=h.q.hc
  have v7:=high.w2
  have v8:=h.pay.pole.1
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
   ·exact q8 AfK 13 hw m h.b0 u9 u3 h.so v5 wax0 hg
   ·exact q8 AfK 14 u3 v5 u9 wax0 h.b0 hw h.so m hg
   ·obtain ⟨s,a0,t⟩:=mixCell
    exact w17 Axg 28 J hw u3 ut av ie h.so v6 h.b0 v5 hg m v2 h.cz wax1 wax2 t wax0
   ·obtain ⟨s,a0⟩:=mixCell
    exact w17 Axg 29 J ie m h.so u5 u2 v6 h.b0 av hg v2 v8 un h.cz u8 wax1 a0 wax0
   ·obtain ⟨s,a0,t,n0⟩:=mixCell
    exact w17 Axg 30 J ie m h.b0 h.so u5 u2 v6 av v2 n0 v8 un h.cz wax1 wax3 hg wax0
   ·obtain ⟨s,a0,t⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with j|j;rcases step53 r (44) with l|l;exact q8 AfK 15 u9 u3 h.so l v5 m h.b0 hg wax0;rcases h.vCases with n|⟨n,k0,t0,r0,j1,n1⟩;exact w17 Axg 31 J l m v2 v5 la v6 h.b0 n j hg av ut h.cz u8 wax2 t wax0;exact q6 Awm 2 v3 m k0 r0 hg j wax0;rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;exact w16 Axe 13 J j ie g0x0 cm h.b0 v2 l u2 u5 ut h.cz u8 wax2 t h.so wax0;rcases step53 r (46) with n|n;exact q9 Aws 0 h.b0 m h.so u0 ie n j u3 hg wax0;exact w16 Axe 14 J n v2 i0 h.so u5 g0x0 uv cm u2 h.b0 l h.cz u8 wax2 t wax0
   ·obtain ⟨s,a0,t,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩
    ·rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;rcases splitGap53 h.q.hp (by decide) (21) with n|n;rcases splitGap53 h.modT (by decide) (23) with o|o;rcases step53 r (42) with x|x;exact q6 AfG 14 ie hg v5 u3 lm x u9;rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;rcases splitGap53 h.modT (by decide) (22) with v0|v0;exact w17 Axi 0 J v0 cm d x lm g0x0 u2 i0 m n m0 h.cz wax1 wax2 t wax0;rcases step53 k (53) with w0|w0;exact w17 Axi 1 J w0 o cm n m lm g0x0 d i0 m0 h.cz wax1 wax2 t x wax0;exact w17 Axi 2 J w0 o v3 m u2 v6 av i0 hg un h.cz wax1 wax2 t n wax0;exact q6 AfG 15 u9 hg n lm u3 o1 v3;exact q1 Afw 0 j r1;rcases step53 r (42) with x|x;exact q6 AfG 16 u3 v5 x hg lm u9 ie;rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;rcases step53 p (30) with v0|v0;rcases step53 i (0) with w0|w0;exact q8 Awq 1 m w0 v0 lm g0x0 x n v1 wax0;rcases step53 T (99) with d1|d1;rcases step53 k (52) with e1|e1;exact q8 Awq 2 e1 ie m lm g0x0 u3 u9 wax0;exact q10 Awu 0 v3 d1 e1 w0 g0x0 i0 m v0 un n wax0;rcases step53 k (52) with e1|e1;exact q8 AfK 16 u9 ie lm g0x0 u3 e1 m wax0;exact w17 Axi 3 J w0 cm ie m e1 d g0x0 wax0 i0 v1 x h.cz wax1 wax2 t m0;rcases step53 i (0) with w0|w0;exact w17 Axi 4 J cm o x m w0 d g0x0 m0 n v1 lm h.cz wax1 wax2 t wax0;exact w17 Axi 5 J v0 o ie w0 g0x0 u9 lm x m m0 h.cz wax1 wax2 t cm wax0;exact q6 AfG 17 o1 hg v3 lm u9 n u3;exact q2 Afy 16 r1 o un;rcases h.uCases with o|⟨o,p0,x0,y0,f1⟩;rcases step53 k (53) with x|x;exact w17 Axi 6 J u3 cm v1 m g0x0 n i0 ie x o h.cz wax1 wax2 t lm wax0;rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with m0|m0;exact w18 Axk 8 J v1 u2 m0 u5 ay m g0x0 ie i0 wax0 o h.cz wax1 wax2 t n cm;rcases step53 T (91) with v0|v0;exact w18 Axk 9 J v0 u2 wax0 ya m g0x0 d i0 m0 x o h.cz wax1 wax2 t u5 cm;exact w17 Axi 7 J x v0 n u2 o m g0x0 u5 v1 d h.cz wax1 wax2 t cm wax0;exact q1 Afw 1 r1 j;rcases step53 k (53) with x|x;rcases splitGap53 (remAeps73 a) (by decide) (1) with d|d;exact q9 Aws 4 u3 n lm m g0x0 ay d x ie wax0;rcases step53 r (44) with m0|m0;exact q7 Awo 1 u3 ie d lm ya m0 n hg;exact w17 Axi 8 J u3 cm high.w5 m g0x0 v1 i0 ie x um h.cz wax1 wax2 t m0 wax0;rcases step53 r (44) with d|d;exact q5 Awk 0 wax0 x0 m d x hg;rcases splitGap53 h.q.hp (by decide) (22) with m0|m0;exact w17 Axi 9 J v1 u2 wax0 cm g0x0 uv i0 m0 x o h.cz wax1 wax2 t d m;exact w17 Axi 10 J v1 u2 wax0 u5 m m0 uv i0 x g0x0 o h.cz wax1 wax2 t cm
    ·rcases splitGap53 h.q.hp (by decide) (21) with l|l;rcases step53 r (42) with n|n;exact q7 AfI 1 u3 u9 j0 n lm hg m v5;rcases h.vCases with o|⟨o,p0,x0,y0,f1,m1⟩;exact w17 Axi 11 J l0 m n o0 ie cm g0x0 o j ut h.cz wax1 wax2 t l wax0;exact q7 AfI 2 m o l v7 hg u9 p0 v3;rcases h.vCases with n|⟨n,k0,t0,r0,j1,n1⟩;rcases h.highCash64 high with ⟨o,p0⟩|o|⟨o,p0,x0,y0⟩|⟨o,p0,x0,y0⟩;exact q1 Afw 0 o j;exact w17 Axi 12 J l0 u5 u2 l g0x0 cm m ie j ut h.cz wax1 wax2 t o wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with x|x;exact q2 Awg 0 p0 x ay;rcases step53 p (189) with d|d;exact w17 Axi 13 J y0 j0 n d ie g0x0 cm l j ut h.cz wax1 wax2 t m wax0;exact w17 Axi 14 J j0 m n u5 v6 p0 d u2 j ut h.cz wax1 wax2 t cm wax0;exact w17 Axi 15 J y0 cm j0 m l g0x0 n x0 j ut h.cz wax1 wax2 t u2 wax0;exact w17 Axi 16 J l0 m n l g0x0 u2 cm ie uv ut h.cz wax1 wax2 t k0 wax0
    ·rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;rcases step53 k (53) with n|n;exact q8 Awq 0 lm n g0x0 v3 j0 l m wax0;exact w17 Axi 17 J l0 hg o0 v3 u2 v6 n l j ut h.cz wax1 wax2 t m wax0;exact q6 AfG 13 u2 l o0 v3 v7 i0
    ·exact w17 Axi 18 J l0 lm u3 m j0 g0x0 cm ie u5 j ut h.cz wax1 wax2 t wax0
    ·exact w17 Axi 19 J l0 cm u5 j0 ie m g0x0 u3 lm j ut h.cz wax1 wax2 t wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨s,a0⟩:=mixCell
     rcases h.mains60 high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;exact w17 Axi 20 J j0 av u5 v7 ie g0x0 lm cm m v1 u2 h.cz u8 y7 a0 wax0;exact w17 Axi 21 J l0 m u2 j0 u5 g0x0 cm u3 j ut h.cz u8 y7 a0 v7 wax0;exact w17 Axi 22 J l0 u2 cm high.w5 v7 g0x0 ie j lm ut h.cz u8 y7 a0 m wax0;exact w17 Axi 23 J l0 u3 cm m j0 g0x0 u5 lm j ut h.cz u8 y7 a0 ie wax0;exact w17 Axi 24 J l0 u5 cm j0 m g0x0 u3 lm j ut h.cz u8 y7 a0 ie wax0
    ·obtain ⟨s,a0⟩:=mixCell
     exact w17 Axi 25 J ge8 v1 ie lm u3 m g0x0 u5 cm v7 av ut h.cz u8 wax1 a0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w17 Axi 26 J av m u5 g0x1 u2 lm h.b0 ie h.so v2 v8 un h.cz u8 y y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w17 Axi 27 J av g0x1 u5 u2 lm m h.b0 ie h.so v2 v8 un h.cz u8 y y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact w17 Axi 28 J av m u5 u2 g0x1 lm h.b0 ie h.so v2 v8 un h.cz u8 y y2 g0x0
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
theorem G64Pay73auxx443a0n0SB:MixRules62 .aux 64 ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ 929:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have u1:=h.q.hi
  have u2:=h.q.hX
  have u5:=h.q.he.2
  have u6:=h.q.hv.1
  have u7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·have mixZ:=pickZero73_0 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,n,n0⟩|⟨s,m,n,n0,i1⟩;exact q14 Awy 0 J o re erz ezr t h.bi u7 u6 h.cz f0 s0 n0;exact q14 Awy 1 J o re erz ezr t h.bi u7 u6 f0 s0 i1 n0
  ·have mixZ:=pickZero73_1 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩|⟨s,m,n⟩;exact q14 Awy 2 J u6 u7 t h.bi erz ezr re h.cz x u2 m o;exact q14 Awy 3 J m u6 u7 t h.bi erz ezr re x u2 n o
  ·have mixZ:=pickZero73_2 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·exact q14 Awy 4 J u6 u7 ezr t h.bi erz re h.cz x u2 m o
  ·have mixZ:=pickZero73_3 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·exact q14 Awy 5 J u6 u7 ezr t h.bi erz re h.cz x u2 m o
  ·have mixZ:=pickZero73_4 (by decide) o mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,n⟩|⟨s,m,n⟩|⟨s,m⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with j|j
    ·exact q6 Awm 0 kwz j u6 ez o
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩
     ·rcases h.zeros60 with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d0|d0;exact q2 Afy 2 c0 l d0;rcases step53 k (0) with y|y;exact q14 Awy 6 J h.so j y t h.bi d0 ez u6 h.cz x m n s;exact q14 Awy 7 J kz j u1 t h.bi y d0 ez h.cz x m n o
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0
       ·rcases h.vCases with y|⟨y,a1,l1,t1,p1,b2⟩
        ·rcases step53 r (16) with d|d;exact q14 Awy 8 J y ut j h.q.hK t h.bi h.so u1 d h.cz x m n;exact q16 AwC 0 J ay u5 d k0 t h.bi y u1 ut h.cz x m n d0 s
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
         exact q14 Awy 9 J ut ez j u1 t h.bi kz y h.cz x m n o
       ·rcases step53 k (0) with y|y
        ·rcases step53 r (16) with d|d;exact q14 Awy 10 J h.so j d t kz h.bi u1 ut h.cz x m n o;exact q14 Awy 11 J h.so ez d t h.b0 y ut h.cz x m n u6 s
        ·rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩
         ·exact q14 Awy 12 J ez j u1 t h.bi y d ut h.cz x m n o
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact q2 Awg 3 d0 g1 ya
      ·exact q15 AwA 0 J u1 h.so ez k0 t h.bi t0 u5 ut h.cz x m n o
      ·exact q15 AwA 2 J h.so ez k0 t h.bi t0 u5 ut h.cz x m n u1 o
      ·exact q15 AwA 0 J u1 h.so ez k0 t h.bi t0 u5 ut h.cz x m n o
      ·exact q15 AwA 3 J u5 h.so k0 t t0 u1 h.bi ut h.cz x m n ez o
      ·exact q15 AwA 4 J u1 h.so t0 k0 t h.bi ez ut h.cz x m n u5 o
     ·exact q14 Awy 13 J u5 j i0 t h.bi z0 uv h.cz x m n l o
   ·rcases splitGap53 h.q.hp (by decide) (7) with j|j
    ·exact q6 Awm 0 kwz j u6 ez o
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩
     ·rcases h.zeros60 with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d0|d0;exact q2 Afy 4 l d0 c0;rcases step53 k (0) with y|y;exact q14 Awy 14 J m h.so j y t h.bi d0 ez u6 x u2 n s;exact q14 Awy 15 J m j u1 t h.bi y d0 ez kz x u2 n o
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d0|d0
       ·rcases h.vCases with y|⟨y,a1,l1,t1,p1,b2⟩
        ·rcases step53 r (16) with d|d;exact q14 Awy 16 J m y ut j h.q.hK t h.bi h.so u1 d x u2 n;exact q16 AwC 1 J m u5 d k0 t h.bi y u1 ut ay x u2 n d0 s
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
         exact q14 Awy 17 J m ez j u1 t h.bi kz y ut x u2 n o
       ·rcases step53 k (0) with y|y
        ·rcases step53 r (16) with d|d;exact q14 Awy 18 J m h.so j d t kz h.bi u1 ut x u2 n o;exact q14 Awy 19 J m h.so ez d t h.b0 y ut x u2 n u6 s
        ·rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩
         ·exact q14 Awy 20 J m j u1 t h.bi y d ut ez x u2 n o
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact q2 Afy 21 g1 d0 ya
      ·exact q15 AwA 1 J m h.so ez k0 t h.bi t0 u5 ut u1 x u2 n o
      ·exact q15 AwA 5 J m h.so ez k0 t h.bi t0 u5 ut x u2 n u1 o
      ·exact q15 AwA 1 J m h.so ez k0 t h.bi t0 u5 ut u1 x u2 n o
      ·exact q15 AwA 6 J m h.so k0 t t0 u1 h.bi ut u5 x u2 n ez o
      ·exact q15 AwA 7 J m h.so t0 k0 t h.bi ez ut u1 x u2 n u5 o
     ·exact q14 Awy 21 J m u5 j i0 t h.bi z0 uv x u2 n l o
   ·exact q14 Awy 22 J u5 ez kwz t h.bi u6 kz ut h.cz x u2 m s
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·obtain ⟨s,l⟩:=jointFarLeft73 mix o
   rcases hf with j|j;exact q15 AwA 8 J m j ie h.q.hK h.so h.q.hc h.bi h.q.hv.2 ut h.cz n t l hg;exact q16 AwC 2 J o j y h.so h.q.ha h.q.hc h.bi m h.q.hv.1 ut h.cz n t l hg
  ·obtain ⟨s,l,x⟩:=jointFarOne73 mix o (by decide)
   rcases h.far1 hg more o with j|j;exact q15 AwA 9 J h.so o m her gr h.bi ie h.q.hc ut h.cz n j x y;exact q15 AwA 10 J h.so o m gr ie h.bi cm y ut h.cz n t x j
  ·rcases jointFarTwo73 mix o hp (by decide) with ⟨s,l,x⟩|⟨s,l⟩;exact q15 AwA 11 J h.so ie her gr h.bi y m h.q.hc ut h.cz l t x o;exact q15 AwA 12 J hw ef ie h.q.he.2 gr h.bi cm m ut h.cz n t l s
  ·obtain ⟨s,l⟩:=jointFarRest73 mix o (by decide) (by decide)
   exact q15 AwA 13 J hw ef ie h.q.he.2 gr h.bi ut cm m h.cz n t l o
  ·obtain ⟨s,l⟩:=jointFarRest73 mix o (by decide) (by decide)
   exact q15 AwA 14 J hw ef ie h.q.he.2 gr h.bi cm m ut h.cz n t l o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hv.1
  have n:=h.q.hi
  have o:=h.q.he.1
  have u0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨s,a0⟩:=mixCell
    rcases nu with j|j;exact q17 AwG 7 J hk o h.so h.q.ha j u0 h.bi n m ut h.cz xmu hX a0 lmu hg;exact q16 AwC 3 J h.so hk j u0 h.bi ie m ut h.cz s hX a0 lmu hg
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j;exact q17 AwG 8 J hk o h.so h.q.ha j u0 h.bi n m ut h.cz s hg n0 xmu wax1;exact q16 AwC 4 J h.so hk j u0 h.bi ie m ut h.cz s hg n0 xmu wax1
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j
    ·exact q17 AwG 9 J hk o h.so h.q.ha wax2 u0 h.bi n m ut h.cz hg j n0 xmu lmu
    ·have l:=j
     rcases h.uCases with x|⟨x,k0,t0,r0,j1⟩
     ·rcases step53 k (9) with d0|d0
      ·exact q8 Awq 3 h.q.hv.2 hk h.so wax0 d0 hg h.b0 l m
      ·rcases splitGap53 h.q.hp (by decide) (15) with d|d
       ·exact q16 AwC 5 J d0 hk h.q.he.2 lmu wax0 u0 h.bi d ut h.cz hg j n0 xmu h.q.hv.2
       ·rcases step53 k (10) with g0|g0
        ·exact q15 AwA 15 J hk wax2 h.so cm g0x0 h.b0 d g0 ut h.cz ie n0 wax1 m
        ·rcases h.vCases with m0|⟨m0,u1,o1,z1,a2,d2⟩
         ·exact q16 AwC 6 J g0 hk o m0 wax0 u0 h.bi n ut h.cz hg j n0 xmu lmu
         ·have vr:=hv m0
          exact q15 AwA 16 J h.so hk m0 wax2 g0x0 h.bi n ie ut h.cz cm n0 wax1 d
     ·rcases step53 k (10) with d0|d0;rcases splitGap53 h.q.hp (by decide) (15) with d|d;rcases h.cash67 with g0|⟨g0,g1⟩;exact q1 Afw 0 k0 g0;rcases step53 k (9) with m0|m0;exact q8 Awq 4 hk wax0 h.b0 m h.q.hv.2 m0 hg h.so l;exact q16 AwC 7 J hk h.q.he.2 d h.bi wax0 u0 lmu m0 uv ut h.cz hg j n0 xmu x;exact q15 AwA 17 J m hk wax2 h.so k0 cm g0x0 h.b0 d0 wax1 d h.cz ie n0 um;exact q16 AwC 8 J d0 hk o k0 wax0 u0 h.bi uv n h.cz hg j n0 xmu lmu x
   ·obtain ⟨s,a0,h0⟩:=mixCell
    exact q15 AwA 18 J h.bi h.q.hr re h.q.hK ie g0x0 h.so n ut h.cz wax1 cm wax0 h0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with s|s;exact q17 AwG 10 J hk o h.so h.q.ha s m h.bi n cm ut h.cz xmu2 hX y2 lmu2 g0x0;rcases nearDiv53 nuq2 with j|⟨j,j0⟩;exact q16 AwC 9 J h.so hk s ie h.bi cm m ut h.cz xmu2 y2 j lmu2 g0x0;rcases nu with l|l;exact q18 AwM 3 J j o y2 h.q.ha l m h.bi n cm ut h.cz j0 h.so xmu lmu hk g0x0;rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;exact q1 Awe 0 x g0x0;exact q16 AwC 10 J h.so j n y2 hk h.bi o m ut h.cz j0 k0 rv xmu2 g0x0;exact q16 AwC 11 J h.so j n k0 y2 h.bi o m ut h.cz j0 hk rv xmu2 x;exact q16 AwC 12 J h.so j n k0 y2 h.bi o m ut h.cz j0 hk rv xmu2 cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=high.eq
  have x:=h.q.hX
  have d:=h.q.hv.1
  have u3:=h.q.hi
  have u6:=h.q.hL
  have u7:=h.q.he.1
  have u8:=h.q.ha
  have v0:=h.q.hv.2
  have v1:=h.q.hc
  have v2:=h.q.he.2
  have v3:=h.q.hp
  have v4:=high.w2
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
   ·exact q8 AfK 13 hw n h.b0 v0 d h.so u8 wax0 hg
   ·exact q8 AfK 14 d u8 v0 wax0 h.b0 hw h.so n hg
   ·obtain ⟨s,a0,h0⟩:=mixCell
    exact q16 AwC 13 J hw d ut la h.so v1 ie u8 hg n h.cz wax1 x h0 wax0
   ·obtain ⟨s,a0⟩:=mixCell
    rcases step53 r (57) with j|j;exact q16 AwC 14 J ie n d u8 h.so v1 v2 j hg ut h.cz u6 x a0 wax0;rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;rcases step53 k (35) with m|m;rcases step53 e (0) with t|t;exact q7 Awo 0 h.so m j h.b0 t d ie wax0;rcases splitGap53 v3 (by decide) (28) with o|o;exact q2 Awg 4 o v2 j;exact q15 AwA 19 J o cm m g0x0 h.bi t h.so d ut h.cz u6 x a0 wax0;rcases h.vCases with t|⟨t,p0,x0,y0,f1,m1⟩;exact q15 AwA 20 J cm j u3 g0x0 h.bi m t wax0 ut h.cz u6 x a0 ie;exact q16 AwC 15 J t h.so hg u3 v1 h.bi p0 wax0 n ut h.cz u6 x a0 ie;exact q16 AwC 16 J h.so i0 u7 u3 v1 h.bi wax0 u0 hg n d h.cz u6 x a0 uv
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    exact q16 AwC 17 J d n h.bi h.so u7 u3 v1 av n0 h.pay.pole.1 un h.cz wax1 wax2 hg wax0
   ·obtain ⟨s,a0,h0⟩:=mixCell
    rcases splitGap53 v3 (by decide) (22) with j|j;rcases step53 r (44) with l|l;exact q8 AfK 15 v0 d h.so l u8 n h.b0 hg wax0;exact q16 AwC 18 J la n l j v1 ut hg d h.cz u6 wax1 h0 wax0;exact q15 AwA 21 J j ie g0x0 cm h.bi u3 u7 ut h.cz u6 wax1 h0 h.so wax0
   ·obtain ⟨s,a0,h0,_⟩:=mixCell
    rcases h.mains60 high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;rcases splitGap53 h.modT (by decide) (0) with m|m;rcases step53 k (53) with t|t;rcases h.cash67 with o|⟨o,a1⟩;exact q1 Afw 0 j o;rcases step53 e (0) with g0|g0;exact q8 Awq 5 d g0 n g0x0 ie t lm wax0;rcases splitGap53 v3 (by decide) (21) with m0|m0;exact q8 Awq 6 hg m0 v0 av d lm j m v2;exact q15 AwA 22 J cm high.w5 m0 g0x0 h.bi g0 j um h.cz wax1 x h0 l wax0;exact q16 AwC 19 J m av j n g0x0 u7 uv t u3 cm h.cz wax1 x h0 h.bi wax0;rcases h.cash67 with t|⟨t,p0⟩;exact q1 Afw 1 t j;rcases splitGap53 v3 (by decide) (21) with o|o;rcases step53 r (42) with g0|g0;exact q6 Awm 13 ie u8 hg d lm v0 g0;exact q16 AwC 20 J n cm l g0 lm g0x0 h.bi m o h.cz wax1 x h0 wax0;rcases step53 k (53) with g0|g0;exact q16 AwC 21 J cm ie m n g0x0 h.bi o g0 l h.cz wax1 x h0 lm wax0;exact q15 AwA 23 J u7 u3 wax0 g0x0 h.bi l m g0 h.cz wax1 x h0 o cm;exact q1 Afw 0 j z0;rcases splitGap53 v3 (by decide) (21) with l|l;rcases step53 r (42) with m|m;exact q7 AfI 1 d v0 j0 m lm hg n u8;rcases h.vCases with t|⟨t,p0,x0,y0,f1,m1⟩;exact q16 AwC 22 J n m o0 cm g0x0 h.bi t ut h.cz wax1 x h0 l wax0;exact q7 AfI 2 n t l v4 hg v0 p0 v2;rcases h.vCases with m|⟨m,k0,t0,r0,j1,n1⟩;exact q16 AwC 23 J j0 m u7 l g0x0 h.bi cm n ut h.cz wax1 x h0 u3 wax0;exact q16 AwC 24 J n m l g0x0 h.bi u3 cm ie ut h.cz wax1 x h0 k0 wax0;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;rcases step53 k (53) with m|m;exact q8 Awq 0 lm m g0x0 v2 j0 l n wax0;exact q16 AwC 25 J u8 o0 v2 u3 v1 h.bi m l ut h.cz wax1 x h0 n wax0;exact q6 AfG 13 u3 l o0 v2 v4 i0;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with m|m;exact q8 Awq 7 lm d n ay j0 ie m;rcases step53 k (53) with t|t;rcases splitGap53 v3 (by decide) (21) with o|o;exact q7 Awo 2 lm d ya v0 hg m o v2;rcases splitGap53 (remAeps73 a) (by decide) (1) with g0|g0;exact q9 Aws 5 ie lm o n t g0x0 g0 d ay wax0;rcases step53 r (44) with m0|m0;exact q7 Awo 3 ie lm m0 d hg g0 o ya;exact q15 AwA 24 J ie t cm m0 g0x0 h.bi high.w5 ut h.cz wax1 x h0 l wax0;exact q16 AwC 26 J u7 t j0 u3 v1 h.bi l hg ut h.cz wax1 x h0 wax0 n;exact q6 Awm 3 l v4 ie j0 i0;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with m|m;exact q8 Awq 8 j0 ie n d lm ay m;rcases step53 k (53) with t|t;rcases splitGap53 v3 (by decide) (21) with o|o;exact q7 Awo 4 hg o v0 v2 lm m ya d;rcases splitGap53 (remAeps73 a) (by decide) (1) with g0|g0;exact q9 Aws 6 n d g0 t g0x0 ie o ay lm wax0;rcases step53 r (44) with m0|m0;exact q7 Awo 5 lm hg d o g0 m0 ya ie;exact q15 AwA 25 J m0 high.w5 l cm g0x0 h.bi t ut h.cz wax1 x h0 ie wax0;exact q16 AwC 27 J n t ie l wax0 v1 h.bi j0 ut h.cz wax1 x h0 u3 hg;exact q6 Awm 4 j0 ie l v4 i0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨s,a0⟩:=mixCell
     exact q16 AwC 28 J u3 lm n ie g0x0 h.bi u7 cm v4 ut h.cz u6 x a0 wax0
    ·obtain ⟨s,a0⟩:=mixCell
     exact q16 AwC 29 J ge8 n lm u3 ie g0x0 h.bi u7 cm v4 ut h.cz u6 x a0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q16 AwC 30 J u3 n u7 g0x1 u8 lm h.bi ie h.so ut h.cz u6 x y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q16 AwC 31 J u3 g0x1 u7 u8 lm n h.bi ie h.so ut h.cz u6 x y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,auxSpec] at y2
   exact q16 AwE 0 J u3 n u7 u8 g0x1 lm h.bi ie h.so ut h.cz u6 x y2 g0x0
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
theorem G64Pay73psix135a0n0SB:MixRules62 .psi 64 ⟨40238834918133632,36755116199082240,-52259985089446144,11699148438212280,24490552836044200,-36189701274256480,-8420269020854536,0,1461076413078462,52259985089446144,536635443226304,781621189047008,-12983973540585944,0,1244574383026055,0,0⟩ 1334279334746954:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have y:=h.q.hv.1
  have u1:=h.q.hr
  have u2:=h.q.he.1
  have u4:=h.limit
  have u5:=h.pay.pole.1
  have u6:=h.q.hv.2
  have u8:=h.q.hi
  have u9:=hz.hw
  have v3:=h.pay.pos
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·have mixZ:=rootZero73 (by decide) o mix (by decide)
   obtain ⟨s,m,h0,n0⟩:=mixZ
   exact w13 AwS 0 J o re erz ezr n h.bi u8 v3 u5 y f0 n0
  ·have mixZ:=rootOne73 (by decide) o mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨s,m⟩:=mixZ
   rcases h.fix with j|⟨j,j0,o0⟩
   ·rcases h.noGPay with l|⟨l,i0⟩|l
    ·exact w14 AwU 4 J y ez az u9 n h.bi l u6 v3 j ut t m o
    ·exact q1 Afw 0 l j
    ·rcases h.zeros60 with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
     ·exact q1 Afw 0 c0 j
     ·exact w14 AwU 5 J l u4 ez ezr u6 n h.bi k0 u5 un t m u8 o
     ·rcases h.zero67plus with d|d|d|d|⟨d,p0⟩|d|d|d;exact q1 Afw 0 d j;exact q3 AfA 1 d k0;exact w14 AwU 6 J r0 ezr y erz n h.bi u9 u1 ut t m d o;exact w14 AwU 7 J d erz u4 n h.bi u9 u6 u2 j ut t m u1 o;exact w14 AwU 8 J d y erz n h.bi u5 u4 p0 ezr u1 t m u2 o;exact w14 AwU 9 J d j y ezr t0 n h.bi erz u2 ut t m u6 o;exact w14 AwU 10 J d u6 u5 n h.bi u2 erz y ezr un t m u4 o;exact w14 AwU 11 J d u5 u6 u4 ezr n h.bi u2 erz un t m y o
     ·rcases h.zero66 with d|d|d|d;exact q1 Afw 0 d j;exact q3 AfA 0 k0 d;rcases h.alignedZero73 c0 k0 with ⟨x,alignedPay⟩|⟨⟨x,a1⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with g0|g0;exact w14 AwU 12 J ut u2 erz n h.bi ezr x u1 y t m g0 o;exact w14 AwU 13 J g0 erz u1 ez n h.bi u2 j y ut t m u4 o;rcases alignedPay with g0|⟨g0,g1⟩;exact w14 AwU 14 J a1 u2 u1 n h.bi ezr erz u5 y t m g0 o;exact w14 AwU 15 J u4 g1 j u1 n h.bi u2 erz y ut t m ez o;exact w14 AwU 16 J r0 x y n h.bi j erz ezr ut t m u1 o;rcases alignedPay with g0|g0;exact w14 AwU 17 J x u1 u2 erz n h.bi ezr r0 u5 y t m g0 o;exact w14 AwU 18 J g0 erz u6 n h.bi y u4 u2 ezr ut t m u1 o;rcases alignedPay with g0|g0;exact w14 AwU 19 J x u1 r0 u2 n h.bi ezr erz u5 y t m g0 o;exact w14 AwU 20 J g0 u2 u4 erz n h.bi j u6 y ut t m u1 o;rcases h.zero67 with x|x|x|⟨x,a1⟩|x|x|x;exact q1 Afw 0 x j;exact q3 AfA 0 k0 x;exact w14 AwU 21 J u1 erz u2 t0 u8 n h.bi d x j ut t m o;exact w14 AwU 22 J a1 d y u1 n h.bi u2 ezr ut t m erz o;exact w14 AwU 23 J r0 x u1 n h.bi u2 y ezr ut t m erz o;exact w14 AwU 24 J x d ezr y n h.bi r0 u2 u5 re t m erz o;exact w14 AwU 25 J x d u8 y t0 n h.bi j ezr ut t m erz o
     ·exact w14 AwU 26 J r0 j ez u1 erz n h.bi t0 y re ut t m o
     ·rcases h.vCases with d|⟨d,p0,x0,y0,f1,m1⟩
      ·rcases h.alignedZero73 c0 k0 with ⟨x,alignedPay⟩|⟨⟨x,a1⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with g0|g0;exact w14 AwU 27 J u9 ut u2 n h.bi x u1 j erz t m g0 o;exact w14 AwU 28 J u4 g0 y u1 n h.bi u2 u6 j ut t m erz o;rcases alignedPay with g0|⟨g0,g1⟩;exact w14 AwU 0 J a1 u1 u2 n h.bi ezr erz u5 y t m g0 o;exact w14 AwU 1 J g1 u1 u4 u2 n h.bi ezr erz u5 y t m u6 o;exact w14 AwU 29 J r0 x y u9 n h.bi erz u1 j ut t m u6 o;rcases alignedPay with g0|g0;exact w14 AwU 30 J x u1 u2 erz n h.bi ezr r0 u5 y t m g0 o;exact w14 AwU 31 J g0 re y u1 n h.bi erz u4 j ut t m u6 o;rcases alignedPay with g0|g0;exact w14 AwW 0 J x u1 u2 erz n h.bi ezr r0 u5 y t m g0 o;exact w14 AwW 1 J g0 u9 y u1 n h.bi erz u4 j ut t m u6 o
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
       exact w14 AwW 2 J r0 erz ez av n h.bi u8 vr uv ut t m p0 o
     ·rcases h.alignedZero73 c0 k0 with ⟨d,alignedPay⟩|⟨⟨d,p0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with x|x;exact w14 AwW 3 J ut u2 n h.bi u1 d u9 j erz t m x o;exact w14 AwW 4 J u4 x erz ez n h.bi y u1 j ut t m u2 o;rcases alignedPay with x|⟨x,a1⟩;exact w14 AwU 0 J p0 u1 u2 n h.bi ezr erz u5 y t m x o;exact w14 AwU 1 J a1 u1 u4 u2 n h.bi ezr erz u5 y t m u6 o;exact w14 AwW 5 J r0 d y u9 n h.bi erz u1 j ut t m u6 o;rcases alignedPay with x|x;exact w14 AwW 6 J d erz u2 u1 n h.bi ezr r0 u5 y t m x o;exact w14 AwW 7 J x u1 y re n h.bi erz u4 j ut t m u6 o;rcases alignedPay with x|x;exact w14 AwW 8 J d erz u2 u1 n h.bi ezr r0 u5 y t m x o;exact w14 AwW 9 J x u1 u6 u9 n h.bi erz u4 j ut t m y o
   ·rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;exact w14 AwW 10 J v6 y ezr u6 n h.bi erz i0 av u9 t m u1 o
  ·have mixZ:=pickZero73_2 (by decide) o mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·rcases h.fix with j|⟨j,j0,o0⟩;rcases h.zeros60 with ⟨l,i0⟩|⟨l,i0⟩|⟨l,i0,u0,q0⟩|⟨l,i0,u0,q0⟩|⟨l,i0,u0,q0⟩|⟨l,i0,u0,q0⟩|⟨l,i0,u0,q0⟩;exact q1 Afw 0 l j;exact w14 AwW 11 J rb u4 ez ezr j n h.bi i0 uv u2 t m u8 o;exact w14 AwW 12 J q0 erz y u6 n h.bi u9 u1 j ut t m u4 o;exact w14 AwW 13 J q0 ezr y erz n h.bi u8 h.q.he.2 u5 un t m u4 o;exact w14 AwW 14 J q0 j ez u1 erz n h.bi u0 y re ut t m o;exact w14 AwW 15 J q0 erz ez ezr u2 n h.bi u4 u5 un t m u8 o;exact w14 AwW 16 J q0 erz ez ezr h.q.he.2 n h.bi u4 u5 un t m u8 o;rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;exact w14 AwW 17 J v6 u9 u1 u6 ezr n h.bi erz i0 y av t m o
  ·have mixZ:=pickZero73_3 (by decide) o mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·exact w14 AwW 18 J rb u9 ez az v6 n h.bi erz y u1 ezr t m o
  ·have mixZ:=pickZero73_4 (by decide) o mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨s,m,h0⟩|⟨s,m,h0⟩|⟨s,m⟩
   ·exact w13 AwS 1 J ez kwz n h.bi u8 uk v3 uv ut t h0 kz o
   ·exact w13 AwS 2 J ez kwz n h.bi u8 uk v3 uv ut t h0 kz o
   ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with l|l;exact q6 Awm 14 kwz l y ez s;exact w13 AwS 3 J l j n h.bi h.so u8 v3 uk ut t m h.q.he.2 s
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     exact w13 AwS 4 J ut ez kwz u8 n h.bi kz v3 uv t m j s
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.q.hL
  have x:=h.pay.pos
  have y:=h.q.he.2
  have d:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·obtain ⟨s,l⟩:=jointFarLeft73 mix o
   rcases hf with j|j;exact w14 AwW 19 J m j ie uk h.so h.q.hc h.bi x uv ut n l y hg;exact w15 Aw2 6 J o j ie h.so h.q.ha h.q.hc h.b0 h.q.he.1 m x av ut n l hg
  ·obtain ⟨s,l,t⟩:=jointFarOne73 mix o (by decide)
   rcases hf with j|j;exact w14 AwW 20 J h.so o m h.q.hc h.b0 ie j x uv ut n t h.q.he.1 hg;exact w15 Aw2 7 J h.so o h.q.hv.1 h.q.he.1 m h.q.hc h.b0 av j x h.pay.pole.1 un n t hg
  ·rcases jointFarTwo73 mix o hp (by decide) with ⟨s,l,t⟩|⟨s,l⟩;exact w14 AwW 21 J x h.so ie her gr h.b0 uv m h.q.hc ut l t um ef;exact w15 Aw2 8 J hw d ie y her gr h.bi av cm m uv ut n l s
  ·obtain ⟨s,l⟩:=jointFarRest73 mix o (by decide) (by decide)
   exact w15 Aw2 9 J hw d ie av y her gr h.bi ut cm uv m n l o
  ·obtain ⟨s,l⟩:=jointFarRest73 mix o (by decide) (by decide)
   exact w15 Aw2 10 J hw d ie av y her gr h.bi uv cm m ut n l o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have o:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨s,x⟩:=mixCell
    rcases nu with j|j;exact w16 Axe 15 J hk n h.so h.q.ha j o h.b0 ie l m av ut s x lmu hg;exact w15 Aw2 11 J h.so hk l j o h.b0 ie m uv ut s x lmu n hg
   ·obtain ⟨s,x,d,n0⟩:=mixCell
    rcases nu with j|j;exact w16 Axe 16 J hk n h.so h.q.ha j o h.b0 ie l m av ut s hg n0 wax1;exact w15 Aw2 12 J h.so hk l j o h.b0 ie m uv ut s hg n0 n wax1
   ·obtain ⟨s,x,d,n0⟩:=mixCell
    rcases nu with j|j;exact w16 Axe 17 J hk n h.so h.q.ha s o h.b0 ie l m av ut hg j n0 lmu;exact w15 Aw2 13 J h.so hk l s o h.b0 ie m uv ut hg j n0 lmu n
   ·obtain ⟨s,x,d⟩:=mixCell
    exact w14 AwW 22 J ur re h.q.hs ie g0x0 h.b0 h.so l m hk ut cm d wax0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with s|s;exact w16 Axe 18 J hk n h.so h.q.ha s l h.b0 ie cm m av ut y2 hL lmu2 g0x0;exact w15 Aw2 14 J h.so hk l s ie h.b0 n cm m ut y2 rv lmu2 ur g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have o:=h.q.hi
  have u3:=h.q.hv.1
  have u5:=h.q.hL
  have u7:=h.q.he.1
  have u8:=h.q.hv.2
  have v1:=h.pay.floor
  have v2:=h.q.ha
  have v5:=h.pay.pos
  have v6:=h.q.he.2
  have v7:=high.w2
  have v8:=h.q.hc
  have v9:=h.q.hp
  have y4:=h.pay.pole.1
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
   ·exact q8 AfK 13 hw m h.b0 u8 u3 h.so v2 wax0 hg
   ·exact q8 AfK 14 u3 v2 u8 wax0 h.b0 hw h.so m hg
   ·obtain ⟨s,a0,d⟩:=mixCell
    exact w15 Aw2 15 J hw u3 ut av ie h.so v8 h.b0 v2 hg m v5 wax1 d wax0
   ·obtain ⟨s,a0⟩:=mixCell
    rcases step53 r (57) with j|j;exact w15 Aw2 16 J ie m u3 v2 h.so v8 h.b0 j hg v5 av ut u5 a0 wax0;rcases h.uCases with l|⟨l,x,u0,q0,z0⟩;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;rcases step53 k (35) with t|t;rcases step53 e (0) with e0|e0;exact q7 Awo 0 h.so t j h.b0 e0 u3 ie wax0;exact w14 AwW 23 J v5 u3 h.so l t j g0x0 h.b0 e0 cm ut u5 a0 wax0;exact w14 AwW 24 J cm j o l v5 g0x0 h.bi t c0 wax0 ut u5 a0 ie;exact w15 Aw2 17 J c0 h.so hg l o v5 v8 h.b0 k0 wax0 m ut u5 a0 ie;exact w15 Aw2 18 J v5 h.so x u7 o v8 h.b0 wax0 u0 hg m u3 u5 a0 uv
   ·obtain ⟨s,a0,d,n0⟩:=mixCell
    exact w15 Aw2 19 J u3 m h.b0 h.so u7 o v8 av v5 hg y4 un wax1 n0 wax0
   ·obtain ⟨s,a0,d⟩:=mixCell
    rcases splitGap53 v9 (by decide) (22) with j|j;rcases step53 r (44) with l|l;exact q8 AfK 15 u8 u3 h.so l v2 m h.b0 hg wax0;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;rcases h.uCases with t|⟨t,p0,x0,y0,f1⟩;exact w15 Aw2 20 J l m v5 t la v8 h.b0 c0 j hg ut u5 d wax0;exact q9 Aws 7 v6 m h.so x0 u3 h.b0 hg j u8 wax0;exact q6 Awm 2 v6 m k0 r0 hg j wax0;rcases h.uCases with l|⟨l,x,u0,q0,z0⟩;exact w14 AwW 25 J j ie g0x0 cm h.b0 v5 u7 o h.so ut u5 d l wax0;rcases step53 r (46) with c0|c0;exact q9 Aws 0 h.b0 m h.so u0 ie c0 j u3 hg wax0;exact w14 AwW 26 J c0 v5 x h.so u7 g0x0 uv cm o h.b0 l u5 d wax0
   ·obtain ⟨s,a0,d,_⟩:=mixCell
    rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases h.mains60 high with ⟨l,x⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0,z0⟩|⟨l,x,u0,q0,z0⟩
     ·rcases h.cash67 with c0|⟨c0,k0⟩
      ·exact q1 Afw 0 l c0
      ·rcases splitGap53 v9 (by decide) (21) with t|t
       ·rcases splitGap53 h.modT (by decide) (23) with e0|e0;rcases step53 r (42) with n|n;exact q6 AfG 14 ie hg v2 u3 lm n u8;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;rcases splitGap53 h.modT (by decide) (22) with v0|v0;rcases step53 k (53) with w0|w0;exact w15 Aw2 21 J j cm w0 n lm g0x0 h.bi v0 k0 m t m0 wax1 d wax0;exact w15 Aw2 22 J v0 o t wax0 j v8 h.bi v2 k0 m w0 av wax1 d n;rcases step53 k (53) with w0|w0;rcases step53 b (0) with d1|d1;exact w15 Aw2 23 J w0 e0 cm t m lm g0x0 d1 j k0 m0 wax1 d n wax0;exact w15 Aw2 24 J n e0 d1 j m lm g0x0 cm h.bi k0 ie m0 wax1 d wax0;exact w15 Aw2 25 J w0 e0 v6 m o v8 h.bi av k0 hg un wax1 d t wax0;exact q6 AfG 15 u8 hg t lm u3 o1 v6;rcases step53 r (42) with n|n;exact q6 AfG 16 u3 v2 n hg lm u8 ie;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;rcases step53 p (30) with v0|v0;rcases step53 b (0) with w0|w0;rcases step53 i (0) with d1|d1;exact q8 Awq 1 m d1 v0 lm g0x0 n t v1 wax0;rcases step53 T (99) with e1|e1;rcases step53 k (52) with s1|s1;exact q8 Awq 2 s1 ie m lm g0x0 u3 u8 wax0;exact q10 Awu 0 v6 e1 s1 d1 g0x0 k0 m v0 un t wax0;rcases step53 k (52) with s1|s1;exact q8 AfK 16 u8 ie lm g0x0 u3 s1 m wax0;exact w15 Aw2 26 J d1 cm ie m s1 j g0x0 w0 wax0 k0 v1 n wax1 d m0;rcases step53 T (99) with d1|d1;rcases step53 k (52) with e1|e1;exact q8 Awq 9 e1 m lm g0x0 ie u3 u8 wax0;exact q11 Aww 0 v6 d1 e1 h.bi g0x0 wax0 k0 m v0 un t w0;rcases step53 k (52) with e1|e1;exact q8 AfK 16 u8 ie lm g0x0 u3 e1 m wax0;exact w15 Aw2 27 J u8 cm ie m e1 h.bi g0x0 wax0 w0 k0 v1 n wax1 d m0;rcases step53 b (0) with w0|w0;rcases step53 i (0) with d1|d1;rcases step53 k (53) with e1|e1;exact q7 AfI 7 m t e1 d1 lm g0x0 n wax0;exact w15 Aw2 28 J cm e0 m o j g0x0 h.bi m0 n v1 e1 wax1 d t wax0;exact w15 Aw2 29 J v0 e0 ie d1 g0x0 w0 u8 lm n m m0 wax1 d cm wax0;rcases step53 k (52) with d1|d1;exact q8 AfM 5 u8 lm g0x0 d1 u3 m ie wax0;exact w15 Aw2 30 J v0 w0 h.bi m cm g0x0 wax0 u8 k0 ie d1 m0 wax1 d n;exact q6 AfG 17 o1 hg v6 lm u8 t u3
       ·rcases h.uCases with e0|⟨e0,a1,l1,t1,p1⟩;rcases step53 k (53) with n|n;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 Aws 8 u3 n ie ay m g0x0 t m0 lm wax0;rcases splitGap53 h.modT (by decide) (22) with v0|v0;exact w16 Axe 19 J u3 cm m0 high.w5 ie lm g0x0 h.bi ya k0 v0 e0 wax1 d n wax0;rcases step53 r (44) with w0|w0;exact q7 Awo 6 m0 w0 ya ie lm u3 hg t;exact w15 Aw2 31 J w0 m high.w5 cm n g0x0 h.bi u3 k0 v1 e0 wax1 d ie wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with m0|m0;exact w16 Axe 20 J v1 o m0 u7 ay m g0x0 h.bi ie k0 wax0 e0 wax1 d t cm;rcases step53 T (91) with v0|v0;exact w16 Axe 21 J v0 o wax0 ya m g0x0 h.bi j k0 m0 n e0 wax1 d u7 cm;exact w15 Aw4 0 J n v0 o t e0 m g0x0 h.bi u7 v1 j wax1 d cm wax0;rcases step53 k (53) with n|n;rcases splitGap53 (remAeps73 a) (by decide) (1) with m0|m0;exact q9 AfO 8 u3 n lm m g0x0 ay m0 t ie wax0;rcases step53 r (44) with v0|v0;exact q7 AfI 8 u3 ie m0 lm ya v0 hg t;rcases step53 e (0) with w0|w0;exact q7 Awo 7 u3 high.w5 g0x0 n ie w0 v0 wax0;exact w15 Aw4 1 J m cm high.w5 v1 v0 g0x0 h.bi w0 k0 j um wax1 d n wax0;rcases step53 r (44) with m0|m0;exact q5 Awk 0 wax0 l1 m m0 n hg;rcases splitGap53 v9 (by decide) (22) with v0|v0;exact w15 Aw4 2 J v1 o wax0 cm g0x0 h.bi uv k0 v0 n e0 wax1 d m0 m;exact w15 Aw4 3 J v1 o wax0 u7 m v0 h.bi uv k0 n g0x0 e0 wax1 d cm
     ·rcases splitGap53 v9 (by decide) (21) with c0|c0;rcases step53 r (42) with t|t;exact q7 AfI 1 u3 u8 x t lm hg m v2;rcases step53 p (158) with e0|e0;exact q9 AfO 9 q0 m u8 u3 g0x0 x v6 e0 c0 wax0;rcases step53 k (53) with n|n;exact w15 Aw4 4 J m c0 n u8 t g0x0 h.bi cm e0 u0 l ut wax1 d wax0;exact w15 Aw4 5 J q0 c0 o av v6 hg v8 h.bi n m y4 un wax1 d wax0;rcases h.highCash64 high with ⟨t,p0⟩|t|⟨t,p0,x0,y0⟩|⟨t,p0,x0,y0⟩;exact q1 Afw 0 t l;exact w15 Aw4 6 J q0 u7 o c0 g0x0 h.bi cm m ie l ut wax1 d t wax0;rcases splitGap53 (remAeps73 a) (by decide) (0) with e0|e0;exact q2 Awg 0 p0 e0 ay;rcases step53 p (189) with n|n;exact w15 Aw4 7 J y0 x n j ie g0x0 h.bi cm c0 l ut wax1 d m wax0;exact w15 Aw4 8 J x m j c0 g0x0 h.bi p0 n o l ut wax1 d cm wax0;exact w15 Aw4 9 J y0 cm x m c0 g0x0 h.bi j x0 l ut wax1 d o wax0
     ·rcases step53 k (53) with c0|c0;exact q8 Awq 0 lm c0 g0x0 v6 x j m wax0;exact w15 Aw4 10 J q0 hg u0 v6 o v8 h.bi c0 j l ut wax1 d m wax0
     ·exact w15 Aw4 11 J q0 lm o m x g0x0 h.bi cm ie u7 l ut wax1 d wax0
     ·exact w15 Aw4 12 J q0 cm u7 x ie m g0x0 h.bi o lm l ut wax1 d wax0
    ·rcases h.mains60 high with ⟨l,x⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0,z0⟩|⟨l,x,u0,q0,z0⟩;exact q1 Afw 0 l c1;exact w15 Aw4 13 J q0 j v7 o ie m g0x0 h.bi cm uv ut wax1 d j0 wax0;exact q6 AfG 13 o j u0 v6 v7 j0;exact q6 Awm 3 j v7 ie x j0;exact q6 Awm 4 x ie j v7 j0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨s,a0⟩:=mixCell
     rcases h.mains60 high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;rcases h.cash67 with l|⟨l,x⟩;exact q1 Afw 0 j l;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;rcases splitGap53 v9 (by decide) (21) with t|t;rcases splitGap53 h.modT (by decide) (55) with e0|e0;rcases step53 r (42) with n|n;exact q6 Awm 15 ie hg v2 u3 u8 lm n;exact w15 Aw4 14 J v1 cm c0 n t g0x0 h.bi e0 x lm m av u5 a0 wax0;rcases step53 r (42) with n|n;exact q6 Awm 16 lm n u3 u8 v2 ie hg;exact w15 Aw4 15 J lm n c0 v1 g0x0 h.bi t x cm av m u5 a0 u8 wax0;rcases h.uCases with e0|⟨e0,a1,l1,t1,p1⟩;rcases step53 k (69) with n|n;exact w15 Aw4 16 J u3 cm m ie v1 g0x0 h.bi t x n e0 u5 a0 lm wax0;exact w15 Aw4 17 J v1 o eq7 m g0x0 h.bi c0 x u7 n e0 u5 a0 t cm;rcases step53 k (69) with n|n;exact w15 Aw4 18 J u3 cm m v1 lm g0x0 h.bi x n t um u5 a0 ie wax0;exact w15 Aw4 19 J v1 o eq7 m g0x0 h.bi uv x n av e0 u5 a0 u7 cm;exact q1 Afw 1 j1 j;rcases splitGap53 v9 (by decide) (21) with l|l;rcases step53 r (42) with c0|c0;exact q7 Awo 8 lm u8 j0 c0 u3 hg m v2;exact w15 Aw4 20 J l0 v7 c0 m ie o0 g0x0 h.bi cm j ut u5 a0 l wax0;exact w15 Aw4 21 J l0 j0 o ie o0 g0x0 h.bi cm m j ut u5 a0 l wax0;rcases h.vCases with l|⟨l,x,u0,q0,z0,k1⟩;exact w15 Aw4 22 J l0 cm v2 lm g0x0 h.bi o j0 l j ut u5 a0 m wax0;exact q6 AfG 1 o o0 v7 v6 l x;exact w15 Aw4 23 J l0 o cm m j0 g0x0 h.bi u7 lm j ut u5 a0 ie wax0;exact w15 Aw4 24 J l0 u7 cm j0 m g0x0 h.bi o lm j ut u5 a0 ie wax0
    ·obtain ⟨s,a0⟩:=mixCell
     exact w15 Aw4 25 J ge8 v1 m lm o ie g0x0 h.bi cm v7 av ut u5 a0 uv
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with s|⟨s,a0⟩|s;exact w15 Aw4 26 J o m u7 g0x1 v2 s h.b0 ie h.so v5 av ut u5 y2 g0x0;exact w15 Aw4 27 J h.so o av g0x1 m u7 h.b0 v5 g0x0 u3 y4 un a0 y2 s;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;rcases h.mains60 high with ⟨l,x⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0⟩|⟨l,x,u0,q0,z0⟩|⟨l,x,u0,q0,z0⟩;exact w15 Aw4 28 J x g0x1 v1 j lm v7 h.bi ie m u7 g0x0 av u5 y2 s;exact w15 Aw4 29 J q0 j u7 g0x1 lm m x h.bi g0x0 v2 l ut u5 y2 s;exact w15 Aw4 30 J q0 g0x1 g0x0 v2 m h.bi o x lm l ut u5 y2 j s;exact w15 Aw4 31 J q0 lm o m ie x h.bi g0x1 g0x0 u7 l ut u5 y2 s;exact w15 Aw6 0 J q0 g0x1 g0x0 u7 m o h.bi ie x lm l ut u5 y2 s;exact w15 Aw6 1 J s v1 o g0x1 m h.bi ie g0x0 v7 uv ut u5 y2 j0 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with s|⟨s,a0,d⟩|s;exact w15 Aw6 2 J o g0x1 u7 s v2 m h.b0 ie h.so v5 av ut u5 y2 g0x0;exact w15 Aw6 3 J v5 g0x1 o av u7 m v7 h.b0 u3 v2 y4 h.so a0 y2 g0x0;exact w15 Aw6 4 J s g0x0 o lm m ie v1 h.bi cm v7 av ut u5 y2 uv
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by clear J;omega)
   simp only[TSpec62,psiSpec] at y2
   exact w15 Aw6 5 J av m u7 o g0x1 lm h.b0 ie h.so v5 y4 un u5 y2 cm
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
theorem wide71PriceProofP6463x337r1:Rules53 .p 64 ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩:=by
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
  have u1:=h.pay.pos
  have u2:=h.q.hv.2
  have u4:=h.pay.pole.1
  have u9:=h.q.he.1
  have v2:=h.limit
  have v5:=h.q.he.2
  have v6:=h.q.hi
  have v7:=hz.hw
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0,s0,b1,c2⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·rcases h.zeros60 with ⟨s,a0⟩|⟨s,a0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩
   ·rcases splitGap53 h.modT (by decide) (0) with j|j
    ·exact q17 AwG 11 J m y h.bi h.so h.cz u1 av ay ez ezr az o f0 s0 b1 s j
    ·rcases step53 r (0) with l|l
     ·rcases step53 k (-1) with x|x;exact q17 AwG 12 J m u9 y d h.so h.cz u1 yn ez ezr o f0 s0 b1 j x;exact q17 AwG 13 J m v6 h.bi h.cz u1 re un yn ezr o f0 s0 b1 j l x
     ·rcases h.uCases with x|⟨x,k0,t0,r0,j1⟩
      ·rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩
       ·rcases step53 e (0) with e0|e0;exact q17 AwG 14 J m u2 h.bi h.so h.cz u1 yn o f0 s0 b1 j l x d0 e0;exact q17 AwG 15 J m y h.bi h.cz u1 yn ez erz o f0 s0 b1 j l x e0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0
        exact q1 Afw 0 s f1
      ·exact q17 AwG 16 J m y h.bi h.so h.cz u1 ay ez ezr az o f0 s0 b1 j x t0
   ·rcases step53 r (0) with j|j
    ·rcases step53 k (-1) with l|l;exact q17 AwG 17 J m u9 y d h.so h.cz u1 ut ay ez o f0 s0 b1 s a0 l;exact q17 AwG 18 J m v6 h.bi h.cz u1 u4 re un yn ezr o f0 s0 b1 j l
    ·rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with x|x;exact q17 AwG 19 J m v5 h.bi h.cz u1 ut ay erz o f0 s0 b1 s a0 j l x;rcases step53 e (0) with d0|d0;exact q17 AwG 20 J m u2 h.bi h.so h.cz u1 ut o f0 s0 b1 s j l x d0;exact q17 AwG 21 J m y h.bi h.cz u1 ut ez erz o f0 s0 b1 s j x d0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact q17 AwG 22 J m v6 h.bi h.cz u1 u4 yn o f0 s0 b1 a0 l i0 k1 ve vr
   ·exact q17 AwG 23 J m h.bi h.so h.cz u1 ut yn ez erz kz o f0 s0 b1 s a0 h0
   ·exact q17 AwG 2 J m u2 h.bi h.so h.cz u1 ut yn ez erz o f0 s0 b1 s a0 h0
   ·exact q17 AwG 2 J m u2 h.bi h.so h.cz u1 ut yn ez erz o f0 s0 b1 s a0 h0
   ·exact q17 AwG 24 J m h.bi h.so h.cz u1 ut ay ez erz o f0 s0 b1 s a0 h0 n0
   ·exact q17 AwG 25 J m y h.bi h.so h.cz ut ay ez erz o f0 s0 b1 s a0 h0 n0
  ·exact q17 AwG 26 J m h.bi h.so u1 u4 re un yn ez ezr erz o f0 s0 b1 c2
  ·rcases h.noGPay with s|⟨s,a0⟩|s;exact q17 AwG 27 J m n t y u2 h.bi h.cz u1 um ut ay ez az v7 o f0 s;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;exact q17 AwG 28 J m n t u9 d h.bi h.cz av yn ez ezr erz v7 o f0 s j0;rcases h.zeros60 with ⟨j,j0⟩|⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩;exact q17 AwG 29 J m n t y u2 d h.bi h.cz av yn ezr erz v7 o f0 s j0;exact q17 AwG 30 J m n t u2 h.bi h.cz v2 u4 un uv ay ez ezr o f0 s j0;rcases h.zero67plus with l|l|l|l|⟨l,i0⟩|l|l|l;exact q1 Afw 1 j l;exact q3 AfA 0 j0 l;exact q17 AwG 31 J m n t u9 y d h.bi h.cz ut yn ez erz o f0 j l0 l;exact q17 AwG 3 J m n t u9 y u2 d h.bi h.cz v2 ut ay erz o f0 j l;exact q17 AwG 0 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j l;exact q17 AwI 0 J m n t u9 y d h.bi h.cz ut yn ez erz o f0 j o0 l;exact q17 AwI 1 J m n t u9 y d h.bi h.cz v2 ut ay ez erz o f0 j l;exact q17 AwI 2 J m n t u9 y d h.bi h.cz ut yn ay ez erz o f0 j l;rcases h.zero67plus with l|l|l|l|⟨l,i0⟩|l|l|l;exact q1 Afw 1 j l;exact q3 AfA 0 j0 l;exact q17 AwI 3 J m n t y u2 d h.bi h.cz ut yn ez erz o f0 j l0 l;exact q17 AwI 4 J m n t u9 d h.bi h.cz v2 ut ay ez erz v7 o f0 j l;exact q17 AwI 5 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j i0;exact q17 AwI 6 J m n t y u2 d h.bi h.cz ut ay ez erz o f0 j l0 l;exact q17 AwG 1 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j l;exact q17 AwI 7 J m n t y u2 d h.bi h.cz ut ay ez erz o f0 j l0 l;exact q17 AwI 8 J m n t y u2 d h.bi h.cz ut yn ez erz o f0 j o0 l0;rcases h.alignedZero73 j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with x|x;exact q17 AwI 9 J m n t u9 d h.bi h.cz u4 ut yn ez ezr erz o f0 l0 x;exact q17 AwG 3 J m n t u9 y u2 d h.bi h.cz v2 ut ay erz o f0 j x;rcases alignedPay with x|⟨x,k0⟩;exact q17 AwG 4 J m n t u2 d h.bi h.cz u4 ut yn ez ezr erz o f0 l0 x;exact q17 AwG 0 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j x;exact q17 AwI 10 J m n t y u2 d h.bi h.cz ut ay ez erz o f0 j l0 l;rcases alignedPay with x|x;exact q17 AwG 4 J m n t u2 d h.bi h.cz u4 ut yn ez ezr erz o f0 l0 x;exact q17 AwG 1 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j x;exact q17 AwI 11 J m n t y u2 h.bi h.cz u4 un ay ezr erz v7 o f0 l0 l;rcases h.alignedZero73 j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with x|x;exact q17 AwI 12 J m n t u9 d h.bi h.cz u4 un yn ez ezr o f0 o0 l0 x;exact q17 AwI 13 J m n t u9 y d h.bi h.cz v2 ut ay ez erz o f0 j x;rcases alignedPay with x|⟨x,k0⟩;exact q17 AwG 5 J m n t u2 d h.bi h.cz ut yn ez ezr erz o f0 j l0 x;exact q17 AwG 0 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j x;exact q17 AwI 14 J m n t y u2 d h.bi h.cz ut ay ez erz o f0 j l0 l;rcases alignedPay with x|x;exact q17 AwG 5 J m n t u2 d h.bi h.cz ut yn ez ezr erz o f0 j l0 x;exact q17 AwG 1 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j x;exact q17 AwI 15 J m n t y u2 d h.bi h.cz ut ay ezr erz o f0 j l0 l
  ·exact q17 AwI 16 J m n t u9 h.bi v8 yn ay rb ez ezr erz az v7 o f0 s0
  ·exact q17 AwI 17 J m n t u9 h.bi h.cz v8 yn ay rb ez ezr erz az v7 o f0
  ·exact q17 AwI 18 J m n v6 h.bi h.so h.cz u1 ut uk yn ez kz kwz o f0 s0
  ·exact q17 AwI 19 J m n t v6 h.bi h.so u1 ut uk yn ez kz kwz o f0 s0
  ·rcases splitGap53 h.q.hp (by decide) (15) with s|s
   ·exact q6 AfG 5 y ez kwz o s
   ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;rcases splitMultiple53 hb0 (by decide) (-3) with x|x;exact q17 AwI 20 J m n t v5 y h.bi h.so h.cz u1 u4 yn ez kwz f0 l x;rcases h.zeros60 with ⟨d0,p0⟩|⟨d0,p0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩;rcases splitGap53 h.modT (by decide) (0) with e0|e0;exact q2 Afy 0 l d0 e0;rcases step53 w (0) with g0|g0;exact q17 AwI 21 J m n t v6 h.q.hK h.bi h.cz u1 yn f0 s j l x e0 g0;rcases step53 e (0) with m0|m0;rcases step53 k (-1) with v0|v0;exact q17 AwI 22 J m n t y u2 h.so h.cz u1 yn f0 s l e0 g0 m0 v0;exact q17 AwI 23 J m n t h.bi h.so h.cz u1 yn o f0 j l e0 g0 m0 v0;rcases splitGap53 (remAeps73 a) (by decide) (0) with v0|v0;exact q6 Awm 17 y ay ez az g0 m0 v0;exact q17 AwI 24 J m n t v5 y h.bi h.so h.cz u1 ez o f0 l e0 g0 v0;rcases step53 w (0) with e0|e0;exact q17 AwI 25 J m n t v6 h.q.hK h.bi h.cz u1 u4 yn f0 s j l x e0;rcases step53 k (-1) with g0|g0;exact q17 AwI 26 J m n t y u2 h.so h.cz u1 u4 ay ez f0 s l p0 e0 g0;rcases splitGap53 (remAeps73 a) (by decide) (0) with m0|m0;exact q4 Awi 0 ay p0 e0 g0 m0;rcases step53 k (0) with v0|v0;rcases step53 e (0) with w0|w0;exact q17 AwI 27 J m n t h.bi h.so h.cz u1 u4 o f0 j l e0 g0 m0 w0;exact q6 Awm 18 y h.b0 h.so ez e0 v0 w0;exact q17 AwI 28 J m n t v5 v6 h.bi h.cz u1 u4 o f0 j l e0 m0 v0;exact q17 AwG 6 J m n t v5 h.bi h.so h.cz u4 v8 ay ez o f0 j l p0 x0;exact q17 AwI 29 J m n t v5 h.bi h.so h.cz u4 ay ez o f0 j l p0 x0 y0;exact q17 AwG 6 J m n t v5 h.bi h.so h.cz u4 v8 ay ez o f0 j l p0 x0;exact q17 AwI 30 J m n t v5 h.bi h.so h.cz u4 ay ez o f0 j l p0 x0 y0;exact q17 AwI 31 J m n t v5 h.bi h.so h.cz u4 ay ez o f0 j l p0 x0 y0;rcases h.fix with x|⟨x,k0,t0⟩;exact q1 Afw 0 i0 x;rcases h.cash67 with d0|⟨d0,p0⟩;exact q1 Afw 0 i0 d0;exact q17 AwK 0 J m n t v5 h.bi h.cz uk ay ez o f0 s j l i0 u0 p0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,i0⟩;exact q17 AwK 1 J m n t v6 h.bi h.cz u1 u4 yn o f0 j l0 h1 ve l;rcases splitGap53 h.q.hp (by decide) (16) with x|x;exact q5 Awk 1 o j ve i0 x;exact q17 AwK 2 J m n t u2 h.bi h.cz u1 u4 yn kz f0 j h1 ve l x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hX
  have n:=h.q.he.2
  have t:=h.pay.pos
  have y:=h.q.hv.2
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩;rcases hf with s|s;exact q18 AwM 4 J h.q.hL m n y h.q.hK h.bi h.so h.cz t d uv uk yn cm hg f0 s;exact q18 AwM 5 J h.q.hL m n h.q.hv.1 y h.q.ha h.bi h.so h.cz t d av yn cm hg o f0 s;exact q18 AwM 6 J h.q.hL m n h.q.hi y h.bi h.so h.cz t d uv yn cm gr her f0 s0;rcases hf with s|s;exact q18 AwM 7 J m n h.q.hv.1 h.bi h.so h.cz t um ut av ay cm hg ie o f0 s0 s;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;exact q18 AwM 8 J m n h.q.ha h.bi h.cz t ut av yn cm ef her hw o f0 s0 s j;rcases step53 r (65) with l|l;exact q5 Awk 2 hg o s j0 l0 l;rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;exact q18 AwM 9 J h.q.hc m n y h.bi h.so h.cz t d yn o f0 s0 j h1 l x;exact q18 AwM 10 J m n y h.bi h.so h.cz t d yn o f0 s0 s j j0 h1 x k0;exact q18 AwM 11 J m n y h.bi h.so h.cz t d yn o f0 s0 s j j0 h1 x k0;exact q18 AwM 12 J m n y h.bi h.so h.cz t d yn o f0 s0 s j j0 h1 x k0;exact q18 AwM 13 J h.q.hL m n h.q.hi y h.bi h.cz d h.pay.floor uv av yn cm gr her hw o f0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have x:=h.q.hc
  have o:=h.q.hv.1
  have d:=h.pay.pole.1
  have u1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with s|s;exact q19 AwQ 0 J x m o h.bi h.so h.cz n d un av yn hg ie hk hL hX wax0 wax1 s;exact q19 AwQ 1 J x m o h.bi h.so h.cz n um ut av ay hg ie hk hL hX wax0 wax1 s
   ·rcases nu with s|s;exact q19 AwQ 2 J x m o h.bi h.so h.cz n d un av yn hg ie hk wax0 wax1 wax2 wax3 s;exact q19 AwQ 3 J x m o h.bi h.so h.cz n um ut av ay hg ie hk wax0 wax1 wax2 wax3 s
   ·rcases nu with s|s;exact q19 AwQ 4 J x m o h.bi h.so h.cz n d un av yn hg ie hk wax0 wax1 wax2 wax3 s;exact q19 AwQ 5 J x m o h.bi h.so h.cz n um ut av ay hg ie hk wax0 wax1 wax2 wax3 s
   ·rcases h.vCases with s|⟨s,a0,h0,n0,i1,v1⟩
    ·rcases h.uCases with j|⟨j,j0,o0,l0,c1⟩;rcases step53 w (1) with l|l;exact q18 AwM 14 J x m h.bi h.so h.cz n d re yn hk g0x0 wax0 wax1 wax2 s j l;exact q18 AwM 15 J x m o u1 h.bi h.so h.cz n d yn hk g0x0 wax0 wax1 wax2 j l;rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j0 l;exact q18 AwM 16 J x m u1 h.bi h.cz uk ur ay hk g0x0 wax0 wax1 wax2 s j j0 o0 i0
    ·have vr:=hv s
     rcases splitGap53 h.q.hp (by decide) (0) with j|j;exact q2 Afy 1 m vr j;exact q18 AwM 17 J x m u1 h.bi h.so h.cz n d yn hs g0x0 wax0 wax1 wax2 s v1 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s|s;exact q19 AwQ 6 J m o u1 h.q.ha h.bi h.so h.cz n d av yn cm hk hX lmu xmu g0x0 y s;exact q19 AwQ 7 J m h.bi h.so h.cz n re ut uv av ay cm ie hk rv lmu xmu g0x0 y s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hv.2
  have t:=h.q.he.2
  have u1:=h.q.hv.1
  have u2:=h.q.hX
  have u3:=h.q.hL
  have u4:=h.pay.pos
  have u7:=h.q.hc
  have u8:=h.pay.pole.1
  have v0:=high.w2
  have v3:=h.q.ha
  have v6:=h.pay.floor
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
   ·exact q8 AfK 7 u1 n v3 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 6 u1 n v3 h.b0 h.so hg hw m wax0
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;rcases splitGap53 h.q.hp (by decide) (31) with j|j;exact q9 Aws 9 t u1 n v3 h.b0 h.so hg m wax0 j;exact q7 Awo 9 u1 n h.b0 h.so ie hw wax0 j;exact q8 Awq 10 u1 n h.b0 h.so hg hw m wax0 o
   ·exact q18 AwM 18 J u7 u3 u2 t u1 n h.bi h.so h.cz u4 ut av yn hg la m wax0 wax1
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;rcases step53 w (77) with j|j;exact q18 AwM 19 J u7 t u1 n h.bi h.cz u4 u8 yn hg la m wax0 wax1 wax2 wax3 s j;exact q18 AwM 20 J u7 t u1 n h.bi h.so h.cz u4 u8 ay m g0x0 wax0 wax1 wax2 wax3 s j;exact q18 AwM 21 J u7 t u1 n h.bi h.so h.cz u4 um ay hg m wax0 wax1 wax2 wax3 x o
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;exact q18 AwM 22 J u7 u3 t u1 n h.bi h.so h.cz u4 u8 yn hg la m wax0 wax1 wax2 s;exact q18 AwM 23 J u7 u3 t u1 n h.bi h.so h.cz u4 um ay hg m wax0 wax1 wax2 x o
   ·exact q18 AwM 24 J u7 u2 t n h.bi h.cz v6 ut uv av ay lm m v0 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨s,x⟩|⟨s,x,o,n0⟩|⟨s,x,o,n0⟩|⟨s,x,o,n0,i1⟩|⟨s,x,o,n0,i1⟩;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;exact q18 AwM 25 J u7 u3 u2 t n h.bi h.cz uv ay lm m v0 high.w5 g0x0 wax0 wax1 s j0;rcases splitGap53 h.q.hp (by decide) (20) with j|j;exact q6 AfG 11 t u1 n v3 hg lm j;rcases h.vCases with l|⟨l,d,u0,q0,z0,k1⟩;exact q18 AwM 26 J u7 u3 u2 t n h.bi h.cz ut yn m g0x0 wax0 wax1 s x n0 j l;exact q18 AwM 27 J u7 u3 u2 t n h.bi h.cz u8 yn m v0 g0x0 wax0 wax1 n0 l d k1;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;exact q18 AwM 28 J u7 u3 u2 t v3 h.bi h.cz ut yn lm m g0x0 wax0 wax1 s x n0 j;exact q6 AfG 0 t h.q.hi v0 o j j0;exact q18 AwM 0 J u7 u3 u2 n h.bi h.cz ut ay ie lm m g0x0 wax0 wax1 s x o n0;exact q18 AwM 0 J u7 u3 u2 n h.bi h.cz ut ay ie lm m g0x0 wax0 wax1 s x o n0
    ·exact q18 AwM 29 J u7 u3 u2 t n h.bi h.cz v6 ut uv av ay lm m v0 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with s|⟨s,x,o,n0,i1,v1⟩;rcases hb2 g0x0 with j|⟨j,j0⟩|j;exact q18 AwM 30 J u3 u2 t u1 n h.bi h.so h.cz u4 ut av yn la m g0x0 g0x1 y j;exact q18 AwM 31 J u2 t u1 n h.bi h.so h.cz u4 ut av yn la m g0x0 g0x1 y j j0;rcases h.mains60 high with ⟨l,d⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0,z0⟩|⟨l,d,u0,q0,z0⟩;exact q18 AwO 0 J u3 u2 t n h.bi h.cz u4 av yn lm m v0 g0x0 g0x1 y s j d;exact q18 AwO 1 J u3 u2 t u1 n h.bi h.cz ut yn m v0 g0x0 g0x1 y j l u0 q0;exact q18 AwO 2 J u3 u2 t v3 h.bi h.cz ut yn lm m g0x0 g0x1 y s j l d q0;exact q18 AwM 1 J u3 u2 n h.bi h.cz ut ay ie lm m g0x0 g0x1 y s j l d q0;exact q18 AwM 1 J u3 u2 n h.bi h.cz ut ay ie lm m g0x0 g0x1 y s j l d q0;rcases hb2 g0x0 with j|⟨j,j0⟩|j;exact q18 AwO 3 J u3 u2 t n h.bi h.so h.cz u4 u8 yn m g0x0 g0x1 y s x v1 j;exact q18 AwO 4 J u2 t n h.bi h.so h.cz u4 u8 yn m g0x0 g0x1 y s x v1 j j0;exact q18 AwO 5 J u3 u2 t n h.bi h.cz u8 v6 yn m v0 g0x0 g0x1 y s x v1 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with s|⟨s,x,o⟩|s;exact q18 AwO 6 J u3 u2 t u1 n h.bi h.so h.cz u4 ut av yn la m g0x0 g0x1 y s;rcases h.uCases with j|⟨j,j0,o0,l0,c1⟩;rcases h.mains60 high with ⟨l,d⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0,z0⟩|⟨l,d,u0,q0,z0⟩;rcases splitGap53 h.modT (by decide) (0) with c0|c0;exact q2 Afy 0 j l c0;rcases splitGap53 h.q.hp (by decide) (63) with d0|d0;exact q6 Awm 5 t u1 n v3 lm g0x0 d0;rcases h.vCases with e0|⟨e0,a1,l1,t1,p1,b2⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with g0|g0;exact q18 AwO 7 J h.bi h.so h.cz u4 ay ie m g0x0 g0x1 y s x o j c0 d0 e0 g0;rcases step53 w (257) with m0|m0;exact q18 AwO 8 J t h.bi h.so h.cz u4 g0x0 g0x1 y s x o j c0 d0 e0 g0 m0;exact q18 AwO 9 J t u1 n h.bi h.so h.cz u4 ay m g0x0 g0x1 y s x o j c0 m0;exact q1 Afw 0 l p1;rcases splitGap53 h.q.hp (by decide) (63) with c0|c0;exact q6 Awm 5 t u1 n v3 lm g0x0 c0;rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩;rcases splitGap53 (remAeps73 a) (by decide) (0) with e0|e0;exact q18 AwO 10 J h.bi h.so h.cz u4 u8 ay m g0x0 g0x1 y s x o j d c0 d0 e0;exact q18 AwO 11 J n h.bi h.cz u4 u8 m g0x0 g0x1 y s x o j d u0 c0 d0 e0;rcases splitGap53 h.q.hp (by decide) (64) with e0|e0;exact q7 Awo 10 t n m v0 g0x0 d0 p0 e0;exact q18 AwO 12 J h.q.hi h.bi h.cz u8 yn ie m g0x0 g0x1 y s x o j q0 d0 p0 e0;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;rcases step53 b (0) with d0|d0;exact q18 AwO 13 J t v3 h.cz u4 u8 yn lm la m g0x0 g0x1 y s x o j c0 d0;exact q4 AfC 0 t h.bi d c0 d0;exact q6 AfG 0 t h.q.hi v0 u0 c0 k0;exact q18 AwM 2 J u1 n h.so h.cz u4 u8 ay ie lm m g0x0 g0x1 y s x o j d;exact q18 AwM 2 J u1 n h.so h.cz u4 u8 ay ie lm m g0x0 g0x1 y s x o j d;rcases h.cash67 with l|⟨l,d⟩;exact q1 Afw 0 j0 l;rcases step53 r (129) with c0|c0;exact q6 Awm 19 u1 n ie lm g0x0 o0 c0;exact q18 AwO 14 J t n h.bi h.so h.cz um uv ay m g0x0 g0x1 y s x o j0 d c0;exact q18 AwO 15 J u3 u2 t n h.bi h.cz v6 ut uv av ay lm m v0 g0x0 g0x1 y s
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q18 AwO 16 J u3 u2 t n h.bi h.so h.cz u4 ut av yn lm la m v0 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
