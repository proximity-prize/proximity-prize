import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAod
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private abbrev _lc (a:List FQ.R)(b:List Int):FQ.C:=⟨a,b⟩
private abbrev _R:=FQ.R
private abbrev _I:=Int
private abbrev _a:=FQ.E.add
private abbrev _s:=FQ.E.sub
private abbrev _m:=FQ.E.mul
private abbrev _l:=FQ.R.le
def AfX:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (0x4139abf9c8e6ecfc00) (_s xv0 xv1)) (_m (0x4139abf9c8e6ecfc00) xv1)) (_m (-0x59acdd5df3bd419a80) xv2)) (_m (0x1a97f9f380837dd400) xv3)) (_m (0x2e76de2612c3d2e400) (_s xv4 xv5))) (_m (-0x490ed819934750b800) xv6)) (_m (0x179fe30cd3d4d4524d) xv7)) (_m (0x13f05be235e0bd800) xv8)) (_m (0x465aeaa94672c5200) xv9)) (_m (0xb9e2b3a4bd4fa6264) YKw)) (_m (0x2b6575ebdd538820c) YKz)) (_m (0x12898ae944dbff55c) YKy)) (_m (0x1efb1df0ca37f1066) YKx)) xk0
def AfY:_R:=_l (_a xv6 (_m (2) xv2)) (_a (_s xv4 YJO) xv0)
def AfZ:_R:=.eq (_m (4) (_a (_s xv3 xv4) YJO)) (.k 512)
def Af0:_R:=_l xk0 (_a (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 21)) (_m (15) YKt)) (_m (20) (_s (_a (_m (3) (_s xk1 xv6)) xv2) (_m (2) xv0))))
def Af3:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (0x73961bbb08e7183de7c7e3b13be00) (_s xv0 xv1)) (_m (0x73961bbb08e7183de7c7e3b13be00) xv1)) (_m (-0x2eaa3821b4c06e24f9c3381ca8ec00) xv2)) (_m (0x73961bbb08e7183de7c7e3b13be00) xv3)) (_m (0x101bba5529d1c58e9e651dd340b800) (_s xv4 xv5))) (_m (-0x17551c10da6037127ce19c0e547600) xv6)) (_m (0x335c883d0011f08738523b3bea00d) xv7)) (_m (0xce2fb7754a7d13ee51db175cd600) xv8)) (_m (0x13547932fefbb9de57ac8a30b4100) xv9)) (_m (0x239df1a8ebbd69962571bd626bf12) YKw)) (_m (0x121bd9665c0b848734ec8515576cc) YKz)) (_m (0x19741e9e05803c142b24aa3e2d980) YKy)) (_m (0x525af3c20ff17478e858056e4776) YKx)) xk0
def Af4:_R:=.eq (_m (4) (_a (_s xv3 xv4) YJO)) (.k 256)
def Af5:_R:=_l YJO (_a xv4 xv0)
def Af6:_R:=_l xk0 (_a (_m (6) (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 21)) (_m (15) YKt))) (_m (20) (_a (_a (_s (_a (_a (_s (.neg YKt) (_m (12) YJO)) (_m (8) xv4)) (_m (10) (_s xk1 xv6))) (_m (3) xv6)) xv0) xk8)))
def Af7:_R:=_l xk0 (_a (_m (12) (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 21)) (_m (15) YKt))) (_m (20) (_a (_s (_a (_a (_s (_m (-4) YKt) (_m (20) YJO)) (_m (16) xv4)) (_m (19) (_s xk1 xv6))) (_m (7) xv6)) (.k 16))))
def Af8:_R:=_l xk0 (_a (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 21)) (_m (15) YKt)) (_m (20) (_s (_a (_a YKt (_m (3) (_s xk1 xv6))) xv6) (_m (4) YJO))))
def Af9:_R:=_l xk0 (_a (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 21)) (_m (15) YKt)) (_m (20) (_s (_a (_a (_m (2) (_s xk1 xv6)) xv4) xk1) (_m (2) YJO))))
def Aga:_R:=_l (_s (_s (_m (2) YKt) xv4) (_m (6) xv0)) (_m (4) xv3)
def Agb:_R:=_l (_a (_s (_m (4) xv2) (_m (3) xv0)) xv1) (_s (_m (2) xv3) YKt)
def Agc:_R:=_l (_a (_a (_s (_s (_s (_m (8) xv3) (_m (4) YKt)) (.k 34)) (_m (31) xv0)) YJO) xv6) xv8
def Agd:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKt)) (.neg (.k 256))
def Age:_R:=_l (_a (_s YJO (_m (2) YKt)) xk1) xv3
def Agf:_R:=_l (_a xv4 (_m (2) YKt)) (_m (2) YJO)
def Agk:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (0x73961bbb08e7183de7c7e3b13be00) (_s xv0 xv1)) (_m (0x73961bbb08e7183de7c7e3b13be00) xv1)) (_m (-0x2eaa3821b4c06e24f9c3381ca8ec00) xv2)) (_m (0x73961bbb08e7183de7c7e3b13be00) xv3)) (_m (0x101bba5529d1c58e9e651dd340b800) (_s xv4 xv5))) (_m (-0x17551c10da6037127ce19c0e547600) xv6)) (_m (0x335c883d0011f08738523b3bea00d) xv7)) (_m (-0x7fa44fb4d56ed269f6bda04800) xv6)) (_m (0xce2fb7754a7d13ee51db175cd600) xv8)) (_m (0x13547932fefbb9de57ac8a30b4100) xv9)) (_m (-0xe1c08f15d5fe8f1d8752644422724) YKw)) (_m (0x239df1a8ebbd69962571bd626bf12) YKz)) (_m (0x121bd9665c0b848734ec8515576cc) YKy)) (_m (0x19741e9e05803c142b24aa3e2d980) YKx)) (_m (0x525af3c20ff17478e858056e4776) YKt)) xk0
def Agl:_R:=_l YKu (_s (_a (_m (2) xv4) xv0) (_m (4) xv2))
def Agm:_R:=_l (_m (5) YKu) (_a (_a (_s (_a (_m (4) YKw) (_m (4) xv4)) (_m (2) xv6)) (_m (5) xv0)) xk2)
def Agn:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKu)) (_m (6) (.k 256))
def Ago:_R:=_l (_s (_s (_a (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKu)) YJO) xv6)) (_m (35) xv6)) (.k 25)) (_m (21) xv0)) xv8
def Agp:_R:=_l (_s (_m (2) YJO) (_m (2) xv0)) YKt
def Agq:_R:=_l (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6)) (_m (18) xv9)) (_m (10) xv5)) xv8
def Agr:_R:=_l (_s (_a (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6)) (_m (4) xv9)) (_m (10) xv5)) (_m (48) xv0)) (.k 28)) xv8
def Ags:_R:=_l (_a xv6 (_m (2) xv2)) (_a (_s xv4 YKt) xv0)
def Agt:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKt)) (.k 512)
def Agu:_R:=_l xk0 (_a (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 31)) (_m (15) YJO)) (_m (20) (_s (_a (_a (_m (2) (_s xk1 xv6)) xv4) xk1) (_m (2) YKt))))
def Agy:_R:=.eq (_a (_s xv3 xv4) YKt) xk0
def Agz:_R:=_l (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6) (_s (_a (.k 34) (_m (31) xv0)) xk1)
def AgA:_R:=_l YKt (_a xv4 xv0)
def AgB:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKt)) (.k 256)
def AgC:_R:=_l (_s (_a (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6)) (_m (4) xv9)) (_m (10) xv5)) (_m (48) xv0)) (.k 28)) xv8
def AgD:_R:=_l (_s (_m (2) YKt) (_m (2) xv0)) YJO
def AgE:_R:=_l (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6)) (_m (18) xv9)) (_m (10) xv5)) xv8
def AgF:_R:=_l (_s (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6)) (_m (40) xv4)) (_m (10) YKt)) xk2) (_m (3) (_a (_a xv8 (.k 34)) (_m (31) xv0)))
def AgG:_R:=_l xv3 (_s YKt (_m (2) YJO))
def AgH:_R:=_l (_s (_s (_s (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6)) (_m (42) xv0)) (.k 16)) (_m (15) YKt)) (_m (20) (_s (_a xk3 xv2) (_m (2) xv0)))) (_m (2) xv8)
def AgI:_R:=_l (_s (_s (_s (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6)) (_m (42) xv0)) (.k 16)) (_m (15) YJO)) (_m (20) (_s (_a xk3 xv2) (_m (2) xv0)))) (_m (2) xv8)
def AgJ:_R:=_l xk0 (_a (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 21)) (_m (15) YJO)) (_m (20) (_a (_s (_a (_s (_m (3) xv4) (_m (2) YJO)) (_m (2) (_s xk1 xv6))) xv6) xk1)))
def AgK:_R:=_l (_s (_s (_s (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6)) (_m (42) xv0)) (.k 16)) (_m (15) YJO)) (_m (20) (_s (_a YJO xk3) (_m (4) YKt)))) (_m (2) xv8)
def AgL:_R:=_l xk0 (_a (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 31)) (_m (15) YJO)) (_m (20) (_s (_a (_m (3) (_s xk1 xv6)) xv2) (_m (2) xv0))))
def AgM:_R:=_l xk0 (_a (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 31)) (_m (15) YJO)) (_m (20) (_a (_s (_a (_s (_m (3) xv4) (_m (2) YJO)) (_m (2) (_s xk1 xv6))) xv6) xk1)))
def AgN:_R:=_l xk0 (_a (_m (6) (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 31)) (_m (15) YJO))) (_m (20) (_a (_a (_s (_a (_a (_s (.neg YJO) (_m (12) YKt)) (_m (8) xv4)) (_m (10) (_s xk1 xv6))) (_m (3) xv6)) xv0) xk8)))
def AgO:_R:=_l xk0 (_a (_m (12) (_a (_a (_a (_s (_s (_m (2) xv8) (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6))) (_m (15) (_s xk1 xv6))) (_m (42) xv0)) (.k 31)) (_m (15) YJO))) (_m (20) (_a (_s (_a (_a (_s (_m (-4) YJO) (_m (20) YKt)) (_m (16) xv4)) (_m (19) (_s xk1 xv6))) (_m (7) xv6)) (.k 16))))
def AgP:_R:=_l (_s (_s (_s (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6)) (_m (42) xv0)) (.k 16)) (_m (15) YJO)) (_m (20) (_a (_s (_m (3) xv4) (_m (2) YJO)) xk3))) (_m (2) xv8)
def AgQ:_R:=_l (_s (_s (_s (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6)) (_m (42) xv0)) (.k 16)) (_m (15) YJO)) (_m (10) (_a (_s (_s (_m (7) YJO) (_m (12) YKt)) (_m (4) xv4)) xk3))) (_m (2) xv8)
def AgR:_R:=_l (_s (_m (5) (_s (_s (_s (_m (8) xv3) (_m (4) YKt)) (.k 34)) (_m (31) xv0))) (_m (40) xv4)) (_m (3) (_a (_a xv8 (_m (8) xv9)) (_m (4) xv5)))
def AgS:_R:=_l (_s (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6)) (_m (40) xv4)) (_m (10) YJO)) xk2) (_m (3) (_a (_a xv8 (.k 34)) (_m (31) xv0)))
def AgT:_R:=_l xv3 (_s YJO (_m (2) YKt))
def AgW:_R:=_l (_s (_s (_s (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKt)) YJO) xv6)) (_m (42) xv0)) (.k 16)) (_m (15) YJO)) (_m (20) (_a (_s (_s (_m (3) YJO) (_m (5) YKt)) (_m (2) xv4)) xk1))) (_m (2) xv8)
def AgX:_R:=_l (_a (_a (_s (_s (_s (_m (8) xv3) (_m (4) YJO)) (.k 34)) (_m (31) xv0)) YKt) xv6) xv8
def AgY:_R:=_l (_s (_m (5) (_s (_s (_s (_m (8) xv3) (_m (4) YJO)) (.k 34)) (_m (31) xv0))) (_m (40) xv4)) (_m (3) (_a (_a xv8 (_m (8) xv9)) (_m (4) xv5)))
def Ag0:_R:=_l xk0 (_a (_a xv3 YKt) xv0)
def Ag1:_R:=_l (_s xv4 xv6) (_m (2) (.k 31))
def Ag2:_R:=_l xk0 (_a (_a xv3 YJO) xv0)
def Ag3:_R:=.eq (_m (4) (_a (_s xv3 xv4) YJO)) (.neg (.k 256))
def Ag4:_R:=_l xk4 (_s (_m (2) xv3) YKt)
def Ag5:_R:=_l YKt (.neg xk1)
def Ag7:_R:=_l xv3 (_s YKt (_m (2) YKu))
def Aha:_R:=_l (_s (_s (_s (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKt) xv6)) (_m (42) xv0)) (.k 16)) (_m (15) YKt)) (_m (20) (_s (_a YKt xk3) (_m (4) YJO)))) (_m (2) xv8)
def Ahb:_R:=_l xv9 (.k 10)
def Ahc:_R:=_l (_a (.k 10) xk1) xv9
def Ahf:_R:=_l (_a (_s (_m (4) xv2) (_m (3) xv0)) xv1) (_s (_m (2) xv3) YJO)
def Ahi:_R:=_l (_a (_a (_s (_s (_s (_m (8) xv3) (_m (4) YJO)) (.k 34)) (_m (31) xv0)) YKu) xv6) xv8
def Ahk:_R:=_l (_a (_s (_m (4) xv2) (_m (3) xv0)) xv1) (_s (_m (2) xv3) YKu)
def Ahl:_R:=_l (_a (_a (_s (_s (_s (_m (8) xv3) (_m (4) YKu)) (.k 34)) (_m (31) xv0)) YJO) xv6) xv8
def Ahm:_R:=_l (_m (4) (_a (_s xv3 xv4) YKu)) xk0
def Aho:_R:=_l (_a (_m (2) YKw) YJO) (_a YKu xv4)
def Ahp:_R:=_l (_s (_s (_m (2) YKu) xv4) (_m (6) xv0)) (_m (4) xv3)
def Ahq:_R:=_l (_a (_s (_m (5) (_s (_s (_s (_m (8) xv3) (_m (4) YKu)) (.k 34)) (_m (31) xv0))) (_m (40) xv4)) (.k 66)) (_m (3) (_a (_a xv8 (_m (8) xv9)) (_m (4) xv5)))
def Aht:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKu)) (_m (2) (.k 256))
def Ahx:_R:=_l (_m (3) YKu) (_s (_a (_m (2) xv4) (_m (3) xv0)) (_m (4) xv2))
def Ahy:_R:=_l (_s YKA (.k 256)) YKy
def Ahz:_R:=_l (_s YKA (_m (2) (.k 256))) YKx
def AhA:_R:=_l (_m (4) (_s (_s (_a YJO (_m (2) YKw)) YKu) xv4)) YKA
def AhB:_R:=_l (_s (_s (_m (2) YJO) xv4) (_m (6) xv0)) (_m (4) xv3)
def AhC:_R:=_l (_m (2) (.k 256)) YKy
def AhD:_R:=.eq xv3 (_s xv4 YJO)
def AhE:_R:=_l (_s YKu (_m (2) (.k 256))) YKx
def AhF:_R:=_l (_s (_m (5) (_s (_s (_s (_m (8) xv3) (_m (4) YKu)) (.k 34)) (_m (31) xv0))) (_m (40) xv4)) (_m (3) (_a (_a xv8 (_m (8) xv9)) (_m (4) xv5)))
def AhG:_R:=_l (_m (7) (.k 256)) YKt
def AhI:_R:=_l (_m (4) (.k 256)) YKy
def AhJ:_R:=_l (_m (15) (.k 256)) YKt
def AhK:_R:=.eq xv3 (_s xv4 YKu)
def AhL:_R:=_l (_m (3) (.k 256)) YKx
def AhM:_R:=_l (_s (_a (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKu)) YJO) xv6)) (_m (4) xv9)) (_m (10) xv5)) (_m (48) xv0)) (.k 28)) xv8
def AhN:_R:=_l (_s xv9 (_m (2) xv5)) (_m (4) xk1)
def AhQ:_R:=_l (_m (4) (_a xk1 xk1)) (_s xv9 (_m (2) xv5))
def AhR:_R:=_l xk4 (_s (_m (2) xv3) YKu)
def AhS:_R:=_l (_a (_m (-4) (.k 256)) (_m (2) YKA)) YKt
def AhT:_R:=_l (_m (4) YKw) YKA
def AhU:_R:=_l (_a (_m (-4) (.k 256)) (_m (2) YKu)) YKt
def AhV:_R:=_l (_s YJO (_m (2) (.k 256))) YKx
def AhW:_R:=_l (_a (_m (-4) (.k 256)) (_m (2) YJO)) YKt
def AhZ:_R:=.eq YKu (_s (_a (_m (2) YKw) YJO) xv4)
def Ah2:_R:=.eq (_m (4) (_a (_s xv3 xv4) YJO)) (_m (3) (.k 256))
def Ah5:_R:=.eq YJO (_s (_a (_m (2) YKw) YKu) xv4)
def Ah8:_R:=_l (_a xv6 xv1) (_a (_a (_s (_s (_a (_s (_m (2) xv3) YJO) (_m (3) xv0)) (_m (4) xv2)) xv1) YKu) xv0)
def Aia:_R:=_l (_a xv6 xv1) (_a (_a (_s (_s (_a (_s (_m (2) xv3) YKu) (_m (3) xv0)) (_m (4) xv2)) xv1) YJO) xv0)
def Aib:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKu)) (_m (5) (.k 256))
def Aid:_R:=.eq (_m (4) (_a (_s xv3 xv4) YJO)) (_m (5) (.k 256))
def Aie:_R:=_l (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKu)) YJO) xv6)) (_m (18) xv9)) (_m (10) xv5)) xv8
def Aif:_R:=_l (_s xv4 xv6) (_m (2) (.k 84))
def Aig:_R:=.eq (_m (4) (_a (_s xv3 xv4) YJO)) (_m (6) (.k 256))
def Aih:_R:=_l (_s (_a (_a (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKu) xv6)) (_m (4) xv9)) (_m (10) xv5)) (_m (48) xv0)) (.k 28)) xv8
def Aii:_R:=_l (_m (5) YJO) (_a (_a (_s (_a (_m (4) YKw) (_m (4) xv4)) (_m (2) xv6)) (_m (5) xv0)) xk2)
def Aij:_R:=_l xk0 (_s (_a (_s (_m (2) xv4) YKu) xv6) YJO)
def Aik:_R:=_l (_s (_s (_s (_s (_a (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKu)) YJO) xv6)) (_m (15) xv6)) (_m (42) xv0)) (.k 31)) (_m (15) YJO)) (_m (20) (_s (_a (_a (_s (_m (2) xv4) YKu) xk1) xv6) YJO))) (_m (2) xv8)
def Ail:_R:=_l xk0 (_s (_a (_s (_m (2) xv4) YJO) xv6) YKu)
def Aim:_R:=_l (_s (_s (_s (_s (_a (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YJO)) YKu) xv6)) (_m (15) xv6)) (_m (42) xv0)) (.k 31)) (_m (15) YKu)) (_m (20) (_s (_a (_a (_s (_m (2) xv4) YJO) xk1) xv6) YKu))) (_m (2) xv8)
def Aip:_R:=_l (_s (_s (_s (_s (_a (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKu)) YJO) xv6)) (_m (15) xv6)) (_m (42) xv0)) (.k 31)) (_m (15) YJO)) (_m (20) (_s (_a (_m (3) xv6) xv2) (_m (2) xv0)))) (_m (2) xv8)
def Aiq:_R:=_l (_s (_a (_a (_s (_m (2) xv4) YKu) xk1) xv6) YJO) (_s (_a (_m (3) xv6) xv2) (_m (2) xv0))
def Ais:_R:=_l (_a (_s (_m (5) (_s (_s (_s (_m (8) xv3) (_m (4) YJO)) (.k 34)) (_m (31) xv0))) (_m (40) xv4)) (.k 66)) (_m (3) (_a (_a xv8 (_m (8) xv9)) (_m (4) xv5)))
def Ait:_R:=_l YJO (_s (_a (_m (2) xv4) xv0) (_m (4) xv2))
def Aiv:_R:=_l (.k 512) YKw
def Aix:_R:=_l (_a xv6 (_m (2) xv2)) (_a (_s xv4 YKu) xv0)
def Aiy:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKu)) (.k 512)
def AiA:_R:=_l (_s (_s (_s (_s (_m (5) (_a (_a (_s (_m (8) xv3) (_m (4) YKu)) YKt) xv6)) (_m (42) xv0)) (.k 16)) (_m (15) YKt)) (_m (20) (_s (_a YKt xk3) (_m (4) YKu)))) (_m (2) xv8)
def AiK:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKt)) (.neg (.k 512))
def AiO:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (0x4139abf9c8e6ecfc00) (_s xv0 xv1)) (_m (0x4139abf9c8e6ecfc00) xv1)) (_m (-0x59acdd5df3bd419a80) xv2)) (_m (0x1a97f9f380837dd400) xv3)) (_m (0x2e76de2612c3d2e400) (_s xv4 xv5))) (_m (-0x490ed819934750b800) xv6)) (_m (0x179fe30cd3d4d4524d) xv7)) (_m (0x714a9988f534e86400) xv6)) (_m (0x13f05be235e0bd800) xv8)) (_m (0x465aeaa94672c5200) xv9)) (_m (-0x2b5e939871d293de3e) YKw)) (_m (0xb9e2b3a4bd4fa6264) YKz)) (_m (0x2b6575ebdd538820c) YKy)) (_m (0x12898ae944dbff55c) YKx)) (_m (0x1efb1df0ca37f1066) YKt)) xk0
def AiT:_R:=_l (_s YKw (.k 512)) xv7
def AiX:_R:=_l (_m (7) (.k 512)) YKt
def AiY:_R:=.eq YKw (.k 512)
def Ai0:_R:=_l (_m (2) (.k 512)) YKw
def Ai1:_R:=_l (_a (_m (-4) (.k 512)) (_m (2) YKA)) YKt
def Ai4:_R:=.eq YKw (_m (3) (.k 512))
def Ai5:_R:=_l (_m (4) (.k 512)) xv7
def Ajb:_R:=.eq (_m (4) (_a (_s xv3 xv4) YJO)) (_m (5) (.k 512))
def Ajd:_R:=.eq (_m (4) (_a (_s xv3 xv4) YKu)) (_m (6) (.k 512))
def Ajj:_R:=.eq (_m (4) (_a (_s xv3 xv4) YJO)) (_m (6) (.k 512))
def Ak1:_I:=0x335c883d0011f08738523b3bea00d
def Ak2:_I:=0x239df1a8ebbd69962571bd626bf12
def Ak3:_I:=0x19741e9e05803c142b24aa3e2d980
def Ak4:_I:=0x525af3c20ff17478e858056e4776
def Ak5:_I:=0x121bd9665c0b848734ec8515576cc
def Ala:_I:=0xce2fb7754a7d13ee51db175cd600
def Alh:_I:=0x13547932fefbb9de57ac8a30b4100
def Alo:_I:=0x179fe30cd3d4d4524d
def Alp:_I:=0xb9e2b3a4bd4fa6264
def Alr:_I:=0x73961bbb08e7183de7c7e3b13be00
def Als:_I:=0x2b6575ebdd538820c
def Alt:_I:=0x12898ae944dbff55c
def Alu:_I:=0x1efb1df0ca37f1066
def AlJ:_I:=0x80ddd2a94e8e2c74f328ee9a05c00
def AlL:_I:=0x465aeaa94672c5200
def AlM:_I:=0x1a97f9f380837dd400
def AlS:_I:=-0x5d5470436980dc49f386703951d80
def AlT:_I:=0x6d8959764f9272969b7c646951b00
def AlU:_I:=0x379ca0bbce93fe014
def AlV:_I:=0x22da81aee37eef272c
def AlW:_I:=0x5cf159d25ea7d3132
def AlX:_I:=-0xce11b3390f71aad00
def AlZ:_I:=0x46dfa9267b7e7cf6e7
def Al0:_I:=0x823061c397fa98624
def Al1:_I:=0x63b1cb6b0d63b3800
def Al5:_I:=0x173b6f130961e97200
def Al8:_I:=0x13f05be235e0bd800
def Amd:_I:=0x101bba5529d1c58e9e651dd340b800
def Ame:_I:=0x2eaa3821b4c06e24f9c3381ca8ec00
def Amf:_I:=0x26875e93ada25d69f7ed4be5bea00
def Amg:_I:=0x55e9371b89b41da34cc5f466ae800
def Amh:_I:=0x9f82df11af05ec00
def Ami:_I:=0xd310bffbd3584f600
def Amj:_I:=0x3bd113a6a1a238800
def Aml:_I:=0x12d5c06874fabd2000
def Amq:_I:=0x60a65dfefaeaa157b65eb2f384500
def Amv:_I:=0x17559bb52a150c814f4b92cbf4be00
def AmC:_I:=0x4d51e4cbfbeee7795eb228c2d040
def AmD:_I:=0x49063ba4350c4c6467a842f0e1200
def AmE:_I:=0x26a8f265fdf773bcaf59146168200
def AmQ:_I:=0x406ee954a747163a7994774d02e00
def AmR:_I:=0x80ddd2a94e8e2c74f328ee9a05c0
def AmS:_I:=0x6717dbbaa53e89f728ed8bae6b00
def AmT:_I:=0xdfb5512bcabd274a4270
def Am0:_I:=0x1cfeb5cc7e7996cd8382cf490e1800
def Am1:_I:=0x6ad9d4fac3383cc27055382743d36
def Am2:_I:=0x4c5c5bda1080b43c816dfeba88c80
def Am3:_I:=0xf710db462fd45d6ab908104ad662
def Am4:_I:=0x36538c3314228d959ec58f4006464
def Am5:_I:=0x2e76de2612c3d2e400
def Am6:_I:=0x2c2320112afc85ac5180
def Am7:_I:=0x78b3444e25c8c70400
def Ank:_I:=0xdb12b2ec9f24e52d36f8c8d2a3600
def Anl:_I:=0x203774aa53a38b1d3cca3ba681700
def Anm:_I:=0x30532eff7d7550abdb2f5979c22800
def Ann:_I:=0x100cea9310059b2a4199b282b92041
def Ano:_I:=0x5a8b3effcc3996a4089e996ab51fc
def Anp:_I:=0x7f4499161b812c64d7b75336e3f80
def Anq:_I:=0xb215b84c9ab30feebb38b2ec1bb5a
def Anr:_I:=-0x1d2a631510f844d71c1a0311e99380
def Ans:_I:=0x19bc6c2ca4fb7465c89b81b27654e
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
@[reducible] def AFG:List FQ.C:=[_lc [F1,Acz,YX] [2,1,1],_lc [AJ,.le (.add xk7 xk1) xv1,.le (.sub xv1 (.mul (2) xv0)) (.mul (4) xk1)] [2,1,1]]
theorem AFH:FQ.YKv 2 AFG=true:=by decide +kernel
@[reducible] def AFI:List FQ.C:=[_lc [An,EE,.le (.add xk7 xk1) xv2,.le (.sub xv2 (.mul (2) xv1)) (.mul (4) xk1)] [2,2,1,1]]
theorem AFJ:FQ.YKv 3 AFI=true:=by decide +kernel
@[reducible] def AFK:List FQ.C:=[_lc [.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.neg (.k 256)),Bs,Hz,Kw,.le (.sub xv1 xv4) (.mul (2) (.k 32))] [1,-4,4,4,4]]
theorem AFL:FQ.YKv 5 AFK=true:=by decide +kernel
@[reducible] def AFM:List FQ.C:=[_lc [AJ,Ao,.le (.sub (.sub (.mul (2) xv2) xv3) (.mul (6) xv4)) (.mul (4) xv5),Act,.le (.add xv4 xv1) xv0,.eq xv5 (.sub xv3 xv2),.le xv5 (.neg xk1)] [5,6,1,1,6,-2,6],_lc [An,CR,C1,.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.neg (.k 512)),PY] [4,4,4,1,4]]
theorem AFN:FQ.YKv 6 AFM=true:=by decide +kernel
@[reducible] def AFQ:List FQ.C:=[_lc [An,AV,Av,Bc,F6,Bt,.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 256)),IA,.le xv7 (.k 231)] [14,6,2,2,12,-6,1,6,10],_lc [An,Ao,Bg,Aw,By,.le xv6 (.add (.add (.mul (2) xv7) xv2) xk1),E8,Hj,Et] [1,53,45,2,2,2,3,-1,1],_lc [AJ,Ao,Bg,Aw,AdX,.eq (.mul (4) (.add (.sub xv6 xv5) xv4)) (.mul (6) (.k 512)),AaV,.le (.sub xv5 xv0) (.mul (2) (.k 170)),.le xv7 (.k 1653)] [80,242,82,10,40,-10,1,80,2]]
theorem AFR:FQ.YKv 8 AFQ=true:=by decide +kernel
@[reducible] def AFS:List FQ.C:=[_lc [AJ,Ao,Bg,Aw,Ax,F6,Mj,Lz,.eq (.mul (4) (.add (.sub xv6 xv8) xv7)) (.mul (3) (.k 256)),Acj] [8,16,8,4,4,12,2,-6,1,10]]
theorem AFT:FQ.YKv 9 AFS=true:=by decide +kernel
@[reducible] def AFU:List FQ.C:=[_lc [Af3,Bi,Aah,AP,An,Ap,AA,Gs,GC,Nr,AK,QG,Gp,BT] [1,Ak1,Ak5,Alr,Alr,Ak2,Ala,AlJ,Ak3,Ak4,Ame,AlT,Amd,Alr],_lc [Af3,Bi,Aah,WG,AP,An,AA,Gs,Wk,Nz,AK,QG,Gp,BT] [1,Ak1,Ak5,Ak3,Alr,Alr,Ala,AlJ,Ak2,Ak4,Ame,AlT,Amd,Alr],_lc [AfX,Bi,JA,An,A3,Ap,AA,Gs,DV,Nu,AK,QG,I0,AdK] [1,Alo,Als,Ao8,AlM,Alp,Al8,Al5,Alt,Alu,Apb,Aml,AsE,AlM],_lc [AfX,Bi,JA,AP,An,Ap,AA,Gs,DV,Nu,AK,QG,I0,BT] [1,Alo,Als,AlM,Apc,Alp,Al8,Al5,Alt,Alu,Apb,Aml,Am5,AlM],_lc [AfX,Bi,JA,AP,An,Ap,AA,DV,Nu,AK,AN,I0,Jg,BT] [1,Alo,Als,AlM,Apc,Alp,Al8,Alt,Alu,Apb,Aqn,Am5,AlL,AlM],_lc [AfX,Bi,JA,AP,An,Ap,AA,Ai,AM,DV,Nu,AK,I0,Ahc] [1,Alo,Als,AlM,Ao8,Alp,Al8,0x13dee4329240551000,AlM,Alt,Alu,Ax1,Am5,AlL]]
theorem AFV:ucx.ucv 14 AFU=true:=by decide +kernel
@[reducible] def AFW:List FQ.C:=[_lc [Af3,Bi,Aah,WG,Ao,Agb,AA,Gs,Agd,Wk,Nz,AK,QG,Gp,AdT] [1,Ak1,Ak5,Ak3,Amf,Amf,Ala,AlJ,Ar3,Ak2,Ak4,Ap6,AlT,AoZ,Aru],_lc [Af3,Bi,Ap,AA,AB,Ay,Ad,Ags,Agy,Aq,Ar,As] [1,Ak1,Ak2,Ala,Alh,Amd,Amd,Alr,Au8,Ak5,Ak3,Ak4],_lc [Af3,Bi,AP,Ao,Agb,AA,AB,Ay,Ad,Agy,Aq,Ar,Wk,Nz] [1,Ak1,Aru,Amf,Amf,Ala,Alh,ApP,ApQ,AnO,Ak5,Ak3,Ak2,Ak4],_lc [Af3,Bi,Aah,AP,Ap,AA,Gs,AM,Ae,Ag0,Agd,GC,Nr,QG,Ag1] [1,Ak1,Ak5,Alr,Ak2,Ala,ArA,Alr,Ame,Ame,Ao0,Ak3,Ak4,AvW,Aol],_lc [Af3,Bi,Aah,Ao,Agb,Ap,AA,Gs,Ae,Agd,GC,Nr,AK,QG,Gp,AL] [1,Ak1,Ak5,AnQ,AnQ,Ak2,Ala,AlJ,AnQ,-0xe72c377611ce307bcf8fc76277c0,Ak3,Ak4,0x1c9ac3cc7b5c525b4d8bfc88f79100,AlT,0x13b86b330218fe508da35cf0ca9700,AnQ],_lc [Af3,Bi,Aah,WG,AP,AA,Gs,AM,Ae,Ag0,Agd,Wk,Nz,QG,Ag1] [1,Ak1,Ak5,Ak3,Alr,Ala,ArA,Alr,Ame,Ame,Ao0,Ak2,Ak4,AvW,Aol],_lc [Af3,Bi,Aah,WG,AP,Ao,Agb,AA,Gs,Ae,Agd,Wk,Nz,QG,AL,Ul] [7,Aoj,AoV,AoW,0x343aa2ff9c99fd21f6d394faa36e00,Ar4,Ar4,ApT,AwB,Ar5,-0xd78e6775953b7ea360fed95ef2a80,AoX,AoY,AwC,Ar5,Ar6],_lc [Af3,Bi,Aah,WG,AP,Ao,Agb,AA,Agd,Wk,Nz,AK,F4,AN,Gp] [1,Ak1,Ak5,Ak3,Aru,Amf,Amf,Ala,Ar3,Ak2,Ak4,Ap6,Alh,Amd,ApQ],_lc [Af3,Bi,Aah,WG,AP,AA,Bd,AM,Wk,Nz,Gp,Ahc,AcM,.le (.sub xv9 (.mul (2) xv5)) (.mul (4) xk2)] [1,Ak1,Ak5,Ak3,Alr,Ala,Ame,Alr,Ak2,Ak4,Amd,0x42c36f79026eb6cffc2b4d01f22600,Ame,0x418e27e5d27efb3216b0845ee6e500],_lc [Af3,Bi,Aah,WG,AP,AA,Bd,AM,Wk,Nz,AK,Gp,AcM,.le (.mul (4) (.add xk2 xk1)) (.sub xv9 (.mul (2) xv5))] [1,Ak1,Ak5,Ak3,Alr,Ala,AwE,Alr,Ak2,Ak4,0x2c824a50ac49cf3552c788abf6c400,Amd,AwE,Alh],_lc [Agk,AP,An,Aq,AA,AQ,Gs,Aa4,Sn,AhL,AhJ,AK,OQ,QG,BT] [1,Asb,Alr,Ak2,Ala,Amd,AlJ,Ak1,Aor,Ak3,Ak4,Ame,Ak5,AlT,Alr],_lc [Agk,AP,Ag,Aq,AA,AQ,Gs,Aa4,Sn,AhL,AhJ,OQ,QG,Ez,AU] [1,Asb,Ame,Ak2,Ala,Amd,AlJ,Ak1,Aor,Ak3,Ak4,Ak5,AlT,Alr,Ar4],_lc [Agk,AP,Aq,AA,AQ,AO,AM,Aa4,Sn,AhI,AhL,AhJ,AK,AhQ] [1,Asb,Ak2,Ala,Amd,0x677c9731963dccef4f30e52167800,Alr,Ak1,AnR,Ak5,Ak3,Ak4,Ame,Alh],_lc [Agk,GC,AP,Aq,AA,Gs,Aa4,Sn,As,IL,LV,AK,AN,TL,AU] [1,Ak5,Amv,Ak2,Ala,Alh,Ak1,AnR,Ak3,Ak4,Amd,Ame,Ank,Alr,Alr],_lc [AfX,Bi,An,Av,Ap,AA,AB,AQ,Ad,Ags,Agy,Aq,Ar,As] [1,Alo,Ao8,Aqg,Alp,Al8,AlL,Al5,Al5,AlM,Aos,Als,Alt,Alu],_lc [AfX,Bi,An,Av,AA,AB,AQ,Ad,Ags,Agy,Aq,Ar,Aiv,W9] [1,Alo,Ao8,Aqg,Al8,AlL,Al5,Al5,AlM,Aos,Als,Alt,Alp,Alu],_lc [AfX,Bi,JA,Ao,Agb,Ap,AA,Gs,AiK,DV,Nu,AK,QG,I0,AL,AdK] [3,AlZ,Al0,Apc,Apc,AlV,Amj,AxP,-0x104e6afe7239bb3f00,AlU,AlW,AxQ,Aql,AxR,Aqm,0xe8e41e0b8a38c8000],_lc [AfX,Bi,JA,Av,Ao,Agb,Ap,AA,Gs,Ae,AiK,DV,Nu,QG,AL,TC] [3,AlZ,Al0,0x1f74800804f57242880,AxS,AxS,AlV,Amj,AxP,AxR,-0x22922104d70b8f6d00,AlU,AlW,Aql,0x14f119e5f93003fa000,0x115ad1e859479b66000],_lc [AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Ae,AiK,DV,Nu,AN,I0,Jg,AL] [7,AxC,AxD,0x1721641e0f58315600,AxY,AxY,AxF,0x8b92832f79252e800,AxQ,-0x26b9a255ef290ba5a0,AxE,AxG,0x107b085b665b657c000,0x1e0269c623ffef2d280,0x1ec7c6aa0ed2363e00,AxZ],_lc [AfX,Bi,JA,An,Ap,AA,Gs,A0,AiK,DV,Nu,Ab,QG,A9,.le xv2 (.add xv3 YKt)] [1,Alo,Als,Ao8,Alp,Al8,Al5,AlM,AsG,Alt,Alu,-0x9f9f4af200d8cf180,Aml,AsE,Am5],_lc [AfX,Bi,JA,IN,AP,Ao,Agb,AA,Gs,Ai,AM,Ae,Ag0,AiK,Aiv,W9] [1,Alo,Als,Alt,Ax3,Aqt,Aqt,Al8,AlL,Ax4,0xe6a0f388b694910,Ax5,Ax6,AsG,Alp,Alu],_lc [AfX,Bi,JA,IN,AP,Ao,Agb,Ap,AA,Gs,Ai,AM,Ae,Ag0,.le (.mul (4) (.add (.sub xv3 xv4) YKt)) (.mul (-2) (.k 512)),.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) YKt)))) YKx] [1,Alo,Als,Alt,Ax3,Aqt,Aqt,Alp,Al8,AlL,Ax4,0xe6a0f388b694910,Ax5,Ax6,AsG,Alu]]
theorem AFX:ucx.ucv 15 AFW=true:=by decide +kernel
@[reducible] def AF4:List FQ.C:=[_lc [AfX,Bi,JA,IN,Az,Av,Ag,Ap,CG,AB,Gs,Ad,AfY,AfZ,Nu,Af0] [1,Alo,Als,Alt,0x2b9dc8fed5db9e8800,0x4b2228f94554117d80,Al1,Alp,Al1,0x2b4aae2da7028e400,0x1b103c7b9f7036e00,Asr,Ao9,AlX,Alu,Amh],_lc [Af3,Bi,Aah,WG,Az,Av,Ag,Ap,CG,Gs,AfY,Af4,Nr,QG,Af0] [1,Ak1,Ak5,Ak3,ApS,Arw,Am0,Ak2,AmQ,AlJ,AnP,AlS,Ak4,AlT,AmS],_lc [Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,Af4,Nr,Af6] [1,Ak1,Ak5,Ak3,Am0,Avs,Ak2,ArF,ArH,Alh,AlT,Avt,ArJ,AlS,Ak4,Avo],_lc [Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,Af4,Nr,Af7] [1,Ak1,Ak5,Ak3,Am0,Avs,Ak2,ArG,ArH,Alh,AlT,Avt,0xff95d0beb9ab0b5f6accea4b13f00,AlS,Ak4,Avp],_lc [Af3,Bi,Aah,WG,Az,Ag,Ap,CG,AB,AQ,Ay,Ad,Af4,Nr,Af8,Af9] [1,Ak1,Ak5,Ak3,ArA,Avk,Ak2,Ao0,Alh,Avl,Avm,Avn,AlS,Ak4,ArB,ArC],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,CG,AB,Ay,Ad,Af4,Nr,Af8,Af9] [1,Ak1,Ak5,Ak3,0x1674093317e5dd700763203168480,Avk,Avl,Ak2,Ao0,Alh,Avm,Avn,AlS,Ak4,ArB,ArC],_lc [Af3,Bi,Aah,Aga,Ao,Agb,Ap,AA,AB,Agc,Be,Ae,Agd,GC,Nr,Age,Agf] [43,ArW,ArX,AvY,ApY,ApY,ArY,AvZ,ArZ,Ar0,Av0,Av1,Av2,Ar1,Ar2,Av3,Av4],_lc [AfX,Bi,JA,IN,Ag,Ap,CG,AA,AQ,Gs,AfY,Agp,AfZ,Nu,Agq,QG] [185,0x11128b144514cd6f79a5,0x1f5c523772f15d5faac,0xd65656292c2fb84f7c,0x147fe0912cc7b6662c80,0x8654d3d20cce8f11a44,0xd346155036384d5a880,0x504def6d18c324e300,0x1bb58263baf18140b200,0xddac131dd78c0a05900,0x162705b3dc2e07013d00,0x10239367e7b285e8b180,-0xaac590e0695c3a19f00,0x166378a302226d2d9b6,0x963d36fa76336a3500,0x153d93d63489cf10d100],_lc [AfX,Bi,JA,IN,AP,Ap,CG,AA,AQ,Ad,AfY,Agp,AfZ,Nu,Agq,Agr] [291,0x1adabf1794caed598d87,0x3154550b1c95f3bd3a4,0x151258e72946133e794,0x5ab909188b7b39b4240,0xd34cb234433189dd7ac,0x1cc02171fe3ec57e9f00,0x43c7632b01ff1f0540,Axo,Axo,0x1e517d4216574e224780,0x22826e25d2384f342cc0,-0x131349af9ab8716d1a80,0x23377308b5dd96fa3f2,0x7273692fe67495e80,0x11fb4ed6433810e2440],_lc [AfX,Bi,JA,IN,Az,Av,Ap,CG,AB,AQ,Ad,AfY,AfZ,Nu,Af8,Af9] [1,Alo,Als,Alt,Aqi,Aqg,Alp,Aqi,AlL,0x1100525c588bae3a00,Al5,AlM,AlX,Alu,AnU,AnU],_lc [AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,Agu,CI] [1,Alo,Als,Alt,0x7ec207e6acd3ea600,Axz,Al5,Alp,AlL,Al5,Apa,AlX,Alu,Amh,Al1],_lc [AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af6] [1,Alo,Als,Alt,Aqj,Al1,Alp,Ast,Aqk,AlL,Aml,Aot,Asu,AlX,Alu,Asv],_lc [AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af7] [1,Alo,Als,Alt,Aqj,Al1,Alp,0x213b43ce59cbe6800,Aqk,AlL,Aml,Aot,Axs,AlX,Alu,0xd4ae7ec23eb2900],_lc [Af3,Bi,Aah,WG,Av,Ag,Ap,CG,AA,AO,Gs,Ae,Agp,Af4,Nr,Agz] [1,Ak1,Ak5,Ak3,Au9,Ava,Ak2,Avb,Ala,Ank,Alh,Avc,Avd,Ave,Ak4,AlJ],_lc [Af3,Bi,Aah,WG,AP,Av,Ag,Ap,CG,AQ,Gs,Agp,Af4,Nr,Agq,QG] [1,Ak1,Ak5,Ak3,0xb405050fb02e2e78615c5afe3ec00,0x196850a61542523b16a8c5c2b40100,0x481288c7ca02c060106bfddf5ced00,Ak2,0x17bf59c84c8d6fb4353ca4659ac500,AlJ,AmQ,0x1bc6485d9701e117dcd5ebda6af300,AoU,Ak4,Ala,Avf],_lc [Af3,Bi,Aah,WG,Az,Ax,Ap,Agc,Be,Ae,Ad,Ags,AgA,AgB,Nr,AgC] [1,Ak1,Ak5,Ak3,0xda44833529da681948a6edbb468a0,0x487cc67f3c2ff901c8c70636a33c0,Ak2,AmR,Anl,0x1945191c00011451554839fd00ba40,0x38610c2a125e33732a61e86362840,0x62ac31ae69cad59b5b10eac69e520,0x1938362088ac6c8016631c4b8aece0,AlS,Ak4,AmC],_lc [Af3,Bi,Aah,WG,Az,Av,Ag,Ap,AQ,Gs,Ags,AgD,AgB,Nr,AgE,QG] [1,Ak1,Ak5,Ak3,Avg,Avh,Anm,Ak2,AlJ,AmQ,Arv,AmQ,AoU,Ak4,Ala,Avf],_lc [Af3,Bi,Aah,WG,Ag,Ap,CG,AA,AQ,Ae,Ad,Agp,Af4,Nr,AgF,Agr] [7,Aoj,AoV,AoW,0x9a536088205d0b2d4703c3b8fbe5e8,AoX,0x59e22b98989823ec25e56e3784efa8,0x12ccb88fb433b89dec1bc6a4bdc78,0x165225a1b411fd084b83b7b9991570,0x50b6749f730ce43a6873ab6e227798,0x2dced9e22eec89cd926f8cd0c00b40,0x7032b800b97713f4614db455bae350,-0x299d0badba2573890ce285bf09cff0,AoY,0xc86c688ca0e28f1bf6cb5ea36e98,0x21d3d4193e388545196df1d53b1c0],_lc [Af3,Bi,Aah,WG,AP,Av,Ag,Ap,CG,AB,Ad,Af4,Nr,AgF,AgG] [1,Ak1,Ak5,Ak3,0xdef9a09d75083d4a07bf553196000,0x67e152a8873d0fe775743e9464000,Arw,Ak2,ApR,Alh,AlJ,Avi,Ak4,0x44ba927c6e29b14f709e5d1ef200,AoZ],_lc [Af3,Bi,Aah,WG,AP,An,Ag,Ap,CG,AA,AB,Ad,Af4,Nr,AgH,AgG] [1,Ak1,Ak5,Ak3,0xe458340f2da37f243c8bb47800e80,0x1416117b96264e934135fa19b15600,0x22956c61d56319fa02f761be386200,Ak2,Avj,AmS,Alh,AlJ,-0x8a55b187558c67e80bdd86f8e1880,Ak4,Arx,ApR]]
theorem AF5:ucx.ucv 16 AF4=true:=by decide +kernel
@[reducible] def AF6:List FQ.C:=[_lc [Af3,Bi,Aah,WG,Az,Av,Ag,Ax,Ap,Gs,Ags,AgB,Nr,QG,AgI,CI] [1,Ak1,Ak5,Ak3,Ary,0x2105a461c8ee08312b1c16bdde4600,Arz,AlJ,Ak2,AlJ,AnP,AlS,Ak4,AlT,AmS,AmQ],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ags,AgA,AgB,Nr,QG,Agf,AgJ] [1,Ak1,Ak5,Ak3,ApT,Am0,Anl,Ak2,AlJ,ArD,0xa786c50f4c85a031a28202fb6de00,AlS,Ak4,AlT,Amq,AmS],_lc [Af3,Bi,Aah,WG,Az,Ag,Ap,CG,AQ,Gs,AfY,Af5,Af4,Nr,QG,Af6] [1,Ak1,Ak5,Ak3,ArE,Am0,Ak2,ArF,AlJ,AlJ,ArD,0x6717dbbaa53e89f728ed8bae6b000,AlS,Ak4,AlT,Avo],_lc [Af3,Bi,Aah,WG,Ag,Ax,Ap,CG,AQ,Gs,AfY,Af5,Af4,Nr,QG,Af7] [1,Ak1,Ak5,Ak3,Am0,ArE,Ak2,ArG,ArH,AlJ,ArD,0x920c77486a1898c8cf5085e1c2400,AlS,Ak4,AlT,Avp],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgK,AgL,CI] [5,Ann,Ano,Anp,0xaa083d112b347aa887f273b5e4080,0x4640090fd9ef483c32c733d94c0600,0x6d2db6085454e5aa3190e697d31800,Anq,Amq,ApU,0x2fc12820d8189b96cad3f03ff50200,Anr,Ans,0x15d5f134ddaa94553d1cfaeb2a380,0xa61837575f8f6c7ffad40bb57380,0x2f6e166c895b705cd2629eee05ac00],_lc [Af3,Bi,Aah,WG,Av,Ag,Ax,Ap,AB,Ay,Ad,AgB,Nr,AgK,Agu,CI] [1,Ak1,Ak5,Ak3,0x49fff7106a85226b9bd9e6089dc80,Avq,0x1239c10dab974c68e04883a37a62c0,Ak2,Alh,0x197df4eca309299e66e13dfa684080,0x14ccd7a0e66d779682a32de6d47c40,AlS,Ak4,ArB,ArC,Ao0],_lc [Af3,Bi,Aah,WG,Ag,Ax,Ap,AQ,Gs,Ad,Ags,AgA,AgB,Nr,AgK,AgM] [1,Ak1,Ak5,Ak3,Arz,0x3d362a76d21d21eac04d0aef8f880,Ak2,Avr,Alh,AlT,0x400a2dddb647d34253511dda06600,ArI,AlS,Ak4,Arx,Arx],_lc [Af3,Bi,Aah,WG,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,Agf,AgK,AgN,CI] [245,0x31278e6261112b3168e6b2b056f2c71,0x1154a70ef61705d565a65b5d6cab13c,0x185c214d3b43b97f4d4a16ed81a2780,0x106c44f8d3a2de6a677d176860fb9800,0x128becc98de64635f4deec16fac3da00,0x22162846a99c460cb1d5da3f314dc3a,0x127fd7fdce06e8e1c9e820409c53500,0x7b544a9c082e108becb62c596780c00,0x6690cb5f6a9c476bef9fbdfefdf1600,-0x5951cf7083f852d2c60fa966db53b80,0x4ed10b48b9421477b65c3d328a63ee,0xd56f64e86a1b79a1b2bbcb2f198600,0x29e1b143d321680c68a080bedb7800,0x976b0aba22b3daa3041ce5282d280,0x80ddd2a94e8e2c74f328ee9a05c0000],_lc [Af3,Bi,Aah,WG,AP,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgK,AgO,CI] [35,0x705a6a0570273e27cb33e1930fe1c7,0x279ceb8fe95931e7c3c5631eaf3de4,0x37ae02f9ac08836c1e60346803bc80,0x375f5084bfc1171a407b96862e7880,0x246957db2bdcd68fb609e61584f5400,0x2bb5e849c2cfe41455cfb7993e48a00,0x4de980a183ae56f871e8ce474c1f76,0x2a48c91f8dc6a6965fc96e4a89e300,0x119e53cd25bd7013fd3e989f0ec9400,0xf372daa22069d1c98e9f9b5877e400,-0xcc28b59376c9e1e1c4b6157d630880,0xb426f53882e02ec87c408be13c522,Avu,0x7c92298187ab915ffc1f08c816a0,0x10b212759a02c0c27c2b783ef469600],_lc [Af3,Bi,Aah,WG,Av,Ag,Ap,Gs,Ad,Ags,AgB,Nr,QG,Agf,AgP] [1,Ak1,Ak5,Ak3,Arz,Am0,Ak2,Amq,Anl,ApR,AlS,Ak4,Avv,Amq,AmS],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgL,CI] [25,ArK,ArL,ArM,0xe68cdae2e68a5b893b073adf8e4980,0x128a9524b1781f657e51b8ff2929200,0x28f124431f9fd61fd2965678ef29000,ArN,Avw,Avx,0x1255ca3a862a57cc70eec248bb29600,Avy,ArO,0x4181d39e98ffbcffb756f0c17ea80,0x5f9373b50931fa92789c397f08880,0x183454a6a22bded9a201457b6de9d00],_lc [Af3,Bi,Aah,WG,Az,Av,Ap,CG,Gs,Ae,AfY,Af4,Nr,QG,Af0] [1,Ak1,Ak5,Ak3,0x392f3be187a8b08718b3c37abf5a00,Arw,Ak2,AmQ,AlJ,Am0,AnP,AlS,Ak4,AlT,AmS],_lc [Af3,Bi,Aah,WG,Ag,Ax,Ap,AB,AQ,Ad,AgB,Nr,AgQ,AK,Agu,CI] [1,Ak1,Ak5,Ak3,Avq,0x1ad1d46f32aa6bd329fafb081fb160,Ak2,Alh,Avz,AlJ,AlS,Ak4,AvA,AvB,AvC,AvD],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ags,AgA,AgB,Nr,QG,AgQ,AgM] [11,0x234f9da9f00c555cf6b888b930e08f,0xc7325765f47eb1cf4629b7eac1ac4,0x117fd50ca3c8294ddda9350abf5880,Ank,0x132dd04098fdc26a9afd311c52a7e00,ArP,0x187c96242212389739be3233aa35c6,ArP,0x6739b2b49a344a7685c82bbb0bd300,0x610d75dab58fdfe1ad87a07f32bb00,-0x402a0d2e58889772d76c6d27684480,0x389e87956af600131fbc83bbd1212,0x4b4e6d8156b4aec78ae58508682900,Alh,ApV],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgN,CI] [365,AvE,AvF,AvG,AvH,AvI,AvJ,AvK,AvL,AvM,AvN,AvO,AvP,ArQ,AvQ,AvR],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgQ,AgO,CI] [65,ArR,ArS,ArT,0x61a819a44d87bdb0a04504d0b85b80,0x439f10e02ce3455408edcfded259c00,0x5a059ffe9b0afc0e5d326d589859a00,ArU,AvS,0x20b8527cfcf21949b1bd64951b75c00,0x1c41e71763c323c765203d75b27cc00,AvT,ArV,Avu,0x17e4dced424c7ea49e270e5fc2220,0x2d02cfff4d857e072e9936ac4c2cd00],_lc [Af3,Bi,Aah,WG,Az,Av,Ag,Ap,Ay,AgR,Ad,AgB,Nr,AgS,A6,AgT] [1,Ak1,Ak5,Ak3,0x186c5203f3dfc072cf9b1f68a22d20,0x438796841eb7c6b832ad72b05ad540,0x14dd5e6269f7589338ea3a93b1e940,Ak2,0x4c9e1224a7b738ec6263ee148b7f80,Aok,Ame,Avi,Ak4,0x37d797051981e0108b80aba924a0,0x140f7a378de19af184b511ff6b50a0,AoZ],_lc [Af3,Bi,Aah,WG,Az,Ag,Ap,Gs,Bd,AfY,Af4,Nr,.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YJO)) YKt) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) YKt)) (.mul (10) (.add (.sub (.sub (.mul (7) YKt) (.mul (12) YJO)) (.mul (4) xv4)) xk3))) (.mul (2) xv8),Bq,AE,.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YJO)) YKt) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) YKt)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))] [5,Ann,Ano,Anp,0x2596081c0c3eccf771969aecec5800,0x4ab983ee9e70a9c75ec6d893fa7200,Anq,Amq,0x16d1f2a35093d7df606494eb465a00,0x51c2cdf113efe7521937a0fdef6a00,Anr,Ans,0xa05e0077abb69db95c1c2e9d8a00,0x56ce4fae7dcdfdf25592aef26afc00,0x8c80121fb3de9078658e67b2980c00,0x163194a2d8e82141a70878bca8d00],_lc [Af3,Bi,Aah,WG,An,Ag,Ap,AB,Ad,AgB,Nr,AgQ,A6,A9,AE,Agu] [1,Ak1,Ak5,Ak3,AvB,Aol,Ak2,Alh,AlJ,AlS,Ak4,AvA,AvD,Avz,0x22ca8b3d8e79b64adf24e5e9db8980,AvC],_lc [Af3,Bi,Aah,WG,Az,Ag,Ap,AB,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgM] [5,Ann,Ano,Anp,0xd417c00bfbf4a92b2588b35d7ecc0,AvU,Anq,Amq,ApU,AvV,Anr,Ans,0x10498c0c27708c04d35adcbc00040,0x3391a81432531dca5b157db44d6980,0x6723502864a63b94b62afb689ad300,0xfede89e2c32ff18696f5eea816c0],_lc [Af3,Bi,Aah,WG,Az,Ag,Ap,AB,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgN] [365,AvE,AvF,AvG,AvH,AvI,AvK,AvL,AvM,AvN,AvO,AvP,ArQ,AvR,AvJ,AvQ],_lc [Af3,Bi,Aah,WG,Az,Ag,Ap,Gs,Ad,Ags,AgB,Nr,AgQ,A6,AE,AgO] [65,ArR,ArS,ArT,ArP,0x46e4b2b97961e175011a59edbb7f200,ArU,AvS,0x1bcfdfb70a342f183d7a957ebdbdb00,0x1f8788f0b041bfe85d4cc7849ba2200,AvT,ArV,0x7a6c54eda43a43d5809a15df1f100,0x2a1dd4840001cc878e230b50568bc00,0x59241bcdf2c183409088e5b70acf900,0x18b30ca4b796fbb88c78e9771ef80],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgW,AgL,CI] [5,Ann,Ano,Anp,0x20cdcccac3d486511a909612352160,0x3f6d2daf54a9f9e18fae256fced480,0x8f4bfeeaeeaf6d6f610e2ea7450f80,Anq,Amq,ApU,0x369403815d5de9f16decfea9723380,Anr,Ans,0x106074e7a63fef3fedd5bc305faa0,0xfd6ffc2ad639bdd4ef47f7621c60,0x518c5f4f23b5f82201dfe6fd77a380],_lc [Af3,Bi,Aah,WG,Az,Ax,Ap,AB,Ae,Ad,Ags,AgB,Nr,AgW,Agu,CI] [5,Ann,Ano,Anp,0x54ae35517a108936a0ac73e68b5580,0x7b7f3f3795f2ea9abe5c8f539ad800,Anq,Amq,AvU,ApU,AvV,Anr,Ans,0xb18ca516c7410a0d3843c5e54680,0x151eaa58e72f7a7c6945ff482d080,0x3dbf9f9bcaf9754d5f2e47a9cd6c00],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,Gs,Ad,Ags,AgA,AgB,Nr,AgW,AgM] [5,Ann,Ano,Anp,0x101bba5529d1c58e9e651dd340b80,0x90f98cfe785ff203918e0c6d467800,Amq,Anq,Amq,0x223aebf4f8ddc3cf1096df60e98700,0x9f1d9e00ed3568b970a26b0198b00,0x56950989c0c785de935f804f7bdd00,Anr,Ans,0x9aa3c997f7ddcef2bd645185a080,Avr],_lc [Af3,Bi,Aah,WG,Az,Ag,Ap,AB,AQ,Ad,Ags,AgB,Nr,AgW,AgN,CI] [275,0x372c665987134561418055a15c5edf7,0x1373ea88f4e05f5d3dda12f5ece9d24,0x1b57bce3bfe8c089aa5862e0cafa480,0x1a18ec2179809ad0cf1e5212011a1a00,0x127fd7fdce06e8e1c9e820409c535000,0x2642aa98753c786c4a392e70b9f4056,0x14c3be31c7e868a9d82e5872516d300,0x194b8a99bbab6839f4bac8d5bba0f000,0x8a6e494bdf62b9c1a134f84f742d400,0x7299c92759bbb1bdd1efafe1f4e4600,-0x6441b4986a556ca370996a8d92eb080,0x5877b3d97720601de1968dd576c3c2,ArQ,0xbe13fd2020ab4e5fb375f98995480,0xca5c54cddd5b41cfa5d646addd07800],_lc [Af3,Bi,Aah,WG,Az,Ag,Ax,Ap,AB,Ad,Ags,AgB,Nr,AgW,AgO,CI] [25,ArK,ArL,ArM,0xa923247e371a9a597f25b92a278c0,0x1a021a2ed63006f8efbded7d15d3c00,0x2697c3c15edbe9505b7cecca2063800,ArN,Avw,Avx,0xade453061727038ff828dcace7ec00,Avy,ArO,0x420b48c391dc106256382d7bbc8c0,0x7eb7fe156b1cdeea77a3fbb10e30,0x134be1e0af6df4a82dbe76651031c00],_lc [Af3,Bi,Aah,WG,Av,Ag,CG,AgX,AO,Gs,Ae,Agp,Af4,Wk,Nz,Agz] [1,Ak1,Ak5,Ak3,Au9,Ava,Avb,Ala,Ank,Alh,Avc,Avd,Ave,Ak2,Ak4,ApW],_lc [Af3,Bi,Aah,WG,Az,Av,Ag,AQ,AO,Ags,AgD,AgB,Wk,Nz,AgE,QG] [1,Ak1,Ak5,Ak3,Avg,Avh,Anm,AlJ,AlJ,Arv,AmQ,AoU,Ak2,Ak4,Ala,ArJ],_lc [Af3,Bi,Aah,WG,Ag,Ax,CG,AA,AQ,Ad,AfY,Agp,Af4,Wk,Nz,Agr] [1,Ak1,Ak5,Ak3,0x88623aaeea9abbd9a37a40c968380,0x3cacb551d940ce88216bce3551a40,0x4e64cf15eda78e3e9c74a2374c080,AmR,0x2c0785d7b692b596e42573a7d3080,0x68b43b298fd3841f059141dd24ac0,0xc86c688ca0e28f1bf6cb5ea36e980,0x668e6695ac6236948a0c4ef42d1c0,-0x4d38b5ee3faf16bb5521526611200,Ak2,Ak4,AmC],_lc [Af3,Bi,Aah,WG,Ag,AA,Gs,Bd,Ae,Ad,Agp,Af5,Af4,Wk,Nz,AgF] [13,0x29bb2eb1900e936dddc2d020ae20a9,0xeb6a0a32ac95baddb002c2157085c,0x14ae58e0647830d0630dca52850b80,0xfb5faa49ae3ef297714410e85d6600,0x779e9d3e2f1f86ad6ffa388bd800,0xfb4a2796f2c8704a73c3047924d00,0x28c1a93bba07848edb37ecfa117a00,0x102c95083b247b432376b7f5534cc00,0x1bdd1ad6899bb64415812e1e782800,0x9425b46d6f69fdf4460d0d9c5a400,0x1137552048d4715ac41f3be9bd1d600,-0x38d280a3b3cdb3e0a82518cd3a3d80,0x1cf054593f89e5c9fe6c69dff7b3ea,0x42e9e60dacf42ea23cc784699a0fe,0x35599e69233137ecee80ca7b90200],_lc [Af3,Bi,Aah,WG,Av,Ag,Ap,CG,AgX,AQ,AgY,Ae,Ad,Agp,.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) YJO)),Nz] [1,Ak1,Ak5,Ak3,0x11675676f7ae1745065b548a897260,0x2475150932f295dda12a14acc0b780,Ak2,0x864ec2f20b17f68464443f84115a0,Aom,0x36c4acbb27c9394b4dbe3234a8d80,Aok,0xae61b70b7b24c2ecdd1f5d5ab4e60,0x85b2f0f60e4d1aec8914112632c40,0x90c72f42ffe050877e6c5fb3c8380,0x39e43cbb40b35cdcfd74c8355d100,Ak4]]
theorem AF7:ucx.ucv 16 AF6=true:=by decide +kernel
@[reducible] def AF8:List FQ.C:=[_lc [Af3,Bi,Aah,AP,Av,Ag,Ao,Agb,Ap,AB,Agc,Be,Agd,GC,Nr,Age,Agf] [1,Ak1,Ak5,0x1686ec596515b9fe8e8fc0f6f7a000,0x1a817044e9d55f20f4ffd79e0d2000,0x2732678af6d3c71f4e3a511ba60400,Av5,Av5,Ak2,Alh,Ala,Amg,0x6c1266c9ce86f95045f37b046cf00,Ak3,Ak4,0x1a622274d6f0b6512caa060ac31a00,0xae8df5d49cff8c57317c0edda8400],_lc [Af3,Bi,Aah,AP,An,Ag,Ao,Agb,Ap,AA,Gs,GC,Nr,QG,Gp,Age,AgQ] [1,Ak1,Ak5,Av6,Av7,Av8,ApZ,ApZ,Ak2,Av9,AlJ,Ak3,Ak4,AlT,Awa,AnQ,Awb],_lc [Af3,Bi,Aah,Aga,Ao,Agb,Ap,AA,AB,Be,Ae,Agd,GC,Nr,Age,Agf,AgW] [77,0xf72d4fa59056558abf0bbd105623e9,0x5726063c9af76dcaaeb24076b4bb5c,0x434fd283544d212527b79b8ef9d380,Awc,Awc,0xab681afcee7f8c2294335f69a7786a,0x1a1748f003ddb48e1e746c77194200,0x5d0687456b1b6e7e05ee590a628d00,0x19d72593486b2cea1e178a82e27c800,0x6aac8c5f60617c6762771c067d7b800,0x25352807fbc9d017bbb4faf964485c0,0x7a7ed3587a7921210fa0734b3b6b80,0x18c55b515ecba0085de279a22b7e7e,0xa5a5694c69a52b0cbf1bd0b1a316100,0x1e9bd70076be26a632d3ae221166280,Ar0],_lc [Af3,Bi,Aah,AP,Ap,AA,Bd,AM,Ae,Ag2,Ag3,GC,Nr,F4,Agr,Ag1] [1,Ak1,Ak5,Awd,Ak2,Awe,Awf,Awg,Awh,Awi,Awj,Ak3,Ak4,Awk,Awl,Awm],_lc [Af3,Bi,Aah,Ao,Agb,Ap,AA,Agc,Ae,AgD,Agd,GC,Nr,AK,AgE,AN,Gp] [17,0x369250c0d0130f8fabd75eefa8a0dd,0x133d96fcc1cc3ccfa83b4d66ace38c,Awn,Awn,0x25d7d0c37a79402f87c8d93892b032,0xc8c7f5980fea8df97ee73f449abf0,0x92e6b81f7441a9e2778d1d0590,0x448e84aadf040ea5aa37d375b2fd30,0x5b50f8f8c446a3981fb9cc7ee9c10,-0xc22fa4f138b4438a6843c6bab8130,0x1b0b6087e5d83fd56dd6f4e2107180,0x5780a2fe30f08bc076dd85c52bed6,0x1e4e7142486ebac78739e397757bb50,0x12418ee90d43131919ea10bc38480,0x1066e66561ea43288d484b091a90b00,0x1426348e4151b2f5b1ec7ecb5fa3cc0],_lc [Af3,Bi,Aah,AP,Ap,AA,AM,Ae,Ag0,Agd,GC,Nr,AgC,AW,BD,Ag1] [1,Ak1,Ak5,Ap0,Ak2,AmR,Ap1,Ame,Ap2,Awo,Ak3,Ak4,AmC,Awp,Aoo,Ap3],_lc [Af3,Bi,Aah,AP,Ap,AA,Ai,AM,Ae,Agd,GC,Nr,AgC,AW,BD,Gp] [1,Ak1,Ak5,Ap0,Ak2,AmR,Ap2,Ap1,Aop,Aoo,Ak3,Ak4,AmC,Awq,Aoo,Ary],_lc [Af3,Bi,Aah,Ag,Ao,Agb,Ap,AA,Gs,Be,Agd,GC,Nr,A6,Ag4,A9,At] [7,Aoj,AoV,Awr,Aoq,Aoq,AoX,ApT,Aws,Ap4,ApS,AoW,AoY,Ap4,Awt,Awu,Awv],_lc [Af3,Bi,Aah,Az,An,Ag,Ap,Agc,Gs,Be,Agd,GC,Nr,A6,Ag5,XX] [1,Ak1,Ak5,ApW,Aww,Ap5,Ak2,Ala,Alh,AmD,Awx,Ak3,Ak4,Awy,Awz,AwA],_lc [Af3,Bi,Aah,WG,Aga,Ao,Agb,AA,AB,Agc,Be,Ae,Agd,Wk,Nz,Age,Agf] [43,ArW,ArX,Ar1,AvY,ApY,ApY,AvZ,ArZ,Ar0,Av0,Av1,Av2,ArY,Ar2,Av3,Av4],_lc [Af3,Bi,Aah,WG,AP,An,Ag,A3,AB,Bd,Ag3,Wk,Nz,.le (.add (.sub YKt (.mul (2) YJO)) xk1) xv3,.le (.add xv4 (.mul (2) YJO)) (.mul (2) YKt),Aha] [1,Ak1,Ak5,Ak3,Avj,0xefc389c59f9366a5bda3930656000,Ap7,0x109ee3c2b39e24c1bae224f64ed400,Alh,Amg,Amg,Ak2,Ak4,ApS,Amg,AmS],_lc [Af3,Bi,Aah,WG,Aga,Ao,Agb,AA,Agc,Gs,Be,Ae,Agd,Wk,Nz,Age,Agf] [43,ArW,ArX,Ar1,0xfaa0de529dc61fbec1ae4709ae400,AwD,AwD,0xfdd4b7a1c73900cd158b50d518e00,0x12c4b856970f724c366717df466400,ArZ,0xc440c0494e910d4dd69433e75d0600,0x3d886fe7e1719cdcec37e1e88e96e00,0x1226e64c52fb851fedc9bdd009f5200,ArY,Ar2,0x47af2b14a7c8491072749c7f6892a00,0x1e4bb54abe2817b02c38e55f7394400],_lc [Af3,Bi,Aah,WG,AP,An,Ag,Ao,Agb,AA,Gs,Wk,Nz,QG,Gp,Age,AgQ] [1,Ak1,Ak5,Ak3,Av6,Av7,Av8,ApZ,ApZ,Av9,AlJ,Ak2,Ak4,AlT,Awa,AnQ,Awb],_lc [Af3,Bi,Aah,WG,AP,An,Ag,Ao,Agb,AA,Gs,Wk,Nz,QG,Gp,Age,AgW] [1,Ak1,Ak5,Ak3,0x50e9136953082a91bbd8b8fc10500,0x1fa38153a1aca0c0c49750459e9400,0x231b355bcd761eeb95c8d48aefbc00,Aon,Aon,0xb58729024c00af2f9eb3dc8c5c00,AlJ,Ak2,Ak4,AlT,0x1208e57625b37d6d84642e6b8a4000,0x35f0b79b8cb01c6127e5d0a80ae00,0xc5447397f3e325f59939d683d00],_lc [Af3,Bi,Aah,WG,AP,AA,Bd,AM,Ae,Ag2,Ag3,Wk,Nz,F4,Agr,Ag1] [1,Ak1,Ak5,Ak3,Awd,Awe,Awf,Awg,Awh,Awi,Awj,Ak2,Ak4,Awk,Awl,Awm],_lc [Af3,Bi,Aah,WG,AP,AA,AM,Ae,Ag0,Agd,Wk,Nz,AgC,AW,BD,Ag1] [1,Ak1,Ak5,Ak3,Ap0,AmR,Ap1,Ame,Ap2,Awo,Ak2,Ak4,AmC,Awp,Aoo,Ap3],_lc [Af3,Bi,Aah,WG,An,AM,Ae,Agd,Wk,Nz,AK,AgC,AW,BD,Ahb] [1,Ak1,Ak5,Ak3,0x9a3f0e2106de8bfa9720f812a4000,Ap8,ApR,AmQ,Ak2,Ak4,0x1b5c0aa624d4a876247ae38324a400,Ala,Arv,AmQ,Anl],_lc [Af3,Bi,Aah,WG,AP,AA,Ai,AM,Ae,Agd,Wk,Nz,AgC,AW,Gp,T2] [1,Ak1,Ak5,Ak3,Ap0,AmR,Ap2,Ap1,Aop,Aoo,Ak2,Ak4,AmC,Awq,Ary,Aoo],_lc [Af3,Bi,Aah,WG,Ag,Ao,Agb,AA,Gs,Be,Agd,Wk,Nz,A6,Ag4,A9,At] [7,Aoj,AoV,AoW,Awr,Aoq,Aoq,ApT,Aws,Ap4,ApS,AoX,AoY,Ap4,Awt,Awu,Awv],_lc [Af3,Bi,Aah,WG,Az,An,Ag,Agc,Gs,Be,Agd,Wk,Nz,A6,Ag5,XX] [1,Ak1,Ak5,Ak3,ApW,Aww,Ap5,Ala,Alh,AmD,Awx,Ak2,Ak4,Awy,Awz,AwA],_lc [Af3,Bi,Aah,WG,AP,At,Ao,Ahf,Ap,AA,AB,AgX,Ai,Ae,Ag2,.le (.mul (4) (.add (.sub xv3 xv4) YJO)) (.mul (-2) (.k 256)),.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) YJO)))) YKx] [59,Ao1,Ao2,Ao3,0xb232156b030ef00a1aa97f0691a400,Amf,AwF,AwF,Ao4,0x2d1c895ecd50adc14d5ea9a4096800,Ao5,Amf,AwG,0x4ac02ec8e16439b620dd6a38889a400,0x444771e61339f40554388e78f195600,0xed98fc6828d621f7a05377ebfa9a00,Ao6],_lc [Agk,Ao,Ahf,Aq,AA,AQ,Gs,Aa4,Ah,AhD,Sn,AhL,AhJ,OQ,QG,AI,AL] [1,AwX,AwX,Ak2,Ala,0x1ae2f2a24e05b6935a20a6d7868200,AlJ,Ak1,0x38d56ed23f0aa120ad5140b91c400,-0xac7384d2433f104bbbb890445ca00,Aor,Ak3,Ak4,Ak5,AlT,0x158ef03e981cb77849e108c62bdc00,0x191c472bbc0d618a54b61cd1bda000],_lc [Agk,AP,Ao,Ahf,Aq,AA,AQ,Aa4,AhD,Sn,AhL,AhJ,AK,OQ,F4,AN] [1,AwY,Amf,Amf,Ak2,Ala,ApQ,Ak1,AnO,Aor,Ak3,Ak4,Ap6,Ak5,Alh,Amd],_lc [Agk,AP,An,Aq,AA,AB,Be,Aa4,Ah,Sn,AhL,AhJ,A6,OQ,BE,Ev] [1,0x3085860ffc68733d75dd4dcef20a00,0x3085066bacb39dcea373571151c200,Ak2,Ala,Alh,Amg,Ak1,Ap7,Aor,Ak3,Ak4,Amg,Ak5,Amd,Alr],_lc [Agk,AP,An,Aq,AA,AQ,Gs,AhV,AhW,OQ,ZN,Sr,Yw,AK,QG,BT] [3,Asd,Ao7,Am1,AmE,Anm,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Ase,Aqc,Ao7],_lc [Agk,AP,Ag,Aq,AA,AQ,Gs,AhV,AhW,OQ,ZN,Sr,Yw,QG,Ez,AU] [3,Asd,Ase,Am1,AmE,Anm,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,Ao7,Aw3],_lc [Agk,AP,Ag,Aq,AA,AQ,AM,A1,AhV,AhW,OQ,ZN,Sr,Yw,AK,AhQ] [3,0x1f61524ca6dfa00e821ff4653dc600,Aw4,Am1,AmE,0x269f80d2d75f85756bc2c3fea07400,Ao7,Aw4,Am2,Am3,Am4,AnS,AnT,Ak1,0x824afa38782b7f387ddd12dad91000,Aop],_lc [Agk,AP,An,Ag,Aq,AA,Gs,AhV,AhW,OQ,ZN,Sr,Yw,QG,BE,Ev] [3,Asd,Aw3,Ase,Am1,AmE,Aqb,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,Anm,Ao7],_lc [Agk,GC,Gc,AP,Ao,Ahf,Aq,AA,Gs,Aa4,Sn,Ah2,NK,XO,AK,AN] [1,Ak5,Ak3,AwY,Amf,Amf,Ak2,Ala,Alh,Ak1,AnR,Ar3,Ak4,ApQ,Ap6,Ank],_lc [AfX,Bi,JA,IN,AP,An,Ag,Ap,CG,Gs,AgY,Ad,AfZ,Nu,AgH,AgG] [5,Ask,Asl,Asm,0xf5642dda2a42b49500,0xca57c8e4f65e239e80,0x119bfea994cb2cf9880,Asn,0x14ac1cd1649925b1e00,0xb29bdc97c433a0a00,0x7371d079bd5c2600,0x6bb418788d167e1400,-0x8abbc91e71ff9ef300,Aso,0x27063a2a1cf136300,0x1325de8bbf77b994000],_lc [AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,AgI,CI] [1,Alo,Als,Alt,0x1144cb90740e977a00,Asp,Asq,Alp,AlL,Al5,Ao9,AlX,Alu,Amh,Al1],_lc [AfX,Bi,JA,IN,Ag,Ax,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,Agf,AgJ] [1,Alo,Als,Alt,Al1,0x5a3d109b536a11140,Alp,0x2e68347da4a56ec0,AlL,Aml,Aot,Ass,AlX,Alu,Axq,Amh]]
theorem AF9:ucx.ucv 16 AF8=true:=by decide +kernel
@[reducible] def AGa:List FQ.C:=[_lc [AfX,Bi,JA,IN,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af6] [1,Alo,Als,Alt,Al1,Aqj,Alp,Ast,Axr,AlL,Aml,Aot,Asu,AlX,Alu,Asv],_lc [AfX,Bi,JA,IN,Ag,Ax,Ap,CG,AQ,Gs,Ad,AfY,Af5,AfZ,Nu,Af7] [1,Alo,Als,Alt,Al1,Aqj,Alp,0x213b43ce59cbe6800,Axr,AlL,Aml,Aot,Axs,AlX,Alu,0xd4ae7ec23eb2900],_lc [AfX,Bi,JA,IN,AP,An,Ag,Ax,Ap,CG,AgY,Ad,AfZ,Nu,AgF,AgG] [3,AlZ,Al0,AlU,Axt,0x18a2c411b8686a1b40,Axu,Axv,AlV,Axw,Aqh,Asi,Axx,AlW,Asj,Axy],_lc [AfX,Bi,JA,IN,Az,Av,Ax,Ap,AB,Ad,Ags,Agt,Nu,AgL,CI] [1,Alo,Als,Alt,0x2d4eccc68fd2a1f600,Asp,Asq,Alp,AlL,Al5,Ao9,AlX,Alu,Amh,Al1],_lc [AfX,Bi,JA,IN,Av,Ax,Ap,CG,AB,AQ,Ad,AfY,AfZ,Nu,Af8,Af9] [1,Alo,Als,Alt,Aqg,Aqi,Alp,Aqi,AlL,0x48a18eef6df37ca00,Al5,AlM,AlX,Alu,AnU,AnU],_lc [AfX,Bi,JA,IN,Ax,Ap,Gs,Ad,Ags,Agt,Nu,QG,AgK,Bo,AgM] [1,Alo,Als,Alt,0x227386214a3eeb22c0,Alp,0x117333c4f1b33ce8c0,0x5c83b4e17aeac8940,Apa,AlX,Alu,AxA,AnU,0xb15da74331b8d10c0,AnU],_lc [AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,Agt,Nu,QG,AgK,AgN,CI] [13,Asw,Asx,Asy,0x178f8492ccaa0febc00,Asz,0x1eb7b98af9b0d8f4bc0,0xc9ed2e2582c12af1c0,0x641775d1f737afd840,AxB,AsA,AsB,0x90c34f7bf983eac7c0,Amh,Al8,0x448a3bd999348b6800],_lc [AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,Ad,AfY,AfZ,Nu,QG,Af6] [1,Alo,Als,Alt,0x14c50a60f81f701000,Al1,Alp,Ast,0x1f55f7c5f1d3cd86c0,0x1490c2204a1e5a84c0,0x2aaacf2bf438eed40,Apa,AlX,Alu,Asu,Asv],_lc [AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,Agt,Nu,QG,AgK,AgO,CI] [7,AxC,AxD,AxE,0xca8125317332849c00,AxF,0x110503a7a7be7960b40,0x7a266a629be6aa5d40,0x28799f22a5c6b7c0c0,0x1116367a62f4faddc00,-0x5a27be68f6c1babb00,AxG,0x5b5ea3b88d14741f40,Amh,AnU,AxH],_lc [AfX,Bi,JA,IN,Az,Ag,Ap,CG,AQ,Gs,AfY,AfZ,Nu,QG,Aha,Af7] [85,0x7d816634255aa7f5391,0xe68b027507cbc32dfc,0x627ab1f73dd0bc778c,0x7cbcfb39d81c57ccd20,0x1e5028ed5504fc90580,0x3db845a5b2db722ab34,0xec0825521b7863f600,0xb76d4ab263393931680,0x7b6bbe1521d8282da00,0xdf0b178ae4ec37fa380,-0x446be081f220bdb7100,0xa4960f0f32493071de,0x640f8e2aed740cba000,0x23b194a91f0e4d420,0x43a4790866e56e0a8],_lc [AfX,Bi,JA,IN,AP,An,Ag,Ax,Ap,AgR,Ad,Agt,Nu,AgS,D7,AgT] [3,AlZ,Al0,AlU,Axt,0xa8bd5bd847bc6ba900,Axu,Axv,AlV,Aqh,Asi,Axx,AlW,Asj,Axw,Axy],_lc [AfX,Bi,JA,IN,Ap,AQ,Gs,Bd,Ad,AfY,AfZ,Nu,QG,Aha,GX,.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YJO)) YKt) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) YKt))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg YKt) (.mul (12) YJO)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))] [13,Asw,Asx,Asy,Asz,0xae7c43e1367a8a8ac0,0x51fb4568b6a536fbc0,0x77f1e8bccc1bf3f600,0x281e81739129b5dd40,AxB,AsA,AsB,0x18d166bf2d67f6d1c0,Amh,0xbc7c249665507f5e00,Al8],_lc [AfX,Bi,JA,IN,Ap,AQ,Gs,Bd,Ae,AfY,AfZ,Nu,QG,Aha,GX,.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YJO)) YKt) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) YKt))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) YKt) (.mul (20) YJO)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))] [1145,0x69aa1e845f72e9a41a65,0xc218cc6bf0ea9bda7ac,0x52e92e4d54fbf90687c,0x33f66f57bd2b93e21144,0x420b8e00f720fc3b3300,0x21f491b2e98300025a40,0x2ea2d6bb7cf7f3685a80,0x1b21941b0f58553cc00,0xb0609d0e049e00d7f000,-0x399ad2a9a361364fc500,0x8a9128e9f8743505836,0xe49c779f7c18ac79840,0x5c9e22e4d991ed4100,0x4192c62d07f13668f280,0x33bc2f116fdaa14640],_lc [AfX,Bi,JA,IN,Az,Av,Ap,AQ,Gs,Ae,Ad,Ags,Agt,Nu,Agf,AgP] [1,Alo,Als,Alt,Al1,0x2ccc6058cd1ad2d580,Alp,0x5d2393e32db468000,AlL,Al1,Aml,AxN,AlX,Alu,Axq,Amh],_lc [AfX,Bi,JA,IN,Az,Av,Ap,AB,Ay,Ad,Ags,Agt,Nu,AgL,CI] [1,Alo,Als,Alt,AxO,0x5dd37f1d57d6c32580,Alp,AlL,Asr,0x2200a4b8b1175c7400,Ao9,AlX,Alu,Amh,Al1],_lc [AfX,Bi,JA,IN,Az,Av,Ap,AB,AQ,Ad,Ags,Agt,Nu,Agu,CI] [1,Alo,Als,Alt,AxH,Axz,Alp,AlL,Al5,Al5,Apa,AlX,Alu,Amh,Al1],_lc [AfX,Bi,JA,IN,Av,Ag,Ax,Ap,CG,AB,Ad,AfY,AfZ,Nu,Af8,Af9] [1,Alo,Als,Alt,0x15533304893b986a80,0x2450c777b6f9be500,0xebb45e4dd1c125500,Alp,0xa312cf5e63cda8b00,AlL,Al5,0x1f2212e27762b59e00,AlX,Alu,0x32b4032911ee5dc0,0x6ccedbe89d178e40],_lc [AfX,Bi,JA,IN,Az,Ag,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgM] [1,Alo,Als,Alt,0x8305cc8cf02a20540,0x48814e1f4f8e54000,Alp,Aqk,AlL,Aml,0x17bca3d58a67710d40,0x13d9a46d4cc16876c0,AlX,Alu,0x2b80c8792fbbcc00,0x740216987f4a2000],_lc [AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgN,CI] [5,Ask,Asl,Asm,0x5edec86cee389efa40,Asn,0x87a78937ce31552400,AsC,AxJ,AxK,0x374b6b92b78bf431c0,AxL,Aso,0x1fe6f969efcdfc00,0x7f9be5a7bf37f000,0x1de889d350d11c4000],_lc [AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgQ,AgO,CI] [13,Asw,Asx,Asy,0xe834f9b0d11d13f440,Asz,0x15ab84933a189a48400,0x3929dea9893d402a00,0xf4dac54df0bb9aa000,0x15208d994bf928fcc40,0xa9afc256bcdcd7a7c0,AsA,AsB,Amh,Amh,0x4ac558904a0ac6a000],_lc [AfX,Bi,JA,IN,Az,Av,Ap,AB,AQ,Ad,Ags,Agt,Nu,AgL,CI] [1,Alo,Als,Alt,AxO,Asp,Alp,AlL,Asq,Al5,Ao9,AlX,Alu,Amh,Al1],_lc [AfX,Bi,JA,IN,Az,Ag,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgM] [1,Alo,Als,Alt,0x69315584fbd29f340,Al1,Alp,Aqk,AlL,Aml,Aot,Ass,AlX,Alu,0x2fda761ee7b4fa00,0x6fa868f2c750f200],_lc [AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgN,CI] [19,0x1c0ddd9f3b8cbc21bb7,0x33887c0816d331a6e4,0x160354f501c53f35d4,0x16dbdab561dc88ddbc0,0xdcbd3553a0ce954d6c,0x20cf53512b5ec9d8c00,0x538bf6a903a84a1600,0x165dd47c0ae9c096000,0x1ee0cef3bdce9e5dbc0,0xd29e34acc79fd7e040,-0xf4b504d3c256fad700,0x24ca338df0226e3792,Amh,AsD,0x7663218f1fe6652800],_lc [AfX,Bi,JA,IN,Az,Ap,AQ,Gs,Ad,Ags,AgA,Agt,Nu,AgW,AgO,CI] [1,Alo,Als,Alt,0x1269cbe69fba9a7740,Alp,0x1ba11dbd9dc915c400,AlL,Aml,0x1a00ae4684e3e3ad40,AxA,AlX,Alu,0xff37cb4f7e6fe00,0xbf69d87b9ed3e80,Al1],_lc [AfX,Bi,JA,IN,AP,CG,AA,AgX,AQ,Gs,Ad,AfY,Agp,AfZ,Aiv,W9] [3,AlZ,Al0,AlU,0x42b43c9ef8808958a,0xcddd55268bd89e092,0x157b0776d70e966b6,0x26560c2fca93a214a,0x4e1897b2e008cd096c,Ami,Aql,0x4e020ad38eabab07c0,0xf4336156566c401dc,-0x18bcbcfc99b512a194,AlV,AlW],_lc [AfX,Bi,JA,IN,At,Ap,CG,AgX,Gs,Al,AgY,Ae,Ad,Agp,.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) YJO)),W9] [227,0x14f2c6545fd5b844fa47,0x267af790254111b50a4,0x106ff62cd80f1369094,0x91a31e191b19bb5e000,0xa4d4054b13dda053eac,0x1b047ee4a7be36c5b480,0xfc2ea545ceb93fcb80,0x2f08e4ea52a2246d200,0x17429d7529d2596bc00,0xa3bd0c6848e6ae980,0x2d2b59f9db37ea4d4180,0x112c772839f4736f5f00,0x12e67ba85bdb544fa000,0x843e41b078828d17500,0x1b78ab8c834f9ab8a72],_lc [AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Agc,Gs,Be,AiK,DV,Nu,Age,Agf,AgI] [2277,0xd2211e811824048006e1,0x181fd71dae797f9cb4bc,0x27ab47afab02da713c1e0,AxT,AxT,0x6755d67d847d570d2374,0x4ba72a4acefed21fe40,0x84cfa3fede2d19d180,0x271c6a9339f9ad355a00,0x6faf7aeb65a6cd73c000,0xa7dee332cf868270e070,0xa4e1608cd178c615b4c,0x1138f914eb6a392cdb3e,0x290c2b406310827e31340,0x1023446e2993246fd8dc0,0x2eb25e5c262b28e3420],_lc [AfX,Bi,JA,AP,An,Ag,A3,Ap,Agc,Gs,Be,AiK,DV,Nu,Age,Agf] [3,AlZ,Al0,0xd76f77124fbbcea000,0x988fd8f5782d497780,0xe75b1748f1424a8f80,0x9e932c2dfa9f7a9400,AlV,Amj,Ami,Aqn,0x30fe0433721ded7200,AlU,AlW,0x93155c4da033d0f000,0x3893765b902c3d1c00],_lc [AfX,Bi,JA,AP,Aga,Ao,Agb,Ap,Agc,Gs,Be,Ae,AiK,DV,Nu,Age,Agf] [9,Aqo,Aqp,0x199ecaa3c83f4689800,0x1613a4baf03ec1bd30,AxU,AxU,Aqq,AxV,AsF,Aou,0xec61bafa6b3f034800,0xaf9505485ce2461c68,Aqr,Aqs,0x2ca3f23cef55ce47da0,0x13239ea85bae5702ad0],_lc [AfX,Bi,JA,AP,Ao,Agb,Ap,Gs,AgR,Ae,AiK,DV,Nu,QG,Age,Agf,AgQ] [243,0x166cc4852d13058a1f17,0x29314eeee3164a37164,0x292a037173edb14100a0,AxW,AxW,0xb07230855fb29ab64ec,0x175fd3ced4df58727480,0x3866e54b293bf9dfc0,0x1ae10945d1a69514a180,0x157d494161e4e17c7280,0x11988edb6c5cd35e654,0x1d685d6b8ff319c90d2,0x187cf481f5df08cd9880,0x6554c7f6446a079ca800,0x283a10b31871a9862500,0x42cee1cd0b48a83460],_lc [AfX,Bi,JA,AP,Ao,Agb,Ap,AA,Gs,Be,Ae,AiK,DV,Nu,Age,Agf,AgW] [9,Aqo,Aqp,0x240ad2524f3ca80f988,AxX,AxX,Aqq,0x30532589e88081f50,AsF,Aou,0x3c5b7068aa475f50c0,0xd4ae0721a788ebd594,Aqr,Aqs,0x3a91d162189830d0930,0x10ca2326b79c193e490,0x41900ab4fe3313c58],_lc [AfX,Bi,JA,AP,Ap,AA,AM,Ae,Ag0,AiK,DV,Nu,AW,BD,AgC,PU] [1,Alo,Als,0x4485eef9b8344e3980,Alp,0x259a137e4440c380,0x5c8d35f2328f16a200,Apb,0x731d83647eeb2bcc80,0x22467b2e593bc259a0,Alt,Alu,0x39148c7692cd328b00,Ax0,0x1196baaa519cb1480,0x5aa30e93522b368280]]
theorem AGb:ucx.ucv 16 AGa=true:=by decide +kernel
@[reducible] def AGc:List FQ.C:=[_lc [AfX,Bi,JA,An,Ap,AM,Ae,AiK,DV,Nu,AK,AW,BD,AgC,I0,Ahb] [1,Alo,Als,0x44f6bd343301108400,Alp,0x655d5283ca8e447400,AxN,Al1,Alt,Alu,0x2c638d4660b7121e80,0x435cadcb1976e80000,Al1,Al8,Asr,0x96684df911030e00],_lc [AfX,Bi,JA,Ao,Agb,Ap,AA,Agc,Gs,Be,AiK,DV,Nu,A6,Ag4,A9,At] [93,0x895157ba8f45121e5f9,0xfc3dbd6af675873e5c,Ax2,Ax2,0x43875b42d8c5ef5be54,0x5dbc639c33673e6fa0,0x1628b276a5c30f0860,0x198f073f7e97b19ca00,0x48fc4994c54b9cdc000,0x4384bacf53448e73500,0x6bbf776be03ebc226c,0xb4139e07976528f50e,0x4799be6d5aef6beb7a0,0x69cd3160a89bea3b560,0x1a743bced3db2543cfa0,0x1e2660f47a1197c64000],_lc [AiO,Bi,DV,DN,AP,An,AhB,Aq,AA,Ai,AM,Aiv,Ah,Ais,.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) YJO)))) YKt,GH] [3,AlZ,Al0,AlU,0x521e213420133c2080,0x58a0aea4b1eae5d540,Ax0,AlV,0x216efba727372e940,0x42353297955bc1ab00,Ax7,0x5db672c6dc158bbc46,0xcad1658245dc032480,Aqh,AlW,0x6fe916c818c6a3ab80],_lc [AiO,Bi,DV,DN,Az,AhB,Ao,Ahf,Aq,AA,AB,Ai,Aiv,Ah,.le xk0 (.mul (4) (.add (.sub xv3 xv4) YJO)),EP,GH] [27,Ax9,Aya,Ayb,0x2964f5e4eb60b621080,0x1ad568793ec6543480,Ayc,Ayc,Ayd,0x21a59b0dbaeb3fc800,Aye,0x4e6896e03faa73e0c00,0x6e31e0d207fcb142676,0x1a7fe08709e039d1380,0x3bd5f263e127db1d00,Ayf,0x5bb0bcf1a4080564b80],_lc [AiO,Az,An,Ao,Ahf,Aq,AA,Gs,AM,A1,AiT,AhD,AF,AiY,Jn,Je,.le (.mul (15) (.k 512)) YKt] [3,Am7,0x578bcfdfe783ee7840,Ayl,Ayl,AlV,Amj,Ami,0x384ff60cda93b0c080,0x1c594632f1a65effc0,AlZ,-0x7d2a7ef37a7983e80,0x76ddfc2e7e4cb1eac0,AsJ,Al0,AlU,AlW],_lc [AiO,DV,An,Ao,Ahf,Aq,AA,Gs,AiT,AiY,Ajb,As,Gd,Ew,AN,AK,Ki] [3,Al0,Aqm,AlM,AlM,AlV,Amj,Ami,AlZ,AsJ,AsL,AlU,AlW,0x11eafd8b3de97bd8400,Aou,AsI,Am7],_lc [AiO,DV,Az,An,Ao,Ahf,Aq,AA,Gs,AiT,Ah,AiY,Ajb,As,Gd,AN,DQ] [3,Al0,0x7c092868056df00480,AxZ,AlM,AlM,AlV,Amj,Ami,AlZ,AsI,AsJ,AsL,AlU,AlW,Aou,0xa5fc9465b8cef68000]]
theorem AGd:ucx.ucv 16 AGc=true:=by decide +kernel
@[reducible] def AGo:List FQ.C:=[_lc [Agk,Gc,Az,Av,Ag,Aq,CH,AB,Be,Aa4,Agl,Agm,Sn,Agn,Ar,NB,Ago] [1,Ak3,0x1c4b21c682544a50342f55f7e5d000,0x355e83f7cee84b2e53eb2d0d98d800,0x4294bde88ab863c4f5196a35fa7000,Ak2,ArG,Alh,Amg,Ak1,0x7055aafd01544ed08f226eb771b00,0x9b4a468ac62e5da2358568eac8f00,0x31b8d2103eea6151f2515ccb35c317,AoU,Ak5,Ak4,Ala],_lc [Af3,Bi,Aah,An,Ao,Agb,Ap,AA,Gs,D5,Agd,GC,Nr,AK,QG,Gp,AgT,D3] [1,Ak1,Ak5,Aon,AvX,AvX,Ak2,Ala,AlJ,Aon,ApX,Ak3,Ak4,0x28e2b6bec11b468847c60653cc5400,AlT,AoZ,Aon,Aon],_lc [Af3,Bi,Aah,WG,AP,An,AA,Gs,Kl,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.neg (.k 256)),Wk,Nz,AK,QG,Ag7,J8,Ul] [1,Ak1,Ak5,Ak3,AoZ,Alr,Ala,AlJ,Alr,-0x39cb0ddd84738c1ef3e3f1d89df00,Ak2,Ak4,Ame,AlT,Alr,Alr,Aol],_lc [Agk,Bi,GC,Gc,AP,Av,Ag,A3,Ao,Ahf,Aq,Ahi,Gs,Ai,Bf,Wk,.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) YJO)))) YKt,GH] [1,Ak1,Ak5,Ak3,Ap9,0x1d0b4d3b5c997f2c884b3a776da800,0x32bdbe25dd54c7e7a624eabfd8aa00,Alr,ApV,ApV,Ak2,Ala,Alh,ArI,Ala,0x121b6bb8f643a22b645515623f48dc,Ak4,Amd],_lc [Agk,Bi,GC,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Be,Wk,Ahm,.le (.add (.mul (-6) (.k 256)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) YKu)))) YKt,Aho] [59,Ao1,Ao2,Ao3,AwH,AwI,AwJ,AwK,AwK,Ao4,Ar7,Ao5,Aqa,AwL,Ar8,AwM,Ao6,AwN],_lc [Agk,Bi,GC,Gc,AP,Ag,Au,Ahp,Aq,AA,Ahl,Ai,Wk,Ahq,.le xk0 (.mul (4) (.add (.sub xv3 xv4) YKu)),NB,GH] [41,0x839d1d1c502df85a8052b7c987a215,0x2e675d164bdd839a779e1506b006ac,0x41398e74ee1899f3ae8df43f54d580,0x3b860575e7b373845c24a7845abe660,0x4cc0dea78e98679efc1bd24b3499f80,AwO,0x4eac2934d85c5dae6239ac3e143800,0x5b44bb40dc155e90bff3754c3499e2,0x167efcea31199e380236c815be1140,AwO,0x2ad3512ed094b29fc3e86d7e3c42c80,0x269657d01ad56335f8c40c78413d13c,0x2105a461c8ee08312b1c16bdde460,0x18aeb8969b3c03d7e2d4049f2e1e80,0xd30910a148daba75d3618dea971e6,0x255f175d4d0d9410d9b81f439560b00],_lc [Agk,Bi,GC,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,Ahl,Gs,Be,Wk,.le (.mul (4) (.add (.sub xv3 xv4) YKu)) (.k 256),NB,Aho] [59,Ao1,Ao2,Ao3,0x55a2f2988b9c37fbd348fc7a5e4ae00,0x3a8f2c83ac2886c195b83c94e7b4e00,0x188bf691e613efbc42f572172ba9000,AwP,AwP,Ao4,0x28f946100f147187db027106e23600,Ar9,Ao5,0x10d46fbed839d59b23e3c76d83e2600,Ar8,AwM,Ao6,AwN],_lc [Agk,Gc,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Ai,Aa4,GV,HU,Aht,Ar,NB] [59,Ao3,0x38a67f777748d190668cfbd70a60a4d,0x383bfe8a7cb84e50e2f977a6ebf8400,ApP,AwQ,AwQ,Ao4,0x1a98592068a4c25c0f7ab7126cc600,Ao5,ApP,AwG,Ao1,0x28310d93f94d888ca4350974e50224d,0x1c16645219ec6b78b00385040c933b3,-0x2384cb302411ae1db08ec1f7cbbb80,Ao2,Ao6],_lc [Agk,GC,Gc,AP,Ag,Ao,Aq,AB,Ahi,Ai,Bf,Aa4,.le xv6 (.sub (.add (.sub (.sub (.add (.sub (.mul (2) xv3) YJO) (.mul (4) xv0)) (.mul (4) xv2)) xv1) xv4) YJO),GV,HU,.le YJO xv4,.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) YJO)),NB] [1,Ak5,Ak3,0x10ef9303f0fe4c61d226d717902217,0x18f4a15b7c7d2b521ab76d08a60600,AwR,Ak2,Alh,Ala,Ank,Ala,Ak1,AwR,AnR,0x3ca4a01c58aa530878047c128cf69,0x9ad62753705d706ed085fe3f1ec00,0x283f061d797c79b5099894f8f2040,Ak4],_lc [Agk,Bi,AP,Av,Ag,Ao,Ahf,Aq,AA,Ai,AgY,Wk,AhD,AhE,Kp,AhC,NK,Ps] [1,Ak1,Amv,0xb08465c3a70e165f9772357814920,0x1b535a24f78aa36f3c833ee12406a0,AwT,AwT,Ak2,Aom,AwU,Aok,0x12e568f621837c74fbb9776a26eedc,AnO,Ak3,0x6a91a8fff60d59872595cc7b76c00,Ak5,Ak4,Asa],_lc [Agk,Bi,AP,An,Ag,Ao,Ahf,Aq,AA,AB,Ai,Wk,AhD,.le (.sub YKu (.k 256)) YKy,AhE,Kr,AhG,Ps] [1,Ak1,Amv,Amf,ApP,Amf,Amf,Ak2,Ala,Alh,Amd,0x16ec578b6bf7edd8a352bedef71cdc,AnO,Ak5,Ak3,0x689189eec3d39a8e8f0e6539600b4,Ak4,0x942181f3255f5b29ef1f948ce5100],_lc [Agk,AP,Aq,Be,AM,Aa4,Ah,AhK,Sn,AhI,AhL,AhJ,AK,AhM,AW,AhN] [1,0x1cf8e9b95f1e780cd388906f7e9800,Ak2,AmQ,Ap8,Ak1,0x9aa3c997f7ddcef2bd645185a0800,Amd,AnR,Ak5,Ak3,Ak4,Ap3,Ala,Ap8,Anl],_lc [Agk,An,Aq,AA,Gs,Be,Aa4,Ah,AhK,Sn,AhL,AhJ,A6,AhR,OQ,BE,G7] [1,Aoq,Ak2,Ala,Alh,AmD,Ak1,Ap5,-0x3153b5c771b2f051642f28e64ee000,Aor,Ak3,Ak4,AmD,0x3153b5c771b2f051642f28e64ee000,Ak5,0x416f701c9b84b5e0029446b98f9800,0x8cc1bf9aa48a5f704e10fc77d8e200],_lc [Agk,Ao,Ahf,Aq,AA,AQ,Gs,Ah,AhD,AhE,AhU,OQ,ZO,Sr,Yw,QG,AI,AL] [3,Aw2,Aw2,Am1,AmE,0x50a8d7e6ea1123ba0e61f486938600,Aqb,0xaa804c76bd1fe36207f3c22b54c00,-0x2055a8e76c9bd30e33329b0cd15e00,Am2,Am3,Am4,AnS,AnT,Ak1,Aqc,0x40acd0bbc8562668dda31a52839400,0x4b54d5833428249efe22567538e000],_lc [Agk,AP,Ao,Ahf,Aq,AA,AQ,AhD,AhE,AhU,OQ,ZO,Sr,Yw,AK,F4,AN] [3,0xe744264503b63543436e0af085400,Alr,Alr,Am1,AmE,Ap8,Au8,Am2,Am3,Am4,AnS,AnT,Ak1,Ar5,Aop,Anm],_lc [Agk,AP,An,Ag,A3,Aq,CH,AA,Gs,Be,Aa4,AF,AhE,AhU,OQ,ZO,ZF] [1,Amv,0x17938aebe7be6c9449ee04d443a000,0x1c23eea62b0f315a9068890351b200,Alr,Ak2,AmD,Ala,Alh,AmD,0xa53352347d6d27392e1a43eeaa44,ArE,Ak3,Ak4,Ak5,Aw0,Asc],_lc [Agk,Bi,AP,Ag,Au,Ahp,Aq,AA,AB,Be,Wk,.le (.add xv4 xk1) YKu,AhZ,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.mul (0) (.k 256)),Ar,Jw,NB] [1,Ak1,Amv,Ap7,0x6ba5f972ab1ee13a805218f519980,0x8162bbc9cc89a4d1b3de3d8384b00,Ak2,Ala,Alh,Amg,0xa15dd20693a76e9e12ddb6736dbdc,0x1d32b1a718d7fc5ce8255800818280,-0xc18f308e34d2feddcd180d5bc8180,0x647d34db0a4fdec239ec449735b80,Ak5,Ak3,Ak4],_lc [Agk,Bi,Gc,AP,Av,Ag,Au,Ao,Ahk,Aq,AB,Ahl,Be,Wk,AhZ,Aht,Ar,NB] [1,Ak1,Ak3,Ap9,Ar7,0x2dbe20c2efea292f60155e77292000,Ar9,Aw6,Aw6,Ak2,Alh,Ala,Amg,Aqd,Aqe,Aqf,Ak5,Ak4],_lc [Agk,Bi,GC,Gc,AP,Ag,Ao,Ahf,Aq,AA,Gs,Ai,Ah5,Ah2,NK,AK,DJ,.le (.add (.k 231) xk1) xv4] [3,0x9a1598b70035d195a8f6b1b3be027,Am4,Am2,Aw7,Aw8,Aw9,Aw9,Am1,AmE,Aop,Axa,-0x152a0d6a0c0fdd6ac4afb966633ab6,0x1b8a9cd6b345ddb7e7e2a024b9a49,Am3,0x14a3809d3760ea18836f03d345a102,Aw8,0x14467a5fc493fbd31c86f80a308426],_lc [Agk,GC,Gc,AP,An,Aq,AA,Gs,Be,Aa4,Ah,AhZ,Sn,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.mul (3) (.k 256)),NK,A6,NX] [1,Ak5,Ak3,0x22e0f25010960d49a7362c70276400,Aoq,Ak2,Ala,Alh,AmD,Ak1,Ap5,Alr,Axb,ApX,Ak4,0xbc9c575f3df364a24f7026a21d000,Aol],_lc [Agk,Bi,AP,Av,Ag,Ao,Ahf,Aq,AB,Ahi,Bf,Wk,Ah8,Ah5,.eq (.mul (4) (.add (.sub xv3 xv4) YJO)) (.mul (4) (.k 256)),Ar,Jw,Jc] [1,Ak1,0xffbb2c5bbb42d5d4f1eaa5914cc00,Anm,0x3449d9fae9008b3f71f06bd2ac3c00,0xfe0f7a51d3cde7ddd687efad81800,0x2c985352b101a5db9b26443d1e000,Ak2,Alh,Ala,Amg,Aqd,Ar9,Aqe,Aqf,Ak5,Ak3,Ak4],_lc [Agk,Bi,GC,Av,Ag,Au,Ao,Aq,AA,AB,Be,Wk,Aia,AhZ,Aib,As,IL,.le xv4 (.k 178)] [1,Ak1,Ak5,0x8a27d73da3f4c63bd6e93f4e542e00,0x561d0d18f7c5c0815eb1ccf4bf3a00,0x2213423ceb0065a48b4e48166ad600,0x2eab376a542a19029e972597e97c00,Ak2,Ala,Alh,Amg,0x6f72d9d63e017f0e46574e0d52d0dc,Amv,-0x3ec77163cdb0b4000f663a28ca7c00,0x9dc756ba8e6e9dfb006a9d7356f80,Ak3,Ak4,0x561d8cbd477a95f0311bc3b25f8200],_lc [Agk,Bi,GC,AP,Ao,Aq,AA,AB,Gs,Be,Wk,Aia,AhZ,Aib,As,IL,AK,AI] [1,Ak1,Ak5,0x11391c25db1884633d058d8a131a00,0xc38ff1e9df9103c248c0a83c34800,Ak2,Ala,0xa6d67cff26c6eaff5f8c26723400,0x8e711630c8f4b2e61b3c7c990d00,0x4ff9d62ed6a9eb8460f8c48af8a00,Aqd,Asg,Aqe,Aqf,Ak3,Ak4,Axc,Axc],_lc [Agk,Bi,GC,AP,An,Ag,Ao,Ahf,Aq,AA,Bf,Wk,Ah5,Aid,As,IL,F4,DJ] [1,Ak1,Ak5,Amv,Aqa,0x10d9a672c0330bd27bdec3ceb77400,Asg,Asg,Ak2,Ala,Amg,Aqd,Aqe,Aqf,Ak3,Ak4,Alh,Aqa],_lc [Agk,GC,AP,An,Ag,Aq,AA,Gs,Ai,Aa4,Ah5,Sn,Aid,As,IL,Br,LW] [1,Ak5,Amv,0x28326eae9b5c915604d029ca927400,Ap3,Ak2,Ala,Alh,Ank,Ak1,Alr,Axb,ApX,Ak3,Ak4,Alr,Aol],_lc [Agk,Gc,Az,Av,Ag,Au,Aq,Be,Aa4,Te,Agm,Sn,Agn,Ar,NB,Aie,QG] [1,Ak3,0x4c39197a33ee3b2c25c6fffc0a900,0x9e64f0fc33616df27fd19c5974700,0x35e13d789ba8e417075a223f0abf00,0x6e5b3558c5a63e1b95de096e35100,Ak2,ArF,Ak1,0x1da04d30a113123b9639841c2dd00,0xb1c1cf23c6726d65855918a912e00,0x2feea0ea56b6a0b3e0b7e7b3bccb17,AoU,Ak5,Ak4,Ala,ArJ],_lc [Agk,Bi,Gc,AP,Av,Ag,Au,Aq,Ahl,Be,Te,Agl,Agn,Ar,NB,AhM,Aif] [1,Ak1,Ak3,0x3e4a4ba913f2ee1046f2faf533cded,0x7718a469746b21ca391397dc93901b,0x23da1fd106090306b7a016b032579b,0x83ba633454401e5eb3e730462d7db,Ak2,AmR,Axd,0x387023c5757fa3c761d49911089c9,AnP,AlS,Ak5,Ak4,AmC,Axe],_lc [Agk,Gc,AP,Aq,Ahi,Aa4,Ah,Tf,Ah5,Sn,Aig,Ar,NB,Aih,AK,N8,AN] [1,Ak3,Axf,Ak2,AmR,Ak1,Axg,Axh,AnP,Axi,AlS,Ak5,Ak4,AmC,0x1768965059f992857847a1da1048c0,Asf,Axj],_lc [Agk,Bi,Gc,AP,Av,Ag,Aq,Ahi,Bf,Tf,Aii,Aig,Ar,NB,Aih,DJ,Kj] [1,Ak1,Ak3,0x2b754fb89dfa44f3ffb3adfa074fed,0xc61bb6c2d3f637f500238f7ecc61b,0x36af1bc17c01ac22fedf63ab5ed59b,Ak2,AmR,Axd,0x9ce00e1d400329b3887b88f74b3c9,0x646fea57ca8385ec26a6efe642a00,AlS,Ak5,Ak4,AmC,0x1b10a223bb3cab02327dbfff8f55db,Axe],_lc [Agk,Gc,AP,Aq,Ahi,Ai,Aa4,Ah,Tf,Ah5,Sn,Aig,Ar,NB,Aih,AK,I2] [1,Ak3,Axf,Ak2,AmR,Axj,Ak1,Axg,Axh,AnP,Axi,AlS,Ak5,Ak4,AmC,0xa520eeb27ff22019795799e6bb340,Asf],_lc [Agk,Gc,AP,Aq,Be,Aa4,AhZ,Agl,Agm,Sn,Agn,Ar,NB,AhM,A6,AhR,QG] [25,ArM,0x85caf2d22293326b847a36955c1000,ArN,0x431e330d8394b72793faa6f0385400,ArK,0xbef057344fd9b0de87294d351da00,0x112e0520f48cd829d340574f711ae00,0xae71faa55a0df9bcedf792769b0000,0x3e222402ec074d4da6433b39de7e53f,-0xd03915bbe7d6418cafe5ad54fae280,ArL,ArO,0x1422a8ea744636f245fe654810e600,-0x15a014137cccc085e18abea4ca5000,0x4c904c8364c452c47528b8d9d2fa00,0x3256a64a22af895daefbfd342a3f00],_lc [Agk,Bi,Gc,AP,Ag,Au,Aq,AB,Be,AhZ,Agl,Agn,Ar,NB,Aij,Aik,Aif] [5,Ann,Anp,0x1cb7c6040f2532385cb21170ef5a568,Axk,0x94e4645de2673298d1f5f65e373bb4,Anq,Amq,Axl,-0x2346165b696fc65c9d24dfaaa561da,Axm,Anr,Ano,Ans,0x785486509fb97e8cf6d08dcb977bda,Anl,0xde7bcf668030667247d6ab4796738e]]
theorem AGp:ucx.ucv 17 AGo=true:=by decide +kernel
@[reducible] def AGq:List FQ.C:=[_lc [Agk,Gc,AP,Aq,Gs,Aa4,Ah,Ah5,Sn,Aig,Ar,NB,QG,Ail,Aim,N8,AeA] [7,AoW,0x22cde08c344cb87d87b781b64aa2a00,AoX,AwB,Aoj,0x146a788ebf1430302d45688c89e7400,0xf9d281d61010868d0fbd3191ac8800,0x23ff0c6aafdb8927be20a7516f1c1a1,-0x667516241dd210c02dc40ccef25280,AoV,AoY,AwC,0xa001d6ba6737bc73a75301aa1cc200,0x8fb444f90e27a9c240a9e63f4c700,0x5d2298d73a428f272b4272a1c23e00,0xc533a9aecbb89acc3d83f245fb400],_lc [Agk,Gc,Az,Ag,Aq,AB,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aik,N8,D6] [5,Anp,0x15d5b9018c92d6ae1021201f684a00,Axk,Anq,Amq,Axl,Ann,0x550e6ff53649b83059abae20f21a00,Axm,0xe09c220e2f6d61efac07691475d773,Anr,Ano,Ans,Anl,0x8a81c38b5efc15349c9afe1b300000,0x5bc4a8435d0bca811bab2538f7bc00],_lc [Agk,Gc,Aq,Gs,Aa4,Ah5,Sn,Aig,Ar,NB,QG,Ail,.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) YJO) xk1) xv6) YKu),N8,AK,.le (.add (.k 798) xk1) xv8,FH] [1,Ak3,Ak2,AlJ,Ak1,0x2b5a48f76229fed28092d058f7940,0x1051898c79a409c3b5025c9ba27997,ApX,Ak5,Ak4,AlT,0xe70c4e622498d4c7351217fa65c0,AnQ,0x11034647dbab33d2380426a8db65c0,0x2b0d8743dc7935630a84f8ff1f0d00,Ala,0x1ce189cc44931a98e6a242ff4cb80],_lc [Agk,Gc,AP,Ag,Aq,Gs,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aik,Ab,A6] [1,Ak3,Amv,0x193e9b06d578a08056d0e2b9177400,Ak2,Alh,AmD,Ak1,Axn,0xf8e12b5e6eacf61a89668098da400,Ash,AlS,Ak5,Ak4,AmS,-0x2d5d1176ffb434a845e1cef1b32a00,0x8507e7fec51bb13732c70bf04b600],_lc [Agk,Gc,AP,Aq,Gs,Aa4,Te,AhZ,Sn,Agn,Ar,NB,QG,AX,Aip,AK] [1,Ak3,0x47216eccd3b35b2fb7106c13339a00,Ak2,AlJ,Ak1,0xbcdf7f03de9d9147be47b79970000,AnP,Ash,AlS,Ak5,Ak4,AlT,0xe7f5ae63f3ccb66c1c167a4870c00,AmS,0x4537703288e61c530ab72eaad05400],_lc [Agk,Gc,AP,Aq,Gs,Be,Aa4,AhZ,Agl,Sn,Agn,Ar,NB,Aiq,Aip,Ab,A6] [1,Ak3,0x49d2d1c2d5064d81fced583e23a600,Ak2,Alh,AmD,Ak1,Axn,0x28ccadbcbc636fe1ff674ac2a51800,Ash,AlS,Ak5,Ak4,0x1130bddc408fbdb9079e53cf771800,AmS,-0x5fda4784aaa575a8f3839463e21200,0x218f1986c1ca5b93c9fd53781c2a00],_lc [Agk,GC,Gc,AP,Ag,Au,Aq,AA,Ahl,Gs,Be,Aa4,Te,Agm,Sn,.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) YKu)),NB] [211,0xeecf42f5ddd7e3b709ef1b0970ea24,0x14fab53c3e88b1849f8f38513f94480,0xad695565e74cc391eb8e30206c13c00,0x22b34a11427f08990dc4ec4cd6a1ae00,0x39a2c13359896d142d3fd57a32c1200,0x1d5b2e2e3a4d1e06c0dcbf181ef7bd6,0x35230e3360a6f3a68471a4b29cb00,0xa69f2352765aa833053079f65a9700,0xfee9fe508297a32424335e62469300,0x3c30232857b922f6c16faf2c898d600,0x2a55444a470ec93f736bc6d261deab7,0x23cda60cd89ef72d3f7429ad1ce1b00,0x2c0c03de99d217d3752f9f3a5e75600,0xb0b5e8ebbd1e894eba0af806ccd43f5,0x2ca512a118e0f34522287f699069480,0x43e0f6e8f32402ffa7808c79e4e642],_lc [Agk,GC,Gc,AP,Ag,Aq,AA,Ahi,Bf,Aa4,Tf,Ais,Ait,Aii,Sn,NB,.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) YJO))] [65,ArS,ArT,0x4652eb0183724d7365b5c5473c52c80,0x6f6b39c8c8c00cfba01c0d8d44af1c0,ArU,0x197633a8b03b82d68c44794cd8bad0,0x1113046032326ad60dfe8974fe2b10,0x16a19f745116628eb4896591cc97d80,ArR,0x730250f6f5113f5c68dd4537ee70d0,0x345a1d94c7e9c20f82c8a0ee92560,0xde1aab2f51dd3faf880e835573df30,0x81bc41c82877d5b627fc1154393ad0,0x2ff5e1f15b2ab9da99d6bd7229074d7,ArV,0xb842cf675661a394ad217abf189b60],_lc [Agk,GC,Gc,AP,An,Ag,A3,Ao,Aq,AA,Gs,Be,Aia,AhZ,Agl,Sp,S3,Ns] [1,Ak5,Ak3,0x14eb0c8eca35954584560185de3c00,0x4c886dde19f06189122b75dcd7400,0xe2e08e4e4aeb9566d885e19088a00,0x264436ef0cf830c48915baee6ba00,Avv,Ak2,Ala,Alh,AmD,AmE,-0x6faf2e0a3303c0211701575249400,AmD,-0x30fa553b901ae1abdf02859c5a0e9,Aw1,Ak4],_lc [Agk,GC,Gc,AP,An,Ag,Au,Ahp,Aq,AA,AO,Gs,AhZ,Agl,Sr,Yw,Ns] [3,Am4,Am2,Aw7,0x4bb520a19a68ee0e89e82f3aa39780,0x613be44388a588c00f2aabba331e00,0x1586c3a1ee3c9ab185427c7f8f8680,0x56b094cc46ad522e6dd5eac4ece80,Am1,AmE,Axa,Aop,-0x1586c3a1ee3c9ab185427c7f8f8680,0xab0b1086566f06bb787bf26f1e980,-0x724fd77645bb89e682fcd99d5d7ae,Ak1,Am3],_lc [Agk,GC,Gc,AP,Ag,Au,Ahp,Aq,AA,Ahl,Gs,Be,Aa4,AhZ,Agl,ZF,Ns] [119,0x86af20e94c95a9ad999f1dceba38d4,0xbd4fa3b748e9bed600e0b22e731a80,0xa9ac76bc3bf52306025a89a214af080,0xd9733e6be6301b78c27eadbc8fa4c00,0x14b6f4652e5000a95752cb97385ef00,0x152f30675657af08a87e8f0b87e1780,0x108e6b5585950c14cb67df08c02d15e,0x21d438d4b52984881194352eae1880,0x3e03f572d0769fbbb678a2ad796180,0x8fc4456b48703665ac1343ca3b3700,0x21f1e5b954a8b782ac2f371df8a5e00,0x35f4cf47a96b82629b25b86f925abc,-0x32c89ac755f14e30481a788a596eb80,0x17eb37555d5f980de4bb831ea804280,0x1480b65fe0719ea8b17bde01e0a0b4f,0x2648474f35693d243400ea864337da],_lc [AfX,Bi,JA,IN,AP,Ap,CG,Abf,VT,AhF,Ae,Ad,Aix,Aiy,Nu,.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YKu)) YKt) xv6)) (.mul (40) xv4)) (.mul (10) YKt)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0))),Ag7] [3,AlZ,Al0,AlU,0x19b74b700487b7aa60,AlV,0x8a0c3d3660c7d54aa0,Axp,Axp,Aqh,0x6eecc2876739312240,Asi,0x60e5a902e8c2c4320,-0x4587efdaa95159c538,AlW,Asj,0x947eebda9d0913d8e0],_lc [AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,Bd,VT,Aix,Aiy,Nu,QG,AiA,GX,.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YKu)) YKt) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) YKt)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))] [45,0x4271ae9413c69527789,0x7a0d5ba75e7aeedc1c,0x3422d6b011aabe212c,0x20acd993f5470034b94,AxI,0x149a1d0264ae3d54b00,0x235ac3d47a60915fb40,0x13fd9860b55734cb480,AxI,0x7f050f578f235cde400,-0x24391c8107b6fb06900,0x5722443538bd55e1ee,0x16fcc894b8fe64b9140,0xa959409a3af85ab00,0x32bed22e934d226e880,0x11746d2c781484d100],_lc [AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,VT,Kl,Ad,Aix,Aiy,Nu,GX,.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YKu)) YKt) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) YKt)) (.mul (20) (.sub (.add (.add YKt (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) YKu)))),.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YKu)) YKt) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) YKt)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) YKu))))] [5,Ask,Asl,Asm,Asn,0x20a1ccc1e93e2978e0,0x2fa36060a27df74dc0,AsC,0x1e6a70f939a7a76790,0x2375bc8af96821150,AxJ,AxK,AxL,Aso,0x3d92008aadd6cf7f90,0x1a1b0a34ba98212d8,0x17bddb80cc19b8928],_lc [AfX,Bi,JA,IN,Ap,Abf,AQ,Gs,VT,Ad,Aix,.le (.sub (.mul (2) YKu) (.mul (2) xv0)) YKt,Aiy,Nu,AiA,GX,.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) YKu)) YKt) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) YKt)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) YKt)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))] [105,0x9b0942042e24b15c195,0x11cc9d5dbdc742d56ec,0x79a69f9ad3e3bba2bc,0x4c3dfbae91a5ab25b04,AxM,0x65c0d6173a1257a8900,0x1cdb4a3f6de512da200,AxM,0x7b9abead7fad7922000,0xaaa477aec8178620f40,0x110bfc4fb18754ba860,-0x5485428267559f0f500,0xcb4ff47c2f0f1db9d6,0x2b067d51da3c046140,0x37b88cf5ea6eb748b60,Ass],_lc [AfX,Bi,JA,An,Ap,AA,Gs,Kl,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.neg (.k 512)),DV,Nu,AK,QG,I0,Ag7,J8,TC] [1,Alo,Als,Apc,Alp,Al8,Al5,AlM,-0xd4bfcf9c041beea00,Alt,Alu,Apb,Aml,AsE,AlM,AlM,AlM],_lc [AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,Ahm,.le (.add (.mul (-6) (.k 512)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) YKu)))) YKt,Aho] [3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,Aov,An6,Ax8],_lc [AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,.le (.mul (4) (.add (.sub xv3 xv4) YKu)) (.k 512),EP,Aho] [3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,Aov,An6,Ax8],_lc [AiO,DN,Az,Ao,Ahf,Aq,AA,AB,Ahi,Gs,Ai,Bf,AiT,GV,Ex,.eq (.mul (4) (.add (.sub xv3 xv4) YJO)) (.mul (2) (.k 512)),Ar,EP] [129,0x9574eff8bb2dbaa35c,0x26a85785ee9fc99d1f8f,Ayg,Ayg,0x5dab3c86036522b9464,0x2cdccebcf939aa6000,0x100063f37da8156cd40,Aqm,0x13736c4bced7bfe84c0,0x139fc9257d0e365f7280,Aqm,0xbe7916976be3efd78cd,0x9f316f65a9cdd858471,0x11ee55f6bb6de5e1fb8f,-0x11de1bef9a58588a700,0x15de206bda87179880c,0xf9c8a1655e63074366],_lc [AiO,DV,DN,Az,An,Ag,Au,Aq,AB,Ahl,Ai,AiT,GV,Ex,.le YKu xv4,.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) YKu)),EP] [1,Als,Alt,0x3f36ddcf6c99877c0f,Ax1,0x2b35ff37e0f96eb680,Al8,Alp,AlL,Al8,Am5,Alo,0x13beb08b9dfdbf8bf1,0x15bc16a1e74de3f80f,0x298c3edd28ec0bf400,0x92409f926dcf72500,Alu],_lc [AiO,Bi,Az,An,Ag,AhB,Aq,AA,AO,Gs,Aiv,AhD,Kb,GZ,I7,EQ,Ps] [3,AlZ,Am7,0xe83b16c0bbd4dab180,0x10d069819db37c4cf80,AsH,AlV,Amj,Aou,Ami,0xaf45740e9ba2b39146,Aos,AlU,0x48de81aa3f5d5beaec,Al0,AlW,0x4c584bb5fc469bcb00],_lc [AiO,Bi,Az,An,Ag,Ao,Ahf,Aq,AA,AO,Gs,Aiv,AhD,Ka,Kb,Kt,AiX,Ps] [3,AlZ,Am7,0x708f31f8f985247780,AsI,AlM,AlM,AlV,Amj,Aou,Ami,0xc9dd6e021c26316546,Aos,Al0,AlU,0x47617a0ae5fe91d9c8,AlW,0x52fe4a32dc677b4000],_lc [AiO,Az,An,Ao,Ahf,Aq,AA,Gs,A1,Ah,AhD,AF,Kb,.le (.add (.mul (-4) (.k 512)) (.mul (2) YKu)) YKt,Ps,OQ,Ai4,Yw] [3,0x74a36542dd638ebaa0,0x2143c958b122d9dc70,AlM,AlM,AlV,Amj,Ami,Aql,0x40fdf0b4865384960,Aos,0x4f4b68a048624a9b10,AlU,AlW,0xf17f54608be3a4278,Al0,-0xa0ff8d95b297c2c50,Alo],_lc [AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Aiv,Ahq,AhZ,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.mul (0) (.k 512)),Ar,DW,EP] [3075,AyB,AyC,AyD,AyE,Aqw,Aqw,AyF,AyG,Am6,AyH,AyI,AyJ,AyK,AyL,AyM,AyN,AyO],_lc [AiO,Bi,DV,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Aiv,Ahq,AhZ,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.mul (1) (.k 512)),As,EP] [3075,AyB,AyM,AyC,AyD,AyE,Aqw,Aqw,AyF,AyG,Am6,AyH,AyI,AyJ,AyK,AyL,AyN,AyO],_lc [AiO,Bi,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.mul (2) (.k 512)),Ar,EP] [3093,AnV,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,AnW,An6],_lc [AiO,Bi,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.mul (3) (.k 512)),EQ] [3093,AnV,AnW,AnX,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,An6],_lc [AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahq,AhZ,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.mul (4) (.k 512)),Ar,DW,Jf] [3093,AnV,AnY,AnZ,An0,AmT,AmT,An1,An2,Am6,An3,An4,An5,AsK,Aov,AnW,AnX,An6],_lc [AiO,Bi,DV,AP,An,Aq,AA,AB,Be,Ah,AhZ,.eq (.mul (4) (.add (.sub xv3 xv4) YKu)) (.mul (5) (.k 512)),As,Gd,A6,AhR,DQ] [6,0x8dbf524cf6fcf9edce,0x10460c3872ff530c48,0x5898a47a0cd54c2636,0x344797bc2465171bf00,0x45b5035dc6fdde4e58,0x77a2274d434471000,0x1a6217ff7a6b09ec00,0x5cedbc4c2587a5c800,0x1bd1f73e790e7e3d700,-0x821bbac95577bb9aba,0x8634cd278a78b051f,0x6f3941779d27fc028,Alp,-0x252dfe7d2ff015d2ba,0x608e877f72d98f863e,0x732046d1388109a8ca],_lc [AiO,Bi,DV,Av,Ao,Ahf,Aq,AA,Bf,Aiv,Ah,Ah5,Ajb,As,Gd,F4,DJ,Kz] [3,AlZ,Al0,0x13ff93fff08a6e7b880,AyP,AyP,AlV,Amj,Am5,0x72be4d120da841b946,Am7,-0x7a6d03edb18ffeaa00,0x43de5a121aede8080,AlU,AlW,Ami,0x4bf625c79ecc2bc600,0x722b56734d6315d200],_lc [AiO,Bi,DV,An,Ao,Ahf,Aq,AA,Bf,Aiv,Ah,Ah5,Ajb,As,Gd,F4,DJ,HX] [3,AlZ,Al0,0xeffaefff467d2dca60,AyQ,AyQ,AlV,Amj,Am5,0x22bffd124b7e87cb26,Am7,-0x526ddbedd07b21b2f0,0xe3dafa119f415be44,AlU,AlW,Ami,0x23f6fdc7bdb74ecef0,0x55d0718c18053b0150],_lc [AiO,DN,Az,Au,Aq,Be,AiT,Ah,Te,Agl,Agm,AiY,Ajd,Ar,EP,Aie,QG] [51,AyR,0x75b956ed79605dbf400,0x266534ac2167e11c980,AyS,0x2420af043c28d23b400,AyT,0xa9db1b01ef2b3d63d80,0x12387d6358a1f231c80,0x13f6cde55365cc5f580,0x3ca088395a0cbc5d480,0xe88ffe150d43fb3c103,-0x3ce9f23ab1be81c9f00,AyU,AyV,AyW,0x397bccbd742b0a43a00]]
theorem AGr:ucx.ucv 17 AGq=true:=by decide +kernel
@[reducible] def AGs:List FQ.C:=[_lc [AiO,DN,Az,Au,Aq,Ahl,Be,AiT,Te,Agl,Agm,AiY,Ajd,Ar,EP,Aie,AhM] [10167,0x2e0347bd63dbd29968c4,0xb9c374efbf74dc25d79c0,0x6fa76861e47796cecf40,0x1cd66a6c839a763f9917c,0xd90999190c5758288c0,0x1ef59d9db8d9f1ff41680,0x3aa3ee24270d97c50900b,0x89ef57b80eb576500040,0x2fe859c6caf5c8a1eb6c0,0x2099bc6780c3782cd5040,0x90edbf078d5a0c4340047,-0x28a70e41bf52632356d00,0x6bb7a7e3a52f0734ca94,0x4ce671215ef13b5442ea,0x2357fd866083ab1cb80,0x21b7d3a857ce582b13c0],_lc [AiO,Bi,DN,Au,Aq,AB,Be,Aiv,Te,Agl,Ajd,Ar,EP,Aij,.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) YKu) xk1) xv6) YJO),Kh,.le (.add (.k 1653) xk1) xv8] [51,AyT,AyR,0x6759b3f4083e598d2c0,AyS,0xe041cbfb908dd45600,0x315e4c0873f01012400,0x1a5c01f2fed583e5226,0x29265e1a3a692ece620,0x377f870a5cb043df7a0,-0x15311b2e0a68c844f00,AyU,AyV,0xeca4c443ab8bba7f60,0xe7a9969923a218c500,0xb78fbd3c2c4a09b34c0,AyW],_lc [AiO,DN,Az,Aq,Gs,AiT,Ah5,AiY,Ajj,Ar,EP,QG,Ail,Aim,IW,AK,.le xv8 (.k 1679)] [21,0x185486522a60bf208c,0x490665f80b9887bf800,0xf3f98bc838788a1234,0x1e7e01c8fc508265a00,0x1f01da00d60756ac051,0x4468ca62f14ab3b8000,0xa2bbdc7d21f272d7ac5,-0x1d1be3c1f4f34f58500,0x38f52ac5927da2aafc,0x28a9974c09696c585e,0x18b88c891989183a000,0x3006c4a4e28289a9400,0x209cd5fce473767e00,0x443ebcbabd933a57000,0x75b2e28b4fe8661ac80,Apa],_lc [AiO,DN,An,Aq,Gs,AiT,Ah,Ah5,AiY,Ajj,Ar,EP,QG,Ail,IW,AK,.le (.add (.k 1679) xk1) xv8] [1,Alt,0x97ec4b8f3d98578c00,Alp,Al5,Alo,0x56b29f9574b16a9000,AsH,0x2e56aa7f1e813d5ff1,AsL,Als,Alu,Aml,AsH,0x3bc2db1fd30591ce00,0x2fa3dc87f0bd70a80,Al8],_lc [AiO,DN,An,Aq,Gs,Be,AiT,Ah,AhZ,Agl,AiY,Ajd,Ar,EP,Aik,Ab,A6] [3,AlU,0x714a9988f534e86400,AlV,Ami,Aqn,AlZ,Am7,AyX,0x7c9344e7d723bb6c00,AyY,AyZ,Al0,AlW,AsD,-0x183a540a491156a2480,0x30f42c2fcbe44d4800],_lc [AiO,DN,An,Aq,Gs,Be,AiT,Te,AhZ,AiY,Ajd,Ar,EP,QG,AX,Aip,AK] [9,Aqr,0x64cee36c96bbff7a00,Aqq,0x3fb0936efc5fa46700,0x60eee2d2e5610b1200,Aqo,0xf2f0e9c7fa3dae1a00,0x23fcfd818d1cfea4400,0x165903dfa4894d80b79,-0x73e9f4d018aff01500,Aqp,Aqs,0x181d6f6fc4bf158500,0x7ee8e455d9d28fc200,0x59b99d79f27354c00,0x3b535cea8f528fd0e80],_lc [AiO,DN,An,Aq,Gs,Be,AiT,AhZ,Agl,AiY,Ajd,Ar,EP,Aiq,Aip,Ab,A6] [3,AlU,0x34f0f761e25084e200,AlV,Ami,Aqn,AlZ,AyX,0xb8ece70eea081eee00,AyY,AyZ,Al0,AlW,0x16f6f5deeddf003200,AsD,-0x1bffee2cba3f9cda680,0x6d4dce56dec8b0ca00],_lc [AiO,DN,Az,Av,Ag,Aq,AB,Be,AiT,Te,Agl,Agm,AiY,Ajd,Ar,EP,Ago] [9,Aqr,0x46d832dfb9fc87bd000,0x2a3636426db7e562180,0x28418b0402c14356400,Aqq,AsF,0x8b649a72384b78ac00,Aqo,0x1bc588020041213c00,0xaebe787082317da000,0x9381e2d6b8f62ee400,0x290a5a03b70bff28b79,-0xabfdf73c5038050d00,Aqp,Aqs,AxV],_lc [AiO,DN,Az,Au,Aq,AB,Be,AiT,Ah,Te,Agm,AiY,Ajd,Ar,EP,Ago,Aip] [261,0x12e63a9fd3344b526cc,0x33bd0c01e59c552f2a80,0xa9b8305045604ddda00,0xbd842126f5023464ff4,0x47bab13e94d302f9a00,0xfca657ef0608cab7c00,0x1816027c13f7fc77e881,0x4d39232722c3958e1000,0x735fa66540571d56c80,0x13b7740ce68480276f80,0x46275098a20fed91b8b5,-0x12b09f8730444166f540,0x2c3e713978a629c963c,0x1f9605867e2b08bb7fe,0x11c9fc252b1aa3db740,0x14508c43ae9beac060],_lc [AiO,DV,DN,Az,Au,Aq,AA,AB,Ahl,Be,AiT,AhZ,Agl,Agm,AiY,.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) YKu)),EP] [1137,0xc0bda0bc91ffff9974c,0x5254e1f60ad5190bd9c,0xeae5113b7c7467b58b80,0x453df28422b59786780,0x33997dfdeaccec0efe24,0x330c215f9608bcb16c0,0x13879cc39d1e3bd83200,0x258266b81b426cf4140,0x44c9fae25dc7e9378c00,0x68ed1f6bf8d4430187fd,-0x46c5b39f1e3f1be0b240,0x525fb212fa70e9c9e9a0,0x1aedc25824680121af20,0x35dd903e6dd5cc81e161,0x22378c1fa2da4e152780,0x89994ffa7222757d506],_lc [AiO,DV,DN,Az,Ao,Ahf,Aq,AA,AB,Ahi,Bf,AiT,Tf,Ait,Aii,AiY,EP,.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) YJO))] [27,Aya,Ayb,0x561582f93ba325f7420,Ay0,Ay0,Ayd,0x12c4d8366bd54a1600,Aye,0xee0c2d74f15f5b200,0x1a22dcf56a8e26a0400,Ax9,0x866f042a734426c600,0x1e006967aefd0006ef8,0x46dd80e951e4a1ec10,0x116d691b52445205aab,Ayf,0xc6e4f6e578090cc98c],_lc [AiO,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,Ahq,AhZ,Agl,.eq YKw (.mul (2) (.k 512)),S3,Gg] [1053,0xb280560b2d6096eeb5c,0x4c3fc061803ce943b6c,0xa57dcaa725ce48de7c00,0x1b5744eff6aea3aa6968,0xb40ba6a238a1b726d28,Ay1,Ay1,0x2fc997cec9eb09e6b554,0x43245aa85520f495a28,0xaa697cf132e25dc5b40,0x40f24131a144dd641920,0x4f51a6db6297cf5f48,-0x5c49862197f3810e8288,Aov,-0x675bb014e70a453a66c3,-0x612ca8ebc3526d5686b9,0x7f6eea276fc81a6738e],_lc [AiO,DV,DN,Az,AhB,Ao,Ahf,Aq,AA,AB,Bf,Ah8,Ais,Ah5,Ait,Ai4,Yw,Gg] [1275,0xd822524db74f06fb1c4,0x5c5306d7c9f3b0b0134,0xecd5f8505af881f385e0,0xd072e3ff44aac1fbf60,0x507db4ebcbe53b56b020,0x794fd168f68dc3aec60,0x39dcc14b57adbb08080c,0x5a057ea987d73dbd9c0,0x11421f7083de50b4f400,0x4de963b70cb1aff31700,0x24745bea9e3e2f8de1e0,0x31833a75e2a5b5a4c0,-0x725dbfa1aaefdf80f8e0,0x30244ab1ca686da98ae0,-0x5b2c560bae54a18756a0,0x27386ff04bac547ca1d5,0x9a4cae1e3f249d6ac02],_lc [AiO,DV,DN,Az,Au,Ahp,Ao,Ahk,Aq,AA,Gs,Be,Ahq,AhZ,Agl,.le (.mul (4) (.k 512)) YKw,Ai5,Gg] [525,0x58ff12d4b4e44e2b29c,0x260411e062372aa2dac,0x52828bb16bd4400bbc00,0x1151f867ca281a1000d4,0x53a59b575a264f879f4,Ay2,Ay2,0x17d35ea68d83c57bc714,0x218175d656fcdeb3874,0x5534be7899712ee2da0,0x1cd3ee790c8f3bb41250,0x27627883080574ea84,-0x2e25e6e0d6b755c41324,0x12e11114a770813e3124,0x35ad9120c01d2496122,0x3072e4a14e6b776cc7e9,0x3f88fc66ceb4b94a12e]]
theorem AGt:ucx.ucv 17 AGs=true:=by decide +kernel
@[reducible] def AGA:List FQ.C:=[_lc [Agk,Bi,AP,Ag,Au,Ao,Ahk,Aq,AA,AB,Ahl,Be,Wk,Ahx,Ahy,Ahz,G1,IL,AhA] [59,Ao1,AwH,AwI,AwJ,AwS,AwS,Ao4,Ar7,Ao5,Aqa,AwL,Ar8,0x9374a2e65bc94a3c12caaa603a6700,Ao2,Ao3,0x33bc864d33e269ca4aec437e2e4fc,Ao6,0xa3deaaf4faf17cd996ee22bbdd6680],_lc [Agk,Bi,AP,Av,Ag,A3,AhB,Aq,Ahi,AO,Gs,Bf,Wk,Jw,Ahy,G1,IL,AaL] [1,Ak1,Ap9,0x345564cb349dcaebe0fd78bd2e800,0x31215eb6f2bfcdbfc98134911efe00,Alr,0x19c5f6eea94fa27dca3b62eb9ac00,Ak2,Ala,ArI,Alh,Ala,0xee2acdb2119addbab0da904cbf0dc,Ak3,Ak5,0x61defdcb9ddad6aed91eb80ee0f34,Ak4,ApW],_lc [Agk,Bi,AP,Ag,Au,Ahp,Aq,AA,Ahl,Gs,Be,Wk,Ahx,Ahz,G3,AhC,NK,AhA] [67,0xd7137a7f704b1f363bd8580ae3e367,0x5f4337798462f10787b9d66b67b3880,0x9067dfaa03d9752a087117f4c316000,0x1661fee778fcd111abc1c22ff796b00,0xc769b6ab47f8581f58f94bb2afb180,0x952563f35b292a24bccc490c2401b6,0xec23431f52b86d81a425272b98080,0x273448d1bd53355f452a04aa928180,0x50f1bb858bbe1a530f2282abf20300,0x131ca19bf9e237fe472109850aeb600,0x13015279f7120bff42b5c696ddb0094,0x7f91271c9ca8804a193d65f8d56b80,0x6a964035b708fb9474a988e45eec80,0x31972fa3a51e5b53859724c5067b60,0x4bd49e5ca1703af62d9e6d495e1764,0x158dcdcbca2c317ba4cf096bdcb3e2,0x9c2d6fd95c2756e7fa40ada96567e0],_lc [Agk,Bi,AP,An,Ag,Au,A3,Aq,AA,Be,AhF,Wk,Ahx,Ahy,Ahz,AhC,AhG,AhA] [1,Ak1,Amv,0xa22cea672736557b0f80cbe666ce0,0x1d034d023f7538dad2968bb1f64480,0x27bbdcafefb01a81ed1b8dd5e3e80,0x93cd90655c8aa35b24921f57bd500,Ak2,Aom,AwV,Aok,0x1ffb163cc71dc9cc5eff78efe90dc,0x30532eff7d7550abdb2f5979c2280,0x6c3560c4e234f0911a5916853d80,Ak3,0xb58835a0de8357e2346f3ad0394c,Ak4,Anl],_lc [Agk,Bi,AP,An,Ag,Au,A3,Aq,AA,Be,AhF,Ahx,AF,Ahy,Ahz,AhI,AhJ,AhA] [6,0x1342b316e006ba32b51ed63677c04e,0x8c01a63efc7e4b07dbc570c7bc7400,0x36d1c3bb495eca37d40065c96adaac,0xa215a5b6b21429744be778d1ce35d8,0x8e75e96948c741a671a6e8339c46c,0x376d162602b3fd422db6cbc0e6fe00,0xd5b3a9f586707984e0aa704e87a6c,0x3ed289e5bcb21c129cf0c11e49340,0x216cbc3d839346bb224504498cb100,AmC,0x101f803c029a21a3ac41c9feaa3e24,0x9fe76f2fe394f0fddafd5caf8d44c,0x1097b39c3f7d82dd22a1cdbe0845b,0x98b8b7b42101687902dbfd7511900,0x5c0f64c9e8c7984e1ae950c20446d,0x1ee21b68c5fa8bad572102095acc4,0xa9506b50607eeb56257dcb3319d5b],_lc [Agk,AP,Av,Ag,Au,Ao,Ahk,Aq,Ahl,Ai,Aa4,AhF,AhK,Sn,AhI,AhL,AhJ,AaL,Ac7] [1,0x16ae14f01ac886e11da910c8f95020,0x31a455c6c113ad5169eb1a07739bc0,0x3776fd3e8965155792cf15615f7b40,Aom,AwW,AwW,Ak2,Aom,AwU,Ak1,Aok,AnO,AnR,Ak5,Ak3,Ak4,Asa,Asa],_lc [Agk,AP,An,Ag,AhB,Aq,AA,AB,Bf,Aa4,AhD,Sn,AhI,AhL,AhJ,AaL,Br,Ac7] [1,Amv,0x17fbaf6634e653d0d6d250a3cf5700,Ap7,0x1343af49d6d12eb4fbf6a5f2df500,Ak2,Ala,Alh,Amg,Ak1,AnO,AnR,Ak5,Ak3,Ak4,AwZ,Amg,AwZ],_lc [Agk,AP,An,Ag,Au,A3,Aq,AA,AB,Be,Aa4,Ahx,Ar,Ahy,Ahz,Yn,AhS,AhA] [1,Amv,0x12be6c9f27ff7e1cb402e248169c00,0x1c68a938a77d5b0bdfd9276070a400,0x44ba927c6e29b14f709e5d1ef2000,Alr,Ak2,Ala,Alh,Amg,Ak1,ApV,0xf326416a5927b6dcdc31b9fe5d38,0x2e9754fb67909196729697571994,Ak3,0x86e38c5719ceff4f2bc87a03088e9,Ak4,AmE],_lc [Agk,AP,Av,Ag,AhB,Aq,AB,Ahi,AO,Bf,Aa4,AhD,Ahy,Ahz,Yn,AhS,AaL,Ac7] [1,Ap9,0x479914150b6ef9a0dcf41eb00dd00,0x325599ab902ce0ab19409ef04cf300,0x2d09a6388020d132c63208de7a100,Ak2,Alh,Ala,Ank,Ala,Ak1,AnO,Ak5,Ak3,Asc,Ak4,0x7d9caed6e54ef2908c06901da8080,0x47c1585a41c503660eea601c5a148],_lc [Agk,AP,Av,Ag,A3,AhB,Aq,GY,Ahi,AQ,Bf,AgY,Ahz,Yn,AhS,OQ,AhT,S3] [1,0x143aee776b5b4a6f28c56bb73eefe0,0x2c8c42331c2311d5e13b8830ad160,0x2be0dce55094be2327761a93719fe0,Alr,0x1cfeb5cc7e7996cd8382cf490e180,Ak2,0x4ea989a86a15b7efebe540946afa0,Aom,0x2732678af6d3c71f4e3a511ba6040,AwV,Aok,Ak3,Asc,Ak4,Ak5,Aw0,Aw1],_lc [Agk,AP,Ag,Aq,Be,AM,AhK,Ahz,AhS,OQ,AhT,Sr,Yw,AK,AhM,AW,AhN] [3,0x39ec075f9ee1d158f716e2056db000,Am0,Am1,Asf,Ar6,Anm,Am2,Am3,Am4,AnS,AnT,Ak1,0x62eb26d8c06a5f7672fb02ae7c2200,AmE,Ar6,Amq],_lc [Agk,Ao,Ahf,Aq,Ahi,Gs,Bf,Ah,AhD,Ahz,AhS,OQ,AhT,Sr,Yw,Br,.le xk4 (.sub (.mul (2) xv3) YJO),BE,G7] [21,Aw5,Aw5,0x2ebf4d2db5689a95112548912dac7a,0x10e9ea0c9f1c42a28cb6f8ea9d8e00,0x195edf12eeaa63f3d312755fec5500,0x5fd82e4785a02443c80cd7dc277a00,0x24fd5396d267d631c2eaac6886bba00,-0x2d6aacc408ce5f26224db660492aa00,0x2168682f67384eda78a01f719bd780,0x6c175feeb4ece8deb0f38720bdcae,0x17c48d5658cf1df175766eac02bebc,0x2eeb542d3dd5ebf64ebe9055b390dc,-0x1f63c17711c5be3ea07fcc41d8c922,Aoj,0x4eee443ae683e1a13b55def189ec00,0x2d14027af3f6c1c8236244ab1b6d800,0x428f1153cfb1b27152326d858e1c200,0x7ec4b605c2b0287552e5bd735196800],_lc [AiO,Bi,Az,An,Av,Au,Ao,Ahk,Aq,AA,AB,Be,Aiv,Ahx,Ar,DW,G2,Gd,AhA] [3,AlZ,Am7,0x104d89d5d0ae1ff800,0x109a3e2b9a3f976480,0x3520ae16f5b85a9c00,Ayh,Ayh,AlV,Amj,Ami,Am5,0x45135db0bb809f6546,0x13e6871a97e7a59600,Al0,AlU,Ayi,AlW,Ayi],_lc [AiO,Bi,Az,An,Ag,A3,AhB,Aq,Ahi,AO,Gs,Bf,Aiv,DW,Aby,G2,Gd,AaL] [1,Alo,0x297ac72d854ba38400,0x1d80c00c5beeec6e80,0x586dd79fd05f35c280,AlM,0x27e0b7c46bc17b000,Alp,Al8,0x21ee6f967fdb56b800,AlL,Al8,0x2c9311bb263ce289c2,Alt,Als,0x134611f6282ea517f4,Alu,AsC],_lc [AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,AhF,Aiv,Ahx,AbA,G4,I7,EQ,AhA] [3093,AnV,AnY,AnZ,An0,Aqu,Aqu,An1,An2,Am6,An3,An5,An4,Ayj,AnX,0x528e3b038c5ed1d1dcc0,AnW,An6,Ayk],_lc [AiO,Bi,Az,Au,Ahp,Ao,Ahk,Aq,AA,AB,Be,AhF,Aiv,Ahx,Aby,AbA,Qp,AiX,AhA] [3093,AnV,AnY,AnZ,An0,Aqu,Aqu,An1,An2,Am6,An3,An5,An4,Ayj,AnW,AnX,0x31c92d67e0cdae16a1c4,An6,Ayk],_lc [AiO,Bi,DV,Az,An,Ag,Au,A3,Aq,AA,AB,Be,Ahx,Aby,AbA,Ai0,Ai1,AhA] [3,AlZ,0x2524a9decff5e7b9c,Am7,0x8f4e5e338601633f80,0x6f0c0b3201d12afb80,0x252be4eb4236425000,Ax7,AlV,Amj,Ami,Am5,0x1be0ebb071a8b1bc00,0x5d0bb7e4c804b0a88,AlU,0x2529cb59547c6ecd46,AlW,0x14e8b0c4553e854d00],_lc [AiO,Az,An,Ag,AhB,Aq,AB,Ahi,AO,Bf,AiT,AhD,Aby,AbA,Ai0,Ai1,AaL,.le YKA (.sub (.mul (4) YKw) (.k 512))] [3,0x7c7055888fe2ea8c00,0x4b36432b538b066180,0x1094986df711da14780,0x14c61f6e947605fa00,AlV,Ami,Amj,0x802d66c2f9fd0e1400,Amj,AlZ,Aos,Al0,AlU,0x21afdbe62efe507e9d,AlW,0x489b3a7b922c784300,0x31603f194fee947a64],_lc [AiO,Az,Ao,Ahf,Aq,GY,AA,Ahi,Gs,Bf,AgY,AhD,AF,AbA,Ai0,Ai1,AaL,OQ,S3] [5415,Aym,Aqv,Aqv,Ayn,Ayo,Ayp,Ayq,Ayr,Ays,Ayt,Ayu,Ayv,Ayw,Ayx,Ayy,Ayz,AyA,-0x1f3b6fba454bad718dabb],_lc [AiO,Az,Ao,Ahf,Aq,GY,AA,Ahi,Gs,Bf,AiT,AgY,AhD,AF,AbA,Ai1,AaL,OQ,Ai5] [5415,Aym,Aqv,Aqv,Ayn,Ayo,Ayp,Ayq,Ayr,Ays,0x106320a2e5b63b98c21c2,Ayt,Ayu,Ayv,Ayw,Ayy,Ayz,AyA,Ayx]]
theorem AGB:ucx.ucv 18 AGA=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.uAod
open ProximityPrize.SubmissionBinaryLower.uAod
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1->q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2->q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3->q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4->q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5->q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6->q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7->q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8->q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9->q9
open ProximityPrize.SubmissionBinaryLower.ucx renaming f14->w14
open ProximityPrize.SubmissionBinaryLower.ucx renaming f15->w15
open ProximityPrize.SubmissionBinaryLower.ucx renaming f16->w16
open ProximityPrize.SubmissionBinaryLower.ucx renaming f17->w17
open ProximityPrize.SubmissionBinaryLower.ucx renaming f18->w18
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kHA:Rules53 .a 256 ⟨0x73961bbb08e7183de7c7e3b13be00,0x73961bbb08e7183de7c7e3b13be00,-0x2eaa3821b4c06e24f9c3381ca8ec00,0x73961bbb08e7183de7c7e3b13be00,0x101bba5529d1c58e9e651dd340b800,-0x17551c10da6037127ce19c0e547600,0,0,0x335c883d0011f08738523b3bea00d,-0x7fa44fb4d56ed269f6bda04800,0xce2fb7754a7d13ee51db175cd600,0x13547932fefbb9de57ac8a30b4100,-0xe1c08f15d5fe8f1d8752644422724,0x239df1a8ebbd69962571bd626bf12,0x121bd9665c0b848734ec8515576cc,0x19741e9e05803c142b24aa3e2d980,0x525af3c20ff17478e858056e4776⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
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
  ·exact w15 AFX 1 J m h.cz u2 u6 un ezr erz s l d y0
  ·exact w15 AFX 2 J m u8 h.b0 h.so u2 u6 un ezr s l d y0 f1
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0
   ·exact w16 AF5 13 J m n t v3 y h.cz v1 u2 um ut ez az s l c0
   ·rcases h.cash67 with x|⟨x,f0⟩;exact w16 AF5 14 J m n t u8 v3 y h.cz v1 re ut az s l k0 x;exact w16 AF5 15 J m n t u5 u7 h.cz v6 av ez ezr erz v4 s l f0
   ·rcases h.ucJ with ⟨x,f0⟩|⟨x,f0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩
    ·rcases h.cash67 with o|⟨o,j0⟩;exact w16 AF5 16 J m n t u5 v3 y h.cz re ut erz az s l f0 o;exact w16 AF5 17 J m n t y h.cz v1 u2 re ez ezr az s l c0 j0
    ·exact w16 AF5 18 J m n t u8 v3 y h.cz v1 u6 ezr s l c0 f0
    ·rcases h.ucM with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 x o;exact w16 AF5 19 J m n t u8 v5 y h.cz v1 u2 u6 ezr s l l0 o;exact w16 AF7 0 J m n t u5 v3 y u7 h.cz ut erz s l x l0 o;exact w16 AF5 1 J m n t u5 v3 y h.cz v1 ut erz s l x o;exact w16 AF5 4 J m n t u5 y h.cz v1 u6 re un ezr s l o j0;exact w16 AF7 1 J m n t u5 y u7 h.cz ut erz v4 s l x o0 o;exact w16 AF7 2 J m n t u5 y h.cz v1 re ut erz v4 s l x o;exact w16 AF7 3 J m n t y u7 h.cz v1 re ut erz v4 s l x o
    ·rcases h.ufO x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w16 AF7 4 J m n t u5 y u7 h.cz u6 ezr erz s l l0 o j;exact w16 AF5 1 J m n t u5 v3 y h.cz v1 ut erz s l x j;rcases alignedPay with j|⟨j,h0⟩;exact w16 AF7 5 J m n t v3 y u7 h.cz u6 un ezr s l l0 j0 j;exact w16 AF5 4 J m n t u5 y h.cz v1 u6 re un ezr s l j h0;exact w16 AF7 6 J m n t y u7 h.cz re ut ezr erz v4 s l l0 o;rcases alignedPay with j|j;exact w16 AF7 7 J m n t y u7 h.cz u6 ezr erz s l o0 l0 o j;exact w16 AF5 2 J m n t y u7 h.cz v1 re ut ezr erz v4 s l j;rcases alignedPay with j|j;exact w16 AF7 8 J m n t u8 y u7 h.cz u6 ezr erz s l l0 o j;exact w16 AF5 3 J m n t y u7 h.cz v1 re ut ezr erz v4 s l j
    ·exact w16 AF7 9 J m n t v3 y h.cz ut ezr erz s l x o0 l0
    ·rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩
     ·rcases h.ufO x f0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with d0|d0;exact w16 AF7 10 J m n t u5 y u7 h.cz u6 ezr erz s l l0 j d0;exact w16 AF7 11 J m n t u5 v3 h.cz v1 ut ez erz s l x d0;rcases alignedPay with d0|⟨d0,u0⟩;exact w16 AF7 12 J m n t y u7 h.cz u6 re ezr s l l0 o h0 d0;exact w16 AF5 5 J m n t u5 y u7 h.cz v1 u6 un ezr s l d0 u0;exact w16 AF7 13 J m n t u5 y u7 h.cz ut erz v4 s l x l0 j;rcases alignedPay with d0|d0;exact w16 AF7 14 J m n t u5 y u7 h.cz u6 ezr erz s l l0 j d0;exact w16 AF5 2 J m n t y u7 h.cz v1 re ut ezr erz v4 s l d0;rcases alignedPay with d0|d0;exact w16 AF7 15 J m n t u5 y u7 h.cz u6 ezr erz s l l0 j d0;exact w16 AF5 3 J m n t y u7 h.cz v1 re ut ezr erz v4 s l d0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
      rcases h.zero67 with j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 x j;exact w16 AF7 16 J m n t u5 v3 y h.cz un rb ezr s l c0 j0 j;exact w16 AF7 17 J m n t u5 y h.cz ut av erz s l l0 j0 vr j;exact w16 AF7 18 J m n t v5 y h.cz u6 ezr s l l0 j0 ve vr h0;exact w16 AF7 19 J m n t u5 y h.cz u6 ezr erz s l l0 j0 vr j;exact w16 AF7 20 J m n t u5 y h.cz u6 ezr erz s l l0 j0 vr j;exact w16 AF7 21 J m n t u5 y h.cz ut ezr erz s l l0 j0 vr j
    ·rcases h.ufO x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w16 AF7 22 J m n t u5 y u7 h.cz u6 ezr erz s l l0 o j;exact w16 AF5 1 J m n t u5 v3 y h.cz v1 ut erz s l x j;rcases alignedPay with j|⟨j,h0⟩;exact w16 AF7 23 J m n t u5 u7 h.cz u6 ez ezr erz s l l0 j0 j;exact w16 AF5 5 J m n t u5 y u7 h.cz v1 u6 un ezr s l j h0;exact w16 AF7 24 J m n t u5 y u7 h.cz ut ezr erz v4 s l l0 o;rcases alignedPay with j|j;exact w16 AF7 25 J m n t u5 y h.cz u6 re ezr erz s l l0 o j;exact w16 AF5 2 J m n t y u7 h.cz v1 re ut ezr erz v4 s l j;rcases alignedPay with j|j;exact w16 AF7 26 J m n t u5 y u7 h.cz u6 ezr erz s l l0 o j;exact w16 AF5 3 J m n t y u7 h.cz v1 re ut ezr erz v4 s l j
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0;exact w16 AF7 27 J m n t v3 y v1 v6 um ut ez az s l d c0;rcases h.cash67 with x|⟨x,f0⟩;exact w16 AF7 28 J m n t u5 v3 y re um erz az s l d k0 x;exact w16 AF7 29 J m n t y u7 v1 u2 re ezr erz az s l d f0;exact w16 AF7 30 J m n t y u2 ut av ez ezr az v4 s l d c0
  ·exact w16 AF7 31 J m n t v3 y h.cz v1 v6 re rb ez ezr az s l
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with x|⟨x,f0,o0⟩;obtain o|o:=ubS v8 (by decide) 31;exact w15 AFX 3 J m n u8 h.cz u2 ut uk ez kwz s l d x o;rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 x j;obtain d0|d0:=ubS (ubj a) (by decide) 0;exact w17 AGp 1 J m n v5 h.b0 h.so h.cz u2 ut ay s l d c0 x o h0 d0;obtain e0|e0:=step53 k 0;exact w15 AFX 4 J m n h.b0 h.so h.cz u2 ut ez s l d c0 x o e0;exact w14 AFV 0 J m n u8 v5 h.cz u2 ut l d c0 x o e0;exact w16 AF5 6 J m n h.q.hs h.b0 h.so h.cz u2 u6 v6 av ez s l d h0 n0;exact w16 AF9 0 J m n u8 v3 y h.b0 h.so h.cz u6 v6 av s l d h0 n0;exact w16 AF5 6 J m n h.q.hs h.b0 h.so h.cz u2 u6 v6 av ez s l d h0 n0;exact w16 AF9 1 J m n u8 v5 y h.b0 h.so h.cz u2 ut l d x o h0 q0;exact w16 AF9 2 J m n h.q.hs h.b0 h.so h.cz u2 u6 av ez s l d h0 n0 q0;rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 x o;rcases h.uCases with j|⟨j,h0,n0,q0,a1⟩;obtain d0|d0:=ubS v8 (by decide) 31;exact w16 AF9 3 J m n u8 h.cz u2 av uk ez kwz s l d x j0 d0;exact w16 AF9 4 J m n h.b0 h.so h.cz u2 v6 ez az s l d c0 o0 j d0;obtain d0|d0:=ubS v8 (by decide) 31;exact w16 AF9 5 J m n u8 h.cz u2 uk ez kwz s l d j0 j n0 d0;exact w16 AF9 6 J m n u8 h.cz u2 uv uk ez s l d j0 j n0 d0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with x|⟨x,f0⟩;exact w16 AF9 7 J m n y h.b0 h.so h.cz u2 ut av s l d k0 m0 ve x;obtain o|o:=ubS v8 (by decide) 32;exact q5 AFL 0 s c0 ve f0 o;exact w16 AF9 8 J m n u5 v5 y h.cz v6 ut av s l d k0 x o
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with x|⟨x,f0,o0⟩;obtain o|o:=ubS v8 (by decide) 31;exact w15 AFX 5 J m n t u8 u2 ut uk ez kwz s l d x o;rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 x j;obtain d0|d0:=ubS (ubj a) (by decide) 0;obtain e0|e0:=step53 r 64;exact w15 AFX 0 J m n t h.b0 h.so u2 ut s l d c0 x o e0;exact w17 AGp 2 J m n t u8 v5 u2 ut ay s l d c0 x h0 d0 e0;obtain e0|e0:=step53 k 0;obtain g0|g0:=step53 r 64;exact w15 AFX 0 J m n t h.b0 h.so u2 ut s l d c0 x o g0;exact w15 AFX 6 J m n t u8 h.b0 h.so u2 ut ez s l d x e0 g0;exact w14 AFV 1 J m n t u8 v5 u2 ut l d c0 x o e0;exact w16 AF9 9 J m n t h.q.hs h.b0 h.so u2 u6 v6 av ez s l d h0 n0;exact w16 AF9 10 J m n t u8 v5 y h.q.hK u6 av s l d h0 n0 q0;exact w16 AF9 11 J m n t h.q.hs h.b0 h.so u2 v6 ut av ez s l d h0 n0;exact w16 AF9 12 J m n t u8 v5 y h.b0 h.so u2 ut l d x o h0 q0;exact w16 AF9 13 J m n t u8 v5 y h.b0 h.so u2 ut l d x o h0 q0;rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 x o;rcases h.uCases with j|⟨j,h0,n0,q0,a1⟩;obtain d0|d0:=ubS v8 (by decide) 31;exact w16 AF9 14 J m n t u8 u2 av uk ez kwz s l d x j0 d0;exact w15 AFX 7 J m n t u8 h.b0 h.so u2 s l d c0 x j d0;obtain d0|d0:=ubS v8 (by decide) 31;exact w16 AF9 15 J m n t u8 u2 uk ez kwz s l d j0 j n0 d0;obtain e0|e0:=step53 T 10;exact w16 AF9 16 J m n t v5 uk ez s l d c0 j0 j n0 e0;obtain g0|g0:=step53 a 3;obtain r0|r0:=h.byT74 2;exact w15 AFX 8 J m n t u8 u2 av uk l d d0 e0 g0 r0;exact w15 AFX 9 J m n t u8 u2 av uk l d c0 d0 g0 r0;exact w16 AF9 17 J m n t u8 u2 uv uk ez s l d j0 j d0 g0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with x|⟨x,f0⟩;exact w16 AF9 18 J m n t y h.b0 h.so u2 ut av s l d k0 m0 ve x;obtain o|o:=ubS v8 (by decide) 32;exact q5 AFL 0 s c0 ve f0 o;exact w16 AF9 19 J m n t u5 v5 y v6 ut av s l d k0 x o
  ·exact w16 AF9 20 J m n t u8 h.q.ha h.b0 h.so h.cz u2 u6 v6 uv ez kwz s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  have y:=h.pay.floor
  have o:=h.pay.pos
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨s,l⟩|⟨s,l,m⟩|⟨s,l,m⟩|⟨s,l⟩;rcases hf with j|j;exact w17 AGp 3 J h.q.hc h.q.hL n t h.q.hv.1 x h.q.hK h.b0 h.so h.cz y ut uv av hg l j;exact w17 AGp 4 J h.q.hc h.q.hL n t x h.q.ha h.b0 h.so h.cz o d y av hg s l j;rcases hf with j|j;exact w17 AGp 5 J h.q.hc h.q.hL n t x h.q.ha h.q.hs h.cz o y uv hg lf s m j;exact w17 AGp 6 J h.q.hc h.q.hL n t x h.q.ha h.b0 h.so h.cz o y ut av hg l m j;exact w17 AGp 7 J n t x h.q.ha h.b0 h.so h.cz o d y uv cm gr a7 s l m;exact w17 AGp 8 J h.q.hL n t x h.b0 h.cz d y uv av cm ef gr a7 hw s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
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
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with n|n;exact w18 AGB 0 J u6 l u2 u8 h.b0 h.so h.cz s u9 u7 av hg hs lmu xmu wax0 wax1 n;exact w18 AGB 1 J u6 l u5 u2 v0 h.q.hs h.cz u7 um ut av hg hX lmu wax0 wax1 n
   ·rcases nu with n|n;exact w18 AGB 2 J u6 l u2 u8 h.q.hs h.cz s u7 ut av hg hs xmu wax0 wax1 wax3 n;exact w17 AGp 9 J u6 l u5 u2 h.b0 h.so h.cz s uv rb hg hk xmu wax0 wax1 wax3 n
   ·rcases nu with n|n;exact w18 AGB 3 J u6 l u4 u2 u8 v0 h.cz s av rb hg hs lmu xmu wax1 wax3 n;exact w17 AGp 10 J u6 l u4 u2 h.b0 h.so h.cz s u9 uv hg hk lmu xmu wax0 wax3 n
   ·rcases nu with n|n
    ·exact w18 AGB 4 J u6 l u4 u2 u8 v0 h.cz s av rb hs rv lmu xmu wax0 wax2 n
    ·rcases h.vCases with d|⟨d,f0,o0,l0,w0,c1⟩
     ·rcases uca nuq with o|⟨o,j0⟩;exact w18 AGB 5 J l u5 u2 u8 h.b0 h.so h.cz u7 uv cm rb hk g0x0 wax0 wax1 wax2 n o;rcases h.cash67 with j|⟨j,h0⟩;obtain m|m:=step53 k (-1);exact q6 AFN 0 l u5 h.q.hs re ie hk m;obtain x|x:=step53 i 0;obtain g0|g0:=step53 k 0;exact w16 AF9 21 J h.b0 h.so h.cz s re ut cm ie hk g0x0 wax1 wax2 o j x g0;exact w15 AFX 10 J l u4 h.cz s re ut cm g0x0 wax1 wax2 d o j g0;exact w15 AFX 11 J l u2 h.cz s re ut cm g0x0 wax1 wax2 o j m x;rcases h.uCases with m|⟨m,u0,h1,k1,m1⟩;exact w16 AF9 22 J l h.b0 h.so h.cz s re cm hk g0x0 wax1 wax2 d o j m;obtain x|x:=step53 T 7;obtain g0|g0:=h.byT74 1;exact w17 AGp 11 J l h.cz av uk cm ie hk g0x0 wax0 wax1 wax2 d h0 m g0;exact q2 AFH 0 m x g0;obtain g0|g0:=h.byT74 1;exact q3 AFJ 0 u5 uv x g0;exact w15 AFX 12 J l h.cz s re um uk cm g0x0 wax0 wax1 wax2 d g0
     ·have vr:=hv d
      rcases uca nuq with o|⟨o,j0⟩;exact w18 AGB 6 J l u4 u2 h.q.hs h.cz s u9 av cm hk g0x0 wax0 wax1 wax2 n f0 o;obtain j|j:=h.byR74 0;exact q2 Afy 1 l vr j;obtain m|m:=step53 k 2;exact w17 AGp 12 J u4 h.cz s ut av cm ie hk g0x0 wax1 wax2 f0 l0 o j m;exact w16 AF9 23 J l u4 h.cz s u9 av cm ie g0x0 wax1 wax2 f0 o j m
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with n|n
   ·exact w18 AGB 7 J l u4 u2 u8 v0 h.cz s u9 av cm hs hL lmu xmu g0x0 y n
   ·rcases uca nuq with d|⟨d,f0⟩
    ·exact w18 AGB 8 J l u5 u2 h.q.hs h.cz u9 u7 um av cm hk lmu xmu g0x0 y n d
    ·rcases h.bucket hg with o|⟨o,j0⟩|⟨o,j0⟩|⟨o,j0⟩
     ·exact q1 Afw 5 g0x0 o
     ·exact w18 AGB 9 J l u5 u2 v0 h.q.hs h.cz h.limit u7 re av rb xmu g0x0 y d f0 j0
     ·rcases h.vCases with j|⟨j,h0,n0,q0,a1,i1⟩
      ·rcases h.cash67 with m|⟨m,u0⟩;obtain x|x:=step53 k (-1);exact q6 AFN 0 l u5 h.q.hs re ie hk x;obtain g0|g0:=step53 i 0;obtain r0|r0:=step53 k 0;exact w17 AGp 13 J h.b0 h.so h.cz s re ut ie hk xmu y d f0 o j0 m g0 r0;exact w16 AF9 24 J l u4 h.cz s re ut xmu y d f0 o j0 j m r0;exact w16 AF9 25 J l u2 h.cz s re ut xmu y d f0 o j0 m x g0;rcases h.uCases with x|⟨x,b1,n1,j1,e1⟩;exact w17 AGp 14 J l h.b0 h.so h.cz s re hk xmu y d f0 o j0 j m x;obtain g0|g0:=step53 T 7;obtain r0|r0:=h.byT74 1;exact w18 AGB 10 J l u2 h.cz av uk hk xmu y d f0 o j0 j u0 x r0;exact q2 AFH 0 x g0 r0;obtain r0|r0:=h.byT74 1;exact q2 AFH 1 um g0 r0;exact w16 AF9 26 J l u2 h.cz s re uk ur xmu y d f0 o j0 j r0
      ·have vr:=hv j
       obtain m|m:=h.byR74 0;exact q2 Afy 1 l vr m;obtain x|x:=step53 k 2;exact w18 AGB 11 J h.b0 h.so h.cz u7 ut av ie hk xmu y d f0 o j0 h0 q0 m x;exact w16 AF9 27 J l u4 u2 h.cz s ut xmu y d f0 o j0 a1 m x
     ·exact w17 AGp 15 J l u4 u2 v0 h.cz h.limit s ut av cm rv xmu y d f0 j0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact w17 AGp 16 J u6 m n u2 h.q.hs h.cz d u7 av hg hw l wax0 wax1 wax2 wax3
   ·exact q8 AfK 5 u3 n u2 h.b0 h.so hg hw l wax0
   ·exact w17 AGp 17 J u6 s m u3 n u2 h.b0 h.so h.cz u7 u8 av hg l wax0 wax1 wax2
   ·obtain x|x:=h.byR74 114;exact q9 AFT 0 m u3 n u2 h.b0 hg la l wax0 x;rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;exact w16 AF9 28 J u1 s m h.b0 h.so h.cz d ut cm g0x0 wax0 wax1 x t o;obtain j|j:=step53 r 231;exact q8 AFR 0 u3 n h.b0 h.so hg l wax0 t0 j;exact w17 AGp 18 J u6 u1 s m n h.b0 h.so h.cz d ut uv l wax0 wax1 t t0 j;obtain o|o:=h.byR74 115;exact q6 AfG 20 m hg l wax0 f0 l0 o;exact w17 AGp 19 J u1 s m h.q.hi h.cz d ut av cm ie l g0x0 wax0 wax1 f0 o
   ·exact w17 AGp 20 J u6 m u3 n h.b0 h.so h.cz u7 u8 av hg la l wax0 wax1 wax2 wax3
   ·obtain x|x:=step53 r 178;exact w17 AGp 21 J u6 u1 u3 n u2 h.b0 h.cz d u7 av hg la l wax0 wax1 wax2 x;rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;obtain j|j:=step53 k 165;exact q8 AfK 19 u3 n u2 h.b0 h.so hg l wax0 j;obtain d0|d0:=step53 i 0;exact w17 AGp 22 J u6 u1 m h.b0 h.cz d u7 ut av hg la l wax0 wax1 wax2 t d0;exact w15 AFX 13 J u1 m h.cz d ut cm g0x0 wax1 wax2 x t o j d0;exact w17 AGp 23 J u6 u1 m h.q.hi n h.b0 h.so h.cz d av hg l wax0 wax1 wax2 j0 t0;obtain o|o:=step53 r 180;exact q5 AfE 1 hg l wax0 f0 l0 o;exact w17 AGp 24 J u1 m h.q.hi n h.cz d ut uv cm l g0x0 wax0 wax1 wax2 f0 o
   ·rcases h.ubv high with ⟨x,k0⟩|⟨x,k0,s0,m0⟩|⟨x,k0,s0,m0⟩|⟨x,k0,s0,m0,v0⟩|⟨x,k0,s0,m0,v0⟩;rcases h.cash67 with t|⟨t,f0⟩;exact w17 AGp 25 J s v4 u3 n u2 h.cz av cm lm v1 g0x0 wax0 wax1 wax2 k0 t;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;obtain j|j:=h.byR74 84;exact w17 AGp 26 J u6 s m u3 n u2 h.cz u8 av lm u5 wax0 wax1 wax2 f0 j;rcases h.uCases with d0|⟨d0,u0,h1,k1,m1⟩;exact w17 AGp 27 J s m h.cz u8 cm ie lm l g0x0 wax0 wax1 wax2 f0 o j d0;obtain e0|e0:=h.byR74 85;exact w17 AGp 28 J u6 s m u3 n h.cz u8 av lm v1 wax0 wax1 wax2 f0 h1 e0;exact w17 AGp 29 J s m h.cz u8 uv cm ie lm l g0x0 wax0 wax1 wax2 f0 o e0;exact w17 AGp 30 J s m h.cz av cm l u5 v1 g0x0 wax0 wax1 wax2 f0 j0 p0 z0;obtain t|t:=h.byR74 84;exact w17 AGp 31 J u6 s m n u2 h.cz u7 av l u5 wax0 wax1 wax2 k0 m0 t;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;obtain j|j:=step53 p 798;exact w17 AGr 0 J s m h.cz ut cm ie l g0x0 wax0 wax1 wax2 x k0 m0 t j;obtain d0|d0:=step53 a 0;exact w17 AGr 1 J s v4 n h.cz u7 av cm l u5 g0x0 wax0 wax1 wax2 m0 t d0;exact w17 AGr 2 J s h.cz ut cm l g0x0 wax0 wax1 wax2 x k0 s0 t o j d0;exact w17 AGr 3 J s m n h.cz ut av cm l u5 g0x0 wax0 wax1 wax2 m0 o j0;rcases h.vCases with t|⟨t,f0,o0,l0,w0,c1⟩;exact w17 AGr 4 J s m h.cz ut cm lm l g0x0 wax0 wax1 wax2 x k0 m0 t;exact w17 AGr 5 J s m h.cz ut av cm l u5 g0x0 wax0 wax1 wax2 s0 m0 t f0;exact w17 AGp 0 J s v4 u3 n h.cz h.limit u7 av cm u5 v1 g0x0 wax0 wax1 wax2 m0;exact w17 AGp 0 J s v4 u3 n h.cz h.limit u7 av cm u5 v1 g0x0 wax0 wax1 wax2 m0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w17 AGr 6 J u1 s m n u2 h.cz d u8 ut av cm lm v1 g0x0 wax0 wax1
    ·exact w17 AGr 7 J u1 s m n h.cz d u8 av cm lm lb u5 v1 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w17 AGr 8 J u1 s m h.q.hi n h.q.hK h.b0 h.cz d ut av la l u5 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w17 AGr 9 J u1 s m h.q.hi n u2 h.q.hs h.cz d um ut l u5 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w17 AGr 10 J u1 s m n u2 h.q.hs h.cz d u8 ut av cm l u5 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kHj:Rules53 .a 512 ⟨0x4139abf9c8e6ecfc00,0x4139abf9c8e6ecfc00,-0x59acdd5df3bd419a80,0x1a97f9f380837dd400,0x2e76de2612c3d2e400,-0x490ed819934750b800,0,0,0x179fe30cd3d4d4524d,0x714a9988f534e86400,0x13f05be235e0bd800,0x465aeaa94672c5200,-0x2b5e939871d293de3e,0xb9e2b3a4bd4fa6264,0x2b6575ebdd538820c,0x12898ae944dbff55c,0x1efb1df0ca37f1066⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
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
  ·exact w15 AFX 14 J m v2 u5 h.cz u6 v1 re ezr erz s l i0 y0
  ·exact w15 AFX 15 J m v2 u5 u6 v1 re ezr erz s l i0 y0 f1
  ·rcases h.noGPay with c0|⟨c0,k0⟩|c0
   ·exact q8 AFR 1 d u5 u4 h.b0 h.so u2 az s c0
   ·rcases h.cash67 with x|⟨x,f0⟩;exact w16 AF5 7 J m n t u4 h.cz u2 u6 re ut erz az s l k0 x;exact w16 AF5 8 J m n t u8 h.cz u2 u6 re ezr erz az s l k0 f0
   ·rcases h.ucJ with ⟨x,f0⟩|⟨x,f0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩|⟨x,f0,o0,l0⟩;rcases h.cash67 with o|⟨o,j0⟩;exact w16 AF5 7 J m n t u4 h.cz u2 u6 re ut erz az s l f0 o;exact w16 AF5 8 J m n t u8 h.cz u2 u6 re ezr erz az s l f0 j0;exact w17 AGr 11 J m n t u8 h.cz u2 h.oddLimit yn rb ez ezr erz s l c0 f0;rcases h.ucM with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 x o;exact w16 AF9 29 J m n t u8 v2 u4 h.cz u2 ut rb ezr s l l0 o;exact w16 AF9 30 J m n t d u5 v4 h.cz v1 ezr erz s l l0 o;exact w16 AF5 0 J m n t d u5 u4 h.cz u2 v1 ut ezr erz s l o;exact w16 AF5 9 J m n t d u5 h.cz u2 v1 re ezr erz s l o j0;exact w16 AF9 31 J m n t u4 v4 h.cz re ut ezr erz v3 s l o0 o;exact w16 AGb 0 J m n t u4 v4 h.cz u2 re ut ezr erz v3 s l o;exact w16 AGb 1 J m n t u4 v4 h.cz u2 re ut ezr erz v3 s l o;rcases h.zero66 with o|o|o|o;exact q1 Afw 1 x o;exact w16 AGb 2 J m n t u8 v2 u4 v4 h.cz u2 rb ezr s l c0 o;rcases h.ufO x f0 with ⟨j,alignedPay⟩|⟨⟨j,h0⟩,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩|⟨j,alignedPay⟩;rcases alignedPay with y|y;exact w16 AGb 3 J m n t d u5 v4 h.cz v1 ezr erz s l j y;exact w16 AF5 0 J m n t d u5 u4 h.cz u2 v1 ut ezr erz s l y;rcases alignedPay with y|⟨y,u0⟩;exact w16 AF5 10 J m n t d u5 v4 h.cz v1 ezr erz s l h0 y;exact w16 AGb 4 J m n t u5 v4 h.cz u2 v1 re ezr erz s l y u0;exact w16 AGb 5 J m n t v4 h.cz ut ezr erz s l x l0 o j;rcases alignedPay with y|y;exact w16 AGb 6 J m n t d h.cz re ut ezr erz s l x l0 j y;exact w16 AGb 7 J m n t d u4 h.cz u2 re ut ezr erz s l x y;rcases alignedPay with y|y;exact w16 AGb 8 J m n t d h.cz re ut ezr erz s l x l0 j y;exact w16 AGb 9 J m n t d u4 h.cz u2 re ut erz s l x l0 y;rcases h.zero67 with j|j|j|⟨j,h0⟩|j|j|j;exact q1 Afw 1 x j;exact w16 AGb 10 J m n t u8 v2 u4 v4 h.cz rb ezr s l c0 o j;exact w17 AGr 12 J m n t h.cz h.oddLimit re ut av yn erz s l x l0 o j;exact w17 AGr 13 J m n t h.cz h.oddLimit re ut yn ay ezr erz s l o j h0;exact w17 AGr 14 J m n t h.cz h.oddLimit re ut yn ezr erz az s l l0 o j;exact w16 AGb 11 J m n t h.cz re ut av ezr erz s l x l0 o j;exact w16 AGb 12 J m n t h.cz re ut av ez erz s l x l0 o j;exact w16 AGb 13 J m n t d u5 h.cz re ut ez ezr erz s l o0 l0;rcases h.ufO x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w16 AGb 14 J m n t d u5 h.cz v1 un ezr erz s l o j;exact w16 AF5 0 J m n t d u5 u4 h.cz u2 v1 ut ezr erz s l j;rcases alignedPay with j|⟨j,h0⟩;exact w16 AGb 15 J m n t d u5 h.cz v1 re ezr erz s l j0 j;exact w16 AGb 16 J m n t u5 u4 v4 h.cz u2 v1 ezr erz s l j h0;exact w16 AGb 17 J m n t d u4 h.cz re ut ezr erz v3 s l l0 o;rcases alignedPay with j|j;exact w16 AGb 18 J m n t d h.cz re ut ezr erz v3 s l l0 o j;exact w16 AF5 11 J m n t d u4 h.cz u2 re ut ezr erz v3 s l j;rcases alignedPay with j|j;exact w16 AGb 19 J m n t d h.cz re ut ezr erz v3 s l l0 o j;exact w16 AF5 12 J m n t d u4 h.cz u2 re ut ezr erz v3 s l j;rcases h.ufO x f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with j|j;exact w16 AGb 20 J m n t d u5 h.cz v1 re ezr erz s l o j;exact w16 AF5 0 J m n t d u5 u4 h.cz u2 v1 ut ezr erz s l j;rcases alignedPay with j|⟨j,h0⟩;exact w16 AF5 10 J m n t d u5 v4 h.cz v1 ezr erz s l j0 j;exact w16 AF5 9 J m n t d u5 h.cz u2 v1 re ezr erz s l j h0;exact w16 AGb 21 J m n t d u4 h.cz re ut ezr erz v3 s l l0 o;rcases alignedPay with j|j;exact w16 AGb 22 J m n t d h.cz re ut ezr erz v3 s l l0 o j;exact w16 AF5 11 J m n t d u4 h.cz u2 re ut ezr erz v3 s l j;rcases alignedPay with j|j;exact w16 AGb 23 J m n t d h.cz re ut ezr erz v3 s l l0 o j;exact w16 AF5 12 J m n t d u4 h.cz u2 re ut ezr erz v3 s l j
  ·exact w16 AGb 24 J m n t u8 u2 u6 v6 re ut ezr erz az s l i0
  ·exact w16 AGb 25 J m n t h.q.ha h.cz u2 v6 ut ue rb ez ezr az s l
  ·rcases h.vCases with c0|⟨c0,k0,s0,m0,v0,l1⟩
   ·rcases h.fix with x|⟨x,f0,o0⟩;obtain o|o:=h.byR74 63;exact q6 AFN 1 u5 ez kwz s o;rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩|⟨j,h0,n0,q0⟩;exact q1 Afw 1 x j;obtain y|y:=ubS (ubj a) (by decide) 0;obtain e0|e0:=step53 r 128;exact w14 AFV 2 J m n v2 h.q.hK h.cz u6 ut l i0 c0 x o e0;exact w17 AGr 15 J m n v2 h.cz u6 ut ay s l i0 c0 x o h0 y e0;obtain e0|e0:=step53 k 0;obtain g0|g0:=step53 r 128;exact w15 AFX 16 J m n h.b0 h.so h.cz u6 ut s l i0 c0 x o e0 g0;exact w15 AFX 17 J m n u5 h.b0 h.so h.cz u6 ut ez s l i0 x e0 g0;exact w14 AFV 3 J m n u8 v2 h.cz u6 ut l i0 c0 x o e0;exact w16 AGb 26 J m n u8 h.b0 h.so h.cz u6 v6 ut av s l i0 h0 n0 q0;exact w16 AGb 27 J m n u8 v2 u4 h.q.hK h.cz v6 ut av s l i0 h0 n0;exact w16 AGb 28 J m n u8 h.q.hs h.b0 h.so h.cz v6 ut av ez s l i0 h0 n0;exact w16 AGb 29 J m n u8 h.b0 h.so h.cz ut rb ez s l i0 x h0 n0 q0;exact w16 AGb 30 J m n u8 h.b0 h.so h.cz u6 ut av ez s l i0 h0 n0 q0;rcases h.uCases with o|⟨o,j0,t0,p0,z0⟩;obtain j|j:=h.byR74 63;exact q6 AFN 1 u5 ez kwz s j;obtain y|y:=h.byT74 0;exact q2 Afy 2 x o y;obtain e0|e0:=step53 k 0;exact w15 AFX 18 J m n u8 h.b0 h.so h.cz u6 ez s l i0 o j y e0;exact w14 AFV 4 J m n u8 v2 h.cz u6 l i0 c0 o j y e0;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 x j;obtain y|y:=h.byR74 63;exact w16 AGb 31 J m n u8 h.cz u6 uk ez kwz s l i0 o t0 h0 y;obtain e0|e0:=step53 T 10;exact w16 AGd 0 J m n v2 h.cz uk ez s l i0 c0 o t0 h0 y e0;exact w14 AFV 5 J m n u8 v2 h.cz u6 uv uk l i0 c0 y e0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
    rcases h.neg hz with x|⟨x,f0⟩;exact w16 AGd 1 J m n h.b0 h.so h.cz u6 v6 ut av s l i0 k0 m0 ve x;exact w15 AFX 19 J m n v2 h.cz u6 ut kz s l i0 c0 v0 ve f0
  ·exact w15 AFX 20 J m n t u8 h.b0 h.so u6 ut uv uk ez kwz s l i0
  ·exact w15 AFX 21 J m n t u8 h.b0 h.so h.cz u6 ut uv uk ez kwz s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.pay.pos
  have x:=h.q.he.1
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨s,l⟩|⟨s,l,m⟩|⟨s,l,m⟩|⟨s,l⟩;rcases hf with j|j;exact w16 AGd 2 J h.q.hc h.q.hL n h.q.he.2 h.q.hi h.q.hs h.cz t uv uk hg ie lf l j;exact w17 AGr 16 J h.q.hc h.q.hL n x h.q.ha h.q.hs h.b0 h.so h.cz t y av hg lf s l j;rcases hf with j|j;exact w16 AGd 3 J h.q.hc h.q.hL n x h.q.hs h.b0 h.so h.cz t y uv hg ie s m j;exact w17 AGr 17 J h.q.hc h.q.hL n x h.q.ha h.q.hs h.b0 h.so h.cz t y av hg lf l m j;exact w17 AGr 18 J n x h.b0 h.so h.cz t y h.pay.floor ut uv av cm gr a7 s l m;exact w17 AGr 19 J h.q.hL n x h.q.hi h.q.hv.2 h.q.ha h.cz y h.pay.floor uv cm gr a7 hw s l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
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
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact w18 AGB 12 J s l n h.q.hv.1 h.q.ha h.b0 h.so h.cz m u0 av hg hs hL hX wax0 wax1 j;exact w18 AGB 13 J s l n u1 h.q.hK h.q.hs h.cz u2 um ut av hg hX lmu wax0 wax1 j;rcases nu with j|j;exact w18 AGB 14 J s l h.q.ha h.q.hs h.b0 h.so h.cz m u0 av rb hg hs xmu wax0 wax1 wax3 j;exact w17 AGr 20 J s l n u1 h.q.hs h.cz m um ut hg hk xmu wax0 wax1 wax3 j;rcases nu with j|j;exact w18 AGB 15 J s l h.q.ha h.q.hs h.b0 h.so h.cz m u0 av rb hg hs lmu xmu wax0 wax3 j;exact w17 AGr 21 J s l n u1 h.b0 h.so h.cz m um ut hg hk lmu xmu wax0 wax3 j;exact w16 AGd 4 J l n h.b0 h.so h.cz m ut uk ur cm hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;exact w18 AGB 16 J s h.q.hL l n u1 h.q.ha h.q.hK h.cz m u0 av hs lmu xmu g0x0 y j;rcases uca nuq with x|⟨x,f0⟩;exact w18 AGB 17 J l n u1 h.q.hs h.cz u0 u2 um av cm hk lmu xmu g0x0 y j x;rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩;exact q1 Afw 4 g0x0 o;exact w18 AGB 18 J l h.b0 h.so h.cz h.limit m u2 ut av rb hk rv xmu g0x0 y j x d;exact w17 AGr 22 J l n h.b0 h.so h.cz m ut ur ie hk rv xmu y j x o d;exact w18 AGB 19 J l h.b0 h.so h.cz h.limit m u2 ut av cm rb hk rv xmu y j x d
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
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
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact w17 AGr 23 J u3 s t h.q.hs h.b0 h.so h.cz x ut av hg lb m wax0 wax1 wax2 wax3
   ·exact w17 AGr 24 J u3 u0 s t h.q.hs h.b0 h.so h.cz x ut av hg lb m wax0 wax1 wax2
   ·exact w17 AGr 25 J u3 n s t h.q.hs h.b0 h.so h.cz x u2 av hg lb m wax0 wax1 wax2
   ·exact w17 AGr 26 J u3 u0 n s t h.q.hs h.b0 h.so h.cz x u2 av hg lb m wax0 wax1
   ·exact w17 AGr 27 J u3 s t h.q.hs h.b0 h.so h.cz x u2 av hg lb m wax0 wax1 wax2 wax3
   ·obtain d|d:=step53 r 358;obtain l|l:=h.byR74 178;exact q9 AfO 13 u8 u7 h.q.hv.2 t h.b0 hg la m wax0 l;exact q9 AfO 2 u7 t h.b0 h.so hg ie m wax0 d l;rcases h.uCases with l|⟨l,f0,o0,l0,w0⟩;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;obtain j|j:=h.byR74 179;exact w16 AGd 5 J u0 u4 h.b0 h.so h.cz x ut cm g0x0 wax0 wax1 wax2 d l o j;exact w16 AGd 6 J u0 s u4 h.b0 h.so h.cz x ut cm ie g0x0 wax0 wax1 wax2 l j;obtain j|j:=h.byR74 179;exact q6 AfG 12 u8 hg m wax0 j0 p0 j;exact w17 AGr 28 J u3 u0 u8 u4 h.cz x u2 av ie m wax0 wax1 wax2 j0 p0 j;obtain o|o:=step53 k 333;exact w17 AGr 29 J u3 u0 u7 h.b0 h.so h.cz x av hg ie m wax0 wax1 wax2 f0 o0 o;exact w17 AGr 30 J u3 u0 u4 h.b0 h.so h.cz x av hg ie m wax0 wax1 wax2 f0 o0 o
   ·rcases h.ubv high with ⟨d,k0⟩|⟨d,k0,s0,m0⟩|⟨d,k0,s0,m0⟩|⟨d,k0,s0,m0,v0⟩|⟨d,k0,s0,m0,v0⟩;rcases h.cash67 with l|⟨l,f0⟩;exact w17 AGr 31 J n s t h.cz av cm ie lm u1 u6 g0x0 wax0 wax1 wax2 k0 l;exact w17 AGt 0 J n s t h.cz v1 av cm lm u1 u6 g0x0 wax0 wax1 wax2 k0 f0;obtain l|l:=h.byR74 170;obtain o|o:=step53 p 1653;exact q8 AFR 2 u8 u7 h.q.hv.2 t u1 wax0 m0 l o;exact w17 AGt 1 J u3 n t h.cz u2 av hg lm u1 wax0 wax1 wax2 k0 s0 l o;rcases h.vCases with o|⟨o,j0,t0,p0,z0,g1⟩;obtain j|j:=step53 p 1679;exact w17 AGt 2 J n s h.cz ut cm m g0x0 wax0 wax1 wax2 d k0 m0 l o j;exact w17 AGt 3 J n u4 h.cz ut cm ie m g0x0 wax0 wax1 wax2 d k0 l o j;exact w17 AGt 4 J n u4 h.cz ut av cm ie m u1 g0x0 wax0 wax1 wax2 m0 o j0;rcases h.vCases with l|⟨l,f0,o0,l0,w0,c1⟩;exact w17 AGt 5 J n u4 h.cz ut av cm lm m g0x0 wax0 wax1 wax2 d k0 m0 l;exact w17 AGt 6 J n u4 h.cz ut av cm m u1 g0x0 wax0 wax1 wax2 s0 m0 l f0;exact w17 AGt 7 J n s u7 h.q.hv.2 h.cz u2 av cm lm u1 u6 g0x0 wax0 wax1 wax2 m0;exact w17 AGt 8 J n s t h.cz u2 av cm ie lm u6 g0x0 wax0 wax1 wax2 m0 v0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact w17 AGt 9 J u0 n s t h.cz x u2 v1 av cm m u1 u6 g0x0 wax0 wax1
    ·exact w17 AGt 10 J u0 n s h.b0 h.so h.cz x u2 v1 av cm lm u1 u6 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w17 AGt 11 J u0 n s t h.q.hs h.b0 h.so h.cz x u2 av lb m u1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w17 AGt 12 J u0 n s h.q.hs h.b0 h.so h.cz x u2 av la lb m u1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact w17 AGt 13 J u0 n s t h.q.hs h.b0 h.so h.cz x ut av lb m u1 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
