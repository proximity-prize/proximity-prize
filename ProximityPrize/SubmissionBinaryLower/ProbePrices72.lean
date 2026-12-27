import ProximityPrize.SubmissionBinaryLower.EdgePrice70
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.StableP3263
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Pay73J
noncomputable section
theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
theorem XF {p : Prop} (h : False) : p := False.elim h
def xv0:FQ.E:=.v 0
def xv1:FQ.E:=.v 1
def xv2:FQ.E:=.v 2
def xv3:FQ.E:=.v 3
def xv4:FQ.E:=.v 4
def xv5:FQ.E:=.v 5
def xv6:FQ.E:=.v 6
def xv7:FQ.E:=.v 7
def xv8:FQ.E:=.v 8
def xv9:FQ.E:=.v 9
def xv10:FQ.E:=.v 10
def xv11:FQ.E:=.v 11
def xv12:FQ.E:=.v 12
def xv13:FQ.E:=.v 13
def xv14:FQ.E:=.v 14
def xv15:FQ.E:=.v 15
def xv16:FQ.E:=.v 16
def xv17:FQ.E:=.v 17
def xv18:FQ.E:=.v 18
def xv19:FQ.E:=.v 19
def xv20:FQ.E:=.v 20
def xv21:FQ.E:=.v 21
def xv22:FQ.E:=.v 22
def xv23:FQ.E:=.v 23
def xv24:FQ.E:=.v 24
def xv25:FQ.E:=.v 25
def xk0:FQ.E:=.k 0
def xk1:FQ.E:=.k 1
def xk2:FQ.E:=.k 2
def xk3:FQ.E:=.k 3
def xk4:FQ.E:=.k 4
def xk5:FQ.E:=.k 5
def xk6:FQ.E:=.k 6
def xk7:FQ.E:=.k 7
def xk8:FQ.E:=.k 8
def xk9:FQ.E:=.k 9
set_option maxHeartbeats 45000000
set_option maxRecDepth 8000
def Aa:FQ.R:=.eq (.add (.sub xv3 xv4) xv7) xk0
def Ab:FQ.R:=.eq xv2 xk1
def Ac:FQ.R:=.eq xv3 (.sub xv4 xv7)
def Ad:FQ.R:=.le (.add (.add xv6 (.mul (2) xv2)) (.mul (2) xv5)) xv4
def Ae:FQ.R:=.le (.add (.add xv6 xv0) xv2) xk1
def Af:FQ.R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv3) xv7)
def Ag:FQ.R:=.le (.add xv0 xv2) xk1
def Ah:FQ.R:=.le (.add xv0 xv2) xv6
def Ai:FQ.R:=.le (.add xv2 xv5) xk1
def Aj:FQ.R:=.le (.add xv4 xk1) xv7
def Ak:FQ.R:=.le (.add xv6 (.mul (2) xv2)) (.add (.sub xv4 xv7) xv0)
def Al:FQ.R:=.le (.add xv6 xv5) (.add xv4 xv0)
def Am:FQ.R:=.le xk0 (.add (.add xv3 xv7) xv0)
def An:FQ.R:=.le xk0 xv0
def Ao:FQ.R:=.le xk0 xv1
def Ap:FQ.R:=.le xk0 xv10
def Aq:FQ.R:=.le xk0 xv11
def Ar:FQ.R:=.le xk0 xv12
def As:FQ.R:=.le xk0 xv13
def At:FQ.R:=.le xk0 xv14
def Au:FQ.R:=.le xk0 xv15
def Av:FQ.R:=.le xk0 xv2
def Aw:FQ.R:=.le xk0 xv3
def Ax:FQ.R:=.le xk0 xv4
def Ay:FQ.R:=.le xk0 xv5
def Az:FQ.R:=.le xk0 xv6
def AA:FQ.R:=.le xk0 xv8
def AB:FQ.R:=.le xk0 xv9
def AC:FQ.R:=.le xk2 xv0
def AE:FQ.R:=.le xk2 xv4
def AF:FQ.R:=.le (.mul (2) xv2) xv4
def AG:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) xk0
def AH:FQ.R:=.le (.sub (.sub (.mul (2) xv7) xv4) (.mul (6) xv0)) (.mul (4) xv3)
def AI:FQ.R:=.le xv0 xk0
def AJ:FQ.R:=.le xv0 xk1
def AK:FQ.R:=.le xv2 xk0
def AL:FQ.R:=.le xv3 xk0
def AM:FQ.R:=.le xv5 (.add xv3 xv0)
def AN:FQ.R:=.le xv5 xk0
def AO:FQ.R:=.le xv5 xk1
def AP:FQ.R:=.le xv6 xk1
def AQ:FQ.R:=.le xv6 xv4
def AR:FQ.R:=.le xv7 (.add xv4 xv0)
def AS:FQ.R:=.le xv7 (.sub (.add (.mul (2) xv4) xv0) (.mul (4) xv2))
def AT:FQ.R:=.le xv7 xv4
def AU:FQ.R:=.le (.add xk0 xk1) xv0
def AV:FQ.R:=.le (.add xv1 xv0) xk1
def AW:FQ.R:=.le xk1 xv5
def AX:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def AY:FQ.R:=.le xk2 xv1
def AZ:FQ.R:=.le xk2 xv10
def A0:FQ.R:=.le (.mul (2) xv2) (.add xv3 xv0)
def A1:FQ.R:=.le (.mul (2) xv5) (.add xv4 xv0)
def A2:FQ.R:=.le (.mul (2) xv5) xv10
def A3:FQ.R:=.le (.neg xv0) xv3
def A4:FQ.R:=.le xv1 xk0
def A5:FQ.R:=.le xv10 xk0
def A6:FQ.R:=.eq xv15 xk1
def A7:FQ.R:=.eq xv4 xk1
def A8:FQ.R:=.eq xv5 xk1
def A9:FQ.R:=.eq xv6 xk0
def Ba:FQ.R:=.eq xv8 xv11
def Bb:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0)) xv15) xv6) xv9
def Bc:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv1)) xv2) (.sub (.mul (2) xv3) xv4)
def Bd:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv14
def Be:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv15
def Bf:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv16
def Bg:FQ.R:=.le (.add xv2 xv1) xk1
def Bh:FQ.R:=.le xk0 xv16
def Bi:FQ.R:=.le xk0 xv7
def Bj:FQ.R:=.le (.mul (2) xv11) (.mul (3) xv8)
def Bk:FQ.R:=.le (.mul (3) xv7) (.sub (.add (.mul (2) xv4) (.mul (3) xv0)) (.mul (4) xv2))
def Bl:FQ.R:=.le (.mul (5) xv7) (.add (.add (.sub (.add (.mul (4) xv11) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def Bm:FQ.R:=.le (.sub (.mul (2) xv11) xv0) xv4
def Bn:FQ.R:=.le xv1 xv0
def Bo:FQ.R:=.le xv6 xk0
def Bp:FQ.R:=.le xv6 (.sub (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv7) (.mul (4) xv0)) (.mul (4) xv2)) xv1) xv4) xv7)
def Bq:FQ.R:=.eq xv14 xk1
def Br:FQ.R:=.eq xv16 xk1
def Bs:FQ.R:=.eq xv3 xk1
def Bt:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv5) xv6) xv7)
def Bu:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv6) xv2) xv7)
def Bv:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv7) xv3) xv8)
def Bw:FQ.R:=.le (.add xk0 xk1) xv1
def Bx:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv1)) xv3) (.sub (.mul (2) xv4) xv5)
def By:FQ.R:=.le (.add (.sub (.mul (4) xv1) (.mul (3) xv2)) xv3) (.sub (.mul (2) xv4) xv5)
def Bz:FQ.R:=.le (.add (.sub (.mul (4) xv1) (.mul (3) xv2)) xv4) (.sub (.mul (2) xv5) xv6)
def BA:FQ.R:=.le (.add xv0 xv1) xv2
def BB:FQ.R:=.le (.add xv7 xk1) xv5
def BC:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv7) xv6) xv15)
def BD:FQ.R:=.le xk3 xv15
def BE:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv4 xv6)
def BF:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (4) xv10)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def BG:FQ.R:=.le (.sub (.mul (4) xv11) (.mul (2) (.add xv4 xv0))) xv16
def BH:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv9 (.mul (8) xv10)) (.mul (4) xv5)))
def BI:FQ.R:=.le xv0 (.add xk1 (.sub xv0 xv1))
def BJ:FQ.R:=.le xv11 xv4
def BK:FQ.R:=.le xv14 xk1
def BM:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv1) xv3) xv4)
def BN:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv11) xv15) xv4)
def BO:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv11) xv16) xv4)
def BP:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv11))) (.add (.mul (3) (.sub xv15 xv0)) xv6)
def BQ:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv11))) (.add (.mul (3) (.sub xv16 xv0)) xv6)
def BR:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0)) xv14) xv6) xv9
def BS:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0)) xv16) xv6) xv9
def BT:FQ.R:=.le (.add xk0 xk1) xv3
def BU:FQ.R:=.le (.add xk0 xk1) xv6
def BV:FQ.R:=.le (.add (.mul (2) xv11) xv15) (.add xv7 xv4)
def BW:FQ.R:=.le (.add (.sub xv0 (.mul (2) xv1)) xk1) xv2
def BX:FQ.R:=.le (.add xv1 xv0) xv2
def BY:FQ.R:=.le (.add xv1 xv2) xk1
def BZ:FQ.R:=.le (.add xv4 (.mul (2) xv7)) (.mul (2) xv14)
def B0:FQ.R:=.le (.add xv4 (.mul (2) xv7)) (.mul (2) xv15)
def B1:FQ.R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv7) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv16) xv0)
def B2:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv14)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def B3:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def B4:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def B5:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv14)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def B6:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def B7:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def B8:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def B9:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def Ca:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv14) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def Cb:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv14) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def Cc:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv14) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def Cd:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv14) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def Ce:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv7) xv6) xv16)
def Cf:FQ.R:=.le xk3 xv2
def Cg:FQ.R:=.le xk3 xv7
def Ch:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv13
def Ci:FQ.R:=.le (.mul (4) (.add xk0 xk1)) (.sub xv10 (.mul (2) xv5))
def Cj:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv15 (.mul (2) xv11)) xv7) xv4)) xv16
def Ck:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv16 (.mul (2) xv11)) xv7) xv4)) xv17
def Cl:FQ.R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv16)
def Cm:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (40) xv4)) (.mul (10) xv14)) xk2) (.mul (3) (.add (.add xv9 (.k 34)) (.mul (31) xv0)))
def Cn:FQ.R:=.le (.sub (.mul (2) xv7) (.mul (2) xv0)) xv14
def Co:FQ.R:=.le (.sub (.mul (4) xv11) (.mul (2) (.add xv4 xv0))) xv15
def Cp:FQ.R:=.le (.sub (.mul (4) xv11) (.mul (2) (.add xv4 xv0))) xv17
def Cq:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv9
def Cr:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv15))) (.mul (2) xv9)
def Cs:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def Ct:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def Cu:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (10) (.add (.sub (.sub (.mul (7) xv14) (.mul (12) xv7)) (.mul (4) xv4)) xk3))) (.mul (2) xv9)
def Cv:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.add (.sub (.mul (3) xv4) (.mul (2) xv14)) xk3))) (.mul (2) xv9)
def Cw:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.add (.sub (.sub (.mul (3) xv14) (.mul (5) xv7)) (.mul (2) xv4)) xk1))) (.mul (2) xv9)
def Cx:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def Cy:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.sub (.add xv14 xk3) (.mul (4) xv7)))) (.mul (2) xv9)
def Cz:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (10) (.add (.sub (.sub (.mul (7) xv15) (.mul (12) xv7)) (.mul (4) xv4)) xk3))) (.mul (2) xv9)
def CA:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) xk3))) (.mul (2) xv9)
def CB:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.sub (.mul (3) xv15) (.mul (5) xv7)) (.mul (2) xv4)) xk1))) (.mul (2) xv9)
def CC:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def CD:FQ.R:=.le (.sub xv0 xv1) (.mul (2) xk0)
def CE:FQ.R:=.le (.sub xv1 (.mul (2) xv0)) (.mul (4) xk0)
def CF:FQ.R:=.le (.sub xv1 xv0) (.mul (2) xk0)
def CG:FQ.R:=.le xv14 (.add (.add (.mul (2) xv4) xv0) xk1)
def CH:FQ.R:=.le xv15 (.add (.add (.mul (2) xv4) xv0) xk1)
def CI:FQ.R:=.le xv15 xk1
def CJ:FQ.R:=.le xv16 xk1
def CK:FQ.R:=.le xv2 (.sub xv0 (.mul (2) xv1))
def CL:FQ.R:=.le xv3 (.sub xv14 (.mul (2) xv7))
def CM:FQ.R:=.le xv7 xk0
def CN:FQ.R:=.eq xv1 (.sub (.add (.mul (2) xv0) xv2) xv3)
def CO:FQ.R:=.eq xv3 (.sub (.add (.mul (2) xv4) xv5) xv6)
def CP:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv4) xv5) xv3)
def CQ:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv4))) (.add (.mul (3) (.sub xv5 xv1)) xv2)
def CR:FQ.R:=.le (.add (.add xv1 xv2) xv0) xk1
def CS:FQ.R:=.le (.add xk0 xk1) xv4
def CT:FQ.R:=.le (.add (.mul (2) xv11) xv16) (.add xv7 xv4)
def CU:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv3)) xv2) (.sub (.mul (2) xv4) xv5)
def CV:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (18) xv10)) (.mul (10) xv5)) xv9
def CW:FQ.R:=.le (.add xv4 xv0) xv5
def CX:FQ.R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv7) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv15) xv0)
def CY:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add xv14 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv7))))
def CZ:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv15)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def C0:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def C1:FQ.R:=.le xk0 (.add (.add xv3 xv4) xv2)
def C2:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv15) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def C3:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv15) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def C4:FQ.R:=.le xk3 xv5
def C5:FQ.R:=.le xk4 (.sub (.mul (2) xv5) xv2)
def C6:FQ.R:=.le (.mul (4) xv11) xv13
def C7:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv16) xk0
def C8:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (4) xv10)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def C9:FQ.R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv15)
def Da:FQ.R:=.le (.sub (.mul (2) xv7) (.mul (2) xv0)) xv15
def Db:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv9
def Dc:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv16))) (.mul (2) xv9)
def Dd:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.sub (.add xv15 xk3) (.mul (4) xv7)))) (.mul (2) xv9)
def De:FQ.R:=.le xv3 xk1
def Df:FQ.R:=.le xv3 (.sub xv15 (.mul (2) xv7))
def Dg:FQ.R:=.le xv7 (.neg xk1)
def Dh:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) (.k 64))
def Di:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) (.k 64))
def Dj:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (4) (.k 64))
def Dk:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) (.k 64))
def Dl:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (6) (.k 64))
def Dm:FQ.R:=.eq xv0 (.sub (.add (.mul (2) xv1) xv2) xv3)
def Dn:FQ.R:=.eq xv1 xk1
def Do:FQ.R:=.eq xv11 (.k 64)
def Dp:FQ.R:=.eq xv11 (.mul (2) (.k 64))
def Dq:FQ.R:=.eq xv11 (.mul (3) (.k 64))
def Dr:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv2) xv3) xv1)
def Ds:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv6) xv1) xv8)
def Dt:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv1))) (.add (.mul (3) (.sub xv2 xv3)) xv4)
def Du:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv2))) (.add (.mul (3) (.sub xv3 xv4)) xv0)
def Dv:FQ.R:=.le (.add xk0 xk1) xv2
def Dw:FQ.R:=.le (.add xk0 xk1) xv7
def Dx:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv2)) xv1) (.sub (.mul (2) xv3) xv4)
def Dy:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (18) xv10)) (.mul (10) xv5)) xv9
def Dz:FQ.R:=.le (.add xv3 xv0) xv7
def DA:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add xv14 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv7))))
def DB:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def DC:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add xv15 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv7))))
def DD:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def DE:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv15) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def DF:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv15) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def DG:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv0) xv3) (.mul (2) xv2))
def DH:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv0) xv7) (.mul (2) xv4))
def DI:FQ.R:=.le xk2 xv16
def DJ:FQ.R:=.le xk3 xv16
def DK:FQ.R:=.le xk4 (.sub (.mul (2) xv4) xv1)
def DL:FQ.R:=.le (.k 512) xv1
def DM:FQ.R:=.le (.k 64) xv11
def DN:FQ.R:=.le (.mul (-2) (.k 512)) xv13
def DO:FQ.R:=.le (.mul (-2) (.k 64)) xv14
def DP:FQ.R:=.le (.mul (-6) (.k 64)) xv14
def DQ:FQ.R:=.le (.mul (2) (.add (.k 179) xk1)) (.sub xv4 xv6)
def DR:FQ.R:=.le (.mul (2) (.k 64)) xv11
def DS:FQ.R:=.le (.mul (4) (.k 64)) xv8
def DT:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def DU:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def DV:FQ.R:=.le (.neg (.k 512)) xv12
def DW:FQ.R:=.le (.neg (.k 512)) xv13
def DX:FQ.R:=.le (.neg (.k 64)) xv12
def DY:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv3) xv2) xk1) xv0) xv5) (.sub (.add (.mul (3) xv0) xv4) (.mul (2) xv1))
def DZ:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv15) xk0
def D0:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (4) xv10)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def D1:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (40) xv4)) (.mul (10) xv15)) xk2) (.mul (3) (.add (.add xv9 (.k 34)) (.mul (31) xv0)))
def D2:FQ.R:=.le (.sub xv11 (.k 64)) xv8
def D3:FQ.R:=.le (.sub xv15 xv16) (.mul (2) xk0)
def D4:FQ.R:=.le xv1 xv2
def D5:FQ.R:=.le xv15 (.add xk1 (.sub xv15 xv16))
def D6:FQ.R:=.le xv15 xk0
def D7:FQ.R:=.le xv15 (.mul (2) xv4)
def D8:FQ.R:=.le xv16 (.k 64)
def D9:FQ.R:=.le xv16 (.mul (2) (.k 64))
def Ea:FQ.R:=.le xv2 (.sub (.add (.mul (2) xv3) xv1) (.mul (4) xv4))
def Eb:FQ.R:=.le xv4 xk1
def Ec:FQ.R:=.le xv8 xk1
def Ed:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 512)
def Ee:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 64)
def Ef:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) (.k 512))
def Eg:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) (.k 512))
def Eh:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (4) (.k 512))
def Ei:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) (.k 512))
def Ej:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (6) (.k 512))
def Ek:FQ.R:=.eq xv1 (.sub (.add (.mul (2) xv2) xv3) xv0)
def El:FQ.R:=.eq xv1 (.sub (.add (.mul (2) xv2) xv3) xv4)
def Em:FQ.R:=.eq xv11 (.k 512)
def En:FQ.R:=.eq xv11 (.mul (2) (.k 512))
def Eo:FQ.R:=.eq xv11 (.mul (3) (.k 512))
def Ep:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv3) xv5) xv6)
def Er:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv5))) (.add (.mul (3) (.sub xv3 xv2)) xv0)
def Es:FQ.R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def Et:FQ.R:=.le (.add (.add (.sub (.mul (8) xv4) (.mul (4) xv5)) xv6) xv0) (.sub (.add (.k 34) (.mul (31) xv2)) xk1)
def Eu:FQ.R:=.le (.add (.k 158) xk1) xv9
def Ev:FQ.R:=.le (.add xk2 xk1) xv3
def Ew:FQ.R:=.le (.add (.k 358) xk1) xv4
def Ex:FQ.R:=.le (.add (.k 512) xv6) xv4
def Ey:FQ.R:=.le (.add (.k 64) xv6) xv4
def Ez:FQ.R:=.le (.add (.neg xk1) xk1) xv3
def EA:FQ.R:=.le (.add (.sub (.mul (4) xv6) (.mul (3) xv5)) xv4) (.sub (.mul (2) xv7) xv1)
def EB:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv9 (.mul (8) xv10)) (.mul (4) xv5)))
def EC:FQ.R:=.le (.add (.sub xv1 (.mul (2) xv2)) xk1) xv0
def ED:FQ.R:=.le (.add xv0 xk1) xv1
def EE:FQ.R:=.le (.add xv0 xv1) xk1
def EF:FQ.R:=.le (.add xv3 xv0) xv4
def EG:FQ.R:=.le (.add xv5 xv6) xk1
def EH:FQ.R:=.le xk0 xv17
def EI:FQ.R:=.le xk3 xv14
def EJ:FQ.R:=.le xk4 (.sub (.mul (2) xv3) xv7)
def EK:FQ.R:=.le (.k 512) xv11
def EL:FQ.R:=.le (.k 512) xv6
def EM:FQ.R:=.le (.k 64) xv6
def EN:FQ.R:=.le (.mul (-2) (.k 64)) xv13
def EO:FQ.R:=.le (.mul (-3) (.k 64)) xv14
def EP:FQ.R:=.le (.mul (-6) (.k 512)) xv14
def EQ:FQ.R:=.le (.mul (0) (.k 512)) xv14
def ER:FQ.R:=.le (.mul (0) (.k 64)) xv14
def ES:FQ.R:=.le (.mul (2) (.add (.k 10) xk1)) (.sub xv4 xv6)
def ET:FQ.R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv4 xv6)
def EU:FQ.R:=.le (.mul (2) (.add (.k 22) xk1)) (.sub xv4 xv6)
def EV:FQ.R:=.le (.mul (2) (.k 512)) xv11
def EW:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def EX:FQ.R:=.le (.mul (2) (.k 64)) xv13
def EY:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def EZ:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def E0:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (-2) (.k 64))
def E1:FQ.R:=.le (.mul (4) (.k 512)) xv8
def E2:FQ.R:=.le (.mul (4) (.k 64)) xv11
def E3:FQ.R:=.le (.mul (7) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def E4:FQ.R:=.le (.mul (8) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def E5:FQ.R:=.le (.neg (.k 64)) xv13
def E6:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv1) xv2) xk1) xv3) xv4) (.sub (.add (.mul (3) xv3) xv5) (.mul (2) xv0))
def E7:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv16) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def E8:FQ.R:=.le (.sub (.mul (2) xv5) (.mul (2) xv2)) xv6
def E9:FQ.R:=.le (.sub xv0 (.mul (2) xv1)) (.mul (4) xk0)
def Fa:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) xk0)
def Fb:FQ.R:=.le (.sub xv11 (.k 512)) xv8
def Fc:FQ.R:=.le (.sub xv15 xv16) xv15
def Fd:FQ.R:=.le (.sub xv16 xv17) (.mul (2) xk0)
def Fe:FQ.R:=.le (.sub xv16 xv17) xv16
def Ff:FQ.R:=.le xv0 (.sub xv1 (.mul (2) xv2))
def Fg:FQ.R:=.le xv1 (.add xk1 (.sub xv1 xv2))
def Fh:FQ.R:=.le xv16 (.add xk1 (.sub xv16 xv17))
def Fi:FQ.R:=.le xv16 xk0
def Fj:FQ.R:=.le xv16 (.mul (3) (.k 64))
def Fk:FQ.R:=.le xv17 (.k 64)
def Fl:FQ.R:=.le xv17 (.mul (2) (.k 64))
def Fm:FQ.R:=.le xv17 (.mul (3) (.k 64))
def Fn:FQ.R:=.le xv2 (.sub (.add (.mul (2) xv1) xv0) (.mul (4) xv5))
def Fo:FQ.R:=.le xv4 xk0
def Fp:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (10) (.k 64))
def Fq:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.k 64))
def Fr:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (1) (.k 64))
def Fs:FQ.R:=.eq xv0 xk1
def Ft:FQ.R:=.eq xv0 (.k 64)
def Fu:FQ.R:=.eq xv2 (.k 64)
def Fv:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv1) xv0) xv3)
def Fw:FQ.R:=.eq xv4 (.k 64)
def Fx:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv5) xv7) xv8)
def Fy:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv6) xv7) xv8)
def Fz:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv7) xv1) xv4)
def FA:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv3) xv2) xv4)
def FB:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv6) xv1) xv5)
def FC:FQ.R:=.eq xv8 xk1
def FE:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv3))) (.add (.mul (3) (.sub xv2 xv1)) xv5)
def FF:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv6))) (.add (.mul (3) (.sub xv1 xv3)) xv4)
def FG:FQ.R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def FH:FQ.R:=.le (.add xk0 xk1) xv16
def FI:FQ.R:=.le (.add (.k 170) xk1) xv4
def FJ:FQ.R:=.le (.add (.k 21) xk1) xv4
def FK:FQ.R:=.le (.add (.k 42) xk1) xv3
def FL:FQ.R:=.le (.add (.k 42) xk1) xv4
def FM:FQ.R:=.le (.add (.k 44) xk1) xv4
def FN:FQ.R:=.le (.add (.k 53) xk1) xv3
def FO:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv2)) xv6) (.sub (.mul (2) xv3) xv5)
def FP:FQ.R:=.le (.add xv1 xv0) xv5
def FR:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv17
def FS:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv8
def FT:FQ.R:=.le (.add xv2 xv0) xk1
def FU:FQ.R:=.le (.add xv2 xv0) xv6
def FV:FQ.R:=.le (.add xv4 xk1) xv5
def FW:FQ.R:=.le (.add xv4 (.mul (2) xv7)) (.mul (2) xv8)
def FX:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv6) xv5) xv2)
def FY:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv7) xv6) xv8)
def FZ:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv6) xv3) xv0) xv5)
def F0:FQ.R:=.le xk0 (.sub xv16 xv17)
def F1:FQ.R:=.le xk1 xv0
def F2:FQ.R:=.le xk2 (.add xv4 xv0)
def F3:FQ.R:=.le xk2 xv15
def F4:FQ.R:=.le xk2 xv9
def F5:FQ.R:=.le (.k 256) xv1
def F6:FQ.R:=.le (.k 256) xv5
def F7:FQ.R:=.le (.k 256) xv6
def F8:FQ.R:=.le xk3 xv8
def F9:FQ.R:=.le (.k 512) xv5
def Ga:FQ.R:=.le (.k 512) xv7
def Gb:FQ.R:=.le (.k 64) xv1
def Gc:FQ.R:=.le (.mul (-2) (.k 256)) xv13
def Gd:FQ.R:=.le (.mul (-2) (.k 512)) xv14
def Ge:FQ.R:=.le (.mul (-2) (.k 64)) xv15
def Gf:FQ.R:=.le (.mul (-3) (.k 512)) xv14
def Gg:FQ.R:=.le (.mul (-4) (.k 512)) xv14
def Gh:FQ.R:=.le (.mul (-4) (.k 64)) xv14
def Gi:FQ.R:=.le (.mul (-4) (.k 64)) xv15
def Gj:FQ.R:=.le (.mul (-6) (.k 64)) xv15
def Gk:FQ.R:=.le (.mul (0) (.k 64)) xv15
def Gl:FQ.R:=.le (.mul (11) (.k 64)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Gm:FQ.R:=.le (.mul (17) (.k 64)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Gn:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv15 xv16)
def Go:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv16 xv17)
def Gp:FQ.R:=.le (.mul (2) (.add (.k 31) xk1)) (.sub xv4 xv6)
def Gq:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Gr:FQ.R:=.le (.mul (2) (.k 64)) xv0
def Gs:FQ.R:=.le (.mul (2) xv5) xv9
def Gt:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv14
def Gu:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (15) (.k 64))
def Gv:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (9) (.k 64))
def Gw:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 64))
def Gx:FQ.R:=.le (.mul (4) (.k 512)) xv11
def Gy:FQ.R:=.le (.mul (4) (.k 64)) xv13
def Gz:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv16 (.mul (2) xv11)) xv7) xv4)) xv18
def GA:FQ.R:=.le (.mul (4) xv11) xv16
def GB:FQ.R:=.le (.mul (5) xv7) (.add (.add (.sub (.add (.mul (4) xv12) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def GC:FQ.R:=.le (.neg (.k 256)) xv12
def GD:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv15) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def GF:FQ.R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) xk1
def GG:FQ.R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv8)
def GH:FQ.R:=.le (.sub (.mul (2) xv10) xv0) xv4
def GI:FQ.R:=.le (.sub (.mul (2) xv12) xv0) xv4
def GJ:FQ.R:=.le (.sub (.mul (2) xv7) (.mul (2) xv0)) xv8
def GK:FQ.R:=.le (.sub (.mul (4) xv11) (.mul (2) (.add xv4 xv0))) xv18
def GM:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv7) (.mul (4) xv3)) xv5) xv0)) (.mul (15) xv0)) (.mul (42) xv2)) (.k 31)) (.mul (15) xv5)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv6) xv3) xk1) xv0) xv5))) (.mul (2) xv8)
def GN:FQ.R:=.le (.sub xv1 xv2) xv1
def GO:FQ.R:=.le (.sub xv16 (.k 64)) xv13
def GP:FQ.R:=.le (.sub xv17 (.k 64)) xv13
def GQ:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 21))
def GR:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 22))
def GS:FQ.R:=.le (.sub xv8 xv0) (.mul (2) (.k 178))
def GU:FQ.R:=.le xv10 (.k 10)
def GV:FQ.R:=.le xv10 xv4
def GW:FQ.R:=.le xv12 xv4
def GX:FQ.R:=.le xv14 (.mul (2) xv4)
def GY:FQ.R:=.le xv16 (.add (.add (.mul (2) xv4) xv0) xk1)
def GZ:FQ.R:=.le xv16 (.mul (2) (.k 512))
def G0:FQ.R:=.le xv16 (.sub (.mul (4) xv11) (.k 64))
def G1:FQ.R:=.le xv17 (.k 256)
def G2:FQ.R:=.le xv17 (.k 512)
def G3:FQ.R:=.le xv17 (.mul (2) (.k 256))
def G4:FQ.R:=.le xv17 (.mul (2) (.k 512))
def G5:FQ.R:=.le xv2 (.add xv3 xv7)
def G6:FQ.R:=.le xv2 xk1
def G7:FQ.R:=.le xv3 xk2
def G8:FQ.R:=.le xv3 (.k 53)
def G9:FQ.R:=.le xv3 (.neg xk1)
def Ha:FQ.R:=.le xv3 (.sub xv8 (.mul (2) xv7))
def Hb:FQ.R:=.le xv4 (.add xv5 xv1)
def Hc:FQ.R:=.le xv5 (.add xv7 xv2)
def Hd:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 32)
def He:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) (.k 32))
def Hf:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) (.k 32))
def Hg:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (4) (.k 32))
def Hh:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) (.k 32))
def Hi:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (5) (.k 256))
def Hj:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.k 512)
def Hk:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (0) (.k 64))
def Hl:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (1) (.k 256))
def Hm:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (2) (.k 512))
def Hn:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (5) (.k 256))
def Ho:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (5) (.k 512))
def Hp:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (5) (.k 512))
def Hq:FQ.R:=.eq xv1 (.k 64)
def Hr:FQ.R:=.eq xv1 (.sub (.add (.mul (2) xv7) xv2) xv5)
def Hs:FQ.R:=.eq xv11 (.k 32)
def Ht:FQ.R:=.eq xv11 (.mul (2) (.k 32))
def Hu:FQ.R:=.eq xv11 (.mul (3) (.k 32))
def Hv:FQ.R:=.eq xv11 xv13
def Hw:FQ.R:=.eq xv17 xk1
def Hx:FQ.R:=.eq xv3 (.k 64)
def Hy:FQ.R:=.eq xv3 (.sub (.add (.mul (2) xv6) xv5) xv2)
def Hz:FQ.R:=.eq xv4 xk0
def HA:FQ.R:=.eq xv5 (.k 64)
def HB:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv1) xv2) xv0)
def HC:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv4) xv2) xv8)
def HD:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv13) xv8) xv4)
def HE:FQ.R:=.eq xv8 xv10
def HF:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv6))) (.add (.mul (3) (.sub xv5 xv1)) xv4)
def HG:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv13))) (.add (.mul (3) (.sub xv8 xv0)) xv6)
def HH:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv3))) (.add (.mul (3) (.sub xv5 xv2)) xv0)
def HI:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv3))) (.add (.mul (3) (.sub xv2 xv1)) xv4)
def HJ:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv4))) (.add (.mul (3) (.sub xv3 xv2)) xv0)
def HK:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv3))) (.add (.mul (3) (.sub xv1 xv4)) xv5)
def HL:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv0) (.mul (4) xv1)) (.k 34)) (.mul (31) xv2)) xv3) xv4) xv5
def HM:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0)) xv17) xv6) xv9
def HN:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0)) xv8) xv6) xv12
def HO:FQ.R:=.le (.add xk0 xk1) xv15
def HQ:FQ.R:=.le (.add (.k 1653) xk1) xv9
def HR:FQ.R:=.le (.add (.k 1679) xk1) xv9
def HS:FQ.R:=.le (.add (.k 21) xk1) xv3
def HT:FQ.R:=.le (.add (.k 22) xk1) xv4
def HU:FQ.R:=.le (.add (.k 256) xv6) xv4
def HV:FQ.R:=.le (.add (.k 30) xk1) xv9
def HW:FQ.R:=.le (.add (.k 32) xv6) xv4
def HX:FQ.R:=.le (.add (.k 333) xk1) xv3
def HY:FQ.R:=.le (.add (.k 35) xk1) xv3
def HZ:FQ.R:=.le (.add (.k 52) xk1) xv3
def H0:FQ.R:=.le (.add (.k 57) xk1) xv4
def H1:FQ.R:=.le (.add (.k 69) xk1) xv3
def H2:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def H3:FQ.R:=.le (.add (.mul (2) xv0) xv4) (.add xv3 xv2)
def H4:FQ.R:=.le (.add (.mul (2) xv13) xv8) (.add xv7 xv4)
def H5:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (18) xv10)) (.mul (10) xv5)) xv12
def H6:FQ.R:=.le (.add (.sub xv14 (.mul (2) xv7)) xk1) xv3
def H7:FQ.R:=.le (.add (.sub xv15 (.mul (2) xv7)) xk1) xv3
def H8:FQ.R:=.le (.add (.sub xv8 (.mul (2) xv7)) xk1) xv3
def H9:FQ.R:=.le (.add xv0 xv3) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv5) xv6) (.mul (3) xv7)) (.mul (4) xv1)) xv3) xv2) xv7)
def Ia:FQ.R:=.le (.add xv1 xv0) xv4
def Ib:FQ.R:=.le (.add xv2 xv0) xv3
def Ic:FQ.R:=.le (.add xv3 xv0) xk1
def Ie:FQ.R:=.le (.add xv4 (.mul (2) xv7)) (.mul (2) xv16)
def If:FQ.R:=.le (.add xv4 xv0) xk1
def Ig:FQ.R:=.le (.add xv4 xv8) xk1
def Ih:FQ.R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv7) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv17) xv0)
def Ii:FQ.R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv7) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv8) xv0)
def Ij:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add xv15 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv7))))
def Ik:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv16)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def Il:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def Io:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def Ip:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv16) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def Iq:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv16) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def Ir:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv2) xv3) xv4) xv5)
def Is:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv7) xv6) xv17)
def It:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv5) xv1) xv3) xv2)
def Iu:FQ.R:=.le xk0 (.sub xv15 xv16)
def Iv:FQ.R:=.le xk0 (.sub xv8 xv9)
def Iw:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv0) xv1) (.mul (2) xv2))
def Ix:FQ.R:=.le (.k 256) xv0
def Iy:FQ.R:=.le xk3 xv17
def Iz:FQ.R:=.le xk3 xv3
def IA:FQ.R:=.le xk3 xv6
def IB:FQ.R:=.le (.k 32) xv1
def IC:FQ.R:=.le (.k 32) xv11
def ID:FQ.R:=.le (.k 32) xv6
def IE:FQ.R:=.le (.k 32) xv7
def IF:FQ.R:=.le xk4 (.sub (.mul (2) xv1) xv3)
def IG:FQ.R:=.le (.k 512) xv0
def IH:FQ.R:=.le (.k 64) xv0
def II:FQ.R:=.le (.k 64) xv3
def IJ:FQ.R:=.le (.mul (-12) (.k 64)) xv13
def IK:FQ.R:=.le (.mul (-12) (.k 64)) xv14
def IL:FQ.R:=.le (.mul (-2) (.k 256)) xv14
def IM:FQ.R:=.le (.mul (-2) (.k 32)) xv13
def IN:FQ.R:=.le (.mul (-2) (.k 512)) xv12
def IP:FQ.R:=.le (.mul (-4) (.k 32)) xv14
def IQ:FQ.R:=.le (.mul (-4) (.k 64)) xv13
def IR:FQ.R:=.le (.mul (-8) (.k 64)) xv13
def IS:FQ.R:=.le (.mul (-9) (.k 64)) xv14
def IT:FQ.R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv1 xv2)
def IU:FQ.R:=.le (.mul (2) (.add (.k 11) xk1)) (.sub xv4 xv6)
def IV:FQ.R:=.le (.mul (2) (.add (.k 14) xk1)) (.sub xv4 xv6)
def IW:FQ.R:=.le (.mul (2) (.add (.k 170) xk1)) (.sub xv4 xv6)
def IX:FQ.R:=.le (.mul (2) (.add (.k 178) xk1)) (.sub xv8 xv7)
def IY:FQ.R:=.le (.mul (2) (.add (.k 20) xk1)) (.sub xv4 xv6)
def IZ:FQ.R:=.le (.mul (2) (.add (.k 341) xk1)) (.sub xv4 xv6)
def I0:FQ.R:=.le (.mul (2) (.add (.k 63) xk1)) (.sub xv4 xv6)
def I1:FQ.R:=.le (.mul (2) (.add xk7 xk1)) (.sub xv4 xv6)
def I2:FQ.R:=.le (.mul (2) (.add (.k 85) xk1)) (.sub xv4 xv6)
def I3:FQ.R:=.le (.mul (2) (.k 256)) xv11
def I4:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def I5:FQ.R:=.le (.mul (2) (.k 32)) xv11
def I6:FQ.R:=.le (.mul (2) (.k 32)) xv12
def I7:FQ.R:=.le (.mul (2) (.k 512)) xv12
def I8:FQ.R:=.le (.mul (2) (.k 64)) xv12
def I9:FQ.R:=.le (.mul (2) (.k 64)) xv14
def Ja:FQ.R:=.le (.mul (2) xv10) (.mul (3) xv8)
def Jb:FQ.R:=.le (.mul (2) xv13) (.mul (3) xv11)
def Jc:FQ.R:=.le (.mul (3) (.k 256)) xv14
def Jd:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Je:FQ.R:=.le (.mul (3) (.k 512)) xv13
def Jf:FQ.R:=.le (.mul (3) (.k 512)) xv14
def Jg:FQ.R:=.le (.mul (4) (.add xk0 xk1)) (.sub xv9 (.mul (2) xv5))
def Jh:FQ.R:=.le (.mul (4) (.add xk1 xk1)) (.sub xv10 (.mul (2) xv5))
def Ji:FQ.R:=.le (.mul (4) (.add (.k 23) xk1)) (.sub xv10 (.mul (2) xv5))
def Jj:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (-2) (.k 512))
def Jk:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 512))
def Jl:FQ.R:=.le (.mul (4) (.k 32)) xv12
def Jm:FQ.R:=.le (.mul (4) (.k 32)) xv8
def Jn:FQ.R:=.le (.mul (4) (.k 512)) xv12
def Jo:FQ.R:=.le (.mul (4) xv0) xv1
def Jp:FQ.R:=.le (.mul (4) xv12) xv14
def Jq:FQ.R:=.le (.mul (4) xv12) xv17
def Jr:FQ.R:=.le (.mul (5) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Js:FQ.R:=.le (.mul (5) (.k 64)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Jt:FQ.R:=.le (.mul (5) xv7) (.add (.add (.sub (.add (.mul (4) xv13) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def Ju:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Jv:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Jw:FQ.R:=.le (.neg (.k 256)) xv13
def Jx:FQ.R:=.le (.neg (.k 32)) xv11
def Jy:FQ.R:=.le (.neg (.k 32)) xv12
def Jz:FQ.R:=.le (.neg (.k 32)) xv13
def JA:FQ.R:=.le (.neg (.k 512)) xv11
def JB:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv17) xk0
def JC:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv8) xk0
def JD:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (40) xv4)) (.mul (10) xv16)) xk2) (.mul (3) (.add (.add xv9 (.k 34)) (.mul (31) xv0)))
def JE:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (40) xv4)) (.mul (10) xv8)) xk2) (.mul (3) (.add (.add xv12 (.k 34)) (.mul (31) xv0)))
def JF:FQ.R:=.le (.sub (.mul (2) xv13) xv0) xv4
def JG:FQ.R:=.le (.sub (.mul (2) xv7) (.mul (2) xv0)) xv16
def JH:FQ.R:=.le (.sub (.mul (4) xv12) (.mul (2) (.add xv4 xv0))) xv17
def JI:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv12 (.mul (8) xv10)) (.mul (4) xv5)))
def JJ:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv9
def JK:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv12
def JL:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv0) (.mul (4) xv1)) xv2) xv3)) (.mul (15) xv3)) (.mul (42) xv4)) (.k 31)) (.mul (15) xv2)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv5) xv1) xk1) xv3) xv2))) (.mul (2) xv6)
def JM:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv15))) (.mul (2) xv9)
def JN:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def JO:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv16))) (.mul (2) xv9)
def JP:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def JQ:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv17)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv17))) (.mul (2) xv9)
def JR:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv17)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def JS:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv8)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv8))) (.mul (2) xv12)
def JT:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (15) xv6)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv8)) (.mul (20) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)))) (.mul (2) xv12)
def JU:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv16)) (.mul (10) (.add (.sub (.sub (.mul (7) xv16) (.mul (12) xv7)) (.mul (4) xv4)) xk3))) (.mul (2) xv9)
def JV:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv16)) (.mul (20) (.add (.sub (.mul (3) xv4) (.mul (2) xv16)) xk3))) (.mul (2) xv9)
def JW:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv16)) (.mul (20) (.add (.sub (.sub (.mul (3) xv16) (.mul (5) xv7)) (.mul (2) xv4)) xk1))) (.mul (2) xv9)
def JX:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv16)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv9)
def JY:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv16)) (.mul (20) (.sub (.add xv16 xk3) (.mul (4) xv7)))) (.mul (2) xv9)
def JZ:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv8)) (.mul (10) (.add (.sub (.sub (.mul (7) xv8) (.mul (12) xv7)) (.mul (4) xv4)) xk3))) (.mul (2) xv12)
def J0:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv8)) (.mul (20) (.add (.sub (.mul (3) xv4) (.mul (2) xv8)) xk3))) (.mul (2) xv12)
def J1:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv8)) (.mul (20) (.add (.sub (.sub (.mul (3) xv8) (.mul (5) xv7)) (.mul (2) xv4)) xk1))) (.mul (2) xv12)
def J2:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv8)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv12)
def J3:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv8)) (.mul (20) (.sub (.add xv8 xk3) (.mul (4) xv7)))) (.mul (2) xv12)
def J4:FQ.R:=.le (.sub xv1 xv2) (.mul (2) xk1)
def J5:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) xk1)
def J6:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 23))
def J7:FQ.R:=.le (.sub xv11 (.k 32)) xv8
def J8:FQ.R:=.le (.sub xv14 xv15) (.mul (2) xk0)
def J9:FQ.R:=.le (.sub xv15 (.k 32)) xv12
def Ka:FQ.R:=.le (.sub xv16 (.k 512)) xv12
def Kb:FQ.R:=.le (.sub xv16 (.mul (2) (.k 512))) xv13
def Kc:FQ.R:=.le (.sub xv16 xv17) (.add (.mul (2) xv4) (.mul (2) xv0))
def Kd:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 179))
def Ke:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 10))
def Kf:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 11))
def Kg:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 14))
def Kh:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 170))
def Ki:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 179))
def Kj:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 85))
def Kk:FQ.R:=.le (.sub xv6 xv0) (.mul (2) (.k 21))
def Kl:FQ.R:=.le xv14 (.add xk1 (.sub xv14 xv15))
def Km:FQ.R:=.le xv15 (.mul (3) (.k 32))
def Kn:FQ.R:=.le xv16 (.k 32)
def Ko:FQ.R:=.le xv16 (.k 512)
def Kp:FQ.R:=.le xv16 (.mul (2) (.k 256))
def Kq:FQ.R:=.le xv16 (.mul (2) (.k 32))
def Kr:FQ.R:=.le xv16 (.mul (3) (.k 256))
def Ks:FQ.R:=.le xv16 (.mul (3) (.k 32))
def Kt:FQ.R:=.le xv16 (.mul (3) (.k 512))
def Ku:FQ.R:=.le xv17 (.mul (3) (.k 256))
def Kv:FQ.R:=.le xv2 xv3
def Kw:FQ.R:=.le xv3 (.add xv0 xv2)
def Kx:FQ.R:=.le xv3 (.k 180)
def Ky:FQ.R:=.le xv3 (.k 21)
def Kz:FQ.R:=.le xv3 (.k 333)
def KA:FQ.R:=.le xv3 (.k 35)
def KB:FQ.R:=.le xv3 (.sub xv16 (.mul (2) xv7))
def KC:FQ.R:=.le xv4 (.k 57)
def KD:FQ.R:=.le xv4 (.sub (.add (.mul (2) xv6) xv1) (.mul (4) xv2))
def KE:FQ.R:=.le xv5 (.k 42)
def KF:FQ.R:=.le xv6 (.k 53)
def KG:FQ.R:=.le xv7 xk1
def KH:FQ.R:=.le xv8 (.add (.add (.mul (2) xv4) xv0) xk1)
def KI:FQ.R:=.le xv8 (.add xk1 (.sub xv8 xv9))
def KJ:FQ.R:=.le xv8 (.k 358)
def KK:FQ.R:=.le xv8 (.k 53)
def KL:FQ.R:=.le xv9 (.k 1679)
def KM:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 1024)
def KN:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 128)
def KO:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 256)
def KP:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (10) (.k 128))
def KQ:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (10) (.k 512))
def KR:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.k 128))
def KS:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) (.k 1024))
def KT:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) (.k 128))
def KU:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) (.k 256))
def KV:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) (.k 1024))
def KW:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) (.k 128))
def KX:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) (.k 256))
def KY:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (4) (.k 1024))
def KZ:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (4) (.k 128))
def K0:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (4) (.k 256))
def K1:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) (.k 1024))
def K2:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) (.k 128))
def K3:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) (.k 256))
def K4:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (6) (.k 1024))
def K5:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (6) (.k 128))
def K6:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (6) (.k 256))
def K7:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (6) (.k 32))
def K8:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (7) (.k 64))
def K9:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 512))
def La:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 64))
def Lb:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv8) xv4)) (.mul (5) (.k 512))
def Lc:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (0) (.k 512))
def Ld:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (1) (.k 512))
def Le:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (2) (.k 256))
def Lf:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (5) (.k 512))
def Lg:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv1) xv5)) (.mul (6) (.k 64))
def Lh:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv6)) (.mul (6) (.k 64))
def Li:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv6) xv3)) (.mul (6) (.k 64))
def Lj:FQ.R:=.eq xv0 (.k 256)
def Lk:FQ.R:=.eq xv0 (.k 512)
def Ll:FQ.R:=.eq xv11 (.k 1024)
def Lm:FQ.R:=.eq xv11 (.k 256)
def Ln:FQ.R:=.eq xv11 (.mul (2) (.k 1024))
def Lo:FQ.R:=.eq xv11 (.mul (2) (.k 256))
def Lp:FQ.R:=.eq xv11 (.mul (3) (.k 1024))
def Lq:FQ.R:=.eq xv11 (.mul (3) (.k 256))
def Lr:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv3) xv1) xv4)
def Ls:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv3) xv4) xv5)
def Lt:FQ.R:=.eq xv3 (.sub xv4 xv5)
def Lu:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv5) xv7) xv6)
def Lv:FQ.R:=.eq xv6 xk1
def Lw:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv1) xv2) xv0)
def Lx:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv11) xv17) xv4)
def Ly:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv4) xv5) xv3)
def Lz:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv5) xv3) xv8)
def LA:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv5) xv6) xv4)
def LC:FQ.R:=.eq xv8 xv12
def LD:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv4))) (.add (.mul (3) (.sub xv2 xv1)) xv5)
def LF:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv4))) (.add (.mul (3) (.sub xv5 xv0)) xv2)
def LG:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv4))) (.add (.mul (3) (.sub xv5 xv2)) xv0)
def LH:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv11))) (.add (.mul (3) (.sub xv17 xv0)) xv6)
def LI:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv5))) (.add (.mul (3) (.sub xv6 xv2)) xv3)
def LJ:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv0)) xv2)
def LK:FQ.R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv4)) xv6) xv7) (.sub (.add (.k 34) (.mul (31) xv1)) xk1)
def LL:FQ.R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv4)) xv7) xv6) (.sub (.add (.k 34) (.mul (31) xv1)) xk1)
def LM:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv2) (.mul (4) xv3)) (.k 34)) (.mul (31) xv4)) xv1) xv5) xv6
def LN:FQ.R:=.le (.add (.add xv4 xv2) xv5) xk1
def LO:FQ.R:=.le (.add xk0 xk1) xv5
def LP:FQ.R:=.le (.add xk0 xk1) xv8
def LQ:FQ.R:=.le (.add xk1 xk1) xv7
def LR:FQ.R:=.le (.add (.k 10) xk1) xv10
def LS:FQ.R:=.le (.add (.k 1024) xv6) xv4
def LU:FQ.R:=.le (.add (.k 128) xv6) xv4
def LV:FQ.R:=.le (.add (.k 178) xk1) xv4
def LW:FQ.R:=.le (.add (.k 180) xk1) xv4
def LX:FQ.R:=.le (.add (.k 28) xk1) xv4
def LY:FQ.R:=.le (.add (.k 373) xk1) xv9
def LZ:FQ.R:=.le (.add (.k 42) xk1) xv0
def L0:FQ.R:=.le (.add (.k 46) xk1) xv4
def L1:FQ.R:=.le (.add xk5 xk1) xv3
def L2:FQ.R:=.le (.add (.k 511) xk1) xv1
def L3:FQ.R:=.le (.add (.k 682) xk1) xv4
def L4:FQ.R:=.le (.add (.k 798) xk1) xv9
def L5:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def L6:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv16)) xv15
def L7:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv17)) xv15
def L8:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) xv17)) xv14
def L9:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) xv18)) xv14
def Ma:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def Mb:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def Mc:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv13
def Md:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def Me:FQ.R:=.le (.add (.mul (2) xv11) xv17) (.add xv7 xv4)
def Mf:FQ.R:=.le (.add (.sub (.mul (4) xv1) (.mul (3) xv0)) xv2) (.sub (.mul (2) xv3) xv4)
def Mg:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (18) xv10)) (.mul (10) xv5)) xv9
def Mh:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (18) xv11)) (.mul (10) xv5)) xv9
def Mi:FQ.R:=.le (.add (.sub xv16 (.mul (2) xv7)) xk1) xv3
def Mj:FQ.R:=.le (.add xv0 xv4) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv6) xv7) (.mul (3) xv2)) (.mul (4) xv1)) xv4) xv3) xv2)
def Mk:FQ.R:=.le (.add xv4 xv1) xk1
def Ml:FQ.R:=.le (.add xv4 xv5) xk1
def Mm:FQ.R:=.le (.add xv6 xk1) xv4
def Mn:FQ.R:=.le (.add xv6 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv3) xv7) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv14) xv0)
def Mo:FQ.R:=.le (.add xv8 xk1) xv5
def Mp:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv12) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv8)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv8)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def Mq:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv12) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv8)) (.mul (20) (.sub (.add (.add xv8 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv7))))
def Mr:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv12) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv8)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def Ms:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv12) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv8)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv8)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def Mt:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv16)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv4) (.mul (2) xv16)) (.mul (2) (.sub xk1 xv6))) xv6) xk1)))
def Mu:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def Mv:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.add xv16 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv7))))
def Mw:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv6)) xv2) (.mul (2) xv0))))
def Mx:FQ.R:=.le xk0 (.add (.add xv0 xv1) xv2)
def My:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv12) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv8))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv8) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def Mz:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv12) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv8))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv8) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def MA:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv16))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv16) (.mul (20) xv7)) (.mul (16) xv4)) (.mul (19) (.sub xk1 xv6))) (.mul (7) xv6)) (.k 16))))
def MB:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv12) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv8))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv8) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def MC:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv16))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv16) (.mul (12) xv7)) (.mul (8) xv4)) (.mul (10) (.sub xk1 xv6))) (.mul (3) xv6)) xv0) xk8)))
def MD:FQ.R:=.le xk0 (.mul (25) xv10)
def ME:FQ.R:=.le xk0 (.mul (4) (.add (.sub xv3 xv4) xv7))
def MF:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv3) xv2) xv4) xv0)
def MG:FQ.R:=.le xk0 (.sub xv17 xv18)
def MH:FQ.R:=.le xk1 (.add xv3 xv0)
def MI:FQ.R:=.le (.k 1024) xv0
def MJ:FQ.R:=.le (.k 1024) xv11
def MK:FQ.R:=.le (.k 1024) xv2
def ML:FQ.R:=.le (.k 1024) xv3
def MM:FQ.R:=.le (.k 1024) xv4
def MN:FQ.R:=.le (.k 128) xv0
def MO:FQ.R:=.le (.k 128) xv1
def MP:FQ.R:=.le (.k 128) xv5
def MQ:FQ.R:=.le (.k 128) xv7
def MR:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv0) xv5) (.mul (2) xv4))
def MS:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv0) xv6) (.mul (2) xv4))
def MT:FQ.R:=.le xk2 xv11
def MU:FQ.R:=.le xk2 xv14
def MV:FQ.R:=.le xk2 xv6
def MW:FQ.R:=.le xk2 xv7
def MX:FQ.R:=.le (.k 256) xv11
def MY:FQ.R:=.le (.k 256) xv14
def MZ:FQ.R:=.le (.k 256) xv7
def M0:FQ.R:=.le xk3 xv4
def M1:FQ.R:=.le (.k 32) xv2
def M2:FQ.R:=.le (.k 32) xv4
def M3:FQ.R:=.le xk4 (.sub (.mul (2) xv3) xv5)
def M4:FQ.R:=.le xk4 (.sub (.mul (2) xv5) xv0)
def M5:FQ.R:=.le (.k 512) xv14
def M6:FQ.R:=.le (.k 64) xv2
def M7:FQ.R:=.le (.k 64) xv4
def M8:FQ.R:=.le (.k 64) xv5
def M9:FQ.R:=.le (.k 64) xv7
def Na:FQ.R:=.le (.mul (-12) (.k 32)) xv14
def Nb:FQ.R:=.le (.mul (-12) (.k 512)) xv14
def Nc:FQ.R:=.le (.mul (-2) (.k 1024)) xv13
def Nd:FQ.R:=.le (.mul (-2) (.k 128)) xv14
def Nf:FQ.R:=.le (.mul (-2) (.k 128)) xv15
def Ng:FQ.R:=.le (.mul (-2) (.k 32)) xv12
def Nh:FQ.R:=.le (.mul (-2) (.k 32)) xv14
def Ni:FQ.R:=.le (.mul (-3) (.k 1024)) xv14
def Nj:FQ.R:=.le (.mul (-3) (.k 128)) xv15
def Nk:FQ.R:=.le (.mul (-3) (.k 256)) xv15
def Nl:FQ.R:=.le (.mul (-3) (.k 32)) xv14
def Nm:FQ.R:=.le (.mul (-3) (.k 512)) xv15
def Nn:FQ.R:=.le (.mul (-3) (.k 64)) xv13
def No:FQ.R:=.le (.mul (-3) (.k 64)) xv15
def Np:FQ.R:=.le (.mul (-4) (.k 1024)) xv14
def Nq:FQ.R:=.le (.mul (-4) (.k 128)) xv15
def Nr:FQ.R:=.le (.mul (-4) (.k 256)) xv13
def Ns:FQ.R:=.le (.mul (-4) (.k 256)) xv14
def Nt:FQ.R:=.le (.mul (-4) (.k 256)) xv15
def Nu:FQ.R:=.le (.mul (-4) (.k 512)) xv13
def Nv:FQ.R:=.le (.mul (-4) (.k 512)) xv15
def Nw:FQ.R:=.le (.mul (-5) (.k 64)) xv14
def Nx:FQ.R:=.le (.mul (-6) (.k 1024)) xv14
def Ny:FQ.R:=.le (.mul (-6) (.k 128)) xv15
def Nz:FQ.R:=.le (.mul (-6) (.k 256)) xv13
def NB:FQ.R:=.le (.mul (-6) (.k 256)) xv14
def NC:FQ.R:=.le (.mul (-6) (.k 256)) xv15
def ND:FQ.R:=.le (.mul (-6) (.k 32)) xv14
def NE:FQ.R:=.le (.mul (-6) (.k 512)) xv15
def NF:FQ.R:=.le (.mul (-6) (.k 64)) xv13
def NG:FQ.R:=.le (.mul (-8) (.k 512)) xv14
def NH:FQ.R:=.le (.mul (-8) (.k 64)) xv14
def NI:FQ.R:=.le (.mul (0) (.k 1024)) xv14
def NJ:FQ.R:=.le (.mul (0) (.k 128)) xv15
def NK:FQ.R:=.le (.mul (0) (.k 256)) xv14
def NL:FQ.R:=.le (.mul (0) (.k 256)) xv15
def NM:FQ.R:=.le (.mul (0) (.k 32)) xv14
def NN:FQ.R:=.le (.mul (0) (.k 512)) xv15
def NO:FQ.R:=.le (.mul (0) (.k 64)) xv13
def NP:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def NQ:FQ.R:=.le (.mul (11) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def NR:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def NS:FQ.R:=.le (.mul (17) (.k 32)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def NT:FQ.R:=.le (.mul (17) (.k 512)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def NU:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv0 xv1)
def NV:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv4 xv2)
def NW:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv8 xv9)
def NX:FQ.R:=.le (.mul (2) (.add (.k 115) xk1)) (.sub xv4 xv6)
def NY:FQ.R:=.le (.mul (2) (.add (.k 127) xk1)) (.sub xv4 xv6)
def NZ:FQ.R:=.le (.mul (2) (.add (.k 15) xk1)) (.sub xv4 xv6)
def N0:FQ.R:=.le (.mul (2) (.add (.k 178) xk1)) (.sub xv4 xv6)
def N1:FQ.R:=.le (.mul (2) (.add (.k 230) xk1)) (.sub xv4 xv6)
def N2:FQ.R:=.le (.mul (2) (.add (.k 255) xk1)) (.sub xv4 xv6)
def N3:FQ.R:=.le (.mul (2) (.add xk3 xk1)) (.sub xv4 xv6)
def N4:FQ.R:=.le (.mul (2) (.add (.k 340) xk1)) (.sub xv4 xv6)
def N5:FQ.R:=.le (.mul (2) (.add (.k 358) xk1)) (.sub xv4 xv6)
def N6:FQ.R:=.le (.mul (2) (.add (.k 64) xk1)) (.sub xv4 xv6)
def N7:FQ.R:=.le (.mul (2) (.add xk8 xk1)) (.sub xv4 xv6)
def N8:FQ.R:=.le (.mul (2) (.add (.k 84) xk1)) (.sub xv4 xv6)
def N9:FQ.R:=.le (.mul (2) (.add (.k 89) xk1)) (.sub xv4 xv6)
def Oa:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Ob:FQ.R:=.le (.mul (2) (.k 1024)) xv11
def Oc:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Od:FQ.R:=.le (.mul (2) (.k 128)) xv13
def Oe:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Of:FQ.R:=.le (.mul (2) (.k 256)) xv0
def Og:FQ.R:=.le (.mul (2) (.k 256)) xv13
def Oh:FQ.R:=.le (.mul (2) (.k 512)) xv0
def Oi:FQ.R:=.le (.mul (2) (.k 512)) xv13
def Oj:FQ.R:=.le (.mul (2) xv12) (.mul (3) xv8)
def Ok:FQ.R:=.le (.mul (2) xv5) xv11
def Ol:FQ.R:=.le (.mul (2) xv5) xv14
def Om:FQ.R:=.le (.mul (2) xv5) xv15
def On:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Oo:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Op:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Oq:FQ.R:=.le (.mul (3) (.k 32)) xv13
def Os:FQ.R:=.le (.mul (3) (.k 64)) xv14
def Ot:FQ.R:=.le (.mul (4) (.add xk0 xk1)) (.sub xv11 (.mul (2) xv5))
def Ou:FQ.R:=.le (.mul (4) (.add (.k 171) xk1)) (.sub xv10 (.mul (2) xv5))
def Ov:FQ.R:=.le (.mul (4) (.add (.k 343) xk1)) (.sub xv10 (.mul (2) xv5))
def Ow:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 64)
def Ox:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (-2) (.k 256))
def Oy:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (15) (.k 128))
def Oz:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (15) (.k 32))
def OA:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (15) (.k 512))
def OB:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (9) (.k 128))
def OC:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (9) (.k 512))
def OD:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 1024))
def OE:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 32))
def OF:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv5) xv4)) (.mul (-2) (.k 64))
def OG:FQ.R:=.le (.mul (4) (.k 1024)) xv11
def OH:FQ.R:=.le (.mul (4) (.k 1024)) xv8
def OI:FQ.R:=.le (.mul (4) (.k 128)) xv8
def OJ:FQ.R:=.le (.mul (4) (.k 256)) xv11
def OK:FQ.R:=.le (.mul (4) (.k 256)) xv13
def OL:FQ.R:=.le (.mul (4) (.k 256)) xv8
def OM:FQ.R:=.le (.mul (4) (.k 512)) xv13
def ON:FQ.R:=.le (.mul (4) (.k 64)) xv12
def OO:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv15 (.mul (2) xv11)) xv7) xv4)) xv17
def OP:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv17 (.mul (2) xv11)) xv7) xv4)) xv18
def OQ:FQ.R:=.le (.mul (4) xv10) xv12
def OR:FQ.R:=.le (.mul (4) xv11) xv17
def OS:FQ.R:=.le (.mul (4) xv11) xv18
def OT:FQ.R:=.le (.mul (4) xv12) xv13
def OU:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def OV:FQ.R:=.le (.mul (5) xv7) (.add (.add (.sub (.add (.mul (4) xv10) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def OW:FQ.R:=.le (.mul (5) xv7) (.add (.add (.sub (.add (.mul (4) xv5) (.mul (4) xv4)) (.mul (2) xv3)) (.mul (5) xv2)) xk2)
def OX:FQ.R:=.le (.mul (6) (.k 64)) xv14
def OY:FQ.R:=.le (.mul (6) (.k 64)) xv15
def OZ:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def O0:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def O1:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def O2:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def O3:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def O4:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def O5:FQ.R:=.le (.mul (9) (.k 64)) xv14
def O6:FQ.R:=.le (.neg (.k 1024)) xv12
def O7:FQ.R:=.le (.neg (.k 1024)) xv13
def O8:FQ.R:=.le (.neg (.k 128)) xv12
def O9:FQ.R:=.le (.neg (.k 128)) xv13
def Pa:FQ.R:=.le (.neg (.k 256)) xv14
def Pb:FQ.R:=.le (.neg (.k 512)) xv14
def Pc:FQ.R:=.le (.neg (.k 64)) xv11
def Pd:FQ.R:=.le (.neg (.k 64)) xv14
def Pe:FQ.R:=.le (.neg xv17) xv14
def Pf:FQ.R:=.le (.neg xv4) xv2
def Pg:FQ.R:=.le (.neg xv4) xv5
def Ph:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv0) xv1) xk1) xv2) xv3) (.sub (.add (.mul (3) xv2) xv4) (.mul (2) xv5))
def Pj:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv3) xk1) xv2) xv5) xk0
def Pk:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv14) xk0
def Pl:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (4) xv10)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def Pm:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv8) (.mul (4) xv7)) xv6) xv3)) (.mul (4) xv9)) (.mul (10) xv1)) (.mul (48) xv2)) (.k 28)) xv10
def Pn:FQ.R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv14)
def Po:FQ.R:=.le (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv17)
def Pp:FQ.R:=.le (.sub (.mul (2) xv4) (.mul (2) xv1)) xv6
def Pq:FQ.R:=.le (.sub (.mul (2) xv4) (.mul (2) xv1)) xv7
def Pr:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 64))) xv14
def Ps:FQ.R:=.le (.sub (.mul (4) xv10) (.mul (2) (.add xv4 xv0))) xv16
def Pt:FQ.R:=.le (.sub (.mul (4) xv12) (.mul (2) (.add xv4 xv0))) xv18
def Pu:FQ.R:=.le (.sub xv0 xv1) xv0
def Pv:FQ.R:=.le (.sub xv0 xv4) (.mul (2) (.k 21))
def Pw:FQ.R:=.le (.sub xv1 xv0) (.mul (2) (.k 255))
def Px:FQ.R:=.le (.sub xv1 xv2) (.mul (2) xk0)
def Py:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 170))
def Pz:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 22))
def PA:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 343))
def PB:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 55))
def PC:FQ.R:=.le (.sub xv11 (.k 1024)) xv8
def PD:FQ.R:=.le (.sub xv11 (.k 256)) xv8
def PE:FQ.R:=.le (.sub xv11 (.mul (2) xv5)) (.mul (4) xk0)
def PF:FQ.R:=.le (.sub xv15 (.mul (2) (.k 32))) xv13
def PG:FQ.R:=.le (.sub xv15 xv16) (.add (.mul (2) xv4) (.mul (2) xv0))
def PH:FQ.R:=.le (.sub xv16 (.k 32)) xv12
def PI:FQ.R:=.le (.sub xv16 (.k 64)) xv12
def PJ:FQ.R:=.le (.sub xv16 (.mul (2) (.k 32))) xv13
def PK:FQ.R:=.le (.sub xv17 (.k 128)) xv13
def PL:FQ.R:=.le (.sub xv17 (.k 256)) xv13
def PM:FQ.R:=.le (.sub xv17 (.k 512)) xv13
def PN:FQ.R:=.le (.sub xv17 (.k 64)) xv12
def PO:FQ.R:=.le (.sub xv17 (.mul (2) (.k 256))) xv14
def PP:FQ.R:=.le (.sub xv17 (.mul (2) (.k 512))) xv14
def PQ:FQ.R:=.le (.sub xv3 xv4) xv3
def PR:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 22))
def PS:FQ.R:=.le (.sub xv4 xv5) (.mul (2) (.k 341))
def PT:FQ.R:=.le (.sub xv4 xv6) (.mul (2) xk3)
def PU:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 63))
def PV:FQ.R:=.le (.sub xv4 xv6) (.mul (2) xk7)
def PW:FQ.R:=.le (.sub xv5 xv0) (.mul (2) (.k 20))
def PX:FQ.R:=.le (.sub xv5 xv1) (.mul (2) (.k 15))
def PY:FQ.R:=.le (.sub xv5 xv1) (.mul (2) (.k 63))
def PZ:FQ.R:=.le (.sub xv8 xv9) (.mul (2) xk0)
def P0:FQ.R:=.le (.sub xv9 (.mul (2) xv5)) (.mul (4) xk0)
def P1:FQ.R:=.le xv0 xv1
def P2:FQ.R:=.le xv1 xk1
def P3:FQ.R:=.le xv1 (.mul (3) (.k 64))
def P4:FQ.R:=.le xv1 (.sub (.add (.mul (2) xv0) xv5) (.mul (4) xv4))
def P5:FQ.R:=.le xv10 (.k 30)
def P6:FQ.R:=.le xv11 xk0
def P7:FQ.R:=.le xv13 xv4
def P8:FQ.R:=.le xv14 xk0
def P9:FQ.R:=.le xv15 (.k 1024)
def Qa:FQ.R:=.le xv15 (.k 32)
def Qb:FQ.R:=.le xv15 (.k 64)
def Qc:FQ.R:=.le xv15 (.mul (2) (.k 1024))
def Qd:FQ.R:=.le xv15 (.mul (2) (.k 32))
def Qe:FQ.R:=.le xv15 (.mul (2) (.k 64))
def Qf:FQ.R:=.le xv16 (.k 1024)
def Qg:FQ.R:=.le xv16 (.k 128)
def Qh:FQ.R:=.le xv16 (.k 256)
def Qi:FQ.R:=.le xv16 (.mul (2) (.k 1024))
def Qj:FQ.R:=.le xv16 (.mul (2) (.k 128))
def Qk:FQ.R:=.le xv16 (.mul (2) xv4)
def Ql:FQ.R:=.le xv16 (.mul (3) (.k 1024))
def Qm:FQ.R:=.le xv17 (.k 128)
def Qn:FQ.R:=.le xv17 (.mul (2) (.k 128))
def Qo:FQ.R:=.le xv17 (.mul (3) (.k 128))
def Qp:FQ.R:=.le xv17 (.mul (3) (.k 512))
def Qq:FQ.R:=.le xv2 (.k 170)
def Qr:FQ.R:=.le xv3 (.k 42)
def Qs:FQ.R:=.le xv3 (.k 44)
def Qt:FQ.R:=.le xv3 (.k 69)
def Qu:FQ.R:=.le xv3 (.sub (.add (.mul (2) xv4) xv0) (.mul (4) xv1))
def Qv:FQ.R:=.le xv3 (.sub (.add (.mul (2) xv6) xv1) (.mul (4) xv2))
def Qw:FQ.R:=.le xv4 (.add xk1 (.sub xv4 xv5))
def Qx:FQ.R:=.le xv4 (.k 165)
def Qy:FQ.R:=.le xv4 (.k 21)
def Qz:FQ.R:=.le xv4 (.k 22)
def QA:FQ.R:=.le xv4 (.k 42)
def QB:FQ.R:=.le xv5 (.k 30)
def QC:FQ.R:=.le xv7 (.k 178)
def QD:FQ.R:=.le xv7 (.k 53)
def QE:FQ.R:=.le xv8 xk0
def QF:FQ.R:=.le xv8 (.k 158)
def QG:FQ.R:=.le xv9 xk0
def QH:FQ.R:=.le xv9 (.k 1653)
def QI:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (2) (.k 128))
def QJ:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (2) (.k 512))
def QK:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (2) (.k 64))
def QL:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv4) xv1)) (.mul (6) (.k 64))
def QM:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv5) xv1)) (.mul (6) (.k 64))
def QN:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv7) xv1)) (.mul (6) (.k 64))
def QO:FQ.R:=.eq (.mul (4) (.add (.sub xv1 xv2) xv3)) (.mul (2) (.k 256))
def QP:FQ.R:=.eq (.mul (4) (.add (.sub xv1 xv2) xv3)) (.mul (2) (.k 512))
def QQ:FQ.R:=.eq (.mul (4) (.add (.sub xv1 xv2) xv7)) (.mul (6) (.k 64))
def QR:FQ.R:=.eq (.mul (4) (.add (.sub xv1 xv6) xv2)) (.k 32)
def QS:FQ.R:=.eq (.mul (4) (.add (.sub xv2 xv0) xv3)) (.k 32)
def QT:FQ.R:=.eq (.mul (4) (.add (.sub xv2 xv6) xv0)) (.k 32)
def QU:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv5)) (.mul (1) (.k 1024))
def QV:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv5)) (.mul (1) (.k 512))
def QW:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv5)) (.mul (1) (.k 64))
def QX:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 16)
def QY:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (0) (.k 64))
def QZ:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (1) (.k 64))
def Q0:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (10) (.k 1024))
def Q1:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (10) (.k 16))
def Q2:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (10) (.k 256))
def Q3:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.k 16))
def Q4:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.k 256))
def Q5:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.k 32))
def Q6:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.k 512))
def Q7:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) (.k 16))
def Q8:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (2) xv16)
def Q9:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (3) (.k 16))
def Ra:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (4) (.k 16))
def Rb:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (4) xv17)
def Rc:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (5) (.k 16))
def Rd:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (6) (.k 16))
def Rf:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (7) (.k 16))
def Rg:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (7) (.k 32))
def Rh:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 16))
def Ri:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 256))
def Rj:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 32))
def Rk:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) xv16
def Rl:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) xv17
def Rm:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.k 1024)
def Rn:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.k 512)
def Ro:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.mul (2) (.k 1024))
def Rp:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.mul (2) (.k 512))
def Rq:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.mul (5) (.k 64))
def Rr:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv6) xv4)) (.mul (2) (.k 256))
def Rs:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv6) xv4)) (.mul (2) (.k 512))
def Rt:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 128))
def Ru:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (5) (.k 16))
def Rv:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv8) xv4)) (.mul (3) (.k 256))
def Rw:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv8) xv4)) (.mul (5) (.k 16))
def Rx:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv3) xv0)) (.mul (5) (.k 32))
def Ry:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (5) (.k 512))
def Rz:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (6) (.k 64))
def RA:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.k 128)
def RB:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.k 256)
def RC:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (0) (.k 128))
def RD:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (0) (.k 16))
def RE:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (0) (.k 256))
def RF:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (1) (.k 128))
def RG:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (1) (.k 16))
def RH:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (3) (.k 32))
def RI:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (5) (.k 16))
def RJ:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv7) xv5)) (.mul (5) (.k 64))
def RK:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (0) xv6)
def RL:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (1) xv6)
def RM:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (5) (.k 32))
def RN:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (5) (.k 64))
def RO:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) xv6
def RP:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv3) xv0)) (.mul (5) (.k 32))
def RQ:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv3) xv0)) (.mul (6) (.k 64))
def RR:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (3) (.k 256))
def RS:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (3) (.k 32))
def RT:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (5) (.k 32))
def RU:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (5) (.k 64))
def RV:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (3) (.k 16))
def RW:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (5) (.k 16))
def RX:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv0) xv5)) (.mul (6) (.k 64))
def RY:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv0) xv7)) (.mul (6) (.k 1024))
def RZ:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv1) xv2)) (.mul (1) (.k 32))
def R0:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv1) xv5)) (.mul (6) (.k 16))
def R1:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv2) xv7)) (.mul (6) (.k 64))
def R2:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv3) xv7)) (.mul (6) (.k 64))
def R3:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv5) xv2)) (.mul (6) (.k 64))
def R4:FQ.R:=.eq (.mul (4) (.add (.sub xv6 xv8) xv7)) (.mul (5) (.k 512))
def R5:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv1)) (.mul (0) (.k 1024))
def R6:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv1)) (.mul (0) (.k 32))
def R7:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv1)) (.mul (0) (.k 512))
def R8:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv0) xv1)) (.mul (0) (.k 64))
def R9:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv6)) (.mul (6) (.k 1024))
def Sa:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv6) xv3)) (.mul (6) (.k 512))
def Sb:FQ.R:=.eq (.mul (4) (.add (.sub xv8 xv2) xv5)) (.mul (5) (.k 32))
def Sc:FQ.R:=.eq (.mul (4) (.add (.sub xv8 xv4) xv7)) (.mul (6) (.k 64))
def Sd:FQ.R:=.eq (.mul (4) (.add (.sub xv8 xv5) xv7)) (.mul (6) (.k 64))
def Se:FQ.R:=.eq (.mul (4) (.add (.sub xv8 xv6) xv3)) (.mul (5) (.k 32))
def Sf:FQ.R:=.eq (.mul (4) (.add (.sub xv8 xv7) xv4)) (.mul (6) (.k 64))
def Sg:FQ.R:=.eq xv0 (.k 16)
def Sh:FQ.R:=.eq xv0 (.sub xv1 xv2)
def Si:FQ.R:=.eq xv1 (.k 1024)
def Sj:FQ.R:=.eq xv1 (.sub (.add (.mul (2) xv6) xv3) xv7)
def Sk:FQ.R:=.eq xv1 (.sub (.add (.mul (2) xv8) xv2) xv5)
def Sl:FQ.R:=.eq xv1 xv4
def Sm:FQ.R:=.eq xv10 (.k 16)
def Sn:FQ.R:=.eq xv10 (.k 256)
def So:FQ.R:=.eq xv10 (.mul (2) (.k 16))
def Sp:FQ.R:=.eq xv10 (.mul (2) (.k 256))
def Sq:FQ.R:=.eq xv10 (.mul (3) (.k 16))
def Sr:FQ.R:=.eq xv10 (.mul (3) (.k 256))
def Ss:FQ.R:=.eq xv11 (.k 128)
def St:FQ.R:=.eq xv11 (.mul (2) (.k 128))
def Su:FQ.R:=.eq xv11 (.mul (3) (.k 128))
def Sv:FQ.R:=.eq xv11 xv12
def Sw:FQ.R:=.eq xv12 (.k 16)
def Sx:FQ.R:=.eq xv12 (.mul (2) (.k 16))
def Sy:FQ.R:=.eq xv12 (.mul (3) (.k 16))
def Sz:FQ.R:=.eq xv13 xk1
def SA:FQ.R:=.eq xv2 (.k 16)
def SB:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv3) xv4) xv0)
def SC:FQ.R:=.eq xv2 (.sub (.add (.mul (2) xv7) xv4) xv1)
def SD:FQ.R:=.eq xv3 (.mul (2) (.k 128))
def SE:FQ.R:=.eq xv3 (.sub xv6 xv4)
def SF:FQ.R:=.eq xv4 (.k 1024)
def SG:FQ.R:=.eq xv4 (.k 128)
def SH:FQ.R:=.eq xv4 (.k 512)
def SI:FQ.R:=.eq xv4 (.mul (2) (.k 512))
def SJ:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv3) xv1) xv5)
def SK:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv7) xv6) xv5)
def SM:FQ.R:=.eq xv4 (.sub (.add (.mul (2) xv7) xv6) xv8)
def SN:FQ.R:=.eq xv5 (.k 16)
def SP:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv3) xv1) xv2)
def SQ:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv6) xv1) xv7)
def SR:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv6) xv4) xv2)
def SS:FQ.R:=.eq xv5 (.sub (.add (.mul (2) xv7) xv2) xv8)
def ST:FQ.R:=.eq xv6 (.k 64)
def SU:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv3) xv4) xv2)
def SV:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv5) xv3) xv4)
def SW:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv7) xv8) xv0)
def SX:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv8) xv3) xv9)
def SY:FQ.R:=.eq xv7 (.k 64)
def SZ:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv10) xv14) xv4)
def S0:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv12) xv17) xv4)
def S1:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv12) xv8) xv4)
def S2:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv3) xv4) xv2)
def S3:FQ.R:=.eq xv7 xv10
def S4:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv0))) (.add (.mul (3) (.sub xv5 xv3)) xv2)
def S5:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv3))) (.add (.mul (3) (.sub xv1 xv4)) xv0)
def S6:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv3))) (.add (.mul (3) (.sub xv1 xv4)) xv5)
def S7:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv0)) xv5)
def S8:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv2) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv5)) xv6)
def S9:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv1))) (.add (.mul (3) (.sub xv0 xv4)) xv2)
def Ta:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv1))) (.add (.mul (3) (.sub xv2 xv6)) xv4)
def Tb:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv2))) (.add (.mul (3) (.sub xv1 xv4)) xv0)
def Tc:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv2))) (.add (.mul (3) (.sub xv5 xv0)) xv4)
def Td:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv10))) (.add (.mul (3) (.sub xv14 xv0)) xv6)
def Te:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv10))) (.add (.mul (3) (.sub xv15 xv0)) xv6)
def Tf:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv10))) (.add (.mul (3) (.sub xv16 xv0)) xv6)
def Tg:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv12))) (.add (.mul (3) (.sub xv17 xv0)) xv6)
def Th:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv12))) (.add (.mul (3) (.sub xv8 xv0)) xv6)
def Ti:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv2))) (.add (.mul (3) (.sub xv3 xv0)) xv5)
def Tj:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv2))) (.add (.mul (3) (.sub xv3 xv5)) xv6)
def Tk:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv6))) (.add (.mul (3) (.sub xv3 xv1)) xv2)
def Tl:FQ.R:=.le (.add (.add (.sub (.mul (8) xv1) (.mul (4) xv2)) xv3) xv0) (.sub (.add (.k 34) (.mul (31) xv4)) xk1)
def Tm:FQ.R:=.le (.add (.add (.sub (.mul (8) xv2) (.mul (4) xv0)) xv3) xv1) (.sub (.add (.k 34) (.mul (31) xv4)) xk1)
def Tn:FQ.R:=.le (.add (.add (.sub (.mul (8) xv2) (.mul (4) xv3)) xv4) xv1) (.sub (.add (.k 34) (.mul (31) xv5)) xk1)
def To:FQ.R:=.le (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def Tp:FQ.R:=.le (.add (.add (.sub (.mul (8) xv4) (.mul (4) xv5)) xv7) xv0) (.sub (.add (.k 34) (.mul (31) xv2)) xk1)
def Tq:FQ.R:=.le (.add (.add (.sub (.mul (8) xv5) (.mul (4) xv0)) xv4) xv3) (.sub (.add (.k 34) (.mul (31) xv2)) xk1)
def Tr:FQ.R:=.le (.add (.add xv3 xv4) xv0) xk1
def Ts:FQ.R:=.le (.add (.add xv4 xv2) xv3) xk1
def Tt:FQ.R:=.le (.add xk1 xk1) xv3
def Tu:FQ.R:=.le (.add (.k 10) xk1) xv0
def Tv:FQ.R:=.le (.add (.k 10) xk1) xv3
def Tw:FQ.R:=.le (.add (.k 10) xk1) xv4
def Tx:FQ.R:=.le (.add (.k 1013) xk1) xv9
def Ty:FQ.R:=.le (.add (.k 110) xk1) xv0
def Tz:FQ.R:=.le (.add (.k 110) xk1) xv10
def TA:FQ.R:=.le (.add (.k 116) xk1) xv4
def TB:FQ.R:=.le (.add (.k 12) xk1) xv4
def TC:FQ.R:=.le (.add (.k 128) xk1) xv4
def TD:FQ.R:=.le (.add (.k 129) xk1) xv4
def TE:FQ.R:=.le (.add (.k 13) xk1) xv3
def TF:FQ.R:=.le (.add (.k 14) xk1) xv4
def TG:FQ.R:=.le (.add (.k 141) xk1) xv3
def TH:FQ.R:=.le (.add (.k 1450) xk1) xv3
def TI:FQ.R:=.le (.add (.k 15) xk1) xv3
def TJ:FQ.R:=.le (.add (.k 16) xk1) xv4
def TK:FQ.R:=.le (.add (.k 16) xv6) xv4
def TL:FQ.R:=.le (.add (.k 165) xk1) xv3
def TM:FQ.R:=.le (.add (.k 17) xk1) xv3
def TN:FQ.R:=.le (.add (.k 189) xk1) xv9
def TO:FQ.R:=.le (.add (.k 20429) xk1) xv9
def TP:FQ.R:=.le (.add (.k 2047) xk1) xv4
def TQ:FQ.R:=.le (.add (.k 21) xk1) xv1
def TR:FQ.R:=.le (.add (.k 21) xk1) xv7
def TS:FQ.R:=.le (.add (.k 213) xk1) xv3
def TT:FQ.R:=.le (.add (.k 22) xk1) xv7
def TU:FQ.R:=.le (.add (.k 230) xk1) xv4
def TV:FQ.R:=.le (.add (.k 239) xk1) xv9
def TW:FQ.R:=.le (.add (.k 24) xk1) xv4
def TX:FQ.R:=.le (.add (.k 25) xk1) xv4
def TY:FQ.R:=.le (.add (.k 2509) xk1) xv9
def TZ:FQ.R:=.le (.add (.k 256) xk1) xv3
def T0:FQ.R:=.le (.add (.k 257) xk1) xv4
def T1:FQ.R:=.le (.add xk3 xk1) xv0
def T2:FQ.R:=.le (.add xk3 xk1) xv15
def T3:FQ.R:=.le (.add (.k 30) xk1) xv4
def T4:FQ.R:=.le (.add (.k 333) xk1) xv4
def T5:FQ.R:=.le (.add (.k 3358) xk1) xv9
def T6:FQ.R:=.le (.add (.k 34) xk1) xv3
def T7:FQ.R:=.le (.add (.k 355) xk1) xv10
def T8:FQ.R:=.le (.add xk4 xk1) xv3
def T9:FQ.R:=.le (.add (.k 40909) xk1) xv9
def Ua:FQ.R:=.le (.add (.k 42) xk1) xv7
def Ub:FQ.R:=.le (.add (.k 4213) xk1) xv9
def Uc:FQ.R:=.le (.add (.k 426) xk1) xv3
def Ud:FQ.R:=.le (.add (.k 462) xk1) xv4
def Ue:FQ.R:=.le (.add (.k 48) xk1) xv9
def Uf:FQ.R:=.le (.add (.k 513) xk1) xv1
def Ug:FQ.R:=.le (.add (.k 52) xk1) xv6
def Uh:FQ.R:=.le (.add (.k 52) xk1) xv8
def Ui:FQ.R:=.le (.add (.k 53) xk1) xv4
def Uj:FQ.R:=.le (.add (.k 53) xk1) xv9
def Uk:FQ.R:=.le (.add (.k 563) xk1) xv3
def Ul:FQ.R:=.le (.add (.k 64) xk1) xv4
def Um:FQ.R:=.le (.add (.k 66) xk1) xv9
def Un:FQ.R:=.le (.add (.k 684) xk1) xv4
def Uo:FQ.R:=.le (.add xk7 xk1) xv0
def Up:FQ.R:=.le (.add (.k 725) xk1) xv3
def Uq:FQ.R:=.le (.add (.k 79) xk1) xv9
def Ur:FQ.R:=.le (.add xk8 xk1) xv4
def Us:FQ.R:=.le (.add (.k 829) xk1) xv9
def Ut:FQ.R:=.le (.add (.k 83) xk1) xv3
def Uu:FQ.R:=.le (.add (.k 852) xk1) xv3
def Uv:FQ.R:=.le (.add (.k 853) xk1) xv3
def Uw:FQ.R:=.le (.add (.k 89) xk1) xv4
def Ux:FQ.R:=.le (.add xk9 xk1) xv3
def Uy:FQ.R:=.le (.add (.k 91) xk1) xv10
def Uz:FQ.R:=.le (.add (.k 921) xk1) xv4
def UA:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def UB:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def UC:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def UD:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) xv16)) xv15
def UE:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) xv17)) xv15
def UF:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) xv16)) xv15
def UG:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) xv17)) xv15
def UH:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) xv16)) xv15
def UI:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) xv17)) xv15
def UJ:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv15)) xv14
def UK:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv16)) xv14
def UM:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) xv18)) xv15
def UN:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) xv15)) xv14
def UO:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) xv16)) xv14
def UP:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) xv17)) xv15
def UQ:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) xv15)) xv14
def UR:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul (3) xv16)) xv14
def US:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) xv16)) xv15
def UT:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul (2) xv17)) xv15
def UU:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def UV:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def UW:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv13
def UX:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def UY:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def UZ:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def U0:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def U1:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv15
def U2:FQ.R:=.le (.add (.mul (2) xv1) xv4) (.add xv2 xv3)
def U3:FQ.R:=.le (.add (.mul (2) xv10) xv14) (.add xv7 xv4)
def U4:FQ.R:=.le (.add (.mul (2) xv12) xv17) (.add xv7 xv4)
def U5:FQ.R:=.le (.add (.mul (2) xv12) xv8) (.add xv7 xv4)
def U6:FQ.R:=.le (.add (.mul (2) xv6) xv1) (.add xv5 xv7)
def U7:FQ.R:=.le (.add (.neg (.k 10246)) xk1) xv7
def U8:FQ.R:=.le (.add (.neg (.k 5126)) xk1) xv7
def U9:FQ.R:=.le (.add (.neg (.k 646)) xk1) xv3
def Va:FQ.R:=.le (.add (.sub (.mul (4) xv0) (.mul (3) xv3)) xv5) (.sub (.mul (2) xv6) xv2)
def Vb:FQ.R:=.le (.add (.sub (.mul (4) xv1) (.mul (3) xv0)) xv7) (.sub (.mul (2) xv8) xv3)
def Vc:FQ.R:=.le (.add (.sub (.mul (4) xv1) (.mul (3) xv0)) xv7) (.sub (.mul (2) xv8) xv5)
def Vd:FQ.R:=.le (.add (.sub (.mul (4) xv1) (.mul (3) xv3)) xv2) (.sub (.mul (2) xv4) xv5)
def Ve:FQ.R:=.le (.add (.sub (.mul (4) xv5) (.mul (3) xv6)) xv7) (.sub (.mul (2) xv8) xv2)
def Vf:FQ.R:=.le (.add (.sub (.mul (4) xv6) (.mul (3) xv7)) xv8) (.sub (.mul (2) xv5) xv0)
def Vg:FQ.R:=.le (.add (.sub (.mul (4) xv7) (.mul (3) xv2)) xv6) (.sub (.mul (2) xv5) xv0)
def Vh:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (18) xv15)) (.mul (10) xv5)) xv9
def Vi:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (18) xv11)) (.mul (10) xv5)) xv9
def Vj:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (18) xv16)) (.mul (10) xv5)) xv9
def Vk:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv17) xv6)) (.mul (18) xv11)) (.mul (10) xv5)) xv9
def Vl:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv1) (.mul (4) xv2)) (.k 34)) (.mul (31) xv3))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv5 (.mul (8) xv6)) (.mul (4) xv7)))
def Vm:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv1) (.mul (4) xv3)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv2)) (.k 66)) (.mul (3) (.add (.add xv4 (.mul (8) xv5)) (.mul (4) xv6)))
def Vn:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv9 (.mul (8) xv11)) (.mul (4) xv5)))
def Vo:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.k 66)) (.mul (3) (.add (.add xv9 (.mul (8) xv16)) (.mul (4) xv5)))
def Vp:FQ.R:=.le (.add xv0 (.mul (2) xv3)) (.mul (2) xv4)
def Vq:FQ.R:=.le (.add xv0 (.mul (3) xv1)) xv2
def Vr:FQ.R:=.le (.add xv0 xv1) xv5
def Vs:FQ.R:=.le (.add xv0 xv7) xk1
def Vt:FQ.R:=.le (.add xv1 xk1) xv2
def Vu:FQ.R:=.le (.add xv1 xv2) xv3
def Vv:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv18
def Vw:FQ.R:=.le (.add xv2 xv0) xv5
def Vx:FQ.R:=.le (.add xv2 xv1) xv8
def Vy:FQ.R:=.le (.add xv2 xv6) xk1
def Vz:FQ.R:=.le (.add xv2 xv7) xk1
def VA:FQ.R:=.le (.add xv3 xv1) xv0
def VB:FQ.R:=.le (.add xv3 xv2) xk1
def VC:FQ.R:=.le (.add xv3 xv4) xk1
def VD:FQ.R:=.le (.add xv3 xv4) xv5
def VE:FQ.R:=.le (.add xv3 xv5) xk1
def VF:FQ.R:=.le (.add xv3 xv5) xv4
def VG:FQ.R:=.le (.add xv4 (.mul (2) xv7)) (.mul (2) xv13)
def VH:FQ.R:=.le (.add xv4 xv7) xk1
def VI:FQ.R:=.le (.add xv5 xv0) xv6
def VJ:FQ.R:=.le (.add xv5 xv4) xk1
def VK:FQ.R:=.le (.add xv6 (.mul (2) xv0)) (.mul (2) xv3)
def VL:FQ.R:=.le (.add xv6 (.mul (2) xv2)) (.mul (2) xv3)
def VM:FQ.R:=.le (.add xv6 xv4) xk1
def VN:FQ.R:=.le (.add xv6 xv5) xk1
def VO:FQ.R:=.le (.add xv7 xv6) xv4
def VP:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv12) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv8)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv6)) xv4) xk1) (.mul (2) xv7))))
def VQ:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv9) (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6))) (.mul (15) (.sub xk1 xv6))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv16)) (.mul (20) (.sub (.add (.add xv16 (.mul (3) (.sub xk1 xv6))) xv6) (.mul (4) xv7))))
def VR:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv2) xv0) xv1)
def VS:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv4) xv7) xv6) xv14)
def VT:FQ.R:=.le xk0 (.sub xv14 xv15)
def VU:FQ.R:=.le xk0 xv18
def VV:FQ.R:=.le (.k 1024) xv1
def VW:FQ.R:=.le (.k 1024) xv6
def VX:FQ.R:=.le (.k 1024) xv7
def VY:FQ.R:=.le (.k 128) xv11
def VZ:FQ.R:=.le (.k 128) xv2
def V0:FQ.R:=.le (.k 128) xv6
def V1:FQ.R:=.le (.k 16) xv1
def V2:FQ.R:=.le (.k 16) xv10
def V3:FQ.R:=.le (.k 16) xv12
def V4:FQ.R:=.le (.k 16) xv3
def V5:FQ.R:=.le (.k 16) xv4
def V6:FQ.R:=.le (.k 16) xv5
def V7:FQ.R:=.le (.k 16) xv6
def V8:FQ.R:=.le (.k 16) xv7
def V9:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv0) xv2) (.mul (2) xv1))
def Wa:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv1) xv2) (.mul (2) xv0))
def Wb:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv4) xv5) (.mul (2) xv3))
def Wc:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv4) xv7) (.mul (2) xv3))
def Wd:FQ.R:=.le xk2 xv17
def We:FQ.R:=.le xk2 xv5
def Wf:FQ.R:=.le xk2 xv8
def Wg:FQ.R:=.le (.k 2048) xv16
def Wh:FQ.R:=.le (.k 2048) xv17
def Wi:FQ.R:=.le (.k 2048) xv4
def Wj:FQ.R:=.le (.k 2048) xv6
def Wk:FQ.R:=.le (.k 256) xv10
def Wl:FQ.R:=.le (.k 256) xv3
def Wm:FQ.R:=.le (.k 256) xv4
def Wn:FQ.R:=.le xk3 xv0
def Wo:FQ.R:=.le (.k 32) xv5
def Wp:FQ.R:=.le xk4 (.sub (.mul (2) xv0) xv1)
def Wq:FQ.R:=.le (.k 512) xv2
def Wr:FQ.R:=.le (.mul (-12) (.k 1024)) xv13
def Ws:FQ.R:=.le (.mul (-12) (.k 1024)) xv14
def Wt:FQ.R:=.le (.mul (-12) (.k 128)) xv14
def Wu:FQ.R:=.le (.mul (-12) (.k 16)) xv14
def Wv:FQ.R:=.le (.mul (-12) (.k 256)) xv14
def Ww:FQ.R:=.le (.mul (-12) (.k 256)) xv15
def Wx:FQ.R:=.le (.mul (-12) (.k 32)) xv13
def Wy:FQ.R:=.le (.mul (-12) (.k 512)) xv13
def Wz:FQ.R:=.le (.mul (-12) xv16) xv15
def WA:FQ.R:=.le (.mul (-2) (.k 1024)) xv12
def WB:FQ.R:=.le (.mul (-2) (.k 1024)) xv14
def WC:FQ.R:=.le (.mul (-2) (.k 128)) xv13
def WD:FQ.R:=.le (.mul (-2) (.k 16)) xv12
def WE:FQ.R:=.le (.mul (-2) (.k 16)) xv13
def WF:FQ.R:=.le (.mul (-2) (.k 16)) xv16
def WG:FQ.R:=.le (.mul (-2) (.k 256)) xv12
def WH:FQ.R:=.le (.mul (-2) (.k 256)) xv15
def WI:FQ.R:=.le (.mul (-2) (.k 512)) xv15
def WJ:FQ.R:=.le (.mul (-2) (.k 64)) xv12
def WK:FQ.R:=.le (.mul (-2) xv16) xv14
def WL:FQ.R:=.le (.mul (-2) xv17) xv15
def WM:FQ.R:=.le (.mul (-3) (.k 128)) xv14
def WN:FQ.R:=.le (.mul (-3) (.k 16)) xv13
def WO:FQ.R:=.le (.mul (-3) (.k 256)) xv13
def WP:FQ.R:=.le (.mul (-3) (.k 256)) xv14
def WQ:FQ.R:=.le (.mul (-3) (.k 32)) xv13
def WR:FQ.R:=.le (.mul (-3) xv17) xv16
def WS:FQ.R:=.le (.mul (-4) (.k 1024)) xv13
def WT:FQ.R:=.le (.mul (-4) (.k 128)) xv14
def WU:FQ.R:=.le (.mul (-4) (.k 16)) xv13
def WV:FQ.R:=.le (.mul (-4) (.k 16)) xv14
def WW:FQ.R:=.le (.mul (-4) (.k 16)) xv15
def WX:FQ.R:=.le (.mul (-4) (.k 16)) xv16
def WY:FQ.R:=.le (.mul (-4) (.k 32)) xv13
def WZ:FQ.R:=.le (.mul (-4) (.k 32)) xv15
def W0:FQ.R:=.le (.mul (-4) xv16) xv15
def W1:FQ.R:=.le (.mul (-5) (.k 1024)) xv14
def W2:FQ.R:=.le (.mul (-5) (.k 256)) xv15
def W3:FQ.R:=.le (.mul (-5) (.k 512)) xv14
def W4:FQ.R:=.le (.mul (-6) (.k 128)) xv14
def W5:FQ.R:=.le (.mul (-6) (.k 16)) xv13
def W6:FQ.R:=.le (.mul (-6) (.k 16)) xv15
def W7:FQ.R:=.le (.mul (-6) (.k 32)) xv13
def W8:FQ.R:=.le (.mul (-6) (.k 32)) xv15
def W9:FQ.R:=.le (.mul (-6) (.k 512)) xv13
def Xa:FQ.R:=.le (.mul (-6) xv17) xv16
def Xb:FQ.R:=.le (.mul (-8) (.k 1024)) xv13
def Xc:FQ.R:=.le (.mul (-8) (.k 1024)) xv14
def Xd:FQ.R:=.le (.mul (-8) (.k 128)) xv14
def Xe:FQ.R:=.le (.mul (-8) (.k 16)) xv14
def Xf:FQ.R:=.le (.mul (-8) (.k 256)) xv14
def Xg:FQ.R:=.le (.mul (-8) (.k 256)) xv15
def Xh:FQ.R:=.le (.mul (-8) (.k 32)) xv13
def Xi:FQ.R:=.le (.mul (-8) (.k 32)) xv14
def Xj:FQ.R:=.le (.mul (-8) (.k 512)) xv13
def Xk:FQ.R:=.le (.mul (-8) xv16) xv15
def Xl:FQ.R:=.le (.mul (-9) (.k 1024)) xv14
def Xm:FQ.R:=.le (.mul (-9) (.k 256)) xv15
def Xn:FQ.R:=.le (.mul (-9) (.k 32)) xv14
def Xo:FQ.R:=.le (.mul (-9) (.k 512)) xv14
def Xp:FQ.R:=.le (.mul (0) (.k 128)) xv14
def Xq:FQ.R:=.le (.mul (0) (.k 16)) xv13
def Xr:FQ.R:=.le (.mul (0) (.k 16)) xv15
def Xs:FQ.R:=.le (.mul (0) (.k 256)) xv13
def Xt:FQ.R:=.le (.mul (0) (.k 32)) xv13
def Xu:FQ.R:=.le (.mul (0) (.k 32)) xv15
def Xv:FQ.R:=.le (.mul (0) xv17) xv16
def Xw:FQ.R:=.le (.mul (1024) (.add (.neg (.k 49)) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Xx:FQ.R:=.le (.mul (11) (.k 1024)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Xy:FQ.R:=.le (.mul (11) (.k 16)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Xz:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def XA:FQ.R:=.le (.mul (15) (.k 64)) xv15
def XB:FQ.R:=.le (.mul (17) (.k 1024)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def XC:FQ.R:=.le (.mul (17) (.k 16)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def XD:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def XE:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv1 xv2)
def XG:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv2 xv3)
def XH:FQ.R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv15 xv16)
def XI:FQ.R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv3 xv4)
def XJ:FQ.R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv4 xv6)
def XK:FQ.R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv5 xv6)
def XL:FQ.R:=.le (.mul (2) (.add xk1 xk1)) (.sub xv8 xv9)
def XM:FQ.R:=.le (.mul (2) (.add (.k 10) xk1)) (.sub xv6 xv2)
def XN:FQ.R:=.le (.mul (2) (.add (.k 10) xk1)) (.sub xv8 xv7)
def XO:FQ.R:=.le (.mul (2) (.add (.k 114) xk1)) (.sub xv4 xv6)
def XP:FQ.R:=.le (.mul (2) (.add (.k 171) xk1)) (.sub xv4 xv6)
def XQ:FQ.R:=.le (.mul (2) (.add (.k 204) xk1)) (.sub xv4 xv6)
def XR:FQ.R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv2 xv6)
def XS:FQ.R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv5 xv2)
def XT:FQ.R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv5 xv4)
def XU:FQ.R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv6 xv5)
def XV:FQ.R:=.le (.mul (2) (.add (.k 256) xk1)) (.sub xv4 xv6)
def XW:FQ.R:=.le (.mul (2) (.add (.k 28) xk1)) (.sub xv4 xv6)
def XX:FQ.R:=.le (.mul (2) (.add (.k 32) xk1)) (.sub xv4 xv6)
def XY:FQ.R:=.le (.mul (2) (.add (.k 341) xk1)) (.sub xv3 xv2)
def XZ:FQ.R:=.le (.mul (2) (.add (.k 342) xk1)) (.sub xv4 xv6)
def X0:FQ.R:=.le (.mul (2) (.add xk4 xk1)) (.sub xv4 xv6)
def X1:FQ.R:=.le (.mul (2) (.add (.k 42) xk1)) (.sub xv4 xv6)
def X2:FQ.R:=.le (.mul (2) (.add (.k 44) xk1)) (.sub xv4 xv6)
def X3:FQ.R:=.le (.mul (2) (.add xk5 xk1)) (.sub xv4 xv6)
def X4:FQ.R:=.le (.mul (2) (.add xk5 xk1)) (.sub xv8 xv6)
def X5:FQ.R:=.le (.mul (2) (.add (.k 511) xk1)) (.sub xv4 xv6)
def X6:FQ.R:=.le (.mul (2) (.add (.k 57) xk1)) (.sub xv4 xv6)
def X7:FQ.R:=.le (.mul (2) (.add xk6 xk1)) (.sub xv4 xv6)
def X8:FQ.R:=.le (.mul (2) (.add (.k 682) xk1)) (.sub xv4 xv6)
def X9:FQ.R:=.le (.mul (2) (.add (.k 683) xk1)) (.sub xv4 xv6)
def Ya:FQ.R:=.le (.mul (2) (.add (.neg xk1) xk1)) (.sub (.sub (.mul (3) xv4) (.mul (2) xv2)) xv0)
def Yb:FQ.R:=.le (.mul (2) (.k 1024)) xv12
def Yc:FQ.R:=.le (.mul (2) (.k 1024)) xv13
def Yd:FQ.R:=.le (.mul (2) (.k 1024)) xv14
def Ye:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub xv0 xv1) xv2))
def Yf:FQ.R:=.le (.mul (2) (.k 128)) xv11
def Yg:FQ.R:=.le (.mul (2) (.k 128)) xv14
def Yh:FQ.R:=.le (.mul (2) (.k 16)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Yi:FQ.R:=.le (.mul (2) (.k 16)) xv0
def Yj:FQ.R:=.le (.mul (2) (.k 16)) xv10
def Yk:FQ.R:=.le (.mul (2) (.k 16)) xv12
def Yl:FQ.R:=.le (.mul (2) (.k 16)) xv14
def Ym:FQ.R:=.le (.mul (2) (.k 16)) xv15
def Yn:FQ.R:=.le (.mul (2) (.k 256)) xv10
def Yo:FQ.R:=.le (.mul (2) (.k 256)) xv15
def Yp:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub xv0 xv1) xv2))
def Yq:FQ.R:=.le (.mul (2) (.k 32)) xv13
def Yr:FQ.R:=.le (.mul (2) (.k 32)) xv14
def Ys:FQ.R:=.le (.mul (2) (.k 512)) (.mul (4) (.add (.sub xv0 xv1) xv2))
def Yt:FQ.R:=.le (.mul (2) (.k 512)) xv14
def Yu:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub xv0 xv1) xv2))
def Yv:FQ.R:=.le (.mul (2) xv0) xv1
def Yw:FQ.R:=.le (.mul (2) xv10) (.mul (3) xv7)
def Yx:FQ.R:=.le (.mul (2) xv12) (.mul (3) xv11)
def Yy:FQ.R:=.le (.mul (2) xv17) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Yz:FQ.R:=.le (.mul (2) xv18) xv13
def YA:FQ.R:=.le (.mul (2) xv5) xv16
def YB:FQ.R:=.le (.mul (2) xv7) xv6
def YC:FQ.R:=.le (.mul (25) (.sub xv11 xk2)) (.mul (25) xv10)
def YD:FQ.R:=.le (.mul (25) (.sub xv14 xk2)) (.mul (25) xv10)
def YE:FQ.R:=.le (.mul (25) (.sub xv15 xk2)) (.mul (25) xv10)
def YF:FQ.R:=.le (.mul (25) (.sub xv16 xk2)) (.mul (25) xv10)
def YG:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub xv3 xv5) xv4))
def YH:FQ.R:=.le (.mul (3) (.k 1024)) xv13
def YI:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub xv0 xv1) xv2))
def YJ:FQ.R:=.le (.mul (3) (.k 128)) xv14
def YK:FQ.R:=.le (.mul (3) (.k 16)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def YL:FQ.R:=.le (.mul (3) (.k 16)) xv13
def YM:FQ.R:=.le (.mul (3) (.k 16)) xv16
def YN:FQ.R:=.le (.mul (3) (.k 32)) xv14
def YO:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub xv0 xv1) xv2))
def YP:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub xv3 xv5) xv4))
def YQ:FQ.R:=.le (.mul (3) (.k 512)) (.mul (4) (.add (.sub xv4 xv7) xv5))
def YR:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub xv0 xv1) xv2))
def YS:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub xv4 xv7) xv5))
def YT:FQ.R:=.le (.mul (3) (.k 64)) xv13
def YU:FQ.R:=.le (.mul (3) (.k 64)) xv15
def YV:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv12
def YW:FQ.R:=.le (.mul (3) xv3) (.sub (.add (.mul (2) xv4) (.mul (3) xv2)) (.mul (4) xv1))
def YX:FQ.R:=.le (.mul (4) (.add xk1 xk1)) (.sub xv1 (.mul (2) xv0))
def YY:FQ.R:=.le (.mul (4) (.add (.k 104) xk1)) (.add (.sub (.sub xv1 xv4) xv3) (.mul (2) xv0))
def YZ:FQ.R:=.le (.mul (4) (.add (.k 174) xk1)) (.sub xv10 (.mul (2) xv5))
def Y0:FQ.R:=.le (.mul (4) (.add xk2 xk1)) (.sub xv10 (.mul (2) xv5))
def Y1:FQ.R:=.le (.mul (4) (.add (.k 23) xk1)) (.sub xv0 (.mul (2) xv1))
def Y2:FQ.R:=.le (.mul (4) (.add (.k 23) xk1)) (.sub xv1 (.mul (2) xv0))
def Y3:FQ.R:=.le (.mul (4) (.add (.k 27) xk1)) (.sub xv0 (.mul (2) xv1))
def Y4:FQ.R:=.le (.mul (4) (.add (.k 27) xk1)) (.sub xv10 (.mul (2) xv5))
def Y5:FQ.R:=.le (.mul (4) (.add (.k 34) xk1)) (.sub xv10 (.mul (2) xv5))
def Y6:FQ.R:=.le (.mul (4) (.add (.k 514) xk1)) (.sub xv10 (.mul (2) xv5))
def Y7:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.k 128)
def Y8:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.k 32)
def Y9:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.k 512)
def Za:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.k 64)
def Zb:FQ.R:=.le (.mul (4) (.add (.sub xv0 xv7) xv1)) (.mul (64) (.neg (.k 49)))
def Zc:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 32)
def Zd:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.k 512)
def Ze:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (-2) (.k 1024))
def Zf:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (-2) (.k 128))
def Zg:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (-2) (.k 16))
def Zh:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (-2) (.k 32))
def Zi:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (1024) (.neg (.k 49)))
def Zj:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (15) (.k 1024))
def Zk:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (15) (.k 16))
def Zl:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (15) (.k 256))
def Zm:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (512) (.neg (.k 49)))
def Zn:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (64) (.neg xk3))
def Zo:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (64) (.neg (.k 49)))
def Zp:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (9) (.k 1024))
def Zq:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (9) (.k 16))
def Zr:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (9) (.k 256))
def Zs:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 128))
def Zt:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 16))
def Zu:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.neg (.k 256))
def Zv:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv5) xv4)) (.neg (.k 16))
def Zw:FQ.R:=.le (.mul (4) (.add (.sub xv5 xv2) xv3)) (.mul (64) (.neg (.k 49)))
def Zx:FQ.R:=.le (.mul (4) (.k 1024)) xv12
def Zy:FQ.R:=.le (.mul (4) (.k 1024)) xv13
def Zz:FQ.R:=.le (.mul (4) (.k 128)) xv11
def ZA:FQ.R:=.le (.mul (4) (.k 128)) xv13
def ZB:FQ.R:=.le (.mul (4) (.k 16)) xv10
def ZC:FQ.R:=.le (.mul (4) (.k 16)) xv11
def ZD:FQ.R:=.le (.mul (4) (.k 16)) xv12
def ZE:FQ.R:=.le (.mul (4) (.k 16)) xv8
def ZF:FQ.R:=.le (.mul (4) (.k 256)) xv7
def ZG:FQ.R:=.le (.mul (4) (.k 32)) xv13
def ZH:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv10)) xv7) xv4)) xv15
def ZI:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv16 (.mul (2) xv10)) xv7) xv4)) xv17
def ZJ:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv17 (.mul (2) xv11)) xv7) xv4)) xv19
def ZK:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv17 (.mul (2) xv12)) xv7) xv4)) xv18
def ZL:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv8 (.mul (2) xv13)) xv7) xv4)) xv19
def ZM:FQ.R:=.le (.mul (4) xv10) xv11
def ZN:FQ.R:=.le (.mul (4) xv10) xv15
def ZO:FQ.R:=.le (.mul (4) xv10) xv16
def ZP:FQ.R:=.le (.mul (4) xv11) xv12
def ZQ:FQ.R:=.le (.mul (4) xv12) xv15
def ZR:FQ.R:=.le (.mul (4) xv12) xv18
def ZS:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def ZT:FQ.R:=.le (.mul (5) (.k 16)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def ZU:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def ZV:FQ.R:=.le (.mul (5) (.k 32)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def ZW:FQ.R:=.le (.mul (5) xv1) (.add (.add (.sub (.add (.mul (4) xv2) (.mul (4) xv3)) (.mul (2) xv4)) (.mul (5) xv5)) xk2)
def ZX:FQ.R:=.le (.mul (5) xv1) (.add (.add (.sub (.add (.mul (4) xv6) (.mul (4) xv7)) (.mul (2) xv4)) (.mul (5) xv2)) xk2)
def ZY:FQ.R:=.le (.mul (512) (.add (.neg (.k 49)) xk1)) (.mul (4) (.add (.sub xv1 xv4) xv2))
def ZZ:FQ.R:=.le (.mul (512) (.add (.neg (.k 49)) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Z0:FQ.R:=.le (.mul (6) (.k 128)) xv15
def Z1:FQ.R:=.le (.mul (6) (.k 256)) xv15
def Z2:FQ.R:=.le (.mul (6) (.k 32)) xv14
def Z3:FQ.R:=.le (.mul (6) (.k 512)) xv15
def Z4:FQ.R:=.le (.mul (64) (.add (.neg xk3) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Z5:FQ.R:=.le (.mul (64) (.add (.neg (.k 49)) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Z6:FQ.R:=.le (.mul (7) (.k 16)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Z7:FQ.R:=.le (.mul (7) (.k 16)) (.mul (4) (.add (.sub xv6 xv1) xv5))
def Z8:FQ.R:=.le (.mul (8) (.k 16)) (.mul (4) (.add (.sub xv3 xv4) xv7))
def Z9:FQ.R:=.le (.mul (9) (.k 1024)) xv14
def Aaa:FQ.R:=.le (.mul (9) (.k 256)) xv15
def Aab:FQ.R:=.le (.mul (9) (.k 512)) xv14
def Aac:FQ.R:=.le (.neg (.k 1024)) xv11
def Aad:FQ.R:=.le (.neg (.k 128)) xv14
def Aae:FQ.R:=.le (.neg (.k 16)) xv11
def Aaf:FQ.R:=.le (.neg (.k 16)) xv13
def Aag:FQ.R:=.le (.neg (.k 16)) xv14
def Aah:FQ.R:=.le (.neg (.k 256)) xv11
def Aai:FQ.R:=.le (.neg (.k 32)) xv14
def Aaj:FQ.R:=.le (.neg xv0) xv1
def Aak:FQ.R:=.le (.neg xv16) xv13
def Aal:FQ.R:=.le (.neg xv17) xv15
def Aam:FQ.R:=.le (.neg xv18) xv15
def Aan:FQ.R:=.le (.neg xv2) xv0
def Aao:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv2) xv3) xk1) xv4) xv5) (.sub (.add (.mul (3) xv4) xv1) (.mul (2) xv0))
def Aap:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv1) xk1) xv0) xv3) (.sub (.add (.mul (3) xv0) xv6) (.mul (2) xv7))
def Aaq:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv14) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def Aar:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv8) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))
def Aas:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv5) xv4) xk1) xv0) xv1) xk0
def Aat:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv5) xv7) xk1) xv4) xv1) xk0
def Aau:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (4) xv11)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def Aav:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv16) xv6)) (.mul (4) xv11)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def Aaw:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv8) xv6)) (.mul (4) xv10)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv12
def Aax:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv6) (.mul (4) xv2)) xv4) xv0)) (.mul (4) xv7)) (.mul (10) xv1)) (.mul (48) xv8)) (.k 28)) xv9
def Aay:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv7) (.mul (4) xv3)) xv5) xv0)) (.mul (4) xv8)) (.mul (10) xv2)) (.mul (48) xv1)) (.k 28)) xv9
def Aaz:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv7) (.mul (4) xv6)) xv5) xv2)) (.mul (4) xv8)) (.mul (10) xv9)) (.mul (48) xv1)) (.k 28)) xv10
def AaA:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv8) (.mul (4) xv4)) xv6) xv0)) (.mul (4) xv9)) (.mul (10) xv3)) (.mul (48) xv2)) (.k 28)) xv10
def AaB:FQ.R:=.le (.sub (.add (.mul (2) xv12) xv4) xv0) (.add (.mul (2) xv3) (.mul (2) xv7))
def AaC:FQ.R:=.le (.sub (.add (.mul (3) xv0) xv1) (.mul (2) xv2)) (.sub (.add (.add (.sub (.mul (2) xv6) xv4) xk1) xv0) xv5)
def AaD:FQ.R:=.le (.sub (.mul (2) xv0) (.mul (2) xv2)) xv4
def AaE:FQ.R:=.le (.sub (.mul (2) xv5) (.mul (2) xv2)) xv7
def AaF:FQ.R:=.le (.sub (.mul (2) xv5) (.mul (2) xv4)) xv1
def AaG:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 1024))) xv14
def AaH:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 256))) xv15
def AaI:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 512))) xv14
def AaJ:FQ.R:=.le (.sub (.mul (4) xv10) (.mul (2) (.add xv4 xv0))) xv14
def AaK:FQ.R:=.le (.sub (.mul (4) xv10) (.mul (2) (.add xv4 xv0))) xv15
def AaL:FQ.R:=.le (.sub (.mul (4) xv10) (.mul (2) (.add xv4 xv0))) xv17
def AaM:FQ.R:=.le (.sub (.mul (4) xv12) (.mul (2) (.add xv4 xv0))) xv15
def AaN:FQ.R:=.le (.sub (.mul (4) xv12) (.mul (2) (.add xv4 xv0))) xv16
def AaO:FQ.R:=.le (.sub (.mul (4) xv13) (.mul (2) (.add xv4 xv0))) xv19
def AaP:FQ.R:=.le (.sub (.mul (4) xv3) (.mul (2) (.add xv4 xv1))) xv5
def AaQ:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv9 (.mul (8) xv11)) (.mul (4) xv5)))
def AaR:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv9 (.mul (8) xv14)) (.mul (4) xv5)))
def AaS:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv9 (.mul (8) xv15)) (.mul (4) xv5)))
def AaT:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv3) (.mul (4) xv7)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv4)) (.mul (3) (.add (.add xv9 (.mul (8) xv16)) (.mul (4) xv5)))
def AaU:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv5) (.mul (4) xv1)) xv3) xv0)) (.mul (15) xv0)) (.mul (42) xv7)) (.k 31)) (.mul (15) xv3)) (.mul (20) (.sub (.add (.mul (3) xv0) xv6) (.mul (2) xv7)))) (.mul (2) xv8)
def AaV:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv6) (.mul (4) xv4)) xv3) xv0)) (.mul (15) xv0)) (.mul (42) xv2)) (.k 31)) (.mul (15) xv3)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv5) xv4) xk1) xv0) xv3))) (.mul (2) xv7)
def AaW:FQ.R:=.le (.sub xv0 (.mul (2) xv1)) (.mul (4) xk1)
def AaX:FQ.R:=.le (.sub xv0 (.mul (2) xv1)) (.mul (4) (.k 171))
def AaY:FQ.R:=.le (.sub xv0 (.mul (2) xv1)) (.mul (4) (.k 27))
def AaZ:FQ.R:=.le (.sub xv0 xv1) (.mul (2) xk1)
def Aa0:FQ.R:=.le (.sub xv1 xv0) (.mul (2) (.k 10))
def Aa1:FQ.R:=.le (.sub xv1 xv0) (.mul (2) (.k 256))
def Aa2:FQ.R:=.le (.sub xv1 xv4) (.mul (2) xk8)
def Aa3:FQ.R:=.le (.sub xv10 (.k 16)) xv8
def Aa4:FQ.R:=.le (.sub xv10 (.k 256)) xv7
def Aa5:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 171))
def Aa6:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 174))
def Aa7:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 26))
def Aa8:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 27))
def Aa9:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 34))
def Aba:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 344))
def Abb:FQ.R:=.le (.sub xv10 (.mul (2) xv5)) (.mul (4) (.k 514))
def Abc:FQ.R:=.le (.sub xv11 (.k 128)) xv8
def Abd:FQ.R:=.le (.sub xv12 (.k 16)) xv11
def Abe:FQ.R:=.le (.sub xv13 xv18) xv11
def Abf:FQ.R:=.le (.sub xv14 xv15) (.add (.mul (2) xv4) (.mul (2) xv0))
def Abg:FQ.R:=.le (.sub xv15 (.k 1024)) xv12
def Abh:FQ.R:=.le (.sub xv15 (.k 512)) xv12
def Abi:FQ.R:=.le (.sub xv15 (.k 64)) xv12
def Abj:FQ.R:=.le (.sub xv15 (.mul (2) (.k 1024))) xv13
def Abk:FQ.R:=.le (.sub xv15 (.mul (2) (.k 512))) xv13
def Abl:FQ.R:=.le (.sub xv15 (.mul (2) (.k 64))) xv13
def Abm:FQ.R:=.le (.sub xv16 (.k 1024)) xv12
def Abn:FQ.R:=.le (.sub xv16 (.k 128)) xv13
def Abo:FQ.R:=.le (.sub xv16 (.k 256)) xv13
def Abp:FQ.R:=.le (.sub xv16 (.k 32)) xv13
def Abq:FQ.R:=.le (.sub xv16 (.k 512)) xv13
def Abr:FQ.R:=.le (.sub xv16 (.mul (2) (.k 1024))) xv13
def Abs:FQ.R:=.le (.sub xv16 (.mul (2) (.k 256))) xv14
def Abt:FQ.R:=.le (.sub xv16 (.mul (2) (.k 32))) xv14
def Abu:FQ.R:=.le (.sub xv16 (.mul (2) (.k 512))) xv14
def Abv:FQ.R:=.le (.sub xv16 (.mul (2) (.k 64))) xv13
def Abw:FQ.R:=.le (.sub xv16 (.mul (2) (.k 64))) xv14
def Abx:FQ.R:=.le (.sub xv17 (.k 32)) xv13
def Aby:FQ.R:=.le (.sub xv17 (.k 512)) xv12
def Abz:FQ.R:=.le (.sub xv17 (.mul (2) (.k 128))) xv14
def AbA:FQ.R:=.le (.sub xv17 (.mul (2) (.k 512))) xv13
def AbB:FQ.R:=.le (.sub xv17 (.mul (2) (.k 64))) xv13
def AbC:FQ.R:=.le (.sub xv17 xv18) (.add (.mul (2) xv4) (.mul (2) xv0))
def AbD:FQ.R:=.le (.sub xv18 (.k 128)) xv13
def AbE:FQ.R:=.le (.sub xv18 (.k 256)) xv13
def AbF:FQ.R:=.le (.sub xv18 (.k 64)) xv13
def AbG:FQ.R:=.le (.sub xv2 xv0) (.mul (2) (.k 63))
def AbH:FQ.R:=.le (.sub xv2 xv3) (.mul (2) (.k 10))
def AbI:FQ.R:=.le (.sub xv3 xv0) (.mul (2) (.k 256))
def AbJ:FQ.R:=.le (.sub xv3 xv2) (.mul (2) (.k 21))
def AbK:FQ.R:=.le (.sub xv3 xv4) (.mul (2) (.k 11))
def AbL:FQ.R:=.le (.sub xv3 xv4) (.mul (2) (.k 21))
def AbM:FQ.R:=.le (.sub xv3 xv4) (.mul (2) (.k 31))
def AbN:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 21))
def AbO:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 340))
def AbP:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 11))
def AbQ:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 115))
def AbR:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 127))
def AbS:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 14))
def AbT:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 21))
def AbU:FQ.R:=.le (.sub xv4 xv0) (.mul (2) xk3)
def AbV:FQ.R:=.le (.sub xv4 xv3) (.mul (2) (.k 21))
def AbW:FQ.R:=.le (.sub xv4 xv5) (.mul (2) xk1)
def AbX:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 115))
def AbY:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 171))
def AbZ:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 204))
def Ab0:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 230))
def Ab1:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 341))
def Ab2:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 358))
def Ab3:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 42))
def Ab4:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 44))
def Ab5:FQ.R:=.le (.sub xv4 xv6) (.mul (2) xk5)
def Ab6:FQ.R:=.le (.sub xv4 xv6) (.mul (2) (.k 89))
def Ab7:FQ.R:=.le (.sub xv4 xv8) (.mul (2) xk1)
def Ab8:FQ.R:=.le (.sub xv5 xv0) (.mul (2) (.k 21))
def Ab9:FQ.R:=.le (.sub xv5 xv0) (.mul (2) (.k 84))
def Aca:FQ.R:=.le (.sub xv5 xv1) (.mul (2) xk1)
def Acb:FQ.R:=.le (.sub xv5 xv3) (.mul (2) (.k 21))
def Acc:FQ.R:=.le (.sub xv5 xv6) xv5
def Acd:FQ.R:=.le (.sub xv6 xv0) (.mul (2) (.k 170))
def Ace:FQ.R:=.le (.sub xv6 xv0) (.mul (2) xk5)
def Acf:FQ.R:=.le (.sub xv7 xv0) (.mul (2) (.k 21))
def Acg:FQ.R:=.le (.sub xv7 xv4) (.mul (2) (.k 21))
def Ach:FQ.R:=.le (.sub xv7 xv4) (.mul (2) (.k 63))
def Aci:FQ.R:=.le (.sub xv8 xv0) (.mul (2) (.k 10))
def Acj:FQ.R:=.le (.sub xv8 xv0) (.mul (2) (.k 114))
def Ack:FQ.R:=.le (.sub xv8 xv0) (.mul (2) (.k 22))
def Acl:FQ.R:=.le (.sub xv8 xv0) (.mul (2) xk5)
def Acm:FQ.R:=.le (.sub xv8 xv0) (.mul (2) xk6)
def Acn:FQ.R:=.le (.sub xv8 xv5) (.mul (2) (.k 178))
def Aco:FQ.R:=.le (.sub xv8 xv9) (.add (.mul (2) xv4) (.mul (2) xv0))
def Acp:FQ.R:=.le xv0 (.add xv1 xv2)
def Acq:FQ.R:=.le xv0 (.k 110)
def Acr:FQ.R:=.le xv0 (.sub (.add (.mul (2) xv3) xv5) (.mul (4) xv4))
def Acs:FQ.R:=.le xv0 (.sub (.add (.mul (2) xv3) xv6) (.mul (4) xv4))
def Act:FQ.R:=.le xv0 xv3
def Acu:FQ.R:=.le xv1 (.k 128)
def Acv:FQ.R:=.le xv1 (.k 341)
def Acw:FQ.R:=.le xv1 (.k 512)
def Acx:FQ.R:=.le xv1 (.k 53)
def Acy:FQ.R:=.le xv1 (.k 64)
def Acz:FQ.R:=.le xv1 xk7
def AcA:FQ.R:=.le xv1 (.mul (2) (.k 128))
def AcB:FQ.R:=.le xv1 (.mul (2) (.k 512))
def AcC:FQ.R:=.le xv1 (.mul (2) (.k 64))
def AcD:FQ.R:=.le xv1 (.mul (3) (.k 128))
def AcE:FQ.R:=.le xv1 (.mul (3) (.k 512))
def AcF:FQ.R:=.le xv10 (.k 15)
def AcG:FQ.R:=.le xv10 (.k 355)
def AcH:FQ.R:=.le xv10 (.k 48)
def AcI:FQ.R:=.le xv10 (.k 692)
def AcJ:FQ.R:=.le xv10 (.k 84)
def AcK:FQ.R:=.le xv10 (.k 91)
def AcL:FQ.R:=.le xv13 xk1
def AcM:FQ.R:=.le xv14 xk3
def AcN:FQ.R:=.le xv15 (.k 16)
def AcO:FQ.R:=.le xv15 xk3
def AcP:FQ.R:=.le xv15 (.k 512)
def AcQ:FQ.R:=.le xv15 (.mul (2) (.k 16))
def AcR:FQ.R:=.le xv15 (.mul (2) (.k 512))
def AcS:FQ.R:=.le xv15 (.mul (3) (.k 1024))
def AcT:FQ.R:=.le xv15 (.mul (3) (.k 16))
def AcU:FQ.R:=.le xv15 (.mul (3) (.k 512))
def AcV:FQ.R:=.le xv15 (.mul (3) (.k 64))
def AcW:FQ.R:=.le xv15 (.sub (.mul (4) xv11) (.k 1024))
def AcX:FQ.R:=.le xv15 (.sub (.mul (4) xv11) (.k 512))
def AcY:FQ.R:=.le xv16 (.mul (3) (.k 128))
def AcZ:FQ.R:=.le xv16 (.sub (.mul (4) xv11) (.k 512))
def Ac0:FQ.R:=.le xv17 xk1
def Ac1:FQ.R:=.le xv17 (.k 16)
def Ac2:FQ.R:=.le xv17 (.k 32)
def Ac3:FQ.R:=.le xv17 (.mul (2) (.k 16))
def Ac4:FQ.R:=.le xv17 (.mul (2) (.k 32))
def Ac5:FQ.R:=.le xv17 (.mul (3) (.k 16))
def Ac6:FQ.R:=.le xv17 (.mul (3) (.k 32))
def Ac7:FQ.R:=.le xv17 (.sub (.mul (4) xv10) (.k 256))
def Ac8:FQ.R:=.le xv17 xv13
def Ac9:FQ.R:=.le xv18 (.sub (.mul (4) xv11) (.k 64))
def Ada:FQ.R:=.le xv18 xv13
def Adb:FQ.R:=.le xv2 (.k 2047)
def Adc:FQ.R:=.le xv2 (.k 257)
def Ade:FQ.R:=.le xv2 (.k 42)
def Adf:FQ.R:=.le xv2 (.k 513)
def Adg:FQ.R:=.le xv2 (.neg (.k 5126))
def Adh:FQ.R:=.le xv3 (.k 10)
def Adi:FQ.R:=.le xv3 (.k 129)
def Adj:FQ.R:=.le xv3 (.k 13)
def Adk:FQ.R:=.le xv3 (.k 141)
def Adl:FQ.R:=.le xv3 (.k 1450)
def Adm:FQ.R:=.le xv3 (.k 15)
def Adn:FQ.R:=.le xv3 (.k 17)
def Ado:FQ.R:=.le xv3 (.k 19)
def Adp:FQ.R:=.le xv3 (.k 213)
def Adq:FQ.R:=.le xv3 (.k 24)
def Adr:FQ.R:=.le xv3 (.k 256)
def Ads:FQ.R:=.le xv3 (.k 34)
def Adt:FQ.R:=.le xv3 (.k 426)
def Adu:FQ.R:=.le xv3 xk5
def Adv:FQ.R:=.le xv3 (.k 563)
def Adw:FQ.R:=.le xv3 (.k 682)
def Adx:FQ.R:=.le xv3 (.k 684)
def Ady:FQ.R:=.le xv3 (.k 725)
def Adz:FQ.R:=.le xv3 (.k 83)
def AdA:FQ.R:=.le xv3 (.k 85)
def AdB:FQ.R:=.le xv3 (.k 853)
def AdC:FQ.R:=.le xv3 (.neg (.k 10246))
def AdD:FQ.R:=.le xv3 (.neg (.k 5126))
def AdE:FQ.R:=.le xv3 (.sub (.add (.mul (2) xv2) xv0) (.mul (4) xv1))
def AdF:FQ.R:=.le xv3 (.sub xv13 (.mul (2) xv7))
def AdG:FQ.R:=.le xv3 xv1
def AdH:FQ.R:=.le xv3 xv4
def AdI:FQ.R:=.le xv4 (.add xk1 (.sub xv4 xv8))
def AdJ:FQ.R:=.le xv4 (.k 10)
def AdK:FQ.R:=.le xv4 (.k 128)
def AdL:FQ.R:=.le xv4 (.k 1365)
def AdM:FQ.R:=.le xv4 (.k 14)
def AdN:FQ.R:=.le xv4 (.k 16)
def AdO:FQ.R:=.le xv4 (.k 170)
def AdP:FQ.R:=.le xv4 (.k 25)
def AdQ:FQ.R:=.le xv4 (.k 358)
def AdR:FQ.R:=.le xv4 (.k 40913)
def AdS:FQ.R:=.le xv4 (.k 46)
def AdT:FQ.R:=.le xv4 (.k 64)
def AdU:FQ.R:=.le xv4 (.k 682)
def AdV:FQ.R:=.le xv4 (.k 89)
def AdW:FQ.R:=.le xv4 (.k 921)
def AdX:FQ.R:=.le xv4 (.sub (.add (.mul (2) xv5) xv2) (.mul (4) xv1))
def AdY:FQ.R:=.le xv5 (.add xv8 xv2)
def AdZ:FQ.R:=.le xv5 (.k 20433)
def Ad0:FQ.R:=.le xv5 (.k 21)
def Ad1:FQ.R:=.le xv5 (.k 2509)
def Ad2:FQ.R:=.le xv5 (.k 44)
def Ad3:FQ.R:=.le xv5 (.k 53)
def Ad4:FQ.R:=.le xv5 (.k 682)
def Ad5:FQ.R:=.le xv5 (.sub (.add (.mul (2) xv2) xv4) (.mul (4) xv6))
def Ad6:FQ.R:=.le xv5 xv6
def Ad7:FQ.R:=.le xv6 (.add xv1 xv0)
def Ad8:FQ.R:=.le xv6 (.k 13)
def Ad9:FQ.R:=.le xv6 (.k 158)
def Aea:FQ.R:=.le xv6 (.k 17)
def Aeb:FQ.R:=.le xv6 (.k 20429)
def Aec:FQ.R:=.le xv6 (.k 22)
def Aed:FQ.R:=.le xv6 (.k 40909)
def Aee:FQ.R:=.le xv6 (.k 44)
def Aef:FQ.R:=.le xv6 (.k 52)
def Aeg:FQ.R:=.le xv6 xv7
def Aeh:FQ.R:=.le xv7 (.k 10)
def Aei:FQ.R:=.le xv7 (.k 21)
def Aej:FQ.R:=.le xv7 (.k 255)
def Aek:FQ.R:=.le xv7 (.k 2731)
def Ael:FQ.R:=.le xv7 (.k 28)
def Aem:FQ.R:=.le xv7 (.k 333)
def Aen:FQ.R:=.le xv7 (.k 44)
def Aeo:FQ.R:=.le xv7 xk5
def Aep:FQ.R:=.le xv7 (.k 511)
def Aeq:FQ.R:=.le xv7 (.k 52)
def Aer:FQ.R:=.le xv7 (.k 852)
def Aes:FQ.R:=.le xv7 (.k 99)
def Aet:FQ.R:=.le xv7 (.neg (.k 10246))
def Aeu:FQ.R:=.le xv7 (.neg (.k 5126))
def Aev:FQ.R:=.le xv7 (.neg (.k 646))
def Aew:FQ.R:=.le xv7 xv8
def Aex:FQ.R:=.le xv8 (.k 12)
def Aey:FQ.R:=.le xv8 (.k 1653)
def Aez:FQ.R:=.le xv8 (.k 22)
def AeA:FQ.R:=.le xv8 (.k 798)
def AeB:FQ.R:=.le xv9 (.k 158)
def AeC:FQ.R:=.le xv9 (.k 189)
def AeD:FQ.R:=.le xv9 (.k 20433)
def AeE:FQ.R:=.le xv9 (.k 239)
def AeF:FQ.R:=.le xv9 (.k 30)
def AeG:FQ.R:=.le xv9 (.k 3358)
def AeH:FQ.R:=.le xv9 (.k 373)
def AeI:FQ.R:=.le xv9 (.k 40913)
def AeJ:FQ.R:=.le xv9 (.k 4213)
def AeK:FQ.R:=.le xv9 (.k 48)
def AeL:FQ.R:=.le xv9 (.k 53)
def AeM:FQ.R:=.le xv9 (.k 66)
def AeN:FQ.R:=.le xv9 (.k 79)
def AeO:FQ.R:=.le xv9 (.k 798)
def AeP:FQ.R:=.le xv9 (.k 829)
def AeQ:FQ.R:=.le xv9 (.k 84)
def AeR:FQ.R:=.le xv9 (.k 99)
def AeS:Int:=160000000000
def AeT:Int:=160000000040
def AeU:Int:=480000000120
def AeV:Int:=1200
def AeW:Int:=2000
def AeX:Int:=480000000000
def AeY:Int:=80000000000
def AeZ:Int:=80000000020
def Ae0:Int:=6000
def Ae1:Int:=240000000060
def Ae2:Int:=240000000000
def Ae3:Int:=3000
def Ae4:Int:=1000
def Ae5:Int:=40000000000
def Ae6:Int:=40000000010
def Ae7:Int:=1120
def Ae8:Int:=159999988000
def Ae9:Int:=60000006000
def Afa:Int:=2400000000600
def Afb:Int:=120000000000
def Afc:Int:=120000000030
def Afd:Int:=800000000000
def Afe:Int:=2400000000000
def Aff:Int:=800000000200
def Afg:Int:=39999997000
def Afh:Int:=3200000000000
def Afi:Int:=3200000000800
def Afj:Int:=320000000000
def Afk:Int:=320000000080
def Afl:Int:=960000000000
def Afm:Int:=960000000240
def Afn:Int:=4000000000000
def Afo:Int:=4000000001000
def Afp:Int:=12000000000000
def Afq:Int:=12000000003000
def Afr:Int:=239999982000
def Afs:Int:=10400000000000
def Aft:Int:=10400000002600
def Afu:Int:=-240000000000
@[reducible] def Afv:List FQ.C:=[⟨[AC,AI],[1,1]⟩,⟨[AI,AC],[1,1]⟩,⟨[Yi,Sg],[1,1]⟩,⟨[Gr,Ft],[1,1]⟩,⟨[Oh,Lk],[1,1]⟩,⟨[Of,Lj],[1,1]⟩]
theorem Afw:FQ.allOk 1 Afv=true:=by decide +kernel
@[reducible] def Afx:List FQ.C:=[⟨[AI,AY,CE],[2,1,1]⟩,⟨[AJ,AY,CF],[1,1,1]⟩,⟨[AC,A4,E9],[1,2,1]⟩,⟨[BI,AC,CD],[1,1,1]⟩,⟨[AI,CE,AY],[2,1,1]⟩,⟨[IH,Jo,Acy],[4,1,1]⟩,⟨[IH,Jo,AcC],[4,1,1]⟩,⟨[IH,Jo,P3],[4,1,1]⟩,⟨[AC,P2,CD],[1,1,1]⟩,⟨[IG,Jo,Acw],[4,1,1]⟩,⟨[IG,Jo,AcB],[4,1,1]⟩,⟨[IG,Jo,AcE],[4,1,1]⟩,⟨[Yv,F1,A4],[1,2,1]⟩,⟨[An,Y2,A4],[2,1,1]⟩,⟨[AJ,Uf,Aa1],[1,1,1]⟩,⟨[AJ,L2,Pw],[1,1,1]⟩,⟨[AI,Y1,Ao],[1,1,2]⟩,⟨[Y3,Ao,Acq],[1,2,1]⟩,⟨[Ty,AaY,A4],[1,1,2]⟩,⟨[AJ,TQ,Aa0],[1,1,1]⟩,⟨[AC,BI,CD],[1,1,1]⟩,⟨[Fs,NU,Pu],[1,1,1]⟩]
theorem Afy:FQ.allOk 2 Afx=true:=by decide +kernel
@[reducible] def Afz:List FQ.C:=[⟨[BW,CK],[1,1]⟩,⟨[Ff,EC],[1,1]⟩,⟨[QI,YI],[1,1]⟩,⟨[AJ,Iw,A4,Dv],[3,1,1,2]⟩,⟨[Yu,Za],[1,1]⟩,⟨[QK,YR],[1,1]⟩,⟨[YR,QK],[1,1]⟩,⟨[Ys,Y9],[1,1]⟩,⟨[QJ,YO],[1,1]⟩,⟨[YO,QJ],[1,1]⟩,⟨[AJ,BY,V9,Bw],[3,1,1,3]⟩]
theorem AfA:FQ.allOk 3 Afz=true:=by decide +kernel
@[reducible] def AfB:List FQ.C:=[⟨[AJ,D4,DG,AL,Bw],[3,2,1,1,2]⟩,⟨[AJ,BY,AdG,V9,BT],[3,1,3,1,3]⟩]
theorem AfC:FQ.allOk 4 AfB=true:=by decide +kernel
@[reducible] def AfD:List FQ.C:=[⟨[An,Ao,Dx,CS,AL,AK],[4,1,1,1,2,3]⟩,⟨[Ix,CN,Hi,Ab,DK,Kx],[12,-6,1,-6,2,10]⟩,⟨[An,Ao,Dx,CS,AK,AL],[4,1,1,1,3,2]⟩,⟨[AJ,Ao,Bg,YW,AbU,L1],[2,7,3,1,2,3]⟩,⟨[IH,CN,Rz,Cf,Ui,Qs],[8,-4,1,4,4,8]⟩,⟨[Ix,QO,H3,A7,IF,Adc],[12,1,6,-6,2,10]⟩,⟨[AJ,DL,Kv,U2,M0,AbI],[2,2,1,1,1,2]⟩,⟨[IG,QP,H3,A7,IF,Adf],[12,1,6,-6,2,10]⟩,⟨[Dm,FJ,Cf,IB,Adq,Rx],[-4,4,4,8,8,1]⟩]
theorem AfE:FQ.allOk 5 AfD=true:=by decide +kernel
@[reducible] def AfF:List FQ.C:=[⟨[AJ,Ao,Ea,DY,A7,A8],[2,1,1,1,-3,1]⟩,⟨[An,E6,Fn,De,A8,A7],[1,1,1,2,-3,1]⟩,⟨[BA,Qu,Dn,A8,Pj],[1,1,-5,1,1]⟩,⟨[An,GN,V4,SJ,Aas,XE,Qz],[1,1,4,-2,1,1,3]⟩,⟨[An,CR,C1,Zv,Aca],[4,4,4,1,4]⟩,⟨[An,CR,C1,OF,PX],[4,4,4,1,4]⟩,⟨[An,AV,Av,II,Ia,HI,KE],[3,2,3,4,1,1,6]⟩,⟨[AJ,Ao,Ea,A7,A8,DY],[2,1,1,-3,1,1]⟩,⟨[AJ,IB,BM,RT,Bs,C5,AbP],[10,12,-6,1,-6,2,10]⟩,⟨[An,BA,Lt,Dn,M3,NV,G7],[1,1,-1,-1,1,1,3]⟩,⟨[AJ,Ao,Bg,II,HH,AbT,C4],[5,3,3,4,1,6,3]⟩,⟨[AJ,Ao,Bg,Aw,M7,HJ,PW],[5,3,3,3,4,1,6]⟩,⟨[AJ,DL,BM,Hp,Bs,C5,Kd],[10,12,-6,1,-6,2,10]⟩,⟨[An,Dn,Aao,Eb,AdE,A8],[1,-3,1,2,1,1]⟩,⟨[BA,II,Ax,Ao,LJ,KE,EE],[1,4,3,3,1,6,2]⟩,⟨[EE,M6,AbL,Tc,Ao,C4,Eb],[3,4,6,1,3,3,5]⟩,⟨[An,Ao,Ade,II,S6,If,CW],[3,3,6,4,1,2,1]⟩,⟨[Wn,Gb,G6,S9,Ml,AbJ,Ay],[3,4,5,1,3,6,3]⟩,⟨[Ph,Ay,P4,G6,A7,Bs],[1,1,1,2,-3,1]⟩,⟨[AJ,IB,BM,RS,AbS,Bs,C5],[10,12,-6,1,10,-6,2]⟩,⟨[AJ,F5,BM,RR,Bs,C5,AbQ],[10,12,-6,1,-6,2,10]⟩,⟨[AJ,Ao,Bg,Aw,Wm,HJ,Ab9],[5,3,3,3,4,1,6]⟩,⟨[AJ,Ao,AbG,U9,Pg,Mk,Zw],[4,4,4,4,4,4,1]⟩,⟨[Dm,Ab,Eb,M4,IB,AbK,RP],[-6,-6,10,2,12,10,1]⟩,⟨[EE,MK,Iz,PS,Ti,AO,Ao],[3,4,3,6,1,5,3]⟩]
theorem AfG:FQ.allOk 6 AfF=true:=by decide +kernel
@[reducible] def AfH:List FQ.C:=[⟨[An,AV,Av,V4,FE,FA,FX,AdJ],[3,3,5,6,1,-1,1,9]⟩,⟨[An,AV,Ir,Ade,HF,EM,Hy,Ay],[3,3,1,9,1,6,-1,5]⟩,⟨[Dm,A7,AbN,Acs,Gb,VM,Ab,AO],[-1,-5,3,1,2,1,-1,3]⟩,⟨[Dt,HB,Hq,RX,Pv,LZ,AL,KF],[4,12,8,-3,4,4,12,12]⟩,⟨[An,GN,II,CW,HK,XU,IT,Aee],[3,3,4,3,1,2,3,8]⟩,⟨[An,AV,Av,II,FE,FA,FX,QA],[3,3,5,6,1,-1,1,9]⟩,⟨[AJ,BY,II,Ep,KD,Kk,Ab,A8],[3,1,2,-1,1,3,-5,-1]⟩,⟨[Dm,AbL,Ad3,Bo,Ta,Hq,FK,RQ],[12,4,12,12,4,8,4,-3]⟩,⟨[An,BX,XI,Tk,PQ,Ad2,EM,XS],[3,3,3,1,3,8,4,2]⟩,⟨[AC,Ao,Tn,Vp,Lv,EG,AL,QS],[17,2,2,1,-62,62,22,-4]⟩,⟨[AI,Ao,Tm,A8,MV,VK,Ml,QT],[22,2,2,-62,17,1,62,-4]⟩,⟨[An,Tl,A8,MV,AK,VL,Ml,QR],[2,2,-62,17,22,1,62,-4]⟩,⟨[AJ,Ao,Bg,V4,Ep,We,AaC,Ace],[1,3,2,2,-1,2,1,3]⟩,⟨[An,Ao,LM,Aed,CW,If,Pf,AdC],[39,1,1,1,1,38,8,4]⟩,⟨[An,Ao,LM,Aeb,CW,If,Pf,AdD],[39,1,1,1,1,38,8,4]⟩]
theorem AfI:FQ.allOk 7 AfH=true:=by decide +kernel
@[reducible] def AfJ:List FQ.C:=[⟨[An,Fg,EF,FF,FB,Aat,Px],[3,1,3,1,2,2,1]⟩,⟨[An,AV,BX,CQ,CP,Fw,Lh,Aeq],[12,8,4,4,12,8,-3,12]⟩,⟨[An,AV,Av,Aw,Bx,V7,BB,Bu,RD],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,V7,BB,Bu,RG],[14,6,1,2,2,2,5,-1,1]⟩,⟨[AJ,Du,Dr,SA,R0,CM,DH,Ad8],[14,4,12,8,-3,6,6,12]⟩,⟨[An,AV,Av,Aw,Bx,F7,BB,Bu,Hl],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,EM,BB,Bu,Fr],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,EM,BB,Bu,Hk],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,Ao,Bg,Aw,By,E8,Hc,RB,Et],[1,51,43,2,2,1,4,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,F7,BB,Bu,RE],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,EL,BB,Bu,Lc],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,EL,BB,Bu,Ld],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,Ao,Bg,Aw,By,E8,Hc,YS,Et],[1,51,43,2,2,1,4,1,1]⟩,⟨[ED,Ek,Ax,EG,Az,EA,Aw,R8,M6],[5,-1,2,6,14,2,1,1,2]⟩,⟨[An,Ao,FT,QW,Az,FV,FO,Fz,M9],[14,1,6,1,2,5,2,-1,2]⟩,⟨[EE,Ao,Mf,Ad2,Az,SK,Av,M9,Rq],[6,14,2,10,6,-6,2,12,1]⟩,⟨[EE,BA,LF,Fw,Ao,Aef,Ly,R2],[8,4,4,8,12,12,12,-3]⟩,⟨[AJ,Du,Dr,Fu,Lg,DH,CM,KF],[14,4,12,8,-3,6,6,12]⟩,⟨[An,Ao,Bg,Aw,By,E8,Hc,Hj,Et],[1,51,43,2,2,1,4,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,F7,Bu,Hn,Qx],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[An,AV,Av,Aw,Bx,F7,Bu,Hn,QC],[14,6,6,2,2,12,-6,1,10]⟩,⟨[An,Ao,Bg,Aw,By,E8,Hc,RA,Et],[1,51,43,2,2,1,4,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,V0,BB,Bu,RC],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,V0,BB,Bu,RF],[14,6,1,2,2,2,5,-1,1]⟩,⟨[An,AV,Av,Aw,Bx,V7,Bu,RI,Aeh],[14,6,6,2,2,12,-6,1,10]⟩,⟨[Bc,Hb,Pp,LK,Av,An,AV,Bi,Rm],[2,4,1,1,2,51,43,1,-1]⟩,⟨[ED,Ek,Ax,EG,Az,EA,Aw,R5,MK],[5,-1,2,6,14,2,1,1,2]⟩,⟨[An,Ao,FT,QU,Az,FV,FO,Fz,VX],[14,1,6,1,2,5,2,-1,2]⟩,⟨[An,Ao,Bg,Aw,By,E8,Hc,Hm,Et],[1,51,43,2,2,1,4,-1,1]⟩,⟨[An,Ao,Bg,Aw,By,E8,Hc,YQ,Et],[1,51,43,2,2,1,4,1,1]⟩,⟨[An,AV,Av,Aw,Bx,EM,Bu,RJ,Aen],[14,6,6,2,2,12,-6,1,10]⟩,⟨[HL,Sj,ZX,ST,QN,Acg,Ua,QB,AK],[5,5,11,54,-10,27,28,5,210]⟩]
theorem AfK:FQ.allOk 8 AfJ=true:=by decide +kernel
@[reducible] def AfL:List FQ.C:=[⟨[An,AV,Av,Aw,Bx,F7,Bu,Le,Aej],[14,6,6,2,2,12,-6,1,10]⟩,⟨[An,AV,Av,Bc,F6,Mm,Lu,Rr,Cg],[14,6,2,2,2,5,-1,1,1]⟩,⟨[An,AV,Av,Aw,Bx,EL,Bu,Hm,Aep],[14,6,6,2,2,12,-6,1,10]⟩,⟨[An,AV,Av,Bc,F9,Mm,Lu,Rs,Cg],[14,6,2,2,2,5,-1,1,1]⟩,⟨[HL,Eb,Aan,Aw,Az,Ach,Vy,Ad1,Zb],[1,3,12,1,43,4,43,1,1]⟩,⟨[EE,S7,Hx,Aef,Ao,S2,Vr,R1],[8,4,8,12,12,12,4,-3]⟩,⟨[ED,Ek,Ax,EG,Az,EA,Aw,R6,M1],[5,-1,2,6,14,2,1,1,2]⟩,⟨[An,Vt,Ic,Ax,Va,Ay,RZ,SC,IE],[14,5,6,1,2,2,1,-1,2]⟩,⟨[An,AV,Av,Bc,Bt,SN,Ru,FJ,AP],[14,6,2,2,4,8,1,10,4]⟩,⟨[AJ,Du,Dr,SA,Z7,CM,DH,Aea],[14,4,12,8,3,6,6,12]⟩,⟨[Bc,Hb,Pp,LK,Av,An,AV,Bi,Ro],[2,4,1,1,2,51,43,1,-1]⟩,⟨[Bc,Hb,Pp,LK,Av,An,AV,Bi,YG],[2,4,1,1,2,51,43,1,1]⟩,⟨[Aaj,Adb,Vm,Vs,Bi,AdC,Ad7,AdR,AN],[28,40,1,195,195,20,12,3,24]⟩,⟨[Bc,Hb,Pp,LK,Av,An,AV,Bi,Rn],[2,4,1,1,2,51,43,1,-1]⟩,⟨[Bc,Hb,Pp,LK,Av,An,AV,Bi,Rp],[2,4,1,1,2,51,43,1,-1]⟩,⟨[Bc,Hb,Pp,LK,Av,An,AV,Bi,YP],[2,4,1,1,2,51,43,1,1]⟩,⟨[An,Vl,YB,Ic,ZY,Adg,Bo,AdZ],[155,1,6,155,10,60,30,3]⟩,⟨[ED,Ek,Ax,EG,Az,EA,Aw,R7,Wq],[5,-1,2,6,14,2,1,1,2]⟩,⟨[An,Ao,FT,QV,Az,FV,FO,Fz,Ga],[14,1,6,1,2,5,2,-1,2]⟩]
theorem AfM:FQ.allOk 8 AfL=true:=by decide +kernel
@[reducible] def AfN:List FQ.C:=[⟨[An,Ao,Av,CU,ID,Dz,Ds,RM,Aez,XN],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Bz,Ga,Bv,Lf,GS],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[An,Ao,Av,CU,EL,Dz,Ds,Ho,KJ,IX],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[An,Fg,EF,FF,FB,ST,Sd,XT,KK,J4],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Bz,V8,Bv,RV,Acm],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[AJ,Ao,Bg,CO,SH,Sa,FZ,GM,Acd,Aey],[20,42,42,25,50,-10,15,1,5,2]⟩,⟨[AJ,Ao,Bg,Aw,By,EM,Fy,RN,Ack,Cg],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[AJ,Ao,Bg,CO,Fw,Li,FZ,GM,Kk,QF],[20,42,42,25,50,-10,15,1,5,2]⟩,⟨[An,Acx,S8,S2,Hx,AdI,Ab7,XR,VI,QQ],[3,4,1,4,4,1,1,2,3,-1]⟩,⟨[JL,Hr,Ig,AA,SY,It,De,Ad9,Acb,QM],[1,25,42,42,50,15,20,2,5,-10]⟩,⟨[EE,Ao,AbH,Ax,SR,De,Bi,ID,Vc,Sb],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[BA,CO,Ao,Aec,Ay,Vb,Bi,M2,XM,Se],[6,-6,14,16,6,2,2,12,6,1]⟩,⟨[Dm,Fo,Ad0,Az,Vf,AA,IB,Cf,VO,RP],[-4,24,20,56,8,8,8,4,24,-1]⟩,⟨[AJ,Ao,Bg,Aw,Ax,F9,Mj,Lz,R4,GS],[8,16,8,4,4,12,2,-6,1,10]⟩,⟨[AJ,Ao,Av,Aw,V5,H9,HC,RW,CM,Acl],[8,8,4,4,12,2,-6,1,8,10]⟩,⟨[EE,Ao,Mf,AO,Az,SM,Av,Ga,Acn,Lb],[6,14,2,10,6,-6,2,12,10,1]⟩]
theorem AfO:FQ.allOk 9 AfN=true:=by decide +kernel
@[reducible] def AfP:List FQ.C:=[⟨[AJ,Ao,Ls,Hx,R3,Aax,Ab8,AeF,LP,Aes,Ug],[20,40,20,40,15,4,40,4,192,16,220]⟩]
theorem AfQ:FQ.allOk 10 AfP=true:=by decide +kernel
@[reducible] def AfR:List FQ.C:=[⟨[An,Ao,Ib,LI,LA,HA,Sc,Pm,AbV,FL,AeR,AcF],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[AJ,D4,Aw,Bt,HA,Sf,AaA,Acf,P5,Bw,AeR,Uh],[20,192,40,20,40,15,4,40,4,192,16,220]⟩,⟨[An,Ao,Ib,LI,LA,OW,HA,Sc,Pm,AcH,AeQ,KK],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
theorem AfS:FQ.allOk 11 AfR=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.Pay73J
open ProximityPrize.SubmissionBinaryLower.Pay73J
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → q12
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → q13
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4 → q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f13 → w13
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f14 → w14
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f15 → w15
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f16 → w16
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f17 → w17
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f18 → w18
open ProximityPrize.SubmissionBinaryLower.WidePrice73 renaming f19 → w19

namespace ProximityPrize.SubmissionBinaryLower.Pay73J5
noncomputable section
set_option maxHeartbeats 45000000
set_option maxRecDepth 8000
def AfT:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27461692394263833887684802983152640) (.sub xv0 xv1)) (.mul (19059422861714085076456213544384512) xv1)) (.mul (-29282596235206324824694159578951680) xv2)) (.mul (4828002149899691636155149266345964) xv3)) (.mul (18535616933269201234833700438086676) (.sub xv4 xv5))) (.mul (-23363619083168892870988849704432640) xv6)) (.mul (-5189048313232681334246113886893076) (.sub xv7 xv5))) (.mul (27932710433035900303461979761602128) xv8)) (.mul (667328431001825995029379327559680) (.add xv9 (.mul (25) xv10)))) (.mul (370399795973683835001675941359381) xv11)) (.mul (699615120046944930176589669786122) xv12)) (.mul (898407909238075477314625755833204) xv13)) xk0
def AfU:FQ.R:=.le (.mul (-3) (.k 512)) xv13
def AfV:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (38105312) (.sub xv0 xv1)) (.mul (38105312) xv1)) (.mul (-24986880) xv2)) (.mul (18236576) (.sub xv3 xv4))) (.mul (-18236576) xv5)) (.mul (-4504032) (.sub xv6 xv4))) (.mul (2407198) xv7)) (.mul (925248) (.add xv8 (.mul (25) xv9)))) (.mul (230308) xv10)) (.mul (1048417) xv11)) xk0
def AfW:FQ.R:=.le (.mul (-2) (.k 128)) xv10
def AfX:FQ.R:=.le xv12 (.add (.add (.mul (2) xv3) xv0) xk1)
def AfY:FQ.R:=.le (.add (.add xv5 xv0) xv2) xk1
def AfZ:FQ.R:=.le (.add (.add xv5 (.mul (2) xv2)) (.mul (2) xv4)) xv3
def Af0:FQ.R:=.le (.add xv5 (.mul (2) xv2)) (.add (.sub xv3 xv6) xv0)
def Af1:FQ.R:=.le (.sub (.mul (2) xv6) (.mul (2) xv0)) xv12
def Af2:FQ.R:=.le xk0 (.mul (25) xv9)
def Af3:FQ.R:=.le (.mul (25) (.sub xv13 xk2)) (.mul (25) xv9)
def Af4:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.k 128)
def Af5:FQ.R:=.le (.mul (-3) (.k 128)) xv11
def Af6:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5)) (.mul (18) xv13)) (.mul (10) xv4)) xv8
def Af7:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv13) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0)) xv12) xv5) xv8
def Af8:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.k 128)
def Af9:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv12) xv5)) (.mul (40) xv3)) (.mul (10) xv12)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def Aga:FQ.R:=.le xv13 (.sub xv12 (.mul (2) xv6))
def Agb:FQ.R:=.le xv5 xv3
def Agc:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv13) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv3)) (.mul (3) (.add (.add xv8 (.mul (8) xv14)) (.mul (4) xv4)))
def Agd:FQ.R:=.le (.mul (25) (.sub xv14 xk2)) (.mul (25) xv9)
def Age:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub xv13 xv3) xv6))
def Agf:FQ.R:=.le (.mul (-6) (.k 128)) xv11
def Agg:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv12) xv5)) (.mul (18) xv14)) (.mul (10) xv4)) xv8
def Agh:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34011568588247107126653562977125632) (.sub xv0 xv1)) (.mul (34011568588247107126653562977125632) xv1)) (.mul (-51382476219495947300932582589556480) xv2)) (.mul (38601095460492881271668481545608192) (.sub xv3 xv4))) (.mul (-38601095460492881271668481545608192) xv5)) (.mul (-8191853886757291884249182475465728) (.sub xv6 xv4))) (.mul (4260418553258822272613946179939394) xv7)) (.mul (1957116430684654393067891579589632) (.add xv8 (.mul (25) xv9)))) (.mul (307277281711440230101097855982865) xv10)) (.mul (380838613072345607198063120251724) xv11)) (.mul (2272994948460675035918716003746032) xv12)) xk0
def Agi:FQ.R:=.le (.neg (.k 256)) xv10
def Agj:FQ.R:=.le (.mul (-2) (.k 256)) xv11
def Agk:FQ.R:=.le xv13 (.add (.add (.mul (2) xv3) xv0) xk1)
def Agl:FQ.R:=.le (.mul (2) xv4) xv14
def Agm:FQ.R:=.le (.sub (.mul (2) xv6) (.mul (2) xv0)) xv13
def Agn:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.k 256)
def Ago:FQ.R:=.le (.mul (-3) (.k 256)) xv12
def Agp:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5)) (.mul (18) xv14)) (.mul (10) xv4)) xv8
def Agq:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub xv15 xv3) xv6))
def Agr:FQ.R:=.le (.mul (-6) (.k 256)) xv12
def Ags:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34011568588247107126653562977125632) (.sub xv0 xv1)) (.mul (34011568588247107126653562977125632) xv1)) (.mul (-51382476219495947300932582589556480) xv2)) (.mul (38601095460492881271668481545608192) (.sub xv3 xv4))) (.mul (-38601095460492881271668481545608192) xv5)) (.mul (-8191853886757291884249182475465728) (.sub xv6 xv4))) (.mul (4260418553258822272613946179939394) xv7)) (.mul (1957116430684654393067891579589632) (.add xv8 (.mul (25) xv9)))) (.mul (-16009594656826847957510876807162824) xv10)) (.mul (307277281711440230101097855982865) xv11)) (.mul (380838613072345607198063120251724) xv12)) (.mul (2272994948460675035918716003746032) xv13)) xk0
def Agt:FQ.R:=.le (.sub (.sub (.mul (2) xv6) xv3) (.mul (6) xv0)) (.mul (4) xv14)
def Agu:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv14) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0)) xv15) xv5) xv8
def Agv:FQ.R:=.le (.mul (2) xv4) xv16
def Agw:FQ.R:=.le (.add xv2 (.mul (3) xv4)) xv15
def Agx:FQ.R:=.le (.mul (3) xv6) (.sub (.add (.mul (2) xv3) (.mul (3) xv0)) (.mul (4) xv2))
def Agy:FQ.R:=.le (.mul (2) xv2) xv3
def Agz:FQ.R:=.le (.mul (25) (.sub xv16 xk2)) (.mul (25) xv9)
def AgA:FQ.R:=.le (.mul (3) (.k 256)) xv12
def AgB:FQ.R:=.le (.mul (6) (.k 256)) xv13
def AgC:FQ.R:=.le (.sub (.mul (4) xv10) (.mul (2) (.add xv3 xv0))) xv17
def AgD:FQ.R:=.le (.add xv2 (.mul (3) xv4)) xv14
def AgE:FQ.R:=.le (.add xv5 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv15) xv6) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv14) xv0)
def AgF:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv10) xv14) xv3)
def AgG:FQ.R:=.le xv6 (.sub (.add (.mul (2) xv3) xv0) (.mul (4) xv2))
def AgH:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (16) (.k 256))
def AgI:FQ.R:=.le (.mul (2) (.add (.k 255) xk1)) (.sub xv3 xv5)
def AgJ:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv14) xv5)) (.mul (18) xv16)) (.mul (10) xv4)) xv8
def AgK:FQ.R:=.le (.mul (4) (.add xk0 xk1)) (.sub xv16 (.mul (2) xv4))
def AgL:FQ.R:=.le (.mul (0) (.k 128)) xv11
def AgM:FQ.R:=.le (.mul (2) xv4) xv12
def AgN:FQ.R:=.le xv6 (.add xv3 xv0)
def AgO:FQ.R:=.le (.mul (25) (.sub xv12 xk2)) (.mul (25) xv9)
def AgP:FQ.R:=.le (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def AgQ:FQ.R:=.le (.add xv2 (.mul (3) xv4)) xv12
def AgR:FQ.R:=.le (.add xv3 (.mul (2) xv6)) (.mul (2) xv12)
def AgS:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def AgT:FQ.R:=.le xv12 xk1
def AgU:FQ.R:=.le (.mul (2) xv4) xv13
def AgV:FQ.R:=.le xv13 xk0
def AgW:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv12)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv5)) xv2) (.mul (2) xv0))))
def AgX:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 10))
def AgY:FQ.R:=.le xv1 (.k 21)
def AgZ:FQ.R:=.le (.mul (2) (.add (.k 10) xk1)) (.sub xv1 xv0)
def Ag0:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv12) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0)) xv13) xv5) xv8
def Ag1:FQ.R:=.le xv13 (.add xk1 (.sub xv13 xv15))
def Ag2:FQ.R:=.eq (.mul (4) (.add (.sub xv12 xv3) xv6)) (.k 128)
def Ag3:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv12) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Ag4:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv12) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv5)) xv2) (.mul (2) xv0))))
def Ag5:FQ.R:=.le (.sub xv13 xv15) (.mul (2) (.k 21))
def Ag6:FQ.R:=.le xv12 xk0
def Ag7:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv14) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv5)) xv2) (.mul (2) xv0))))
def Ag8:FQ.R:=.le xv14 (.k 44)
def Ag9:FQ.R:=.le xv13 (.k 31)
def Aha:FQ.R:=.le (.add (.k 31) xk1) xv12
def Ahb:FQ.R:=.le (.add (.k 138) xk1) xv8
def Ahc:FQ.R:=.le (.sub xv13 xv15) xv13
def Ahd:FQ.R:=.le (.mul (2) (.add (.k 21) xk1)) (.sub xv13 xv15)
def Ahe:FQ.R:=.le (.add (.k 44) xk1) xv13
def Ahf:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv12)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv5)) xv3) xk1) (.mul (2) xv6))))
def Ahg:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv12)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv3) (.mul (2) xv12)) (.mul (2) (.sub xk1 xv5))) xv5) xk1)))
def Ahh:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Ahi:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv12))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv12) (.mul (12) xv6)) (.mul (8) xv3)) (.mul (10) (.sub xk1 xv5))) (.mul (3) xv5)) xv0) xk8)))
def Ahj:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv12))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv12) (.mul (20) xv6)) (.mul (16) xv3)) (.mul (19) (.sub xk1 xv5))) (.mul (7) xv5)) (.k 16))))
def Ahk:FQ.R:=.le (.sub xv12 xv13) (.add (.mul (2) xv3) (.mul (2) xv0))
def Ahl:FQ.R:=.le xk0 (.sub xv12 xv13)
def Ahm:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5)) (.mul (40) xv3)) (.mul (10) xv12)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def Ahn:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (20) (.sub (.add xv12 xk3) (.mul (4) xv6)))) (.mul (2) xv8)
def Aho:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (20) (.add (.sub (.mul (3) xv3) (.mul (2) xv12)) xk3))) (.mul (2) xv8)
def Ahp:FQ.R:=.le (.add xv2 xv4) xk1
def Ahq:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (10) (.add (.sub (.sub (.mul (7) xv12) (.mul (12) xv6)) (.mul (4) xv3)) xk3))) (.mul (2) xv8)
def Ahr:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv12)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv5)) xv2) (.mul (2) xv0))))
def Ahs:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (10) (.add (.sub (.sub (.mul (7) xv12) (.mul (12) xv6)) (.mul (4) xv3)) xk3))) (.mul (2) xv8)
def Aht:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv12)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv5)) xv3) xk1) (.mul (2) xv6))))
def Ahu:FQ.R:=.le (.mul (2) xv4) (.add xv3 xv0)
def Ahv:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv12)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv3) (.mul (2) xv12)) (.mul (2) (.sub xk1 xv5))) xv5) xk1)))
def Ahw:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv12))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv12) (.mul (12) xv6)) (.mul (8) xv3)) (.mul (10) (.sub xk1 xv5))) (.mul (3) xv5)) xv0) xk8)))
def Ahx:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv12))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv12) (.mul (20) xv6)) (.mul (16) xv3)) (.mul (19) (.sub xk1 xv5))) (.mul (7) xv5)) (.k 16))))
def Ahy:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv12) (.mul (4) xv6)) xv13) xv5)) (.mul (40) xv3)) (.mul (10) xv13)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def Ahz:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv12) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (10) (.add (.sub (.sub (.mul (7) xv13) (.mul (12) xv6)) (.mul (4) xv3)) xk3))) (.mul (2) xv8)
def AhA:FQ.R:=.eq xv5 xk0
def AhB:FQ.R:=.le xk2 xv3
def AhC:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (20) (.add (.sub (.sub (.mul (3) xv12) (.mul (5) xv6)) (.mul (2) xv3)) xk1))) (.mul (2) xv8)
def AhD:FQ.R:=.le (.add xv5 xv4) (.add xv3 xv0)
def AhE:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv12) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv3)) (.mul (3) (.add (.add xv8 (.mul (8) xv13)) (.mul (4) xv4)))
def AhF:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv12) (.mul (4) xv6)) xv14) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.add (.sub (.sub (.mul (3) xv14) (.mul (5) xv6)) (.mul (2) xv3)) xk1))) (.mul (2) xv8)
def AhG:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub xv14 xv3) xv6))
def AhH:FQ.R:=.le (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv12) xv5) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def AhI:FQ.R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv12) xv6)
def AhJ:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub xv12 xv3) xv6))
def AhK:FQ.R:=.le xv12 (.sub xv13 (.mul (2) xv6))
def AhL:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (20) (.sub (.add xv12 xk3) (.mul (4) xv6)))) (.mul (2) xv8)
def AhM:FQ.R:=.le (.sub (.sub (.mul (2) xv6) xv3) (.mul (6) xv0)) (.mul (4) xv12)
def AhN:FQ.R:=.le (.sub (.mul (2) xv6) (.mul (2) xv0)) xv14
def AhO:FQ.R:=.le (.add xv3 (.mul (2) xv6)) (.mul (2) xv14)
def AhP:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv12) (.mul (4) xv6)) xv14) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv14)) (.mul (20) (.add (.sub (.mul (3) xv3) (.mul (2) xv14)) xk3))) (.mul (2) xv8)
def AhQ:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv12) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv12)) (.mul (20) (.add (.sub (.sub (.mul (3) xv12) (.mul (5) xv6)) (.mul (2) xv3)) xk1))) (.mul (2) xv8)
def AhR:FQ.R:=.le (.add xv2 (.mul (3) xv4)) xv13
def AhS:FQ.R:=.le xk0 (.add (.add xv12 xv6) xv0)
def AhT:FQ.R:=.eq (.mul (4) (.add (.sub xv12 xv3) xv6)) (.neg (.k 128))
def AhU:FQ.R:=.le (.neg (.k 128)) xv10
def AhV:FQ.R:=.le (.mul (-2) (.k 128)) xv11
def AhW:FQ.R:=.le xv4 (.add xv12 xv0)
def AhX:FQ.R:=.le (.mul (4) (.add (.sub xv12 xv3) xv6)) (.mul (-2) (.k 128))
def AhY:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub xv12 xv3) xv6)))) xv11
def AhZ:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (38105312) (.sub xv0 xv1)) (.mul (38105312) xv1)) (.mul (-24986880) xv2)) (.mul (18236576) (.sub xv3 xv4))) (.mul (-18236576) xv5)) (.mul (-4504032) (.sub xv6 xv4))) (.mul (2407198) xv7)) (.mul (24986880) xv5)) (.mul (925248) (.add xv8 (.mul (25) xv9)))) (.mul (-6981426) xv10)) (.mul (230308) xv11)) (.mul (1048417) xv12)) xk0
def Ah0:FQ.R:=.le (.neg xv0) xv13
def Ah1:FQ.R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv13) xv6)
def Ah2:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv13) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0)) xv14) xv5) xv8
def Ah3:FQ.R:=.le (.mul (2) xv4) xv15
def Ah4:FQ.R:=.le (.k 128) xv10
def Ah5:FQ.R:=.le xv10 xv3
def Ah6:FQ.R:=.le (.mul (25) (.sub xv15 xk2)) (.mul (25) xv9)
def Ah7:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub xv13 xv3) xv6)))) xv12
def Ah8:FQ.R:=.le (.mul (4) (.add (.sub xv13 xv3) xv6)) (.k 128)
def Ah9:FQ.R:=.le (.mul (-6) (.k 128)) xv12
def Aia:FQ.R:=.le (.sub (.sub (.mul (2) xv6) xv3) (.mul (6) xv0)) (.mul (4) xv13)
def Aib:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.mul (2) (.k 128))
def Aic:FQ.R:=.le (.sub (.mul (2) xv10) xv0) xv3
def Aid:FQ.R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv14) xv6)
def Aie:FQ.R:=.le (.add xv0 xv2) xv5
def Aif:FQ.R:=.le xv6 xv3
def Aig:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (2) (.k 128))
def Aih:FQ.R:=.le (.add (.mul (2) xv10) xv13) (.add xv6 xv3)
def Aii:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv14) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0)) xv13) xv5) xv8
def Aij:FQ.R:=.le (.sub xv10 (.k 128)) xv7
def Aik:FQ.R:=.le xv5 (.sub (.add (.sub (.sub (.add (.sub (.mul (2) xv14) xv6) (.mul (4) xv0)) (.mul (4) xv2)) xv1) xv3) xv6)
def Ail:FQ.R:=.le (.add (.k 128) xv5) xv3
def Aim:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub xv14 xv3) xv6))
def Ain:FQ.R:=.le (.sub xv15 (.mul (2) (.k 128))) xv11
def Aio:FQ.R:=.le xv15 (.k 128)
def Aip:FQ.R:=.le (.mul (-4) (.k 128)) xv12
def Aiq:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv13 (.mul (2) xv10)) xv6) xv3)) xv15
def Air:FQ.R:=.le (.sub xv16 (.mul (2) (.k 128))) xv11
def Ais:FQ.R:=.le (.sub (.mul (4) xv10) (.mul (2) (.add xv3 xv0))) xv16
def Ait:FQ.R:=.le xv15 (.mul (2) (.k 128))
def Aiu:FQ.R:=.le (.mul (1) (.k 128)) xv12
def Aiv:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv14) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv3)) (.mul (3) (.add (.add xv8 (.mul (8) xv15)) (.mul (4) xv4)))
def Aiw:FQ.R:=.le (.mul (6) (.k 128)) xv12
def Aix:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv13 (.mul (2) xv10)) xv6) xv3)) xv16
def Aiy:FQ.R:=.eq xv10 (.k 128)
def Aiz:FQ.R:=.le (.mul (3) (.k 128)) xv11
def AiA:FQ.R:=.le (.neg (.k 128)) xv11
def AiB:FQ.R:=.le (.mul (2) (.k 128)) xv10
def AiC:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) xv15)) xv12
def AiD:FQ.R:=.le xv14 (.add (.add (.mul (2) xv3) xv0) xk1)
def AiE:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv13) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv3)) (.mul (3) (.add (.add xv8 (.mul (8) xv15)) (.mul (4) xv4)))
def AiF:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) xv16)) xv12
def AiG:FQ.R:=.le (.add xv5 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv13) xv6) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv14) xv0)
def AiH:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.mul (0) (.k 128))
def AiI:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv10) xv13) xv3)
def AiJ:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (1) (.k 128))
def AiK:FQ.R:=.le (.add xv3 xk1) xv6
def AiL:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.mul (3) (.k 128))
def AiM:FQ.R:=.le (.mul (-3) (.k 128)) xv12
def AiN:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (4) (.k 128))
def AiO:FQ.R:=.le (.mul (-2) (.k 128)) xv12
def AiP:FQ.R:=.le xv3 (.k 102)
def AiQ:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.mul (4) (.k 128))
def AiR:FQ.R:=.le (.add (.k 102) xk1) xv3
def AiS:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 51))
def AiT:FQ.R:=.le (.mul (2) (.add (.k 51) xk1)) (.sub xv3 xv5)
def AiU:FQ.R:=.le xv13 (.k 77)
def AiV:FQ.R:=.le xk3 xv13
def AiW:FQ.R:=.le (.add (.k 77) xk1) xv14
def AiX:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (4) (.k 128))
def AiY:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 51))
def AiZ:FQ.R:=.le xk4 (.sub (.mul (2) xv14) xv6)
def Ai0:FQ.R:=.le (.add xv5 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv14) xv6) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv13) xv0)
def Ai1:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (5) (.k 128))
def Ai2:FQ.R:=.le (.mul (0) (.k 128)) xv12
def Ai3:FQ.R:=.le xv3 (.k 89)
def Ai4:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.mul (5) (.k 128))
def Ai5:FQ.R:=.le (.add (.k 89) xk1) xv3
def Ai6:FQ.R:=.le xv13 (.k 83)
def Ai7:FQ.R:=.le (.add (.k 83) xk1) xv13
def Ai8:FQ.R:=.le xk4 (.sub (.mul (2) xv13) xv6)
def Ai9:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv10))) (.add (.mul (3) (.sub xv13 xv0)) xv5)
def Aja:FQ.R:=.le (.mul (5) xv6) (.add (.add (.sub (.add (.mul (4) xv10) (.mul (4) xv3)) (.mul (2) xv5)) (.mul (5) xv0)) xk2)
def Ajb:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (6) (.k 128))
def Ajc:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.mul (6) (.k 128))
def Ajd:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv3) xv6) xv5) xv14)
def Aje:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv14) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv14))) (.mul (2) xv8)
def Ajf:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv10))) (.add (.mul (3) (.sub xv14 xv0)) xv5)
def Ajg:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv13) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv3)) (.k 66)) (.mul (3) (.add (.add xv8 (.mul (8) xv15)) (.mul (4) xv4)))
def Ajh:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0))
def Aji:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv14) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Ajj:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (6) (.k 128))
def Ajk:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5)) (.mul (35) xv5)) (.k 25)) (.mul (21) xv0)) xv8
def Ajl:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv13))) (.mul (2) xv8)
def Ajm:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Ajn:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub xv15 xv3) xv6))
def Ajo:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub xv14 xv3) xv6))
def Ajp:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv3) xv6) xv5) xv13)
def Ajq:FQ.R:=.le (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv13)
def Ajr:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 42))
def Ajs:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv14) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv14))) (.mul (2) xv8)
def Ajt:FQ.R:=.le (.mul (2) (.add (.k 42) xk1)) (.sub xv3 xv5)
def Aju:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv14) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv3)) (.k 66)) (.mul (3) (.add (.add xv8 (.mul (8) xv15)) (.mul (4) xv4)))
def Ajv:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5)) (.mul (18) xv15)) (.mul (10) xv4)) xv8
def Ajw:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv14) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Ajx:FQ.R:=.le (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv14)
def Ajy:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv14) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv14))) (.mul (2) xv8)
def Ajz:FQ.R:=.le xk2 (.sub (.add (.mul (3) xv2) xv1) (.mul (2) xv0))
def AjA:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv4))) (.add (.mul (3) (.sub xv5 xv1)) xv0)
def AjB:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub xv7 xv3) xv6))
def AjC:FQ.R:=.le xv7 (.k 138)
def AjD:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (7) (.k 128))
def AjE:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv14) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv14)) (.mul (20) (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def AjF:FQ.R:=.le xv8 (.k 1014)
def AjG:FQ.R:=.le (.add (.k 138) xk1) xv15
def AjH:FQ.R:=.le (.add xk3 xk1) xv14
def AjI:FQ.R:=.le xv14 xk2
def AjJ:FQ.R:=.le (.add (.k 1014) xk1) xv8
def AjK:FQ.R:=.le (.add xk2 xk1) xv14
def AjL:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub xv15 xv3) xv6))
def AjM:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub xv13 xv3) xv6))
def AjN:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub xv14 xv3) xv6))
def AjO:FQ.R:=.eq xv10 (.mul (2) (.k 128))
def AjP:FQ.R:=.eq xv10 (.mul (3) (.k 128))
def AjQ:FQ.R:=.le (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (15) (.k 128))
def AjR:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.mul (16) (.k 128))
def AjS:FQ.R:=.le (.mul (17) (.k 128)) (.mul (4) (.add (.sub xv13 xv3) xv6))
def AjT:FQ.R:=.le (.mul (4) (.k 128)) xv7
def AjU:FQ.R:=.le (.mul (0) (.k 256)) xv12
def AjV:FQ.R:=.le (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv14) xv5) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def AjW:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.k 256)
def AjX:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5)) (.mul (40) xv3)) (.mul (10) xv13)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def AjY:FQ.R:=.le xv14 (.sub xv13 (.mul (2) xv6))
def AjZ:FQ.R:=.le (.add xv3 (.mul (2) xv6)) (.mul (2) xv13)
def Aj0:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Aj1:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv5)) xv2) (.mul (2) xv0))))
def Aj2:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv15) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv5)) xv2) (.mul (2) xv0))))
def Aj3:FQ.R:=.le xv15 (.k 87)
def Aj4:FQ.R:=.le (.add (.k 87) xk1) xv13
def Aj5:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.add xv13 (.mul (3) (.sub xk1 xv5))) xv5) (.mul (4) xv6))))
def Aj6:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv3) (.mul (2) xv13)) (.mul (2) (.sub xk1 xv5))) xv5) xk1)))
def Aj7:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv13) (.mul (12) xv6)) (.mul (8) xv3)) (.mul (10) (.sub xk1 xv5))) (.mul (3) xv5)) xv0) xk8)))
def Aj8:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.sub (.add xk3 xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Aj9:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 21)) (.mul (15) xv13))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv13) (.mul (20) xv6)) (.mul (16) xv3)) (.mul (19) (.sub xk1 xv5))) (.mul (7) xv5)) (.k 16))))
def Aka:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5)) (.mul (40) xv3)) (.mul (10) xv13)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def Akb:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.sub (.add xv13 xk3) (.mul (4) xv6)))) (.mul (2) xv8)
def Akc:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.mul (3) xv3) (.mul (2) xv13)) xk3))) (.mul (2) xv8)
def Akd:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.k 256)
def Ake:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv14) xv5)) (.mul (40) xv3)) (.mul (10) xv14)) xk2) (.mul (3) (.add (.add xv8 (.k 34)) (.mul (31) xv0)))
def Akf:FQ.R:=.le xv13 (.sub xv14 (.mul (2) xv6))
def Akg:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (10) (.add (.sub (.sub (.mul (7) xv13) (.mul (12) xv6)) (.mul (4) xv3)) xk3))) (.mul (2) xv8)
def Akh:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.mul (3) (.sub xk1 xv5)) xv2) (.mul (2) xv0))))
def Aki:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (10) (.add (.sub (.sub (.mul (7) xv13) (.mul (12) xv6)) (.mul (4) xv3)) xk3))) (.mul (2) xv8)
def Akj:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.add xv13 (.mul (3) (.sub xk1 xv5))) xv5) (.mul (4) xv6))))
def Akk:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.sub (.add (.add (.mul (2) (.sub xk1 xv5)) xv3) xk1) (.mul (2) xv6))))
def Akl:FQ.R:=.le xk0 (.add (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.add (.sub (.mul (3) xv3) (.mul (2) xv13)) (.mul (2) (.sub xk1 xv5))) xv5) xk1)))
def Akm:FQ.R:=.le xk0 (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg xv13) (.mul (12) xv6)) (.mul (8) xv3)) (.mul (10) (.sub xk1 xv5))) (.mul (3) xv5)) xv0) xk8)))
def Akn:FQ.R:=.le xk0 (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) xv8) (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5))) (.mul (15) (.sub xk1 xv5))) (.mul (42) xv0)) (.k 31)) (.mul (15) xv13))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) xv13) (.mul (20) xv6)) (.mul (16) xv3)) (.mul (19) (.sub xk1 xv5))) (.mul (7) xv5)) (.k 16))))
def Ako:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.sub (.mul (3) xv13) (.mul (5) xv6)) (.mul (2) xv3)) xk1))) (.mul (2) xv8)
def Akp:FQ.R:=.le (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv13) xv5) (.sub (.add (.k 34) (.mul (31) xv0)) xk1)
def Akq:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub xv14 xv3) xv6))
def Akr:FQ.R:=.le (.add xv3 (.mul (2) xv6)) (.mul (2) xv15)
def Aks:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv15) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv15)) (.mul (20) (.add (.sub (.mul (3) xv3) (.mul (2) xv15)) xk3))) (.mul (2) xv8)
def Akt:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv13) xv5)) (.mul (42) xv0)) (.k 16)) (.mul (15) xv13)) (.mul (20) (.add (.sub (.sub (.mul (3) xv13) (.mul (5) xv6)) (.mul (2) xv3)) xk1))) (.mul (2) xv8)
def Aku:FQ.R:=.le xk0 (.add (.add xv13 xv6) xv0)
def Akv:FQ.R:=.eq (.mul (4) (.add (.sub xv13 xv3) xv6)) (.neg (.k 256))
def Akw:FQ.R:=.le xv4 (.add xv14 xv0)
def Akx:FQ.R:=.le xk0 (.add (.add xv14 xv6) xv0)
def Aky:FQ.R:=.le (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (-2) (.k 256))
def Akz:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub xv14 xv3) xv6)))) xv12
def AkA:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 63))
def AkB:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub xv13 xv3) xv6)))) xv12
def AkC:FQ.R:=.le (.mul (2) (.add (.k 63) xk1)) (.sub xv3 xv5)
def AkD:FQ.R:=.le (.mul (4) (.add (.sub xv13 xv3) xv6)) (.mul (-2) (.k 256))
def AkE:FQ.R:=.le xv6 (.neg xk1)
def AkF:FQ.R:=.le xv2 (.add xv14 xv6)
def AkG:FQ.R:=.le (.mul (2) xv2) (.add xv13 xv0)
def AkH:FQ.R:=.le xv2 (.add xv13 xv6)
def AkI:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv5) xv4)) (.mul (-2) (.k 256))
def AkJ:FQ.R:=.le xv4 (.add xv13 xv0)
def AkK:FQ.R:=.le xk1 xv4
def AkL:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv13) (.mul (4) xv6)) xv15) xv5)) (.mul (4) xv14)) (.mul (10) xv4)) (.mul (48) xv0)) (.k 28)) xv8
def AkM:FQ.R:=.le (.neg xv0) xv14
def AkN:FQ.R:=.le (.mul (4) (.add (.sub xv14 xv3) xv6)) xk0
def AkO:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub xv14 xv3) xv6)))) xv13
def AkP:FQ.R:=.le (.add (.sub (.mul (4) xv2) (.mul (3) xv0)) xv1) (.sub (.mul (2) xv15) xv6)
def AkQ:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) xv15) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0)) xv14) xv5) xv8
def AkR:FQ.R:=.le (.mul (4) (.add (.sub xv15 xv3) xv6)) xk0
def AkS:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub xv15 xv3) xv6)))) xv13
def AkT:FQ.R:=.le (.add (.mul (2) xv10) xv14) (.add xv6 xv3)
def AkU:FQ.R:=.le (.add (.k 256) xv5) xv3
def AkV:FQ.R:=.le (.mul (4) (.add (.sub xv15 xv3) xv6)) (.k 256)
def AkW:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (2) (.k 256))
def AkX:FQ.R:=.le xv5 (.sub (.add (.sub (.sub (.add (.sub (.mul (2) xv15) xv6) (.mul (4) xv0)) (.mul (4) xv2)) xv1) xv3) xv6)
def AkY:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (2) (.k 256))
def AkZ:FQ.R:=.le (.add (.k 128) xk1) xv14
def Ak0:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv15) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv3)) (.k 66)) (.mul (3) (.add (.add xv8 (.mul (8) xv16)) (.mul (4) xv4)))
def Ak1:FQ.R:=.le (.mul (4) (.k 256)) xv10
def Ak2:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 128))
def Ak3:FQ.R:=.le (.add (.mul (2) xv10) xv15) (.add xv6 xv3)
def Ak4:FQ.R:=.le (.mul (2) (.add (.k 128) xk1)) (.sub xv3 xv5)
def Ak5:FQ.R:=.le (.add (.k 257) xk1) xv1
def Ak6:FQ.R:=.le (.sub xv1 xv0) (.mul (2) (.k 128))
def Ak7:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub xv14 xv3) xv6))
def Ak8:FQ.R:=.le (.sub xv16 (.k 256)) xv11
def Ak9:FQ.R:=.le (.sub xv16 (.mul (2) (.k 256))) xv12
def Ala:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv10)) xv6) xv3)) xv16
def Alb:FQ.R:=.le (.sub xv17 (.k 256)) xv11
def Alc:FQ.R:=.le (.sub xv17 (.mul (2) (.k 256))) xv12
def Ald:FQ.R:=.le (.mul (1) (.k 256)) xv13
def Ale:FQ.R:=.le xv15 (.add (.add (.mul (2) xv3) xv0) xk1)
def Alf:FQ.R:=.le (.sub xv15 xv16) (.add (.mul (2) xv3) (.mul (2) xv0))
def Alg:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) xv14) (.mul (4) xv6)) (.k 34)) (.mul (31) xv0))) (.mul (40) xv3)) (.mul (3) (.add (.add xv8 (.mul (8) xv17)) (.mul (4) xv4)))
def Alh:FQ.R:=.le (.mul (25) (.sub xv17 xk2)) (.mul (25) xv9)
def Ali:FQ.R:=.le (.sub xv18 (.k 256)) xv11
def Alj:FQ.R:=.le (.sub xv18 (.mul (2) (.k 256))) xv12
def Alk:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv15 (.mul (2) xv10)) xv6) xv3)) xv18
def All:FQ.R:=.eq xv14 (.sub xv3 xv6)
def Alm:FQ.R:=.le (.add xk0 xk1) xv14
def Aln:FQ.R:=.le xv4 (.add xv15 xv0)
def Alo:FQ.R:=.eq xv15 (.sub xv3 xv6)
def Alp:FQ.R:=.le xk2 (.add xv3 xv0)
def Alq:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv14) xv5)) (.mul (4) xv16)) (.mul (10) xv4)) (.mul (48) xv0)) (.k 28)) xv8
def Alr:FQ.R:=.le xv16 (.sub (.mul (4) xv10) (.k 256))
def Als:FQ.R:=.le (.mul (2) (.add xk0 xk1)) (.sub xv3 xv5)
def Alt:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) xv15)) xv13
def Alu:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv10)) xv6) xv3)) xv15
def Alv:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) xv17)) xv13
def Alw:FQ.R:=.le (.sub (.sub (.mul (2) xv6) xv3) (.mul (6) xv0)) (.mul (4) xv15)
def Alx:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (0) (.k 256))
def Aly:FQ.R:=.le (.add (.k 255) xk1) xv1
def Alz:FQ.R:=.le (.sub xv1 xv0) (.mul (2) (.k 127))
def AlA:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv10) xv15) xv3)
def AlB:FQ.R:=.le (.mul (2) (.add (.k 127) xk1)) (.sub xv3 xv5)
def AlC:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (3) (.k 256))
def AlD:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (4) (.k 256))
def AlE:FQ.R:=.le (.sub xv8 xv0) (.mul (2) (.k 101))
def AlF:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (4) (.k 256))
def AlG:FQ.R:=.le (.mul (2) (.add (.k 101) xk1)) (.sub xv3 xv5)
def AlH:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (4) (.k 256))
def AlI:FQ.R:=.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (4) (.k 256))
def AlJ:FQ.R:=.le (.sub xv4 xv0) (.mul (2) (.k 102))
def AlK:FQ.R:=.le (.mul (2) (.add (.k 102) xk1)) (.sub xv3 xv5)
def AlL:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (5) (.k 256))
def AlM:FQ.R:=.le xv3 (.k 179)
def AlN:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (5) (.k 256))
def AlO:FQ.R:=.le (.add (.k 179) xk1) xv3
def AlP:FQ.R:=.le (.add (.k 178) xk1) xv3
def AlQ:FQ.R:=.le (.add (.k 165) xk1) xv14
def AlR:FQ.R:=.le (.add (.k 180) xk1) xv3
def AlS:FQ.R:=.eq (.mul (4) (.add (.sub xv15 xv3) xv6)) (.mul (6) (.k 256))
def AlT:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub xv16 xv3) xv6))
def AlU:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv16) (.mul (4) xv6)) xv14) xv5)) (.mul (18) xv15)) (.mul (10) xv4)) xv8
def AlV:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub xv15 xv3) xv6))
def AlW:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 84))
def AlX:FQ.R:=.le (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv15)
def AlY:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv16) (.mul (4) xv6)) xv15) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv15))) (.mul (2) xv8)
def AlZ:FQ.R:=.le xv8 (.k 2078)
def Al0:FQ.R:=.le xk0 (.sub (.add (.sub (.mul (2) xv3) xv6) xv5) xv15)
def Al1:FQ.R:=.le (.mul (2) (.add (.k 84) xk1)) (.sub xv3 xv5)
def Al2:FQ.R:=.le (.add (.k 2078) xk1) xv8
def Al3:FQ.R:=.le xv16 (.k 277)
def Al4:FQ.R:=.eq (.mul (4) (.add (.sub xv16 xv3) xv6)) (.mul (7) (.k 256))
def Al5:FQ.R:=.le (.add (.k 277) xk1) xv16
def Al6:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv10))) (.add (.mul (3) (.sub xv15 xv0)) xv5)
def Al7:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv16) (.mul (4) xv6)) xv15) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 31)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Al8:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv16) (.mul (4) xv6)) xv15) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv15))) (.mul (2) xv8)
def Al9:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv16) (.mul (4) xv6)) xv15) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Ama:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 85))
def Amb:FQ.R:=.le (.mul (2) (.add (.k 85) xk1)) (.sub xv3 xv5)
def Amc:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub xv17 xv3) xv6))
def Amd:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv17) (.mul (4) xv6)) xv15) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.mul (3) xv5) xv2) (.mul (2) xv0)))) (.mul (2) xv8)
def Ame:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv15) (.mul (4) xv6)) xv14) xv5)) (.mul (35) xv5)) (.k 25)) (.mul (21) xv0)) xv8
def Amf:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv16) (.mul (4) xv6)) xv15) xv5)) (.mul (35) xv5)) (.k 25)) (.mul (21) xv0)) xv8
def Amg:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub xv16 xv3) xv6))
def Amh:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub xv15 xv3) xv6))
def Ami:FQ.R:=.le (.add xv5 xv1) (.add (.add (.sub (.sub (.add (.sub (.mul (2) xv14) xv6) (.mul (3) xv0)) (.mul (4) xv2)) xv1) xv15) xv0)
def Amj:FQ.R:=.le (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (15) (.k 256))
def Amk:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 255))
def Aml:FQ.R:=.le (.sub xv3 (.mul (2) xv1)) (.mul (4) xk0)
def Amm:FQ.R:=.le xv3 (.k 512)
def Amn:FQ.R:=.le (.add (.k 512) xk1) xv3
def Amo:FQ.R:=.eq (.mul (4) (.add (.sub xv14 xv3) xv6)) (.mul (16) (.k 256))
def Amp:FQ.R:=.le xv14 (.k 512)
def Amq:FQ.R:=.le (.add (.k 512) xk1) xv14
def Amr:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv7))) (.add (.mul (3) (.sub xv8 xv3)) xv0)
def Ams:FQ.R:=.eq xv7 (.mul (3) (.k 256))
def Amt:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv6) xv5)) (.mul (16) (.k 256))
def Amu:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv6) xv5) xk1) xv0) xv8) xk0
def Amv:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv10))) (.add (.mul (3) (.sub xv16 xv0)) xv5)
def Amw:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv16) xk0
def Amx:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv14) (.mul (4) xv6)) xv15) xv5)) (.mul (15) xv5)) (.mul (42) xv0)) (.k 21)) (.mul (15) xv15)) (.mul (20) (.sub (.add (.add (.sub (.mul (2) xv3) xv6) xk1) xv5) xv15))) (.mul (2) xv8)
def Amy:FQ.R:=.eq xv6 (.sub (.add (.mul (2) xv10) xv16) xv3)
def Amz:FQ.R:=.le (.sub xv3 xv5) (.mul (2) (.k 256))
def AmA:FQ.R:=.le (.mul (2) (.add (.k 256) xk1)) (.sub xv3 xv5)
def AmB:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub xv15 xv3) xv6))
def AmC:FQ.R:=.le (.mul (0) (.k 512)) xv13
def AmD:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv13
def AmE:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27461692394263833887684802983152640) (.sub xv0 xv1)) (.mul (19059422861714085076456213544384512) xv1)) (.mul (-29282596235206324824694159578951680) xv2)) (.mul (4828002149899691636155149266345964) xv3)) (.mul (18535616933269201234833700438086676) (.sub xv4 xv5))) (.mul (-23363619083168892870988849704432640) xv6)) (.mul (-5189048313232681334246113886893076) (.sub xv7 xv5))) (.mul (27932710433035900303461979761602128) xv8)) (.mul (667328431001825995029379327559680) (.add xv9 (.mul (25) xv10)))) (.mul (-8970891999464022994424227309795114) xv11)) (.mul (370399795973683835001675941359381) xv12)) (.mul (699615120046944930176589669786122) xv13)) (.mul (898407909238075477314625755833204) xv14)) xk0
def AmF:FQ.R:=.le (.mul (1) (.k 512)) xv14
def AmG:FQ.R:=.le (.mul (6) (.k 512)) xv14
def AmH:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (4) xv16)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv9
def AmI:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul (2) xv16)) xv14
def AmJ:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (0) (.k 512))
def AmK:FQ.R:=.eq (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (1) (.k 512))
def AmL:Int:=1957116430684654393067891579589632
def AmM:Int:=2001985293005477985088137982679040
def AmN:Int:=15204620786867794693709649535071232
def AmO:Int:=925248
def AmP:Int:=667328431001825995029379327559680
def AmQ:Int:=4260418553258822272613946179939394
def AmR:Int:=5871349292053963179203674738768896
def AmS:Int:=6673284310018259950293793275596800
def AmT:Int:=307277281711440230101097855982865
def AmU:Int:=380838613072345607198063120251724
def AmV:Int:=2272994948460675035918716003746032
def AmW:Int:=2775744
def AmX:Int:=1111199387921051505005027824078143
def AmY:Int:=2098845360140834790529769009358366
def AmZ:Int:=2695223727714226431943877267499612
def Am0:Int:=370399795973683835001675941359381
def Am1:Int:=699615120046944930176589669786122
def Am2:Int:=898407909238075477314625755833204
def Am3:Int:=8191853886757291884249182475465728
def Am4:Int:=13732544
def Am5:Int:=30409241573735589387419299070142464
def Am6:Int:=8402269532549748811228589438768128
def Am7:Int:=6866272
def Am8:Int:=27932710433035900303461979761602128
def Am9:Int:=20019852930054779850881379826790400
def Ana:Int:=2407198
def Anb:Int:=230308
def Anc:Int:=1048417
def Ane:Int:=921831845134320690303293567948595
def Anf:Int:=1142515839217036821594189360755172
def Ang:Int:=6818984845382025107756148011238096
def Anh:Int:=7221594
def Ani:Int:=690924
def Anj:Int:=3145251
def Ank:Int:=29356746460269815896018373693844480
def Anl:Int:=3336642155009129975146896637798400
def Anm:Int:=83798131299107700910385939284806384
def Ann:Int:=13346568620036519900587586551193600
def Ano:Int:=25206808597649246433685768316304384
def Anp:Int:=12781255659776466817841838539818182
def Anq:Int:=10017050463132372970401263153239040
def Anr:Int:=63906278298882334089209192699090910
def Ans:Int:=45613862360603384081128948605213696
def Ant:Int:=40039705860109559701762759653580800
def Anu:Int:=54388078862924920727894320508967105
def Anv:Int:=67408434513805172474057172284555148
def Anw:Int:=346409608231183827573016809587364864
def Anx:Int:=402320105877539481357612732663047664
def Any:Int:=-4543642692484052884185683954384891
def Anz:Int:=380115519671694867342741238376780800
def AnA:Int:=4609159225671603451516467839742975
def AnB:Int:=5712579196085184107970946803775860
def AnC:Int:=34094924226910125538780740056190480
def AnD:Int:=1794145252850399773857738645138405376
def AnE:Int:=333664215500912997514689663779840
def AnF:Int:=4626240
def AnG:Int:=9785582153423271965339457897948160
def AnH:Int:=754094083926811542252668473849272738
def AnI:Int:=206791320973072833281628067966729984
def AnJ:Int:=1773440429256827516281425101311590400
def AnK:Int:=26912675998392068983272681929385342
def AnL:Int:=20250912
def AnM:Int:=44855616
def AnN:Int:=106510463831470556815348654498484850
def AnO:Int:=7681932042786005752527446399571625
def AnP:Int:=9520965326808640179951578006293100
def AnQ:Int:=56824873711516875897967900093650800
def AnR:Int:=51382476219495947300932582589556480
def AnS:Int:=6803151390916197138444836284831256576
def AnT:Int:=317167102640140980932531860845971456
def AnU:Int:=29242505591042846640484948741393408
def AnV:Int:=56885455300715631927113257355421042
def AnW:Int:=4504032
def AnX:Int:=171656800
def AnY:Int:=20598816
def AnZ:Int:=988522912
def An0:Int:=5571628800
def An1:Int:=1392907200
def An2:Int:=33723289980248565132987639954669568
def An3:Int:=319531391494411670446045963495454550
def An4:Int:=23045796128358017257582339198714875
def An5:Int:=28562895980425920539854734018879300
def An6:Int:=170474621134550627693903700280952400
def An7:Int:=146783732301349079480091868469222400
def An8:Int:=1754550335462570798429096924483604480
def An9:Int:=116970022364171386561939794965573632
def Aoa:Int:=88070239380809447688055121081533440
def Aob:Int:=166832107750456498757344831889920
def Aoc:Int:=14981451117484023715002705401003008
def Aod:Int:=25028378161620966336082011403409920
def Aoe:Int:=1110185104
def Aof:Int:=13878720
def Aog:Int:=11370304
def Aoh:Int:=25819714701489815242404380501659904
def Aoi:Int:=978558215342327196533945789794816
def Aoj:Int:=34011568588247107126653562977125632
def Aok:Int:=91227724721206768162257897210427392
def Aol:Int:=41099445044377742254425723171382272
def Aom:Int:=4205207911185503362813276046893413048
def Aon:Int:=1549182882089388914544262830099594240
def Aoo:Int:=77459144104469445727213141504979712
def Aop:Int:=38601095460492881271668481545608192
def Aoq:Int:=44944353352452071145008116203009024
def Aor:Int:=-13630928077452158652557051863154673
def Aos:Int:=27779984698026287625125695601953575
def Aot:Int:=52471134003520869763244225233959150
def Aou:Int:=50049632325136949627203449566976000
def Aov:Int:=67380593192855660798596931687490300
def Aow:Int:=15189758134516873463284505163065344
def Aox:Int:=168006400
def Aoy:Int:=3329154834
def Aoz:Int:=10137893712
def AoA:Int:=6446489696
def AoB:Int:=477394704
def AoC:Int:=802223280
def AoD:Int:=6330702784
def AoE:Int:=1279617984
def AoF:Int:=1449960711
def AoG:Int:=48927910767116359826697289489740800
def AoH:Int:=228069311803016920405644743026068480
def AoI:Int:=66905346807296923676285929863154688
def AoJ:Int:=152046207868677946937096495350712320
def AoK:Int:=11749176103568025684896930627223430
def AoL:Int:=896665260240198675727326849896162304000
def AoM:Int:=8867202146284137581407125506557952000
def AoN:Int:=1157039041887450343993081207259053056
def AoO:Int:=17614047876161889537611024216306688
def AoP:Int:=4095926943378645942124591237732864
def AoQ:Int:=812855795016678409255528745568460800
def AoR:Int:=76023103934338973468548247675356160
def AoS:Int:=1851998979868419175008379706796905
def AoT:Int:=3498075600234724650882948348930610
def AoU:Int:=42011347662748744056142947193840640
def AoV:Int:=4492039546190377386573128779166020
def AoW:Int:=10009926465027389925440689913395200
def AoX:Int:=70090857249506678612966549113297920
def AoY:Int:=15936027615169804924106573027758080
def AoZ:Int:=1000992646502738992544068991339520
def Ao0:Int:=928604191471937732214152858166886400
def Ao1:Int:=1387523619141417758084269626860047
def Ao2:Int:=50056756323241932672164022806819840
def Ao3:Int:=5550094476565671032337078507440188
def Ao4:Int:=6005955879016433955264413948037120
def Ao5:Int:=309328792000
def Ao6:Int:=369383805500
def Ao7:Int:=4589526872245774145014918568482560
def Ao8:Int:=270951931672226136418509581856153600
def Ao9:Int:=1140346559015084602028223715130342400
def Apa:Int:=13099630559936247710907798782475264
def Apb:Int:=456138623606033840811289486052136960
def Apc:Int:=9091979793842700143674864014984128
def Apd:Int:=4545989896921350071837432007492064
def Ape:Int:=3519453082721927725646350620880616448
def Apf:Int:=2047963471689322971062295618866432
def Apg:Int:=828235203446328064859742653173008384
def Aph:Int:=430728471384822881741009389004699844
def Api:Int:=11464284073298317199057075749443708928
def Apj:Int:=2213498683104344118559785376515873792
def Apk:Int:=347530605615638900244341675116620315
def Apl:Int:=2570757286709023465624067800236762192
def Apm:Int:=54984803234007465040166846496539648
def Apn:Int:=1656470406892656129719485306346016768
def Apo:Int:=879863270680481931411587655220154112
def App:Int:=38343766979329400453525515619454546
def Apq:Int:=2765495535402962070909880703845785
def Apr:Int:=3427547517651110464782568082265516
def Aps:Int:=20456954536146075323268444033714288
def Apt:Int:=85394044807743054427586145566682112
def Apu:Int:=115803286381478643815005444636824576
def Apv:Int:=105684287256971337225666145297840128
def Apw:Int:=1467837323013490794800918684692224000
def Apx:Int:=147382067391519833493781885059487378
def Apy:Int:=2935674646026981589601837369384448
def Apz:Int:=56067269540407878219545546588908544
def ApA:Int:=144648770881482892809312243000555520
def ApB:Int:=4593777379877733797885636605669598208
def ApC:Int:=-4828002149899691636155149266345964
def ApD:Int:=266931372400730398011751731023872
def ApE:Int:=139663552165179501517309898808010640
def ApF:Int:=16683210775045649875734483188992000
def ApG:Int:=125141890808104831680410057017049600
def ApH:Int:=30036903393187152821282642980029440
def ApI:Int:=39099377358633744582580038506513408
def ApJ:Int:=5004963232513694962720344956697600
def ApK:Int:=33366421550091299751468966377984000
def ApL:Int:=2094953282477692522759648482120159600
def ApM:Int:=13630928077452158652557051863154673
def ApN:Int:=173505392060474758707638625165516800
def ApO:Int:=8675269603023737935381931258275840
def ApP:Int:=7181816962494961522931953232349184
def ApQ:Int:=18024991635154284910753815083955200
def ApR:Int:=18961818433571877309037752451807014
def ApS:Int:=8970891999464022994424227309795114
def ApT:Int:=20034100926264745940802526306478080
def ApU:Int:=4671299017012781965205655292917760
def ApV:Int:=47779586853089482592477426123898880
def ApW:Int:=12909857350744907621202190250829952
def ApX:Int:=17499384222990681766217108819312512
def ApY:Int:=584911866840627164448970800263424000
def ApZ:Int:=1810677885134999465860927126474242450
def Ap0:Int:=130592844727362097792966588792717625
def Ap1:Int:=161856410555746883059176826106982700
def Ap2:Int:=16528357891973750637060135752151481600
def Ap3:Int:=10879051948136814100554497757721907200
def Ap4:Int:=466243163152942534047792062058176000
def Ap5:Int:=9268614469957269659592583512136371200
def Ap6:Int:=4634307234978634829796291756068185600
def Ap7:Int:=5309194501312026965836211848410022400
def Ap8:Int:=12706708547576992015584807054058995200
def Ap9:Int:=383219643322447104097637712410325504
def Aqa:Int:=448554839718531012956216208915268096
def Aqb:Int:=966022853095786890265454301592063600
def Aqc:Int:=365531319888035583006061859267417600
def Aqd:Int:=348887545634323793294791754074640128
def Aqe:Int:=347224594085125236527200857603806208
def Aqf:Int:=464981776005884758872204851671088640
def Aqg:Int:=6549815279968123855453899391237632
def Aqh:Int:=661823113771530605229900110395016448
def Aqi:Int:=7602310393433897346854824767535616
def Aqj:Int:=579016431907393219075027223184122880
def Aqk:Int:=42967638980471630508637747806433280
def Aql:Int:=77232162113920402231314737807287296
def Aqm:Int:=44636476803157742908039716363566848
def Aqn:Int:=-9785582153423271965339457897948160
def Aqo:Int:=8733087039957498473938532521650176
def Aqp:Int:=-244639553835581799133486447448704000
def Aqq:Int:=24463955383558179913348644744870400
def Aqr:Int:=101169869940745695398962919864008704
def Aqs:Int:=745573246820293897707440581489393950
def Aqt:Int:=53773524299502040267692124797001375
def Aqu:Int:=66646757287660481259661046044051700
def Aqv:Int:=2660808637701864071399188668637465600
def Aqw:Int:=236063029861739955930913479682686976
def Aqx:Int:=106432345508074562855967546745498624
def Aqy:Int:=397774115980618131285775300655555600
def Aqz:Int:=17787247459855582988163225301246969950
def AqA:Int:=1282882651145262960672083548728461375
def AqB:Int:=1590001209577042910051913527050947700
def AqC:Int:=9489753909823318274960639315639683600
def AqD:Int:=270314843164489262956925437841364800
def AqE:Int:=14874288980936169020764440796381440
def AqF:Int:=162571159003335681851105749113692160
def AqG:Int:=563229005205406616704013342539653120
def AqH:Int:=785611432273375378534753179639728640
def AqI:Int:=3868809340866974497138581139540864
def AqJ:Int:=8875159218834446202301315137610944
def AqK:Int:=190057759835847433671370619188390400
def AqL:Int:=93092298765633218108945000711398144
def AqM:Int:=11108693843489148751585058297338368
def AqN:Int:=46792949347250173155917664021073920
def AqO:Int:=29509115666650181127993617530624064
def AqP:Int:=958970949906829956994182977413584064
def AqQ:Int:=218548898678370197381662788975360
def AqR:Int:=14876797438850239397637155351608192
def AqS:Int:=121380013111458674365801017866806528
def AqT:Int:=312249403963637041502303983288954880
def AqU:Int:=107611432494721351930756262161358848
def AqV:Int:=913765109297565628893726814697913344
def AqW:Int:=2079604170331540546226756721018547110
def AqX:Int:=241659689659340110585350883026238976
def AqY:Int:=4406965203683130839538799506548544
def AqZ:Int:=8502892147061776781663390744281408
def Aq0:Int:=45500693296818491419988591292074724900
def Aq1:Int:=3715200619902188314205264982765376435200
def Aq2:Int:=1295474313128218667363104317143832300800
def Aq3:Int:=199523025635115268997385094453704806400
def Aq4:Int:=1256785992235264933506508588158778931200
def Aq5:Int:=11434486640311271538133750672588825600
def Aq6:Int:=222849378381350262935177945825786010624
def Aq7:Int:=10977107174698820676608400645685272576
def Aq8:Int:=333987763716986622482325918222192896000
def Aq9:Int:=36711953232474321491328666343552795875
def Ara:Int:=271566071467339149916388594547557173200
def Arb:Int:=1921870099421790962750611282973051827200
def Arc:Int:=-2440007383869792056798161779258584355150
def Ard:Int:=-509013506650597791020551219848259098150
def Are:Int:=-4707937300470044390981721696126261540
def Arf:Int:=251364694642270514084222824616424246
def Arg:Int:=34333257353920860275324577094621360128
def Arh:Int:=11180487945815048872669173133112861952
def Ari:Int:=1756119217491893257034435349612320768
def Arj:Int:=457379465612450861525350026903553024
def Ark:Int:=3518842141917167067652862699471869952
def Arl:Int:=20715268251864642866238476323637433344
def Arm:Int:=23323684946858120692532150978373712744
def Arn:Int:=4818533383735727990326373129511454614
def Aro:Int:=28221611606186696736917392203737984
def Arp:Int:=57901643190739321907502722318412288
def Arq:Int:=42209926157687286602373491859345415850
def Arr:Int:=798208842995167911635808671803312128
def Ars:Int:=2672396870450581522435003644176879360
def Art:Int:=177979692588991296867421949285721088
def Aru:Int:=168429915642192530705594860301643776
def Arv:Int:=1625715337208207243152143784836761600
def Arw:Int:=5865755137869879542743917701467694080
def Arx:Int:=758066757303751838209636162426631859
def Ary:Int:=497097893039820300232535398429465600
def Arz:Int:=124274473259955075058133849607366400
def ArA:Int:=387295720522347228636065707524898560
def ArB:Int:=1060844219761446745880872598804909106
def ArC:Int:=9534213625558257990918238763351460096
def ArD:Int:=154918288208938891454426283009959424
def ArE:Int:=409862847136009498146691861812838656
def ArF:Int:=3669761859773376710142883021975267200
def ArG:Int:=679923872600855226392682145463655424
def ArH:Int:=4998540972073300263317135670719981056
def ArI:Int:=340531516849543875468189682438807680
def ArJ:Int:=146790474390935068405715320879010688
def ArK:Int:=76512043146148617295173366139733385
def ArL:Int:=94828814655014056192317716942679276
def ArM:Int:=565975742166708083943760284932761968
def ArN:Int:=8565726071228834330052386016120134000
def ArO:Int:=16084022602288264499738654255379263550
def ArP:Int:=272051935829776380683504444823451136
def ArQ:Int:=45013677905747051040561506330561536
def ArR:Int:=94099805061467712679587684869674496
def ArS:Int:=23524951265366928169896921217418624
def ArT:Int:=1469421722458581910391151302202482240
def ArU:Int:=6175682672935403799980336255379975300
def ArV:Int:=112886446424746786947669568814951936
def ArW:Int:=1278487680917818506219911306517482496
def ArX:Int:=1307597387670630343659029860016125952
def ArY:Int:=734667941330111389599903710247884800
def ArZ:Int:=2282940957500267180654780533966003200
def Ar0:Int:=6136626673962463228224724228182739200
def Ar1:Int:=2895831439360332087574580483822387200
def Ar2:Int:=9421412979587741660124200793813273600
def Ar3:Int:=8140688409501756896317349449378755650
def Ar4:Int:=14678373230134907948009186846922240
def Ar5:Int:=1536386408557201150505489279914325
def Ar6:Int:=1904193065361728035990315601258620
def Ar7:Int:=11364974742303375179593580018730160
def Ar8:Int:=59224754880805198693748322717802496
def Ar9:Int:=319297036524223688567902640236495872
def Asa:Int:=17005784294123553563326781488562816
def Asb:Int:=200716040421890771028857789589464064
def Asc:Int:=136841587081810152243386845815641088
def Asd:Int:=33025493760932703271932725152851968
def Ase:Int:=442146202174559500481345655178462134
def Asf:Int:=8807023938080944768805512108153344
def Asg:Int:=723587682417138172464408788244378880
def Ash:Int:=1494839914127820191012475340147758592
def Asi:Int:=117667631224744727190940395082399232
def Asj:Int:=2113530849551581453589367583640393472
def Ask:Int:=40976702264024531549315007321296384
def Asl:Int:=376856519183509666404968031752530944
def Asm:Int:=1519756909231460924696066057133289690
def Asn:Int:=293567464602698158960183736938444800
def Aso:Int:=238139893326366178328350838386720375
def Asp:Int:=295149925131067845578498918195086100
def Asq:Int:=70882371749085075214449646116114156800
def Asr:Int:=11783581109822540887624978389680204800
def Ass:Int:=3301824378775587261275808289453030350
def Ast:Int:=37840436317900788989483661337349331200
def Asu:Int:=2257344823346550404733286527337856000
def Asv:Int:=4084210847787814289019257405620083200
def Asw:Int:=10040561604891491047383399821002713600
def Asx:Int:=1045421989387705519122616838594756608
def Asy:Int:=471343244392901635504999135587208192
def Asz:Int:=40238478606444982476395574410757588650
def AsA:Int:=7989722018334728052607190015357952000
def AsB:Int:=1761571085057023152837004902903174800
def AsC:Int:=81179169886338455893822028889625600
def AsD:Int:=717793031947134349366896972646169600
def AsE:Int:=5177386649692173709981275039646050304
def AsF:Int:=1856072806271283787730676730477904640
def AsG:Int:=2561821344232291632827584367000463360
def AsH:Int:=1005986655946108491212957951017533440
def AsI:Int:=73726684980815626958242642279191552
def AsJ:Int:=-3136420680901727967109290164029222292
def AsK:Int:=102284772680730376616342220168571440
def AsL:Int:=13827477677014810354549403519228925
def AsM:Int:=17137737588255552323912840411327580
def AsN:Int:=16383707773514583768498364950931456
def AsO:Int:=11742698584107926358407349477537792
def AsP:Int:=68753383850744787475211602201987328
def AsQ:Int:=28075769608350103893550598412644352
def AsR:Int:=19883915721592812009301415937178624
def AsS:Int:=59651747164778436027904247811535872
def AsT:Int:=2067828427014020078344512336769687552
def AsU:Int:=9358589869450034631183532804214784
def AsV:Int:=218312010553258743180649807315622240
def AsW:Int:=9042372398581712106054950391145472
def AsX:Int:=4098073311094941016695953278720000
def AsY:Int:=484443394656804792919581669638183424
def AsZ:Int:=501259076558673221854882629523756032
def As0:Int:=46777216314207235047898187393371648
def As1:Int:=496932594663680551434662431347635200
def As2:Int:=57651635390500369403806275388352512
def As3:Int:=400397058601095597017627596535808
def As4:Int:=10874419076293134355908087994980864
def As5:Int:=3715050487593774740360443308293083024
def As6:Int:=49263172864499950055222900200797673
def As7:Int:=93048810966243675713486426081554226
def As8:Int:=96517823995653640971663349078277120
def As9:Int:=1117501847829116591893402395356161024
def Ata:Int:=2455123274591871091508963384132838400
def Atb:Int:=19303564799130728194332669815655424
def Atc:Int:=2088633655093443871516794861545902080
def Atd:Int:=887546813232428573389074505654374400
def Ate:Int:=15429008862070091694689675572961280
def Atf:Int:=88754681323242857338907450565437440
def Atg:Int:=119488251928664038482845225525816132
def Ath:Int:=23150372174704043048191593583260672
def Ati:Int:=2705861033216778096260173938803471360
def Atj:Int:=11644808962474893739855808763204608
def Atk:Int:=23356495085063909826028276464588800
def Atl:Int:=940328501475815119182721147067392
def Atm:Int:=233564950850639098260282764645888000
def Atn:Int:=57238573285736894195095976039169024
def Ato:Int:=50071004319451898762085169286507520
def Atp:Int:=4747134907222852653920978358399488
def Atq:Int:=15272718022831927196960401468390912
def Atr:Int:=21451717676583451664537181266923008
def Ats:Int:=83416053875228249378672415944960
def Att:Int:=1671883076557056510053734938821120
def Atu:Int:=9259994899342095875041898533984525
def Atv:Int:=17490378001173623254414741744653050
def Atw:Int:=210056738313743720280714735969203200
def Atx:Int:=22460197730951886932865643895830100
def Aty:Int:=20026976928159762895841953066634240
def Atz:Int:=-22718213462420264420928419771924455
def AtA:Int:=146124399845458164060701942412390400
def AtB:Int:=630170214941231160842144207907609600
def AtC:Int:=500496323251369496272034495669760000
def AtD:Int:=524538835646138602623645517334732800
def AtE:Int:=-340773201936303966313926296578866825
def AtF:Int:=73406127410200859453231726031564800
def AtG:Int:=45302497417914096973282471208576512
def AtH:Int:=6284859847433077568278945446360478800
def AtI:Int:=83339954094078862875377086805860725
def AtJ:Int:=157413402010562609289732675701877450
def AtK:Int:=202141779578566982395790795062470900
def AtL:Int:=44915754929977833510083421311129344
def AtM:Int:=11228938732494458377520855327782336
def AtN:Int:=626010858344441943042546931966156000
def AtO:Int:=32857996202586387789613077582033996800
def AtP:Int:=97123856759982331655013393320497600
def AtQ:Int:=4815197347657889855021787237671953
def AtR:Int:=9094996560610284092295665707219586
def AtS:Int:=3877277131238332376524645622569984
def AtT:Int:=11679302820094981205090134825831652
def AtU:Int:=55463318918197741128935425921535515950
def AtV:Int:=1083419403223025217379902128476189425
def AtW:Int:=2046374226137313920766524784124406850
def AtX:Int:=18604644211636189560068310290649241600
def AtY:Int:=11095597415266200697845781101321164800
def AtZ:Int:=13481040967441814574997843007075609600
def At0:Int:=1023331469208403303246781674945177600
def At1:Int:=2727037356225851716275670102888140800
def At2:Int:=30798825926739304080024891881964339200
def At3:Int:=26239859098432267258690864881150708450
def At4:Int:=48805337415160884355359922236649344000
def At5:Int:=1842854166431306966809907728996538368
def At6:Int:=109081494249034068651026804115525632
def At7:Int:=1352835528662882314132162886188545825
def At8:Int:=2627843134521370771145280335812121700
def At9:Int:=68088871956501200627878411130618880
def Aua:Int:=14954587693151574841234279614682112
def Aub:Int:=29282596235206324824694159578951680
def Auc:Int:=2592798571815786845011731589515667
def Aud:Int:=4897305840328614511236127688502854
def Aue:Int:=6288855364666528341202380290832428
def Auf:Int:=8262495746092019309764053613481909462400
def Aug:Int:=6910958524801358511238501742571174912000
def Auh:Int:=1547933549378818241949270642216217557300
def Aui:Int:=74071350734575906627002009078828190500
def Auj:Int:=1881608455278754483798205835052516065800
def Auk:Int:=603782872449461214563210920935096196600
def Aul:Int:=191716141498072834105210150702125668700
def Aum:Int:=1323544477125290589163909706467725860400
def Aun:Int:=1893202797422431741493418130009225100
def Auo:Int:=3089366199566759660475674259130492114200
def Aup:Int:=1230778999862723858931944753311449074300
def Auq:Int:=195578275204814594857856723687344487904
def Aur:Int:=1817474685525534471833681404808856096
def Aus:Int:=109564259649015678393495743454104899800
def Aut:Int:=206946152509886310346235224322734887600
def Auu:Int:=265749059552622726189666298575461743200
def Auv:Int:=717869506626027207778295087170985854425
def Auw:Int:=802298773761055592317774459750860050
def Aux:Int:=14484006449699074908465447799037892
def Auy:Int:=1909381137765982546120057298854038
def Auz:Int:=8007941172021911940352551930716160
def AuA:Int:=90990015091578064802035289804626944
def AuB:Int:=23363619083168892870988849704432640
def AuC:Int:=84923754511966991881043540450574336
def AuD:Int:=60866515444084208925363301271392614
def AuE:Int:=387050489981059077117040009984614400
def AuF:Int:=32224782249710493645145806898266147
def AuG:Int:=58057573497158861567556001497692160
def AuH:Int:=78161488103712566526372440757488748
def AuI:Int:=3333598163763154515015083472234429
def AuJ:Int:=6296536080422504371589307028075098
def AuK:Int:=8085671183142679295831631802498836
def AuL:Int:=1089375706888400111835017210702482992
def AuM:Int:=905473989200393243228664970071557120
def AuN:Int:=164275509423124844634340617166811136
def AuO:Int:=44490669135516015115471434216854528
def AuP:Int:=283197842633924188522443553895102464
def AuQ:Int:=20318653765877635066245625373511680
def AuR:Int:=5707155043193578739900168401315840
def AuS:Int:=431020610663477252903213890704380058
def AuT:Int:=-390442699321287074842879377893194752
def AuU:Int:=26025808809071213806145793774827520
def AuV:Int:=83111590269052943328908734798046403
def AuW:Int:=14445592042973669565065361713015859
def AuX:Int:=27284989681830852276886997121658758
def AuY:Int:=35037908460284943615270404477494956
def AuZ:Int:=222644462304005894875140921128993792
def Au0:Int:=122432646008215362780903192212571350000
def Au1:Int:=818684504768235395337301044704742597500
def Au2:Int:=3969871753855617302897644323967582203000
def Au3:Int:=773270809403106499811423796426838061000
def Au4:Int:=1153333493336391593274690067046478219500
def Au5:Int:=39354095850438644082820847538978030800
def Au6:Int:=520455237585860644043207432873073436000
def Au7:Int:=4888224325781282553105846458280372400000
def Au8:Int:=355038662181489947654395032583017913750
def Au9:Int:=158531837429907224345156542368972090250
def Ava:Int:=1184618218650259579924796702349574776250
def Avb:Int:=61034042131405297496070597278488502176
def Avc:Int:=55748433293914251634070785044455497824
def Avd:Int:=64819964295394671125293289737891675000
def Ave:Int:=157221384116663208530059507270810700000
def Avf:Int:=77428379574880905047320534783965969200
def Avg:Int:=5784144576907017835448087047858659349
def Avh:Int:=183579434508446996037724474237506560
def Avi:Int:=10158217134377846185135557946555762
def Avj:Int:=73639914164729854725250381338250622
def Avk:Int:=1365417938079689474988291936954691932
def Avl:Int:=224769609469337142875742970067912088
def Avm:Int:=27573266397241270082803562475619244
def Avn:Int:=41190418496804647710007373899554818
def Avo:Int:=8859213828332301917196075667421182
def Avp:Int:=333664215500912997514689663779840000
def Avq:Int:=188913669537326373941798837682039134
def Avr:Int:=-513718671209907069539292425794457952
def Avs:Int:=249145689600322697059740676002725622
def Avt:Int:=94540304896159407238438438764147876
@[reducible] def Avu:List FQ.C:=[⟨[An,AgY,AgZ],[1,1,1]⟩,⟨[AJ,Ak5,Ak6],[1,1,1]⟩,⟨[AJ,Aly,Alz],[1,1,1]⟩,⟨[BI,T1,AaZ],[1,1,1]⟩]
theorem Avv:FQ.allOk 2 Avu=true:=by decide +kernel
@[reducible] def Avw:List FQ.C:=[⟨[An,BA,Ajz,AK],[3,1,1,4]⟩]
theorem Avx:FQ.allOk 3 Avw=true:=by decide +kernel
@[reducible] def Avy:List FQ.C:=[⟨[An,Vq,G6,AhB,Aml],[2,2,2,3,3]⟩]
theorem Avz:FQ.allOk 4 Avy=true:=by decide +kernel
@[reducible] def AvA:List FQ.C:=[⟨[AJ,MO,BM,AiX,Bs,C5,AiY],[10,12,-6,1,-6,2,10]⟩,⟨[An,CR,C1,AkI,PY],[4,4,4,1,4]⟩,⟨[AJ,F5,BM,AlI,Bs,C5,AlJ],[10,12,-6,1,-6,2,10]⟩]
theorem AvB:FQ.allOk 6 AvA=true:=by decide +kernel
@[reducible] def AvC:List FQ.C:=[⟨[AJ,BY,AjA,CP,SG,AjB,V9,AjC],[8,4,4,12,8,3,4,12]⟩]
theorem AvD:FQ.allOk 8 AvC=true:=by decide +kernel
@[reducible] def AvE:List FQ.C:=[⟨[AJ,Ao,Bg,Aw,Ax,Bz,MZ,Bv,AlD,AlE],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[AJ,Ao,Av,Vd,VA,Amr,Ams,Amt,Ec,Amu],[8,54,6,6,30,4,-16,3,6,18]⟩]
theorem AvF:FQ.allOk 9 AvE=true:=by decide +kernel
@[reducible] def AvG:List FQ.C:=[⟨[AfV,Bi,An,AA,Agb,Ax,AfZ,Af0,Af2,Ap,Aq],[1,Ana,33601280,AmO,5743136,2246272,7989408,AnW,AmO,Anb,Anc]⟩,⟨[AfV,Bi,An,AA,Agb,Ax,AfZ,Af0,Af2,Ap,AgL],[1,Ana,33601280,AmO,5743136,2246272,7989408,AnW,AmO,Anb,Anc]⟩]
theorem AvH:FQ.allOk 12 AvG=true:=by decide +kernel
@[reducible] def AvI:List FQ.C:=[⟨[AfV,Bi,AfW,AO,An,AA,Ahp,AhW,AfY,AhS,Af2,AhX,AhY],[1,Ana,Anb,2478208,35627104,AmO,9228512,AnW,15758368,Am4,AmO,3510727,Anc]⟩,⟨[AhZ,Ay,An,AA,Ahu,Aij,Aie,Agx,Agy,Af2,Aiy,Aiz,Aiw],[1,AnW,28981280,AmO,Am7,Ana,2246272,1501344,8367616,AmO,4574228,Anb,Anc]⟩]
theorem AvJ:FQ.allOk 13 AvI=true:=by decide +kernel
@[reducible] def AvK:List FQ.C:=[⟨[AfV,Bi,AfW,AO,AfX,AA,Af7,AfZ,Af0,Af2,Af8,Af5,Af9,Aga],[123,296085354,28327884,560606080,1189174320,23301072,7561608,844551456,692141664,113805504,-694461808,128955291,27647608,1611450048]⟩,⟨[AfV,Bi,AfW,AO,Ag,AfX,Af7,AfZ,Af0,Af2,Af8,Af5,Af9,Aga],[3,Anh,Ani,24850256,23301072,46337976,894828,AnY,5230968,AmW,-22218722,Anj,626972,56637384]⟩,⟨[AfV,Bi,AfW,AfX,Agb,AgQ,Af0,Af1,Af2,Af8,Af5,AgR,AgS,AgT],[3,Anh,Ani,36717568,3277600,Am4,44492768,15164928,AmW,-13878720,Anj,10980896,1387872,28020416]⟩,⟨[AfV,Bi,AfW,Ay,Av,AgM,Af0,Af2,Af8,Af5,Ag6,HS,Ahb,Ag9],[1,Ana,Anb,19868736,51223744,Am7,38105312,AmO,-8400320,Anc,Am7,Am4,AmO,33601280]⟩,⟨[AfV,Bi,AfW,Ay,An,Av,Aw,AfX,Eb,Af0,Af2,Af8,Af5,Ahf],[1,Ana,Anb,9398656,292352,2526144,4480064,AnF,Am4,13756512,AmO,-4626240,Anc,462624]⟩,⟨[AfV,Bi,AfW,An,Ag,AfZ,Af2,Ag2,Af5,Ahy,Ahz,Sz,AhA,AhB],[25,60179950,5757700,631968960,281358400,AnX,23131200,-96278160,26210425,3875568,5752248,402046320,236118520,744437440]⟩,⟨[AfV,Bi,AfW,AO,Ao,AhI,Agk,AA,AfY,AfZ,Af2,AhJ,Agf,Ahy,AhK],[129,310528542,29709732,630404000,199061472,199061472,1611051552,10875936,655563456,885749088,119356992,800436992,135245793,36160352,2153456832]⟩,⟨[AfV,Bi,AfW,AO,AfX,Ahp,AfY,AfZ,Af0,Af2,Age,Agf,Af9,AhQ],[45,108323910,10363860,185915200,666294720,214758720,184586880,201602880,160929120,41636160,175223680,47178765,6591424,10930944]⟩,⟨[AfV,Bi,AO,AhM,Ao,AhI,AA,Ag0,AhR,AfZ,AhS,Af2,AhT,AhU,AhV],[171,411630858,1993477072,59846288,530277952,530277952,59907232,98310176,98310176,1026667248,1518481312,158217408,507985240,39382668,179279307]⟩,⟨[AhZ,An,Ao,Ah1,AA,Aij,Af2,Aiy,AiQ,AiA,AiO,AiR,AK,Fo,AiS],[1,33601280,1501344,1501344,AmO,Ana,AmO,4574228,750672,Anb,Anc,21984192,18981504,Am4,6750304]⟩,⟨[AhZ,Ay,An,Ao,Ah1,AA,Aij,Aie,Af2,Aiy,AiQ,AiA,AiO,Fo,AiT],[1,3002688,52582784,1501344,1501344,AmO,Ana,18981504,AmO,4574228,750672,Anb,Anc,Am4,15233888]⟩,⟨[AhZ,Ay,Av,Ao,Ah1,AA,Aij,Af2,Aiy,Ai4,Aq,Ai2,Ai5,Fo,Ai6],[3,AnL,77460608,38105312,38105312,AmW,Anh,AmW,13722684,-6148304,Ani,Anj,79302944,41197632,100803840]⟩,⟨[AhZ,An,AA,Aij,Aie,Af2,Aiy,Ai4,Aq,Ai2,Ai5,AK,Fo,Ai7],[1,AnM,AmO,Ana,6750304,AmO,4574228,1126008,Anb,Anc,Am4,18236576,Am4,AnW]⟩]
theorem AvL:FQ.allOk 14 AvK=true:=by decide +kernel
@[reducible] def AvM:List FQ.C:=[⟨[AfV,Bi,AfW,Ar,AfX,AA,AfY,AfZ,Af0,Af1,Af2,Af3,Af4,Af5,Af6],[4375,10531491250,1007597500,10101918000,59552584000,2080739200,30580232000,20203836000,19164848000,59286770000,2631561024,1416398976,-19672208000,4586824375,1967220800]⟩,⟨[AfV,Bi,AfW,AfX,AA,Agb,Agc,AfZ,Af0,Af1,Af2,Agd,Age,Agf,Agg],[5445,13107193110,1254027060,44464730400,2783788960,21390324320,92658720,28061752160,39965028640,54345781600,3526151616,1511823744,20688689600,5708630565,1976210240]⟩,⟨[AfV,Bi,AfW,Av,Ag,AA,AgM,AfY,Agm,AgN,Af2,AgO,Af4,Af5,AgP],[25,60179950,5757700,5916538400,6256952800,23131200,AnX,284257600,AnX,1829168800,16264928,Am7,-343313600,26210425,AnX]⟩,⟨[AfV,Bi,AfW,Ay,An,Av,AfX,AgU,Af0,Af2,Af4,Af5,AgV,AgW,AgX],[1,Ana,Anb,32383680,292352,30283584,AnF,Am7,32261472,AmO,-4626240,Anc,Am7,462624,4772416]⟩,⟨[AfV,Bi,AfW,Ay,Av,AgM,Af0,Af2,Af8,Af5,Ag6,Ag7,HS,Ag8,Ag9],[1,Ana,Anb,42074688,40120768,Am7,37180064,AmO,-5855888,Anc,Am7,462624,4480064,AnF,4918592]⟩,⟨[AfV,Bi,AfW,AO,An,Ag0,Agl,Af0,Af2,Ag2,Af5,P8,Ag4,HS,Aha],[1,Ana,Anb,345856,784384,771040,Am7,13264480,AmO,-1033552,Anc,Am7,77104,9106304,5118272]⟩,⟨[AfV,Bi,AfW,Ay,Av,Ag0,Agl,AfY,Af0,Af2,Ag2,Af5,P8,HS,Ahe],[1,Ana,Anb,4480064,12411520,AmO,Am7,6184384,15607008,AmO,-1850496,Anc,Am7,10031552,AmO]⟩,⟨[AfV,Bi,AfW,Ay,AfX,AA,AgU,Af0,Af1,Af2,Af3,Af4,Af5,AgR,Ahg],[1525,3670976950,351219700,23322047600,2018074000,127790000,10471064800,19052496000,5046276800,992160608,418842592,-6416066000,1598835925,8109997600,641606600]⟩,⟨[AfV,Bi,AfW,Ay,AfX,AA,AgU,Af0,Af1,Af2,Af3,Af4,Af5,Ahh,Ahi],[1675,4032056650,385765900,4553147600,13256690400,184961600,11501005600,25603373600,7148307200,1089750176,460040224,-6824144000,1756098475,467686160,35788040]⟩,⟨[AfV,Bi,AfW,Ay,AfX,AgU,Af0,Af1,Af2,Af3,Af4,Af5,AgR,Ahh,Ahj],[475,1143419050,109396300,3882220400,3828016000,3261479200,6324204000,138867200,309033632,130459168,-2197464000,497998075,1348390400,38982000,15063700]⟩,⟨[AfV,Bi,AfW,AO,AfX,Ahk,Ahl,AfY,AfZ,Af0,Af2,Af4,Af5,Ahm,Ahn],[105,252755790,24182340,354339880,754371840,184755840,184755840,70198080,720958560,555753600,97151040,-427180720,110083785,11714896,31003176]⟩,⟨[AfV,Bi,AfW,AO,AfX,AA,AgU,Af0,Af1,Af2,Af3,Af4,Af5,AgR,Aho],[1525,3670976950,351219700,5550249400,2018074000,127790000,10471064800,19052496000,5046276800,992160608,418842592,-6416066000,1598835925,8109997600,641606600]⟩,⟨[AfV,Bi,AfW,AfX,AA,Ahp,Agc,Af0,Af2,Agd,Af8,Af5,Af9,Ahq,Ahr],[3080725,7415915058550,709515613300,51934033460000,118550532000,43448037003200,95153782400,22831202949600,2759087013696,91347631104,-13055566555200,3229884462325,25617019360,578149003040,606636850720]⟩,⟨[AfV,Bi,AfW,Ay,AfX,AgU,AfZ,Af0,Af2,Af3,Af4,Af5,Ahm,Ahs,Aht],[175,421259650,40303900,777110800,1663753600,417586400,784011200,1402340800,145214944,16703456,-775917200,183472975,6734960,15088720,55768040]⟩,⟨[AfV,Bi,AfW,Ay,AfX,AA,AgU,Ahu,Af0,Af2,Af3,Af4,Af5,Ahs,Ahv],[1175,2828457650,270611900,9974177600,3396586800,127018800,1533606400,6534263200,14679792000,1025822144,61344256,-4800738000,1231889975,161807280,318266520]⟩,⟨[AfV,Bi,AfW,Ay,AfX,AA,AgU,AgQ,Af0,Af2,Af3,Af4,Af5,Ahs,Ahw],[12025,28946555950,2769453700,81860978400,86854918400,659917600,37212961600,30235972800,135115629600,9637588736,1488518464,-52330948000,12607214425,296340640,822792360]⟩,⟨[AfV,Bi,AfW,Ay,AfX,AA,AgU,AgQ,Af0,Af2,Af3,Af4,Af5,Ahs,Ahx],[38675,93098382650,8907161900,235092132000,322622048800,1711896800,122763987200,95192721600,435587431200,30873406912,4910559488,-170360348000,40547527475,2225772320,1234188540]⟩,⟨[AfV,Bi,AfW,AO,AfX,AgU,AfY,AfZ,Af2,Af4,Af5,Ahm,AgV,AhC,AK],[5,12035990,1151540,42635990,91913760,11931040,16039400,22400320,AnF,-20214340,5242085,583372,11931040,1438062,64094360]⟩,⟨[AfV,Bi,AfW,AhD,AhE,AfY,AfZ,Af0,Af2,Af3,Ag2,Af5,AhF,Bq,AhB],[725,1745218550,166973300,2174002900,112394100,2311428900,4565410350,3336619200,562906464,107898336,-2792053500,760102325,166811250,11676787500,16490385150]⟩,⟨[AfV,Bi,AfW,AO,AfX,AA,Af7,Agc,AfZ,Af0,Af1,Af2,Agd,Af8,AgL],[835,2010010330,192307180,4623045900,3087649920,355182520,172472660,81642300,6223190920,4208831480,3260122580,694205472,78376608,-1161368320,875428195]⟩,⟨[AfV,Bi,AfW,Av,Ag,AfX,AA,AgU,AfY,Af1,Af2,Af3,AhG,Agf,AhH],[25,60179950,5757700,6831122800,7171537200,914584400,23131200,AnX,284257600,1086241200,16264928,Am7,343313600,26210425,AnX]⟩,⟨[AfV,Bi,AfW,AO,AfX,AA,Af7,Agl,Af0,Af1,Af2,Agd,Age,Agf,AgS],[21575,51935296850,4968895100,12266474800,180037611200,3215689600,2147282400,148139818400,342542236000,109188625600,14036632864,5925592736,77290832800,22619596775,7299626800]⟩,⟨[AfV,Bi,AfW,AO,Ar,AfX,Agc,AfZ,Af0,Af2,Agd,Age,Agf,Af9,AhL],[225,541619550,51819300,854542775,320265150,1957163700,3712050,1567183500,1243840500,204617232,3563568,912446150,235893825,21979520,65553045]⟩,⟨[AfV,Bi,AfW,AO,AhM,AA,AgU,Af0,AhN,Af2,Af3,AhJ,Agf,AhO,AhP],[2025,4874575950,466373700,7204587400,1009037000,103522000,13904200800,25299216000,4318804800,1317459168,556168032,7841489000,2123044425,11116386600,885052600]⟩,⟨[AfV,Bi,AfW,AO,AfX,Ahp,Agc,AfY,AfZ,Af2,Agd,Age,Agf,Af9,Ahq],[11125,26780077750,2562176500,60446637800,196154810400,135865278400,1149613200,111409129600,15352316000,9189755328,1103628672,42843781200,11663639125,575014560,2559750360]⟩,⟨[AfV,Bi,AfW,AhM,Ao,AhI,AA,Ag0,Agl,AhR,AfY,AhS,Af2,Agd,AhT,AgL],[25,60179950,5757700,41137400,42189400,42189400,1398550,21732650,139057825,21732650,434181750,339709800,17568887,5562313,103694250,26210425]⟩,⟨[AhZ,Bi,AhV,Ay,Aia,Ao,Ah1,AA,Ah2,Ahp,AgD,Ah4,Af2,Aib,Ah9,Aic],[165,397187670,38000820,1184645248,15719104,499663904,499663904,81820832,70845088,2053334496,70845088,3843809542,152665920,123860880,172988805,2497872416]⟩,⟨[AhZ,Bi,AhV,An,As,Ao,Aid,AA,AhR,Ah4,Aie,Aif,Af2,Aig,Ah9,Aih],[3,Anh,Ani,103833960,11988420,10244296,10244296,AmW,Am4,30497650,AnL,8500172,AmW,5122148,Anj,25720964]⟩,⟨[AhZ,AhV,Ay,As,Ao,Aii,Ahp,Aij,Aie,Aik,Ah5,Ail,Aif,Af2,Aim,Ah9],[1,Anb,17386260,AmO,2584620,AmO,Am4,Ana,915856,2584620,4574228,8041944,5268528,AmO,558186,Anc]⟩,⟨[AhZ,Bi,Ay,Aia,Ao,Ah1,AA,Ah2,AgD,Ah4,AiG,AgF,Af2,AiH,AiA,Ah9],[345,830483310,4102142880,207025680,3371930184,148685336,157544984,161665576,1579242560,3649806846,1611622424,-3029199408,319210560,763848408,79456260,361703865]⟩,⟨[AhZ,Bi,Ay,As,Agt,Ao,Aid,AA,Aii,AhR,Ah4,AiI,Af2,AiJ,Aq,Ah9],[1383,Aoy,Aoz,AoA,Aoe,7056538064,7056538064,AoB,AoC,AoD,14294626242,-11974969200,AoE,3034007576,318515964,AoF]⟩,⟨[AhZ,Bi,AhV,Av,As,Ao,Aid,AA,AhR,Ah4,Aie,AiK,AiI,Af2,Aig,Ah9],[3,Anh,Ani,138445280,29294080,AnM,AnM,AmW,Am4,65108970,AnL,78028128,-43026624,AmW,22427808,Anj]⟩]
theorem AvN:FQ.allOk 15 AvM=true:=by decide +kernel
@[reducible] def AvO:List FQ.C:=[⟨[AhZ,Bi,AhV,Ay,Aia,Ao,Ah1,AA,Ah2,AgD,Ah4,AiG,AgF,Af2,AiL,AiM],[345,830483310,79456260,4102142880,207025680,3371930184,148685336,157544984,161665576,1579242560,3649806846,1611622424,-3029199408,319210560,763848408,361703865]⟩,⟨[AhZ,Bi,Av,As,Ao,Aid,AA,AhR,Ah4,Aie,AiI,Af2,AiN,AiA,AiO,AiP],[3,Anh,138445280,107322208,AnM,AnM,AmW,Am4,221165226,AnL,-121054752,AmW,22427808,Ani,Anj,156056256]⟩,⟨[AhZ,Bi,Av,Ao,Ah1,AA,AgD,Ah4,Aie,AgF,Af2,AiQ,AiA,AiO,EI,AiU],[3,Anh,138445280,AnM,AnM,AmW,Am4,65108970,AnL,-43026624,AmW,2920776,Ani,Anj,29294080,78028128]⟩,⟨[AhZ,Bi,Ay,An,AA,AhR,Ah4,AiI,Af2,AiN,AiA,AiO,AK,AiV,AiW],[3,Anh,AnL,114315936,AmW,Am4,20253354,-20598816,AmW,8527728,Ani,Anj,61228096,Am7,34110912]⟩,⟨[AhZ,Ay,An,AA,AhR,Aij,Aie,Af2,Aiy,AiN,AiA,AiO,Sz,AiZ,AiT],[3,4724480,175544032,AmW,Am4,Anh,61228096,AmW,13722684,2252016,Ani,Anj,Am4,AnW,45701664]⟩,⟨[AhZ,Bi,Ay,Av,As,Ao,AA,AhR,Ah4,Ai0,AiI,Af2,Ai1,Aq,Ai2,Ai3],[3,Anh,48829896,53087840,29913328,57157968,AmW,Am4,123505434,28578984,-72224856,AmW,14289492,Ani,Anj,74673096]⟩,⟨[AhZ,Bi,Ay,An,Ao,Ah1,AA,AgD,Ah4,AgF,Af2,Ai4,Aq,Ai2,AK,EI],[15,36107970,101254560,366914208,68221824,68221824,Aof,68662720,169488594,-137104992,Aof,34110912,3454620,15726255,33253184,68442272]⟩,⟨[AhZ,Bi,An,Ao,Ah1,AA,Ax,AgD,Ah4,Aie,AgF,Af2,Ai4,Aq,Ai2,Ai8],[5,12035990,190167168,Aog,Aog,AnF,68442272,45701664,56496198,33751520,-45701664,AnF,Aog,1151540,5242085,Aog]⟩,⟨[AhZ,AhV,An,Ah2,AgD,Aij,AgF,AgG,Aja,Af2,Aiy,Ajc,Ai2,Ajd,Aje],[63,14509404,608104128,14171072,288383424,151653474,427933312,321447504,21053840,58290624,1228258348,-248939904,66050271,481547904,22059776]⟩,⟨[AhZ,AhV,Ay,AA,AhR,Aij,Ai9,AgG,Aja,Af2,Aiy,Ajj,Ai2,Ajk,Ajl],[1485,342007380,46693072160,793463520,6797609280,3574689030,1298320160,7576976880,6584665200,1373993280,27938108740,-5677801320,1556899245,555030504,12749628]⟩,⟨[AhZ,AhV,Ay,AA,AhR,Aij,Ai9,AgG,Aja,Af2,Aiy,Ajj,Ai2,Ajk,Ajm],[15345,3534076260,484846677040,8284120560,70241962560,36938453310,13897627600,78550420320,68466528000,14197930560,288467130260,-58628114880,16087958865,5811812976,50998512]⟩,⟨[AhZ,AhV,As,AhR,Aij,AiI,AgG,Af2,Aiy,Ajo,Ah9,Ajp,Ajq,Ajl,Ajr],[21,4836468,232885344,96127808,50551158,92447920,66430880,19430208,280954628,97151040,22016757,161436880,162873152,9715104,306065808]⟩,⟨[AhZ,AhV,An,AhR,Aij,Aie,AiI,AgG,Af2,Aiy,Ajo,Ah9,Ajl,Ab,Sz],[3,Ani,35030656,Am4,Anh,AnL,27781408,41245568,AmW,69285500,Aof,Anj,1387872,-124005088,27635232]⟩,⟨[AhZ,Bi,AhV,AO,As,AhR,Ai9,AgG,Aja,Af2,Ajo,Ah9,Ajh,Ajm,Ajr],[258,621057084,59419464,14360733660,2548448168,1180998784,1641005624,2369941541,1190703647,238713984,1193569920,270491586,1827010068,119356992,9869415126]⟩,⟨[AhZ,Bi,AhV,An,AgU,Aij,Ajf,AgF,Af2,Ah9,AgV,AK,LO,AjJ,AjK],[3,4734340,Ani,80205024,AnY,2487254,Aog,13512096,AmW,Anj,AnY,74960640,31621216,AmW,AnY]⟩,⟨[AhZ,AhV,AO,An,AhR,Aij,AiI,AgG,Af2,Aiy,Ajo,Ah9,Ajm,Ab,Sz],[3,Ani,35263968,42537184,Am4,Anh,27781408,69003008,AmW,69285500,Aof,Anj,1387872,-187026496,55392672]⟩,⟨[AhZ,AhV,Ay,As,AhR,Aij,Aie,Ai9,Aja,Af2,Aiy,Ajo,Ah9,Ajk,Ajl],[495,114002460,8204176160,709126560,2265869760,1191563010,10102635840,228335840,3732360960,457997760,16280343340,3199033020,518966415,181808844,138094458]⟩,⟨[AhZ,AhV,Ay,Av,Ag,AhR,Aij,AgG,Aja,Af2,Aiy,Ajo,Ah9,Ajk,Ajm],[45,10363860,2925000640,2016522560,1849508160,205988160,108323910,271907120,484473200,41636160,2143733060,415265280,47178765,41416896,109632]⟩,⟨[AhZ,AhV,An,Ah2,AgD,Aij,AgF,AgG,Aja,Af2,Aiy,Ah9,AjM,Ajd,Aje],[63,14509404,608104128,14171072,288383424,151653474,427933312,321447504,21053840,58290624,1228258348,66050271,248939904,481547904,22059776]⟩,⟨[AhZ,AhV,Ay,AA,AhR,Aij,Ai9,AgG,Aja,Af2,Aiy,Ah9,AjN,Ajk,Ajl],[1485,342007380,46693072160,793463520,6797609280,3574689030,1298320160,7576976880,6584665200,1373993280,27938108740,1556899245,5677801320,555030504,12749628]⟩,⟨[AhZ,AhV,Ay,AA,AhR,Aij,Ai9,AgG,Aja,Af2,Aiy,Ah9,AjN,Ajk,Ajm],[15345,3534076260,484846677040,8284120560,70241962560,36938453310,13897627600,78550420320,68466528000,14197930560,288467130260,16087958865,58628114880,5811812976,50998512]⟩,⟨[AhZ,AhV,Ay,As,Ao,Aid,AA,Aii,AhR,AiI,AgG,Aja,Af2,AjO,S3,AiO],[411,94656588,4406124608,1014697280,1039435264,1039435264,120418112,259858816,1881358528,-2636196992,1057627024,685945424,380276928,-648604580,-989358378,430899387]⟩,⟨[AhZ,AhV,Ay,As,Ao,Aid,AA,Aii,AhR,AiI,Aja,Af2,AjP,Yw,AiO,AjQ],[1137,261860196,10552586112,5400970432,5801362096,5801362096,394886720,657120256,5204634176,-9948484352,Aoe,1052006976,-9343003010,912328042,1192050129,1586440536]⟩,⟨[AhZ,Ay,An,Ao,Ah1,AA,AgD,Ajf,AgF,AgG,Af2,AjP,Yw,AiO,AjR,AiA],[9,71115872,261213888,2361720,2361720,8327232,41197632,10363136,-10108224,43559352,8327232,-13279346,Anh,9435753,1180860,2072772]⟩,⟨[AhZ,AhV,Ay,Ao,Ah1,AA,Ah2,AgD,Ajf,AgG,Aja,Af2,AjP,Yw,AiO,AjS],[189,43528212,2198160544,43478472,43478472,44264928,130606944,865150272,244847776,920864040,273449184,174871872,1130588198,151653474,198150813,239474652]⟩,⟨[AhZ,AhV,Ay,Ao,Ah1,AA,Ah2,AgD,Aij,AiG,AgF,AgG,Aja,Af2,AjT,AiO],[111,25564188,1423281568,512178064,4829424,38076592,64625936,508104128,92028398,253674320,-697152512,307856144,177848784,102702528,175170580,116374287]⟩]
theorem AvP:FQ.allOk 15 AvO=true:=by decide +kernel
@[reducible] def AvQ:List FQ.C:=[⟨[AfV,Bi,AfW,Ag0,Agl,Ag1,Af0,Agm,Af2,Ag2,Af5,P8,Ag3,Ag4,HS,Ag5],[27,64994346,6218316,11066832,185389344,190987272,406897200,132479784,24981696,-91707984,28307259,185389344,6076624,880808,452322288,190987272]⟩,⟨[AfV,Bi,AfW,Av,Ag0,Agl,Ahc,Af0,Af2,Ag2,Af5,P8,Ag4,HS,Ahd,Aha],[9,21664782,2072772,10464512,7012448,61796448,438528,124247136,8327232,-10628304,9435753,61796448,657392,82395264,438528,39882048]⟩,⟨[AhZ,Bi,AhV,Ay,Ah0,Ao,Ah1,AA,Ah2,Ah3,Ahp,AgD,Ah4,Ah5,Af2,Ah6,Ah7],[215,517547570,49516220,1619321760,768182100,738753860,738753860,30921920,Aox,99660200,2249157360,Aox,1518218630,3019225220,194941912,3986408,225409655]⟩,⟨[AhZ,Bi,AhV,Ay,Ao,Ah1,AA,Ah2,Ah3,Ahp,AgD,Ah4,Ah5,Af2,Ah6,Ah8,Ah9],[215,517547570,49516220,1619321760,994814560,994814560,30921920,Aox,611781600,1224914560,Aox,1774279330,3275285920,174457056,24471264,161394480,225409655]⟩,⟨[AhZ,Bi,Ay,As,Agt,Ao,Aid,AA,Aii,AhR,Ah4,Agx,Af2,Ain,Aio,Aip,Aiq],[1383,Aoy,Aoz,AoA,Aoe,AnZ,AnZ,AoB,AoC,AoD,14294626242,6068015152,AoE,318515964,2675226336,AoF,2993742300]⟩,⟨[AhZ,Bi,Ay,As,Agt,Ao,Aid,AA,Aii,AhR,Ah4,Agx,Af2,Ain,Ait,Aiu,Aiq],[1383,Aoy,Aoz,AoA,Aoe,AnZ,AnZ,AoB,AoC,AoD,14294626242,6068015152,AoE,318515964,2675226336,AoF,2993742300]⟩,⟨[AhZ,Ay,As,Agt,Ao,Aid,AA,Aii,AhR,Aij,Agx,AiA,Af2,Ain,AiB,AiC,Aiq],[1383,Aoz,AoA,Aoe,AnZ,AnZ,AoB,AoC,AoD,Aoy,6068015152,224695086,AoE,93820878,17623781076,AoF,2993742300]⟩,⟨[AhZ,AhV,Ay,As,AA,AhR,Aij,Ai9,AgG,Aja,Af2,Agd,Aiy,Ajb,Ai2,Agp],[13875,3195523500,Ao5,23652120000,5501313600,39058008000,33399872250,8675872000,76908738000,85154970000,7555534272,5282281728,Ao6,-73365024000,14546785875,7336502400]⟩,⟨[AhZ,AhV,Ah2,Ah3,Aij,Ajf,Ajg,AgG,Aja,Af2,Ah6,Aiy,Ajc,Ai2,Ajh,Aji],[965925,222460254900,510424478400,6708259096800,2325172728150,405388571200,12659219200,7413994764400,2836150078000,613236960096,280483214304,14141407208100,-2874031340800,1012692190725,2067346609600,172659019200]⟩,⟨[AhZ,AhV,Ay,As,AA,AhR,Aij,Ai9,AgG,Aja,Af2,Agd,Aiy,Ajn,Ah9,Agp],[13875,3195523500,Ao5,23652120000,5501313600,39058008000,33399872250,8675872000,76908738000,85154970000,7555534272,5282281728,Ao6,73365024000,14546785875,7336502400]⟩,⟨[AhZ,AhV,Ay,An,AgU,Aij,AgF,Af2,Aiy,Ajn,Ah9,AgV,Ajd,Ajs,Ajt,AK],[1,Anb,11230368,18675104,Am7,Ana,13817616,AmO,32209460,AnF,Anc,Am7,9191376,462624,13671440,24986880]⟩,⟨[AhZ,AhV,As,Aii,AhR,Aij,Aju,AgG,Aja,Af2,Ah6,Aiy,Ajo,Ah9,Ajh,Ajv],[177575,40896943100,137899193600,56039600000,455585326400,427458184850,257443200,1363820576400,1314648747600,86661699648,77639213952,6070863527500,1189543472000,186172648775,1473822416000,107488984000]⟩,⟨[AhZ,AhV,An,AgU,Aij,AgF,AgG,Af2,Aiy,Ajn,Ah9,AgV,Ajh,Ajw,BK,Ajt],[5,1151540,216761728,34331360,12035990,107985216,53322144,AnF,238841572,23131200,5242085,34331360,42091776,2313120,131116416,185048608]⟩,⟨[AhZ,AhV,An,AgU,Aij,AgF,AgG,Af2,Aiy,Ajn,Ah9,AgV,Ajh,MU,Ajx,Ajy],[33,7600164,394355200,226586976,79437534,305595488,203887264,30533184,762140500,152665920,34597761,226586976,240796000,96884416,249813984,15266592]⟩,⟨[AhZ,AhV,AO,AgU,Aij,AgF,Af2,Aiy,Ah9,AjD,AgV,AK,AjE,AjF,AjG,AcM],[1,Anb,755355936,Am7,Ana,183660288,AmO,371894804,Anc,50474216,Am7,406040000,19052656,37180064,964003104,374186848]⟩,⟨[AhZ,AhV,AgU,Aij,AgF,Aja,Af2,Aiy,Ajn,Ah9,AgV,Ajh,AK,AjE,LO,AjH],[9,2072772,61796448,21664782,-54661792,69003008,8327232,207856500,41636160,9435753,61796448,5197232,313351472,4163616,16622416,13025632]⟩,⟨[AhZ,AhV,AO,An,AgU,Aij,Ajf,AgF,Af2,Aiy,Ajn,Ah9,AgV,AK,AjE,AjI],[3,Ani,762464,8035680,AnY,Anh,34501504,96784416,AmW,69285500,Aof,Anj,AnY,102718080,1387872,7158624]⟩,⟨[AhZ,AhV,Ay,As,AA,AhR,Aij,Ai9,AgG,Aja,Af2,Agd,Aiy,Ah9,AjL,Agp],[13875,3195523500,Ao5,23652120000,5501313600,39058008000,33399872250,8675872000,76908738000,85154970000,7555534272,5282281728,Ao6,14546785875,73365024000,7336502400]⟩,⟨[AhZ,AhV,An,Ah2,Ah3,Aij,Ajf,AgG,Aja,Af2,Ah6,Aiy,Ah9,AjM,Ajh,Aji],[12525,2884607700,12659219200,6603851200,86000056800,30150154950,6106849600,96779945200,37685134000,8148728928,3440002272,183605343300,13131422925,38132102400,24310308800,2492440000]⟩]
theorem AvR:FQ.allOk 16 AvQ=true:=by decide +kernel
@[reducible] def AvS:List FQ.C:=[⟨[AhZ,Bi,Ay,Ao,Ah1,AA,Ah2,Ah3,AgD,Ah4,Agx,Agy,Af2,Ah6,Air,Qg,Aip,Ais],[2575,6198534850,18774940000,An0,An0,989606400,An1,15591289600,An1,35279400850,3865960800,12598975200,1758862016,623651584,593043100,12721100100,2699673775,13314143200]⟩,⟨[AhZ,Bi,Ay,Ao,Ah1,AA,Ah2,Ah3,AgD,Ah4,Agx,Agy,Af2,Ah6,Air,Qj,Aiu,Ais],[2575,6198534850,18774940000,An0,An0,989606400,An1,15591289600,An1,35279400850,3865960800,12598975200,1758862016,623651584,593043100,12721100100,2699673775,13314143200]⟩,⟨[AhZ,Bi,Ay,As,Agt,Ao,Aid,AA,AhR,Aiv,Ah4,Agx,Af2,Ah6,Air,AcY,Aiw,Aix],[15465,37227317070,104393451360,9635285080,7955112920,24200938160,24200938160,8292285720,78813497120,2005558200,68929811310,52701212360,12383624448,1925335872,3561713220,18550482330,16213768905,22112195550]⟩,⟨[AhZ,Bi,Ay,Ao,Ah1,AA,Ah2,Ah3,AgD,Ah4,Agx,Agy,Af2,Ah6,Air,AcY,Aiw,Ais],[2575,6198534850,18774940000,An0,An0,989606400,An1,15591289600,An1,35279400850,3865960800,12598975200,1758862016,623651584,593043100,12721100100,2699673775,13314143200]⟩,⟨[AhZ,Ay,Ao,Ah1,AiD,AA,Ah2,AgD,Aij,AiE,Agx,Agy,Af2,Ah6,Air,AiB,AiF,Ais],[18315,134217856770,42500632040,42500632040,73282437310,6336406710,10586039010,83868476320,44087831370,7823800,27497115360,46887620640,16938406272,7510848,4218091020,86709437100,19201757355,42621605730]⟩]
theorem AvT:FQ.allOk 17 AvS=true:=by decide +kernel
@[reducible] def AvU:List FQ.C:=[⟨[Agh,Bi,An,AA,Agb,Ax,AfZ,Af0,Af2,Ap,Aq,Ar],[1,AmQ,Aoh,AmL,ApW,Ao7,ApX,Am3,AmL,AmT,AmU,AmV]⟩,⟨[Agh,Bi,An,AA,Agb,Ax,AfZ,Af0,Af2,Ap,Aq,AjU],[1,AmQ,Aoh,AmL,ApW,Ao7,ApX,Am3,AmL,AmT,AmU,AmV]⟩]
theorem AvV:WidePrice73.allOkay73 13 AvU=true:=by decide +kernel
@[reducible] def AvW:List FQ.C:=[⟨[Agh,Bi,Agi,AO,An,Ah0,AA,AfY,AfZ,Aku,Af2,Akv,Aah,WG],[1,AmQ,AmT,2423240027864728664445548491122944,31588328560382378462208014486002688,Am3,AmL,20973234645760357913513283519414016,AmN,AmN,AmL,5849118668406271644489708002634240,AmU,AmV]⟩,⟨[Agh,Bi,Agi,Agj,AO,An,Ao,Ah1,AA,Aku,Af2,AkB,AK,Fo,AkC],[3,Anp,Ane,Anf,27275939381528100431024592044952384,66566912496455929064686914410958784,Am3,Am3,AmR,10892231608013516662526227094020928,AmR,Ang,AqS,Aok,88527346999950543383980852591872192]⟩,⟨[AfT,AA,An,Av,Bn,AB,AQ,Ad,Ak,MD,Aa,Aq,Ar,As],[1,Am8,AsW,AsX,Am6,AmP,AmS,AmS,Anq,AmP,ApC,Am0,Am1,Am2]⟩,⟨[AfT,AA,An,Av,Bn,AB,AQ,Ad,Ak,MD,Aa,Aq,Ar,AmC],[1,Am8,AsW,AsX,Am6,AmP,AmS,AmS,Anq,AmP,ApC,Am0,Am1,Am2]⟩]
theorem AvX:WidePrice73.allOkay73 14 AvW=true:=by decide +kernel
@[reducible] def AvY:List FQ.C:=[⟨[AfT,AA,JA,IN,Az,Ag,Bn,CG,AQ,Ad,Ak,MD,Ed,AfU,CY,B3],[25,698317760825897507586549494040053200,Atu,Atv,88117696382607324974586021680296960,212405812694023169713636408870492160,Atw,245546519118305672540103642099543040,162130465243077423161431226154583040,166832107750456498757344831889920000,92997438842610976694513958411729920,ApF,-113591067312101322104642098859622275,Atx,8106523262153871158071561307729152,235082125368953779795680286766848]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Agk,AA,AfY,AfZ,Af2,AjW,Ago,AjX,AjY],[15,Anr,AnA,AnB,Aqd,Aqe,Aqf,Aqg,Aqh,AoH,Ank,-220777211911187278237305053471386880,AnC,Aqi,Aqj]⟩,⟨[Agh,Bi,Agi,Agj,AO,Av,Ag,Agk,Aii,AfZ,Af2,AjW,Ago,AjX,AjY],[1,AmQ,AmT,AmU,20498492582482225025926451566289664,41051134704254554306720715509636608,62024369350014912220233999029050624,35365328587037733161782923038897664,545817939997343654621158282603136,AmN,AmL,-16537873927403630731224197840102912,AmV,470432830229103579482244432328832,Aqk]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,Agb,AhR,Af0,Af2,AjW,Ago,AjZ,Aj0,AcL],[33,140593812257541134996260223938000002,10140150296477527593336229247434545,12567674231387405037536082968306892,707901705363015015502235780385912576,1116165239214978099770897248223369216,462840657317183238597293147407694336,334501657311091483261612289771567104,649533387347597855939665688281231360,64584842212593594971240422126457856,-322924211062967974856202110632289280,75008833299202276185317628123619056,779171528646600312688884998601436672,32292421106296797485620211063228928,1099603686452281983724687149383360512]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,AA,Agb,AfZ,Af2,AjW,Ago,AjZ,Aj0,Aj5],[455,1938490441732764134039345511872424270,139811163178705304695999524472203575,173281568947917251275118719714534420,11597410715025859782757327880927760640,13985443439973648754802525266964024320,71611362384639718617331548344488960,930482961852365104678861608755392000,6918102458024846585637890538457410560,890487975961517748845890668713282560,-4094383067884390151142795601843968000,1034212701549607141343015781704444560,1878441593762687616741461170513251840,102729447560244846605439193979719168,306708859228194168508840366204677632]⟩,⟨[Agh,Bi,Agi,Agj,AO,Av,Ag,Ao,Ah1,AiD,AfZ,Af2,Akd,Ago,Ake,Akf],[3,Anp,Ane,Anf,60403841867451987768537038133662720,182101741632476777619247241050048512,192622923330012860516155896478389504,Apa,Apa,73346909361272580208079272160504832,Ans,AmR,-38697262982264019101249427868246016,Ang,AmL,102703655821542396104097645854349312]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Agk,AA,AfY,AfZ,Af2,Akq,Agr,AjX,AjY],[15,Anr,AnA,AnB,Aqd,Aqe,Aqf,Aqg,Aqh,AoH,Ank,220777211911187278237305053471386880,AnC,Aqi,Aqj]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Aw,Agk,Eb,AfY,Af2,Akq,Agr,AjX,Akt],[15,Anr,AnA,AnB,AqD,AqE,AqF,AqG,Apb,AqH,Ank,127439685597014206994398962771518080,AnC,AqI,AqJ]⟩,⟨[Agh,Bi,Agi,Agj,Aia,AA,Ah2,AgD,AhD,AfY,AfZ,Aku,Af2,Akv,AjU],[123,524031482050835139531515380132545462,37795105650507148302435036285892395,46843149407898509685361763790962052,354117602209790919844998242169843712,147633022208579272238405663578126592,AqL,AqL,105613383519274532375589975560683264,2871505842479064991955613849871403520,1677723216876651653975074403966322688,1938748520320809355711127645424768256,240725320974212490347350664289524736,652620134758726822554890152103239488,279578378660663029418002068460761936]⟩,⟨[Agh,Bi,Agi,Agj,AO,AA,AgU,Akw,AfY,Akx,Af2,Aky,Akz,AgV,AkA],[1,AmQ,AmT,AmU,Aoj,AmL,AqM,Am3,AnR,77202190920985762543336963091216384,AmL,19075516253475088570977820387924496,AmV,AqM,AqN]⟩,⟨[Agh,Bi,Agi,Agj,AO,An,Ao,Ah1,AA,Agl,Af2,AkB,P8,AkC,Az,AK],[1,AmQ,AmT,AmU,Apc,20373598897483056911141266954649440,Apd,Apd,AmL,AmN,AmL,AmV,AmN,AqO,5446115804006758331263113547010464,33198516631810547013582854559588224]⟩,⟨[Agh,Bi,Agi,Agj,Ao,Ah1,AA,Ah2,AgD,Af2,AkD,AkB,Az,Bq,Ai8,AhA],[93,396218925453070471353096994734363642,28576787199163941399402100606406445,35417991015728141469419870183410332,AqP,AqP,172780762602495726561887064494354112,9231065451177131993426852407481664,942686488785803271009998271174416384,182011828053672858555313916901835776,686086939249616711225851607587009488,211388530206842778340440588348380976,4623010405270328792162579205394030080,933455423334626139016571418766934720,872904250810797550112108824087123520,3580670812374660826271741931334080192]⟩,⟨[Agh,Bi,Agi,Agj,AO,An,AA,AgU,Af2,Akz,AgV,AkC,AkE,AkF,AK],[1,AmQ,AmT,AmU,Apc,Aoj,AmL,AmN,AmL,AmV,AmN,AqO,Am3,Apc,42290496425653247157257718574572352]⟩,⟨[Ags,WG,AO,An,AA,Aa4,AkU,Af2,AkW,Aq,Nz,AK,Fo,Sn,AkZ],[1,AmU,Am3,Aoj,AmL,AmQ,Am5,AmL,Apf,AmT,AmV,AnR,Am5,AoK,Am3]⟩,⟨[Ags,Agt,Ao,Aid,AA,Agb,Aa4,Aie,All,Af2,Sn,OJ,AgA,AgB,Fo,P8],[23,9949913294942597841658372378255104,ArP,ArP,ArQ,981414405320637534435806695814982912,97989626724952912270120762138606062,93589209729301265187431620265994496,-103539123024243863029089992644249600,ArQ,270231050382064590752629404426138890,7067377479363125292325250687605895,8759288100663948965555451765789652,52278883814595525826130468086158736,699412556195918555910643878613276672,687442647863567015762732371804172288]⟩,⟨[Ags,AO,An,AA,AhD,Aa4,All,Af2,Sn,OJ,AgA,AgB,AK,Alm],[1,Am3,3602327014511517739234263906983168,AmL,Am5,AmQ,Am3,AmL,AoK,AmT,AmU,AmV,AnR,Am3]⟩,⟨[Ags,AO,An,AA,AgD,Aa4,Aie,AgF,Af2,Sn,Aq,GC,Gc,Bq,AlK],[3,99162625424480376862630901272129792,225772892849493573895339137629903872,AmR,Am5,Anp,123738187084752252515378448698526976,24575561660271875652747547426397184,AmR,84398651631247828360185886734464658,Ane,Anf,Ang,Apm,140378848041750519467752992063221760]⟩,⟨[Ags,Aah,AO,An,Ao,Aid,AA,Aa4,Af2,Sn,AlN,Ar,Xs,AK,Fo,AlO],[3,Ane,Apu,Aoo,Am3,Am3,AmR,Anp,AmR,35247528310704077054690791881670290,AoP,Anf,Ang,AqS,Aok,99419578607964060046507079685893120]⟩,⟨[Ags,Aah,AO,AA,Aa4,Af2,Sn,AlN,Ar,Xs,AlP,AK,Fo,AU,AlQ],[1,AmT,Aop,AmL,AmQ,AmL,AoK,Apf,AmU,AmV,Am5,AnR,Am5,Aoj,Am3]⟩,⟨[Ags,AO,Ag,At,AA,AgD,Ajf,Aja,Af2,Sr,Yw,Gc,Aq,GC,Amk],[45,AsE,AsF,AsG,Aoa,Apb,AsH,AsI,Aoa,AsJ,Anr,AsK,AsL,AsM,ApB]⟩,⟨[Ags,An,AA,Aa4,AgF,Af2,Sr,Gc,Aq,GC,AK,AgI,Fo,Ajx,Amn],[1,Aoh,AmL,AmQ,AoP,AmL,19941029990325317569146113102689158,AmV,AmT,AmU,47286549276117301358807991351823616,Am5,Am5,AoP,AoP]⟩,⟨[Ags,AO,An,AA,Aa4,Af2,Sr,Gc,Amo,Aq,GC,AK,AgI,Fo,Amq],[1,Am3,Aoj,AmL,AmQ,AmL,AoK,AmV,Apf,AmT,AmU,AnR,Am5,Am5,Am3]⟩,⟨[Ags,AO,Ag,AA,AgD,Ajf,Aja,Af2,Sr,Yw,Gc,Aq,GC,EI,Amz],[45,AsE,AsF,Aoa,Apb,AsH,AsI,Aoa,AsJ,Anr,AsK,AsL,AsM,AsG,ApB]⟩,⟨[Ags,AO,AA,AgD,AgF,AgG,Af2,Sr,Yw,Gc,Aq,GC,Ab,Bq,Amz],[3,281528555633952088487134519367733504,AmR,Am5,-77459144104469445727213141504979712,102034705764741321379960688931376896,AmR,-115410341344975992127121544948349740,AmQ,Ang,Ane,Anf,-284400635974213033004464307026980608,-47049902530733856339793842434837248,165725269252473444672129074730908928]⟩,⟨[AfT,AA,JA,IN,At,Bn,CG,AB,Ae,Ad,Ak,MD,Ed,AfU,Cm,CL],[133,As5,As6,As7,As8,As9,Ata,Atb,Atc,Atd,Ate,Atf,-1068500051535399701449118133639477863,Atg,Ath,Ati]⟩,⟨[AfT,AA,JA,IN,AP,Bn,CG,AB,Ae,Ad,Ak,MD,Ed,AfU,Cx,CL],[1,Am8,Am0,Am1,4735069669583305075044658684143616,Am6,13543732800300438336025605305219584,AnE,2969539359451155804473877504928768,AmS,8151565205363889547389796080313856,AmP,-5844174545678456233725274882065787,Am2,Aob,11875411722795873348452156986320384]⟩,⟨[AfT,AA,JA,IN,Az,Ag,Bn,CG,AQ,Ay,Ad,Ak,MD,Ed,AfU,CY],[1,Am8,Am0,Am1,Anl,8308166807465763764708912125406208,Am6,AoW,6203120059280352390702432702063104,Atl,7143448560756167509885153849130496,3343766153114113020107469877642240,AmP,Any,Am2,AnE]⟩,⟨[AfT,AA,JA,IN,AP,Av,Ag,Bn,CG,Ad,MD,Ed,AfU,Cm,CL],[3,Anm,AmX,AmY,46734362164442768786938272648709120,17156123436997436223569776946525184,64964206282506850995889496029799424,Ano,60080930784479288687525859199902720,Am9,AmM,-27817000234819698330651792503680753,AmZ,AmP,AoX]⟩,⟨[AfT,AA,JA,IN,Az,Bn,CG,AQ,Ay,Ad,Cn,MD,Ed,AfU,Cy,BK],[1,Am8,Am0,Am1,11611370382417832566697479294114816,Am6,1701759657561626160731777787988992,18665370270478998037765800890172416,AoY,14641298117603162412347079789475840,Att,AmP,Any,Am2,AnE,9980049884022820274762647064227328]⟩,⟨[AfT,AA,JA,IN,Az,Ax,Bn,Ae,Ad,Ak,AR,MD,Ed,AfU,Cy,B2],[1,Am8,Am0,Am1,6275849441946823842940100220591104,Anl,Am6,Atj,AmS,2145609326347455592125382132276736,14544725446803177328569674296559104,AmP,Any,Am2,Aob,Aob]⟩,⟨[AfT,AA,JA,IN,Az,Ax,Bn,Ad,Ak,AR,MD,Ed,AfU,Cu,B7,BK],[5,ApE,AoS,AoT,16458629013937799730443706935652160,116448089624748937398558087632046080,AoU,ApK,49245274211423353598591035281384320,13603175535950707458903613894728320,Anl,Atz,AoV,727800560154680858740988047700288,940520517349884128832460271198912,67629249985873309987603646528012160]⟩,⟨[AfT,AA,JA,IN,Ag,Ax,Bn,Ad,Ak,MD,Ed,AfU,Cu,DA,B6,BK],[75,ApL,Aos,Aot,AtA,1610157301791124098298414490853040640,AtB,AtC,AtD,Aou,AtE,Aov,Atl,16300249805552341422346650576564096,7784237855540318272072353059856512,642076152840038634925740739660879360]⟩]
theorem AvZ:WidePrice73.allOkay73 15 AvY=true:=by decide +kernel
@[reducible] def Av0:List FQ.C:=[⟨[AfT,AA,JA,IN,Ag,Ax,Bn,AQ,Ad,Ak,MD,Ed,AfU,Cu,Cd,BK],[365,10195439308058103610763622612984776720,135195925530394599775611718596174065,255359518817134899514455229471934530,881105282003272280916703355453777920,7420009538385591774976042002712040960,3066828379380658316098435145150366720,848189265012919035676876804941068800,2435748773156664881857234545592832000,2467772398766853258191097899838960640,243574877315666488185723454559283200,-1658429582756679302727774643350485215,327918886871897549219838400879119460,AtG,12747490206653191186596542678510848,4134099401699255405326459403826554880]⟩,⟨[AfT,AA,JA,IN,Ag,Ax,Bn,AQ,Ad,Ak,MD,Ed,AfU,Cu,Cb,BK],[195,5446878534442000559175086053512414960,72227960214868347825326808565079295,136424948409154261384434985608293790,379923439598191226557825050272215040,4064522998162515947347378769122100480,1638442558847201018189574940559784960,481955030405501629276529108693917440,1301290440453560690307289688741376000,1363800972679960366821478345070305280,130129044045356069030728968874137600,-886010325034390312416208371105053745,175189542301424718076352022387474780,26822051402718460955574856401536256,3186872551663297796649135669627712,2273239014284008788311953938908008960]⟩,⟨[AfT,AA,JA,IN,Bn,Af,CG,AB,Bd,Ae,MD,Ed,AfU,Cm,Bq,CL],[3057,85390295793790747227683272131217705296,1132312176291551483600123352735627717,2138723421983510651549834620536174954,23784703859817213119228041883189666816,1901034101187368996697756031124500480,64929628197282624044896252627697361920,174037008699625896997227084094196736,13600153423817213778698750695666278400,68312606862459045223600271012691005440,2040023013572582066804812604349941760,-24518922206966845544751755821560088907,2746432978540796734150810935582104628,621995334957652056602528506751915008,1579336261862489461339674237883335680,62238741059692680576575103771193144320]⟩,⟨[AfT,AA,JA,IN,Az,Ag,Bn,Bd,Ak,MD,Ed,AfU,Cu,Bq,AE,B7],[225,AtH,AtI,AtJ,279026957114327207287272953042261760,207386531938643817009816728574264320,1890510644823693482526432623722828800,1000992646502738992544068991339520000,3139260036539798473101984305786465280,150148896975410848881610348700928000,-1022319605808911898941778889736600475,AtK,30158693557727590930721753039334656,3862845680420724602102643447597585920,6326879938990523037731583973302824960,AtL]⟩,⟨[AfT,AA,JA,IN,Ag,Bn,Bd,Ak,MD,Ed,AfU,Cu,Bq,A9,AE,B6],[45,1256971969486615513655789089272095760,16667990818815772575075417361172145,31482680402112521857946535140375490,221140326107640097442297030959370240,378102128964738696505286524744565760,200198529300547798508813798267904000,448188987588048360580063175912775680,30029779395082169776322069740185600,-204463921161782379788355777947320095,40428355915713396479158159012494180,3785950965046626510640179542310464,615363993829222503135236714930564480,247375954354484934735608503241670720,1130628723008171107016066530727176960,AtM]⟩,⟨[AfT,AA,JA,IN,Ag,Bn,Bd,Ak,MD,Ed,AfU,Cu,Bq,A9,AE,B5],[135,3770915908459846540967367267816287280,50003972456447317725226252083516435,94448041206337565573839605421126470,663420978322920292326891092878110720,1134306386894216089515859574233697280,600595587901643395526441394803712000,1344566962764145081740189527738327040,90089338185246509328966209220556800,-613391763485347139365067333841960285,121285067747140189437474477037482540,22586791627634337909441393954713728,1733802594162722925630501591513870080,573693782076037928544012679808277120,3167307394374624153497782485625884160,22457877464988916755041710655564672]⟩,⟨[AfT,AA,JA,IN,Ag,Bn,Bd,Ak,MD,Ed,AfU,Cu,Bq,A9,AE,Cd],[1095,30586317924174310832290867838954330160,405587776591183799326835155788522195,766078556451404698543365688415803590,5979958001018946817897006704159733760,9200485138141974948295305435451100160,4871497546313329763714469091185664000,10606493665109324550714314471803345920,730724631946999464557170363677849600,-4975288748270037908183323930051455645,983756660615692647659515202637358380,95867786393632731218084653972148736,14337550655003061601564578261402736640,5514179312996882784911368422463782400,26239352536849458321271921977212641280,AtL]⟩,⟨[AfT,AA,JA,IN,Ag,Bn,Bd,Ak,MD,Ed,AfU,Cu,Bq,A9,AE,Cb],[585,16340635603326001677525258160537244880,216683880644605043475980425695237885,409274845227462784153304956824881370,2874824239399321266749861402471813120,4915327676541603054568724821679354880,2602580880907121380614579377482752000,5826456838644628687540821286866083840,390387132136068207092186906622412800,-2658030975103170937248625113315161235,525568626904274154229056067162424340,60446301278100603015843189377818368,7887442532454947956982868740819514880,3047453325620887275900097712224984320,14473594624456335223658447792897653760,AtM]⟩,⟨[AfT,AA,JA,IN,Ax,Bn,CG,Al,Ad,Ak,MD,Ed,AfU,Cw,B7,BK],[1,Am8,Am0,Am1,27611863593670329312379710236425216,Am6,690212934475332038775386884129792,114857292583890858067833178675200,6615855663726314521259876686259200,9287104743963625093450928270013440,AmP,Any,Am2,207497986492235277278317147100160,126166229008677720236372516679680,15096308410067914573070538579678208]⟩,⟨[AfT,AA,JA,IN,Ag,Ax,Bn,AQ,Ad,Ak,MD,Ed,AfU,Cw,Cd,BK],[275,7681495369084872583452044434440585200,101859943892763054625460883873829775,192394158012909855798562159191183550,639023159088539884540923091802941440,6018619833281757185414345414836712960,2310624121451180923087862095661235200,943131963157376088755296372109058560,1835153185255021486330793150789120000,1871692217541578234794192245415265280,183515318525502148633079315078912000,-1249501740433114543151063087455845025,247062175040470756261522082854131100,AtG,7742526974139496223876197721813248,3480875898219566637084820893472885760]⟩,⟨[AfT,AA,JA,IN,Ag,Ax,Bn,AQ,Ad,Ak,MD,Ed,AfU,Cw,Cb,BK],[75,ApL,Aos,Aot,AtA,1681914072805299326283265237592218240,AtB,273054795126387902845736687733452160,AtC,AtD,Aou,AtE,Aov,13411025701359230477787428200768128,967815871767437027984524715226656,977484433965843614564500962662835200]⟩,⟨[AfT,AA,JA,IN,An,Ag,Bn,Ad,MD,Ed,AfU,Cm,Cw,Bq,A9,AE],[1,Am8,Am0,Am1,20149173886619507372399239843900672,AoY,Am6,AmS,AmP,-4404912769279713428761253812803451,Am2,27745984640867891084886028316288,292045238539611160887360621305408,Aty,15091378657248237660833823180727360,40053953856319525791683906133268480]⟩,⟨[AfT,AA,JA,IN,At,Bn,CG,AB,Ae,Ad,Ak,MD,Gq,W9,Cm,CL],[133,As5,As6,As7,As8,As9,Ata,Atb,Atc,Atd,Ate,Atf,1068500051535399701449118133639477863,Atg,Ath,Ati]⟩,⟨[AfT,AA,JA,IN,AP,An,Ag,Bn,CG,AQ,Ad,Cn,MD,Gq,W9,Cy],[1,Am8,Am0,Am1,8348729385627807982827814834339840,5955977731146984649343925963530752,AoY,Am6,11681809541584446435494424852216320,AmS,AmS,Att,AmP,4543642692484052884185683954384891,Am2,AnE]⟩,⟨[AfT,AA,JA,IN,AP,Bn,Af,AB,AaR,Ae,Ad,Am,MD,YD,K9,AmC],[18075,504883741077123897985075284190958463600,6694976312224335317655292640070811575,12645543294848529612941858281384155150,286966380348134755244703275774014182400,84094720131129022937290074698986649600,67776301669707686825666679406747264000,10948425495957733908306171009368908800,371178631466756983949953445424102400,12484348887762392893160148504649011200,122846685692380590505260034128956774400,163898125896481774486530065465168665600,11705629904149918155564076038034077696,356331486208086704591955307607138304,49334361279447485614090240868123949575,16238722959478214252461860536685162300]⟩,⟨[AfT,AA,JA,IN,AP,Bn,Af,AB,Ol,Ai,Ae,Am,MD,YD,Jj,AmD],[75,ApL,Aos,Aot,1429456714628556380734216015828838400,379743953362921836582112629076633600,250426261578309324260031578830976000,Aou,64658845892306256161040525122828800,871674954718126480221987941093862400,322814716609110584589947712003609600,1251418908081048316804100570170496000,47463278489444699380761828562062848,2586353835692250246441621004913152,280162224305941862354534951526634875,Aov]⟩,⟨[AmE,AA,DN,AP,An,Bn,AB,Fb,Ex,MD,Ef,Ar,EP,AK,AN,TZ],[1,ApR,Am1,Anq,19059422861714085076456213544384512,Am6,AmP,ApS,Ann,AmP,1297262078308170333561528471723269,Am0,Am2,Aub,Ann,Anq]⟩,⟨[AmE,AA,Av,Ao,Af,AB,AQ,AM,Fb,Ac,MD,Jn,Je,AmG,AL,AI],[1,ApR,10785605617323167056910893034004480,1614780930582624159172673714470912,Anq,AmP,AuB,Ann,ApS,ApC,AmP,Am0,Am1,Am2,33380669546301265841390112857671680,AoY]⟩,⟨[AmE,AA,AP,Ag,Bn,Af,AB,AQ,Fb,Ac,MD,Jn,Je,AmG,AN,AU],[3,AnV,ApT,ApV,Aow,Anq,AmM,Ao2,AnK,Ao3,AmM,AmX,AmY,AmZ,Ant,AuC]⟩,⟨[AmE,AA,AP,An,Bn,AB,Al,Fb,Ac,MD,Jn,Je,AmG,AK,BT],[1,ApR,Anq,5712854241677565175868626993190912,Am6,AmP,Ann,ApS,5189048313232681334246113886893076,AmP,Am0,Am1,Am2,Aub,Anq]⟩,⟨[AmE,AA,DN,AP,Av,Ao,Af,AB,Aj,MD,Em,Ef,Ar,EP,AN,N2],[3,Anm,AmY,2589458995133285023518986476564480,21998980871436361076656733195755520,2254883796614587453999034666848256,27461692394263833887684802983152640,AmM,52333925793394382751850619489740800,AmM,AnK,10109844584707148216726039541816847,AmX,AmZ,Ant,67501398254373393589447562636733440]⟩,⟨[AmE,AA,AP,An,Ag,Bn,Af,AB,Fb,MD,Eh,Ar,DW,Gd,AN,XQ],[3,AnV,ApT,AuC,ApV,Aow,Anq,AmM,AnK,AmM,Ao1,AmX,AmY,AmZ,Ant,Ao2]⟩,⟨[AmE,AA,DV,AP,An,Bn,Af,AB,Fb,MD,Ei,As,EQ,AN,Ew,AK],[3,AnV,AmX,AoX,37144167658877509288566114326675456,Aow,Anq,AmM,AnK,AmM,Ao1,AmY,AmZ,Ant,Ao2,ApV]⟩]
theorem Av1:WidePrice73.allOkay73 15 Av0=true:=by decide +kernel
@[reducible] def Av2:List FQ.C:=[⟨[AfT,AA,JA,IN,Az,Av,Ag,Bn,CG,Om,Ak,MD,Ed,AfU,D6,B4],[1,Am8,Am0,Am1,Atk,ApI,Aoc,Am6,Anl,AmS,ApH,AmP,Any,Am2,AmS,AnE]⟩,⟨[AfT,AA,JA,IN,Ag,Ax,Bn,CG,AQ,Om,Ak,AR,MD,Ed,AfU,D6,Ca],[3,Anm,AmX,AmY,Aoq,Atp,Ano,Anl,Atq,Am9,Atr,35292570952886707047841781295181312,AmM,Aor,AmZ,Am9,Ats]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,AA,Agb,Agl,AfY,Agm,Af2,Agd,Agn,Ago,Agp],[425,ApZ,Ap0,Ap1,Ap2,Ap3,Ap4,Ap5,Ap6,Ap7,Ap8,Ap9,Aqa,-3655313198880355830060618592674176000,Aqb,Aqc]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,AA,Agb,Agl,AfY,Agm,Af2,Agd,Agq,Agr,Agp],[425,ApZ,Ap0,Ap1,Ap2,Ap3,Ap4,Ap5,Ap6,Ap7,Ap8,Ap9,Aqa,3655313198880355830060618592674176000,Aqb,Aqc]⟩,⟨[AfT,AA,JA,IN,Az,Av,At,Bn,CG,Om,Ae,Cn,MD,YE,Ed,AfU,Vh],[5,ApE,AoS,AoT,179993673474945255179739337996055040,133715576939712445535478305434467840,ApF,AoU,ApG,ApF,280128558115744069658949103329226240,ApG,ApD,3069710782608399577135144906774528,-39401424237465914296662902960916455,AoV,Anl]⟩,⟨[AfT,AA,JA,IN,Ag,Ax,Bn,CG,AQ,Om,Ak,AR,MD,Ed,AfU,D6,Cc],[3,Anm,AmX,AmY,Aoq,Atp,Ano,AmS,Atq,Am9,Atr,28619286642868447097547988019584512,AmM,Aor,AmZ,Am9,Aob]⟩,⟨[AfT,AA,JA,IN,Az,At,Bn,CG,AB,Om,Ae,Cn,MD,YE,Gq,W9,Vh],[125,3491588804129487537932747470200266000,46299974496710479375209492669922625,87451890005868116272073708723265250,948021824412519544957340961798324000,AtN,1050283691568718601403573679846016000,2292824914329418007413512016460816000,41786117793660139229836970448271200,AtN,3660324529400790603086769947368960000,1874963736392816615115142311978104000,28402065562721532349809017908697824,55013988312506717028863398036262176,567174428000046465118202869540199375,112300988654759434664328219479150500,41629936081568110148835445496688800]⟩,⟨[Agh,Bi,Agi,Agj,Av,Ag,AA,AgU,AfY,AhN,AgN,Af2,Af3,Agn,Ago,AjV],[25,AnN,AnO,AnP,14414912572858235232154449172921164800,15114562611505006750228792937396652800,AoG,Anz,ApY,Anz,4005951543885880970533641945654451200,An2,AmN,-760231039343389734685482476753561600,AnQ,Anz]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Ag,Agk,Agl,Af0,Af2,Agn,Ago,P8,Aj1,Qr],[1,AmQ,AmT,AmU,Aql,107493529891409099029000077704423424,Aqm,AnG,AmN,AoI,AmL,Aqn,AmV,AmN,Aoi,Aqo]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Ag,AgU,Af0,Af2,AjW,Ago,AgV,Aj2,Aj3,FK],[1,AmQ,AmT,AmU,Aql,97707947737985827063660619806475264,34850894649734470942700258465618688,AmN,AoI,AmL,Aqn,AmV,AmN,Aoi,AnG,10838077266889045456740383274246144]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Agk,Aii,Ah3,AfY,Af0,Af2,AjW,Ago,D6,Aj4],[1,AmQ,AmT,AmU,64659951768613727289552115261108992,81598705633899151468284004068112384,11290387925498485907573866375891968,AmL,AmN,69626679743448809567088823796586240,31677251054973144601063881430541312,AmL,-3914232861369308786135783159179264,AmV,AmN,13247504356183140300641757955481600]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Ag,Aw,Agk,Agl,Agm,Af2,Agd,Agn,Ago,Aj6],[25,AnN,AnO,AnP,258170382665586963875720198603315200,667666849682756436131252467639692800,1952228755170155118654567032378604800,Ao8,102398173584466148553114780943321600,Anz,836316835091211545953574123289433600,An2,AmN,Aqp,AnQ,Aqq]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,AA,Agb,Agl,Af0,Af2,Agd,Agn,Ago,AjZ,Aj7],[475,2023698812797940579491624435471212150,145956708812934109298021481591860875,180898341209364163419079982119568900,18524992610199622014619959570230790400,12353754389330083188639090247245376000,74370385313897385186080713957318400,Ao9,7222194873762202479512083529158835200,2940841797030476476661508579904268800,640742509624722737526765159138721792,288887794950488099180483341166353408,-4276299596306567257605838931738784000,1079672600518820642061390101779365200,4751443995896185841784265479709760000,71271659938442787626763982195646400]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Ag,Agk,Agl,Af0,Af2,Agd,Agn,Ago,Aj8,Aj9],[75,An3,An4,An5,2326032799764472782660190810208102400,6533724509863120194235762636542976000,3347735760236830718102978727267513600,515591485507807935551996029304857600,Ao9,3926265130552581966479128174530329600,Aqr,Ans,-733918661506745397400459342346112000,An6,40642789750833920462776437278423040,2729089699986718273105791413015680]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Agk,Agb,Agl,AfY,AfZ,Af2,Agd,Agn,Ago,Aka,Akb],[15,Anr,AnA,AnB,378648918052725551349523150002990080,326558092703154717975978272203361280,258759895682148228384501120887992320,87587135979577568211005044464076800,489772791645560505124709341719363840,140482175823439352194639698561991680,25853261021086713167578171915281408,3503485439183102728440201778563072,-137300973617941369441400424035530240,AnC,1896551736681542007738288886738432,11833545625112594936401753516814592]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Agk,Agl,AfY,Agm,Af2,Agd,Agn,Ago,AjZ,Akc],[25,AnN,AnO,AnP,838569213903397850011088635606598400,396714918010530299712742885783539200,373350105256692284971624362799475200,Anz,1681276823497928982236057450522451200,565364903418985409535064541433280000,An2,AmN,Aqp,AnQ,Ao8,Aqq]⟩,⟨[Agh,Bi,Agi,Agj,Ag,As,Agt,Agk,Ah3,Af0,Af2,Ah6,AjW,Ago,Akg,Akh],[175,Aqs,Aqt,Aqu,7051007580044735896194274460493523200,56011854890623393068944145724518400,7538510976824007513891385027430400,7483202739529143527474689619851801600,Aqv,1866552040634107528887248829625164800,Aqw,Aqx,-1704938365872248586420513747113497600,Aqy,81638771539849250578162004885519360,89608916145058008815278508328573440]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,Agb,Agl,AfZ,Af2,Agd,Agn,Ago,Aki,Akj,Akk],[65,276927205961823447719906501696060610,19973023311243614956571360638886225,24754509849702464467874102816362060,2463330021817165564694048106557482240,2002618052168674281388857693930800640,549498152876161194197830243436883200,550034884921371150157842338897785600,438265466225035504933284880881844480,105211172597647689543099259117414656,22001395396854846006313693555911424,-636062839972512677747064763366630400,147744671649943877334716540243492080,15475237363467897988554324558163456,14164429837670437222149510574636416,33966616796112932564002641203863168]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,Agb,Agl,AfZ,Af0,Af2,Agd,Agn,Ago,Aki,Akl],[275,1171615102146176124968835199483333350,84501252470646063277801910395287875,104730618594895041979467358069224100,10807193797854888504910003315288659200,8073105276574199371405052765807232000,2103900162986003472547983448058854400,3304699630980159512714531669785753600,876571085408484028055621952358835200,784922495844764473367606496060851200,406019033199073577585088917595718656,132187985239206380508581266791430144,-2691035092191399790468350921935744000,625073610826685634877646901030158800,An7,122319776917790899566743223724352000]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,Agb,Agl,AhR,Af0,Af2,Agd,Agn,Ago,Aki,Akm],[4175,Aqz,AqA,AqB,176102438144058984295511577505340268800,118729989670753981859759156974106470400,41339084362826837336571119802111795200,60546875615346847262247801533023001600,1954944113217463722659990183932928000,18232227979559565981610982311062553600,5749086073494558200568535283465793536,2421875024613873890489912061320920064,-40854805490542160455292236723933568000,AqC,1220979662234205606821422849648424960,477416814470001739784633470457488640]⟩,⟨[Agh,Bi,Agi,Agj,Ag,Agk,Agb,Agl,AhR,Af0,Af2,Agd,Agn,Ago,Aki,Akn],[895,3813074605166645933989481831045757630,275013167131739005940482581104664175,340850558699749318442266492625292980,37019452581155635882601486863796793600,26241321383273730723113393158798074880,9502278961859168660844335247293890560,13459785460241780983666405496521446400,98900096003263511469153891578204160,4434481769644986720132010331139025920,1213227787053094442449106743871862784,538391418409671239346656219860857856,-8758096027313828408978814818663603200,2034330478872304157147250823352698640,302909425367380753156321317317373952,47741681447000173978463347045748864]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,Aw,Agk,Agl,AfY,Af2,Agn,Ago,Aka,P8,Ako],[15,Anr,AnA,AnB,AqD,AqE,AqF,AqG,AoH,AqH,Ank,-127439685597014206994398962771518080,AnC,AqI,AoH,AqJ]⟩,⟨[Agh,Bi,Agi,Agj,As,Agk,AA,AhD,Aiv,AfY,AfZ,Agm,Af2,Ah6,AjW,AjU],[16725,71255500303253802509468249859486364650,5139212536623837848440861641313417125,6369525803634980280387605686210083900,29872467114050536130923087268996848000,178248662275992329962735014439812342400,24745590599807450679082672796663260800,37668701915216250001871617505318604800,2662393901131131348325937957324444800,356497324551984659925470028879624684800,251437295109542529341313707465353721600,148376195161941793831811927170815494400,30176874158114958629667586229605128192,2555898145085886094392900439031467008,-26623939011311313483259379573244448000,38015840513004789975740525162652385200]⟩,⟨[Agh,Bi,Agi,Agj,Av,Ag,Agk,AA,Agl,AfY,Agm,Af2,Agd,Agq,Agr,Akp],[25,AnN,AnO,AnP,16417888344801175717421270145748390400,17117538383447947235495613910223878400,2002975771942940485266820972827225600,AoG,Anz,ApY,2383091291614635352609562211204006400,An2,AmN,760231039343389734685482476753561600,AnQ,Anz]⟩,⟨[Agh,Bi,Agi,Agj,Av,Ag,Agk,AA,Agl,Af0,AgN,Af2,Agd,Agq,Agr,Aj8],[25,AnN,AnO,AnP,798242591310559221419756600591239680,722923003280856141373758945614913280,AqK,10916358799946873092423165652062720,Anz,869998506594398314956026729046009600,475144399589618584178426547970976000,An2,AmN,AqK,AnQ,19005775983584743367137061918839040]⟩,⟨[Agh,Bi,Agi,Agj,Ay,As,Agk,Agl,AfY,AfZ,Af2,Agd,Agq,Agr,Aka,Akb],[75,An3,An4,An5,1030711604656466995465945347054976000,862532985607160761281670402959974400,2495323449122934351161561763976780800,869202172701468221695860423800371200,3311396943834963286905217111556793600,271144386313616380332363291329971200,112015645393290350612257451517207552,34768086908058728867834416952014848,686504868089706847207002120177651200,An6,9482758683407710038691444433692160,59167728125562974682008767584072960]⟩,⟨[Agh,Bi,Agi,Agj,Av,Ag,AA,AgU,Af0,Af2,Af3,Akq,Agr,Akr,Aks],[175,Aqs,Aqt,Aqu,9426864887858032710099982711744163840,6428876893784094512050181077460803840,38402959632458624912688035726760960,Aqv,5994960666242864487856501793727872000,Aqw,Aqx,1520462078686779469370964953507123200,Aqy,2280693118030169204056447430260684800,AoJ]⟩,⟨[Agh,Bi,Agi,Agj,Ay,Av,As,Agk,Agl,AfY,Af2,Agd,Agq,Agr,Aka,Aki],[75,An3,An4,An5,1565706996922705851695863067342817280,303296158036331125685560274013918720,406427897508339204627764372784230400,2867566554781994440055778479978058240,Ao9,4156981874498527173255503968230654720,Aqr,Ans,607614563922289547630990430065553920,An6,25260819516891169953893782456111616,35500636875337784809205260550443776]⟩,⟨[Agh,Bi,Agi,Agj,An,AA,Ah2,Ah3,AgD,AkG,Af2,AkD,AkB,D6,AkH,AhA],[1,AmQ,AmT,AmU,16422112058319896754992880575719424,1738567532006284195686228790614272,AqQ,AqR,AqQ,10814440670897734252829135943170048,AmL,7377278916662545281998404382656016,AmV,AqR,29535045979022108597892647914241024,38382546561814511074286818756632832]⟩,⟨[Agh,Bi,Agi,Agj,AO,Ao,Ah1,AkJ,AfY,Aku,Af2,Agd,AkD,AkB,AkK,BD,AkL],[25,AnN,AnO,AnP,684823543043889716144126959608408320,AqT,AqT,2203722781305002762201154981404226560,35564289632850516514098631583092480,93922227964699579653840670247700480,Aol,7828465722738617572271566318358528,184431972916563632049960109566400400,AnQ,1932770849632776625782645399548072960,244639553835581799133486447448704000,AoG]⟩,⟨[Ags,Bi,Aah,WG,AO,Ag,AkM,AA,Ahp,Wk,Aju,Af2,Ah6,AkN,AkO,Aic],[4175,Aqz,AqA,AqB,161159573547557779309215910452914201600,82648142313995119158368449208274080000,58776551637483569269487884261466598400,6942183015094838308421069973466854400,131873695902400460823025083103124224000,137925986127896329856848141712990416200,409592694337864594212459123773286400,7777752111544082080614486585964358656,393208986564350010443960758822354944,1108457056168928100286740511994102000,AqC,102383021910074210039728026191447603200]⟩,⟨[Ags,Bi,Aah,WG,AO,Ag,At,Ao,AkP,AA,AkQ,AgD,Wk,Af2,AkR,AkS,AkT],[177,AnH,Anu,Anv,AnS,AnI,An8,AnJ,AnJ,AnT,AnU,AnD,Aom,Anw,425915097568788583502129920509960720,Anx,Ape]⟩]
theorem Av3:WidePrice73.allOkay73 16 Av2=true:=by decide +kernel
@[reducible] def Av4:List FQ.C:=[⟨[Ags,Aah,WG,AO,Ag,At,Ao,AkP,AA,AkQ,Ahp,Aa4,Ah5,AkU,Af2,AkV,Nz],[177,Anu,Anv,2938631496474179636637403990962144166,57202095109320835116943924144627456,AqU,AqV,AqV,238798175736462475642260547426006016,AqU,5382435758551199321573215935415216128,AnH,AqW,3786150967538338996517160980449146970,Anw,AqX,Anx]⟩,⟨[Ags,Bi,WG,AO,An,AkM,AA,Ah3,Aie,AkU,Af2,Ah6,AkW,Aq,Nz,Aic],[25,AnN,AnP,1689478185866666579098430086715090500,1729934839814308464114538117190874300,204796347168932297106229561886643200,AoG,Anz,1284561905487398682523314564738912000,560111106133054135216596516664026300,An2,AmN,51199086792233074276557390471660800,AnO,AnQ,200119933210335599468885960089535300]⟩,⟨[Ags,WG,At,Ao,AA,Aa4,AkX,AkU,Af2,AkY,Aq,Nz,AkT,AK,Fo,Sn,Aio],[1,AmU,AqY,AqZ,AmL,AmQ,AqZ,30098203313431104490005090801326784,AmL,-1101741300920782709884699876637136,AmT,AmV,AqY,17370907631248840174279019612430848,Am5,2935245696201764005819331614126342,21412749497806684402865580995111360]⟩,⟨[Ags,WG,AO,Ag,At,Ao,AkP,AA,AkQ,AgD,Af2,AkY,Aq,Nz,AkT,Sr,Yw],[177,Anv,AnS,AnI,An8,AnJ,AnJ,AnT,AnU,AnD,Anw,Apg,Anu,Anx,Ape,Are,Arf]⟩,⟨[Ags,WG,AO,Ag,At,Ao,AA,AkQ,AgD,AkX,Af2,AkY,Aq,Nz,AkT,Ak1,ZF],[1131,Aph,Arg,Arh,9708363644178776528706750601097277440,AoM,Ari,Arj,Api,AoM,Apj,Ark,Apk,Apl,Arl,Arm,Arn]⟩,⟨[Ags,Bi,WG,AO,Ag,Ao,AA,AgD,Wk,AkX,Af2,AkY,Aq,Nz,AkT,EI,Ak2],[3,Anp,Anf,144754107976848304768756805796030720,10851740660005465567708879883575040,Aro,AmR,Am5,128592985558469278717311412355621032,Aro,AmR,14110805803093348368458696101868992,Ane,Ang,88310884764474911294922021388554752,Arp,57172433201556357690668753362944128]⟩,⟨[Ags,WG,AO,Ag,Ao,Aid,AA,Agu,Agw,Aa4,Af2,AkW,Aq,Nz,A6,Sn,Ak4],[177,Anv,Arr,Ars,AoN,AoN,Art,Aru,AnD,AnH,Anw,AqX,Anu,Anx,Arv,AqW,Arw]⟩,⟨[Ags,WG,AO,Ag,Ao,Aid,AA,Agu,Agw,Af2,AkW,Aq,Nz,Ak3,A6,Sr,Yw],[177,Anv,AnS,AnI,AnJ,AnJ,AnT,AnU,AnD,Anw,Apg,Anu,Anx,Ape,-1754550335462570798429096924483604480,Are,Arf]⟩,⟨[Ags,WG,AO,Ag,Ao,AA,Agu,Agw,Aik,Af2,AkW,Aq,Nz,Ak3,A6,Ak1,ZF],[1131,Aph,Arg,Arh,AoM,Ari,Arj,Api,AoM,Apj,Ark,Apk,Apl,Arl,-9708363644178776528706750601097277440,Arm,Arn]⟩,⟨[Ags,Aah,WG,AO,Ag,AA,Agu,Ahp,Agw,Aa4,Ah5,AkU,Aif,Af2,Ak7,Nz],[29,8911041169631766672931837823503085,11044319779098022608743830487299996,743244279421456604625737819467604526,718193411195065309572218915056085760,1771573255847512358802009311559680,Apm,716913595936309697114659133544512512,Apm,123552138044505845905804439218242426,340726107003472744862010988189479470,321202685698829487212481298858493394,897381401524051045125228449746981888,56756376489854977398968855808099328,109969606468014930080333692993079296,65916853505359576041642764108634928]⟩,⟨[Ags,AO,Ag,Ao,Aid,AA,Agu,Agw,Aa4,All,Af2,Sn,AgA,AgB,A6,ZM,Als],[177,Arr,Ars,AoN,AoN,Art,Aru,AnD,AnH,966638758637360442341403532104955904,Anw,1862051854879840863315179438982678690,Anv,Anx,Arv,Anu,Arw]⟩,⟨[Ags,AO,An,Ag,Aw,At,AA,Eb,Aa4,Agx,Aq,GC,Af2,Yn,Alt,Alu],[1,Aop,23850480034043439360522021054002816,16214724920239024405467368582311168,2833260223179019536586146512017280,18183959587685400287349728029968256,AmL,Am5,AmQ,8791937824814230723866303501811328,AmT,AmU,AmL,24618743071802774889802525432713082,AmV,Apd]⟩,⟨[Ags,Bi,AO,Ag,At,Alw,AA,AgD,Wk,AiK,AgF,Af2,Alx,Aq,GC,Nz],[9,App,347409859144435931445016333910473728,371214561254256757546135346095580928,102057085572976777554963733012689664,ArV,AoO,Aok,242483268676925459816845369181768696,410307183273481549010553140387403008,-193284810294183545717221630223117056,AoO,ArV,Apq,Apr,Aps]⟩,⟨[Ags,Bi,WG,Av,Ag,Ao,Aid,AA,Agw,Wk,AiK,AlA,Af2,AkW,Aq,Nz,AlB],[3,Anp,Anf,371985420804707807097763881336870912,154147428658487841902797747768669440,Apt,Apt,AmR,Am5,12789699176990634902305967718796456,201197331189221698242591590203506688,-30409241573735589387419299070142464,AmR,42697022403871527213793072783341056,Ane,Ang,Apu]⟩,⟨[Ags,Bi,AO,An,At,Ao,AA,AgE,AgF,Af2,AlF,Aq,GC,Gc,AlG,AK,Fo],[3,Anp,40211043200410987799270936089791376,37248100904058457927942205415188336,7817740770069556073261694331697096,32393302430341431726009241758094280,AmR,16196651215170715863004620879047140,-24014391985240271936266315210744236,AmR,8098325607585357931502310439523570,Ane,Anf,Ang,59395591965896940152729887667986060,89360823797804978450779264252480880,Aok]⟩,⟨[Ags,Bi,AO,Ag,Ao,Aid,AA,Agu,Agw,Wk,AlA,Af2,AlH,Aq,GC,Gc,BD],[177,AnH,AnS,AnI,AnJ,AnJ,AnT,AnU,AnD,Aom,-3519453082721927725646350620880616448,Anw,Apg,Anu,Anv,Anx,An8]⟩,⟨[Ags,Bi,Aah,Av,At,Ao,AA,AgD,Wk,AgE,AgF,Af2,AlL,Ar,Xs,AI,AlM],[3,Anp,Ane,339474958441162322744643329848771328,176621769528949822589844042777109504,231606572762957287630010889273649152,AmR,Am5,597639810997847567712004942546664616,Apu,-322834297484164055792268786484076544,AmR,Arp,Anf,Ang,361178439761173253880061089615921408,438637583865642699607274231120901120]⟩,⟨[Ags,Bi,Aah,AO,Ao,Aid,AA,Agu,Agw,Wk,AlA,Af2,AlN,Ar,Xs,AK,BD],[129,549593993370388073167199057212181826,39638769340775789683041623421789585,4961733917463890674345925225690012928,ArW,ArW,234660622618629407006449120073618688,17807396939691009699308893693443840,ArX,3064812545440282111880862203668080696,-2565025128085472749199882655896042496,252468019558320416705758013767062528,603629046579527233711337865871853568,49128181086332583328550142512472396,293216348351427079633514364483238128,AnI,1275235137354533415240161689573360384]⟩,⟨[Ags,Aah,AO,An,Ag,AA,Agl,Aa4,AlA,Af2,Sn,Ar,Xs,A6,P8,AlR],[1,AmT,Aop,Apt,AnR,AmL,AmN,AmQ,Am3,AmL,28132883877082609453395295578154886,AmU,AmV,Am3,AmN,AqN]⟩,⟨[Ags,WG,AO,Av,Ag,At,AkQ,AgD,Aa4,Ajf,AgF,Af2,Sn,AlS,Aq,Xs],[3,Anf,66964298108953050127164022091622400,85141852145594176185888022691231744,208880039230346428701266471389758720,9333271494813831514505974796302336,AmR,Am5,Anp,Aqk,95031753164919433803191644291623936,AmR,53440478718656422626523089239185042,-11742698584107926358407349477537792,Ane,Ang]⟩,⟨[Ags,Bi,Aah,WG,AO,Ag,At,AgD,AgF,AgG,Af2,AlV,Nz,Ajd,Ajs,AlW],[15,Anr,AnA,AnB,2507851494508712180145579969125754224,208792704558319874048644371029606656,842419624075469200957701768119070904,AoJ,-120071959926201359681331576053721180,102474557716360347132061968115757056,Ank,An7,AnC,727610139716596708733374818946839644,Ar4,1201224922884722252337177926994791700]⟩,⟨[Ags,Aah,WG,AO,Av,At,AgD,Aa4,Aie,Ajf,Aja,Af2,Sn,AlV,Nz,Ame],[15,AnA,AnB,Asg,Ash,Asi,AoJ,Anr,Asj,Ask,Asl,Ank,Asm,Asn,AnC,Ank]⟩,⟨[Ags,Aah,WG,Av,Ag,At,AgD,Aa4,AgF,Af2,Sn,Nz,Amh,Ajd,Ajx,Ajs],[9,Apq,Apr,297792019878184673100656916401802240,467268016790019525814511322247692032,86446539921208827918987070942980096,Aok,App,168201808621223634658636639766725632,AoO,Ase,Aps,Aoa,Apz,201738564342421904832280940249691136,Asf]⟩,⟨[Ags,Aah,WG,AO,An,Ag,Eb,AgD,Aa4,Ajf,Aja,Af2,Sn,Nz,Amh,Ajw],[15,AnA,AnB,704171413698136919457685194764891648,325037721025242930933796928563577856,1029444740483873221514282574899436288,351559021372241399931619783405069824,34859867411264146959889900882355712,Anr,60547866570871075479993923117192704,Asb,Ank,736910336957599167468909425297436890,AnC,An7,Ar4]⟩,⟨[Ags,Aah,WG,AO,Av,At,AgD,Aa4,Aie,Ajf,Aja,Af2,Sn,Nz,Amh,Ame],[15,AnA,AnB,Asg,Ash,Asi,AoJ,Anr,Asj,Ask,Asl,Ank,Asm,AnC,Asn,Ank]⟩,⟨[Ags,Aah,WG,AO,At,Ao,AA,AkQ,AgD,AgE,AgF,AgG,Aja,Af2,Sp,S3,Gc],[447,137352944925013782855190741624340655,170234860043338486417534214752520628,14652023456848804277008685322848750592,310012272061883363730133970889521152,1072067712802793796943863768304196608,740822580415691289083364565038540928,134008464100349224617982971038024576,4530976994486602818725475561451227136,536033856401396898471931884152098304,-5243014658849533856309558445454822016,4073213612505624507725915329868031552,966311946744883764168605536423994176,874831044516040513701347536076565504,-1368899812424625174795766754844794118,-1904407093306693555858433942432909118,1016028741961921741055666053674476304]⟩,⟨[Ags,Aah,WG,AO,Ao,Aid,AA,Agw,Ami,AlA,AgG,Af2,Sr,Yw,Gc,Amj],[3,Ane,Anf,92278335116111715645108523419405952,47312555129460093210506498987081888,262652598726236870712656552244640,AmR,Am5,ArS,-53934192839102517557316220287561088,7146942907094898088235034404968480,AmR,-68360438814242135787327702513512492,AmQ,Ang,11893801932046582520304788884831632]⟩,⟨[Ags,An,At,Ao,AkP,AA,Aa4,Ajf,Af2,Gc,AgH,Aq,GC,AK,AgI,Fo,Amm],[6,102046995742882775872390095187453989,52871292466056115582036187822505435,AsN,AsN,AsO,25562511319552933635683677079636364,17623764155352038527345395940835145,AsO,13637969690764050215512296022476192,Am3,1843663690268641380606587135897190,2285031678434073643188378721510344,242760026222917348731602035733613056,213982808607605249102665493332814007,182455449442413536324515794420854784,120886236323789360173723709606038637]⟩,⟨[Ags,AO,Ao,Aid,AA,Ah3,Af2,Sr,Yw,Gc,Amo,Aq,GC,AgI,D6,Ajh,Amp],[5,26509348499539912134584797755842048,AsP,AsP,AnG,AoR,AnG,65846578106604832212174563436016140,7100697588764703787689910299898990,Ar7,-6948528604239582013491422456164672,Ar5,Ar6,220799591719422734412308097552699648,AoR,18101154305499413396183495860166912,165300882118447903004388894228633344]⟩,⟨[Ags,AO,Ao,Aid,AA,Agu,Ahp,AgG,Af2,Sr,Yw,Gc,Amo,Aq,GC,BD,AmA],[43,218547112570439357958896171152462208,AsV,AsV,58336291817950323659514957420694272,Aoh,ArX,7150261888665104389617990518078432,84156006519440138901919337922354176,566280571716801557024701245549738804,61065999263376452574133228579131314,97738782783809026544504788161079376,57516575873649741105516142654491312,13212923113591929894347207807263195,16376060362110861109516714170824132,Aoh,1415480277529264721480444154807030144]⟩,⟨[Ags,Ag,AA,Agu,Agw,AlA,AgG,Af2,Sr,Yw,Gc,Amo,Aq,GC,A6,AmA],[3,12564991906817036413614895962238208,3071142876664461444747716780396544,2800206415389501734455957958372352,Am5,30384739850462092440778154742793216,27793298794483804025440888184072192,AmR,100277426564887084208861047547196116,AmQ,Ang,-5600412830779003468911915916744704,Ane,Anf,57993775008808180093741495854563328,113003079966089142080549486678452224]⟩,⟨[Ags,Aah,WG,AO,Ag,At,AA,AkQ,AgD,Ajf,Aja,Af2,Sr,Yw,Gc,AmB],[1899,583519557970024996961984828511460635,723212526224384308069121865358023876,44228428006981028494747991431329897472,78326272424648175842234558026167575808,11639535749170297149725691568357991424,1419675411931291793493107806805912064,2296888689938866898942818302834799104,19249049916174628082236416311400179712,9530565658468686111006429858974457344,8623798962043700015100603430985401344,3716564101870158692435926109640711168,21381463579188570890560593481042705972,2696844944212834498564627931901636402,4316417407126821893209641691113714768,ApB]⟩]
theorem Av5:WidePrice73.allOkay73 16 Av4=true:=by decide +kernel
@[reducible] def Av6:List FQ.C:=[⟨[Ags,Aah,WG,AO,At,Alw,AA,AkQ,AgD,Aa4,AgF,AgG,Aja,Af2,ZF,Gc],[1131,Apk,Aph,39448746344866589690422720645613690624,852746777442661538236424247142545920,804050784602095347707897826228147456,1811473290803296444705836463401800064,402025392301047673853948913114073728,Api,1890975097290925621026465640666993304,-11915005458439931063439551083472181120,11662324132737899799574418789836167488,1903533614324905676990191534677550400,Apj,2927558286444802369299907488844461310,Apl]⟩,⟨[AfT,AA,JA,IN,Az,Av,Af,CG,AB,Om,Ae,Cn,MD,YE,Ed,AfU,FG],[1,Am8,Am0,Am1,AsY,AsZ,Am6,As0,AmP,AmS,As1,As2,As3,ApD,-18754703923786317215240668587164155,Am2,As4]⟩,⟨[AfT,AA,JA,IN,Az,Av,Bn,AQ,Ol,Ae,Ak,MD,Ed,AfU,P8,CC,CI],[1,Am8,Am0,Am1,26659698660015978628016843633297408,35762735203624614607433141868715008,Am6,AmS,AmS,Atj,ApH,AmP,Any,Am2,AmS,AnE,Anl]⟩,⟨[AfT,AA,JA,IN,Ag,Bn,AQ,Ol,Ak,AR,MD,Ed,AfU,P8,B0,CC,CZ],[35,977644865156256510621169291656074480,12963992859078934225058657947578335,24486529201643072556180638442514270,524350789111940830025094689035105280,294079433639241208393000630356884480,58391237712659774565070691161472000,Atm,271654892842564994891248537038430720,514828712772725608349812175991083520,Atk,-159027494236941850946498938403471185,31444276823332641706011901454162140,Atm,132404006573129872751915895635758080,2138485328242472547164808892432896,9539762214289482365849329339861504]⟩,⟨[AfT,AA,JA,IN,Az,Av,Ag,Ax,Bn,CG,Om,Ak,MD,Ed,AfU,D6,Cc],[3,Anm,AmX,AmY,Ann,Atn,Aoq,Am9,Ano,AmS,Am9,Ato,AmM,Aor,AmZ,Am9,Aob]⟩,⟨[AfT,AA,JA,IN,Az,Av,Bn,CG,Om,Ae,Ak,MD,Ed,AfU,D6,B4],[1,Am8,Am0,Am1,38337946202547933541030981865591808,ApI,Am6,Anl,AmS,Aoc,ApH,AmP,Any,Am2,AmS,AnE]⟩,⟨[AfT,AA,JA,IN,Az,Av,Ax,Bn,CG,Om,Ae,Ak,MD,Ed,AfU,D6,Cc],[3,Anm,AmX,AmY,58290921972488591045595702754202624,Atn,Am9,Ano,AmS,Am9,Aoq,Ato,AmM,Aor,AmZ,Am9,Aob]⟩,⟨[AfT,AA,JA,IN,Az,Av,Ag,Ax,Bn,CG,Om,Ak,MD,Ed,AfU,D6,Ca],[3,Anm,AmX,AmY,Am9,70585141905773414095683562590362624,Aoq,Am9,Ano,Anl,Am9,56744288629470158712378962562104320,AmM,Aor,AmZ,Am9,Ats]⟩,⟨[AfT,AA,JA,IN,Az,Av,Bn,Ol,Ae,Ad,Ak,MD,Ed,AfU,P8,B0,CA],[1,Am8,Am0,Am1,Aoc,29089450893606354657139348593118208,Am6,ApJ,Aoc,1668321077504564987573448318899200,Aty,AmP,Any,Am2,ApJ,ApJ,AnE]⟩,⟨[AfT,AA,JA,IN,Az,Av,Ag,Bn,CG,AQ,Om,Ak,MD,Ed,AfU,D6,B3],[1,Am8,Am0,Am1,AoW,19079524428578964731698658679723008,Aoc,Am6,Anl,AmS,AmS,16690334773150632920695056428835840,AmP,Any,Am2,AmS,AnE]⟩,⟨[AfT,AA,JA,IN,Ag,Ax,Bn,AQ,Ol,Ak,AR,MD,Ed,AfU,P8,Cz,B8],[11,307259814763394903338081777377623408,4074397755710522185018435354953191,7695766320516394231942486367647342,154786035827296870939589069497637888,38538228308208282906973932686854656,92424964858047236923514483826449408,34867899101992576546257793344710144,AtF,83661261379986351066023342935415296,126625558364743650862797450884166144,7340612741020085945323172603156480,-49980069617324581726042523498233801,9882487001618830250460883314165244,AtF,AoZ,2669313724007303980117517310238720]⟩,⟨[AfT,AA,JA,IN,Az,Ax,Bn,Ol,Ae,Ak,MD,Ed,AfU,P8,CB,B9,CI],[5,ApE,AoS,AoT,11498424207763839694457818780596480,119209117345415382024777139562383360,AoU,ApK,31985907689758077438359440412815360,57213536743136773342555678740971520,Anl,Atz,AoV,ApK,437302285376939854348660056720128,1231018792127625133224788262179072,42921347897662041136654086592199680]⟩,⟨[AfT,AA,JA,IN,Ag,Ax,Bn,AQ,Ol,Ak,AR,MD,Ed,AfU,P8,CB,B8],[1,Am8,Am0,Am1,Aoc,2638981651493842043436843388102656,Am6,4034302658524417906856949887494144,AmS,7150572558861150554845727088974336,12876404369298612340996225977659904,AmP,Any,Am2,AmS,100099264650273899254406899133952,233564950850639098260282764645888]⟩,⟨[AfT,AA,JA,IN,At,Bn,CG,AB,Om,AaS,Ae,Ad,Cn,MD,YE,Ed,AmC],[1075,30027663715513592826221628243722287600,398179780671710122626801636961334575,752086254050465799939833895020081150,1327626409427393386744715667797235200,9032439747490979972070733646675737600,9376495037983160243039902658578560000,450907662864751306186131972535121920,1343820995753813373273521265341660160,88823466820737212823483601530511360,18752990075966320486079805317157120000,6362900438440239350233208115107968000,8048868628555766856295186990781324800,578354695348902685415097669043698688,139023367978060259241485108082957312,-2185760245992914255451532380635591425,965788502430931138113222687520694300]⟩,⟨[AfT,AA,JA,IN,Az,Av,Af,CG,AB,Om,Ae,Cn,MD,YE,Gq,W9,FG],[1,Am8,Am0,Am1,AsY,AsZ,Am6,As0,AmP,AmS,As1,As2,As3,ApD,18754703923786317215240668587164155,Am2,As4]⟩,⟨[AfT,AA,JA,IN,Az,Bn,CG,Om,Ae,Ak,Cn,MD,YE,Gq,W9,Cx],[3,Anm,AmX,AmY,30869792156386801376029802479983616,Ano,49109303823661134508020728419908608,Am9,84043730711085815727588154709522432,11911955462293969298687851927061504,ApI,1201191175803286791052882789607424,800794117202191194035255193071616,ApM,AmZ,AoZ]⟩,⟨[AfT,AA,JA,IN,Bn,CG,AB,Om,Ae,Ak,Cn,MD,YE,Gq,W9,BZ,Cv],[37,1033510286022328311228093251179278736,13704792451026301895062009830297097,25885759441736962416533817782086514,310883972704340706015457809234420736,326736740448164786744756622910458880,3099982636094863292899549329483776,246911519470675618160870351197081600,537495904897000561323553544755681280,272980077902816728595065179832765440,94781588449506762412837220779985920,14814691168240537089652221071824896,9876460778827024726434814047883264,152614866441435640250372559664822087,33241092641808792660641152965828548,277911345831624251089865844491919360,10795584655486349261593742895112192]⟩,⟨[AfT,AA,JA,IN,Bn,CG,AB,AaS,Ae,Ad,Ak,MD,YE,Gq,W9,Cm,Cu],[146665,4096750975661210318007251261735376103120,54324686076480339660520801939473614365,102609051581685178184349523919181583130,1232318860991408909398841070036927493120,2487992935172642675158813471371552793600,2197298029558016934387936476857681920,610360563766115815107760132460467200,2136173939447352938863771103206493542400,982399406711424790500485751560167475200,96879611983166555274513154160059827200,97287778191667338378480469349378418688,585946141215471182503449727162048512,605472808848463503174870609059546976115,131764996008402339880349586479276864660,9376450735617889867348849012744463360,AtO]⟩,⟨[AfT,AA,JA,IN,Bn,CG,AB,AaS,Ae,Ad,Ak,MD,YE,Gq,W9,Cm,Cw],[121735,3400388504565625323441944106278635052080,45090619162856401653929020721384246035,85167646638914841075047143451413561670,1022850281544943671534912335328438062080,2292771973571951058337312437759773158400,7671099284190160657393493825393633280,2130860912275044627053748284831564800,1790185016387693792245645616719121049600,825157430953723142811337414113765836800,62108487198850937332911535698515020800,79191600072223244662929894087039342592,2045626475784042841971598353438302208,501681288650854789122240361308383176285,109367686831097118230895966386355088940,485850707273072462373532865507107840,AtO]⟩,⟨[AfT,AA,JA,AH,Bn,Af,AB,BR,Om,Bd,Ae,Am,MD,YE,K9,DV,DN],[225,AtH,AtI,403415873486375876002112314666611200,1557568180021587935130508943281132800,332942464802105547395923680441696000,53025040215428517226596955380430400,AtP,1355803184614134991333583397028533600,AtP,5159690436953018564317477790176846400,3350840850756769074410189395844876800,95916769590845449228267012819786656,54232127384565399653343335881141344,941774484124798600458867570975722725,AtJ,AtK]⟩,⟨[AmE,AA,DV,DN,AP,Ag,Au,A3,Bn,AB,Bb,Ai,EK,MD,AG,Mb,Bm],[13,363125235629466703945005736900827664,AtQ,AtR,299849770949957274946330400535054336,207168358997207464013385449360855040,AtS,176748981595580837133512168462947328,109229503923146734545971662703985664,4797992471785405558857285635705856,AtS,ApN,199370971078010559475565130323137246,ApO,9062381329149565507734380929140829,AtT,157996283535521429201540042675236864]⟩,⟨[AmE,AA,DN,AP,Av,Ag,Bn,Af,CH,Bb,Be,EK,MD,Ef,Ar,EP,Bm],[3,Anm,AmY,At9,77244178219581707956056209386271744,79645431764547022886535841236112384,ApP,ApQ,11344583327031041915499448568514560,AmM,Ann,27822503339967628699057569410196098,AmM,Ao1,AmX,AmZ,27367589669179848841165125669790720]⟩,⟨[AmE,AA,DN,Bn,AB,Be,Fb,Ah,Bp,Ex,MD,Ef,Ar,EP,BV,AN,Adr],[13,276412815022737554699959341102855406,AtR,21587838127887626849725866848458752,ApO,Aua,86712420606729149245046395797972258,15152500183494217094806611489582080,87641665795259107696245795855526912,231237882469430716721415861791679488,ApO,-23217778956335445801514457891690431,AtQ,AtT,Aua,128641628981020034183935786321470464,205390419467164007328532482815318016]⟩,⟨[AmE,AA,DN,AP,An,Ag,Bn,Af,AB,Be,Fb,MD,Ef,Ar,EP,A6,XV],[3,AnV,AmY,ApT,71577185891930471980455953899380736,34433018233052962691889839572705280,Aow,Anq,AmM,Ann,AnK,AmM,Ao1,AmX,AmZ,Ann,Ao2]⟩,⟨[AmE,AA,DV,DN,AP,Ag,Bn,Bb,Ai,Be,Fb,Bp,Ex,AT,MD,EY,EP],[7,132732729035003141163264267162649098,Auc,Aud,52847398337303084399004235805602816,58323087428890453820314177488494592,43172960750017305533889339998465024,ApU,79412083289217293408496139979601920,ApU,62796243996248160960969591168565798,15642925977830936144710786072911872,90383710250035447588001270759596032,63603237534756249796433561296038912,ApU,9970138807434556221327428765485021,Aue]⟩,⟨[AmE,AA,AP,Bn,Af,AB,Ai,Fb,Ah,Ac,MD,Jn,Je,AmG,Co,Ab,AcX],[3,AnV,83003445913871101996564457593442304,Aow,Anq,AmM,Ant,AnK,12912588664364423383597908480144384,Ao3,AmM,AmX,AmY,AmZ,Aod,-5172707671384500492883242009826304,Aod]⟩,⟨[AmE,AA,AP,Ag,Bn,Af,AB,Bb,Be,Fb,Bk,MD,Jn,Je,AmG,A6,BE],[165,3128700041539359755991229154548157310,1033073412290913390279851532210633758,792981784359550764625342542168220128,712855740889393448012767784340556522,673518731981315105839949473056184598,41307052461653652715560174401686558,68802138653647636464287414645660642,734061274102008594532317260315648000,1480197179911563794079997506116193810,152627598105555953389269658954605170,110109191115301289179847589047347200,61115966335657832775276530324297865,115436494807745913479137295514710130,148237305024282453756913249712478660,665259135448360958068029845669987358,2753121597778306296969021254375091200]⟩,⟨[AmE,AA,AP,Au,AH,Af,AB,Be,EK,CX,Aj,BN,MD,AmJ,Ar,DW,EP],[9,251394393897323102731157817854419152,190528061019759137467963511530226688,33195214368975058930661127221827072,9963829271175513971310597270161408,36131404335425942559185033329579008,Ao4,Ant,105220833920514827056901999581993862,19744510728760898370936135809667072,44277835693576732881255699974480384,-92979430957845517003360022685074944,Ao4,27038781965994628255022095990506029,AuI,AuJ,AuK]⟩,⟨[AmE,AA,DV,AP,An,Av,Au,Af,AB,Be,EK,Aj,BN,MD,AmK,As,EP],[3,Anm,AmX,AoX,6764651389843762361997104000544768,26326014305014531161248181079556096,19276688608842883167136677433748992,Ano,AmM,Ann,38333838459366737152175846040499842,12946017174671217322129251504253440,-32623257228879403067724263984942592,AmM,8982402686399854489726522208392719,AmY,AmZ]⟩,⟨[AmE,AA,DV,DN,AP,Av,Ao,Af,AB,Bb,Be,EK,CX,BN,MD,Eg,Gf],[33,921779444290184710014245332132870224,12223193267131566555055306064859573,23087298961549182695827459102942026,584630899418808136289892252448020480,84185802383108751687620680091258880,133615344876367409819752115184104448,40959372211748755407736680403314688,20618741516675111974509173141281792,1403096706385145861460344668187648,146812254820401718906463452063129600,364709747484480752456565599826783126,184965433619380182591279443130068992,-330374591733396755636282550525010944,22021838223060257835969517809469440,70325191766121721278307390982962341,29647461004856490751382649942495732]⟩,⟨[AmE,AA,AP,Av,Ao,AB,Be,EK,CX,BN,MD,Eh,Ar,DW,Gd,AN,AbZ],[1,Am8,17444641931131460917283539829913600,1892891893057053036431781742538240,5328576664582168132613812052808192,AmP,3713795733999543973441138338337280,12187545665666981896300450858455766,6865423098565958471921200745788160,-10579218832565502445362339084125440,AmP,2225711011808056326921813056307589,Am0,Am1,Am2,2205181418037887980264171536181760,946445946528526518215890871269120]⟩,⟨[AmE,AA,AP,Av,Bn,Af,AB,Bb,Be,EK,BN,MD,Eh,Ar,DW,Gd,BD],[39,AuL,AuM,AuN,AuO,AuP,AuQ,AuR,ApN,AuS,AuT,AuU,AuV,AuW,AuX,AuY,AuZ]⟩]
theorem Av7:WidePrice73.allOkay73 16 Av6=true:=by decide +kernel
@[reducible] def Av8:List FQ.C:=[⟨[AmE,AA,DV,Au,Bn,Af,AB,Bb,Be,Ah,BN,MD,Ei,As,EQ,AdQ,N0],[330,9217794442901847100142453321328702240,122231932671315665550553060648595730,101403651494623411009729529424888598,820158255678027592290496890138493418,1952590690063389515414937624654988822,130889362443525772365328634154703612,89329019787076805994366543939990788,1468122548204017189064634520631296000,384771449160511941424687641802803112,-1480197179911563794079997506116193810,220218382230602578359695178094694400,399327128090816585735935909973970805,230872989615491826958274591029420260,296474610048564907513826499424957320,4966188831115163512385261501769057474,8005436726819169782856641500325583524]⟩,⟨[AmE,AA,DV,AP,Bn,Bb,Be,Fb,Ah,CX,BN,MD,Ei,As,EQ,A6,DQ],[9,55060350232034444183164866622363734,AuI,7225132629210893926320615269053440,6002481205392847035926049593148416,Ao4,Ant,196334043665288658547992951232055418,84267771081637579190222165845454848,34808972293777446132565627677882368,57798007835056225799087452721949696,Ao4,-5470430448418451025595099906411475,AuJ,AuK,126640730109926797678151426105375744,246500282028152841014971156290375680]⟩,⟨[AmE,AA,DV,AP,Av,Bn,Af,AB,Bb,Be,EK,BN,MD,Ei,As,EQ,BD],[39,AuL,AuW,AuM,AuN,AuO,AuP,AuQ,AuR,ApN,AuS,AuT,AuU,AuV,AuX,AuY,AuZ]⟩,⟨[AmE,AA,DN,AP,Au,Bn,AB,Be,Fb,BN,AS,MD,Ej,Ar,EQ,BC,Cr],[189,919065886615275997732018554594746126,132227257688872591803375447589577058,6116371243062909672811823503981680640,105748968072983383409778391521397760,1588028941651902525322203403927176192,10466182768105188302567940148564992,840833823062300753737017952725196800,4360216385228509159622295620348056066,1332358898664904406838058329398389760,1173394216347923659532544551924167680,126125073459345113060552692908779520,-806417555038960053598254566635919439,70005561439026244815316752916923009,169799094845996265212464267852475556,1700647236343988920194930909843911680,57829445345619962378992376380107264]⟩,⟨[AmE,DN,Av,Ag,Au,Bn,AB,Be,Fb,BP,Bl,MD,Ej,Ar,EQ,Cq,Cr],[240,167907628811266783242381520748669280,640406823866031544188763070214007582,6600504430712627910068354445066922782,608226243849892939080495302452079270,2016544687811939714694861465304350720,27504593234576536280983992172985538,1067725489602921592047006924095488000,6703850503928616072830875142784510720,337560194141168672832388998113626320,1475269300155481311374654145222047160,160158823440438238807051038614323200,-1242847503211840384981597518250710270,88895951033684120400402225926251440,215617898217138114555510181399968960,57979244637710074836390666012652824,37337492784075813844838190214342419]⟩,⟨[AmE,DN,Ag,Au,Bn,AB,AQ,Be,Fb,BP,Bl,MD,Ej,Ar,EQ,Cq,Cs],[57096,39945224894200367733362563786108421712,1533590112206945632151716529034681713060,111534649693613138999080091567082301172,479735981230460458125907542595905036288,9851015291759463490515680223363049360,16738208386326978482453606502111019096,254011893976535046747982947242316595200,1594846034884617763726465196468435100288,113325197061561524949205323483883294584,383986193382366501658410201980976612420,38101784096480257012197442086347489280,-293581144965805955276815348779080095846,21148346750913452243255689547855217576,51295497985857157452755872155052615584,16682479650906757850785587767267121222,Avg]⟩,⟨[AmE,DV,DN,Av,Ag,Bn,Be,Fb,Ah,BN,MD,Em,E3,EP,C9,Cr,AeJ],[3,AmX,AmY,543207549414133852347632508483243008,307294189112292473558057414755995648,Ano,Ann,Anm,Avh,Avh,AmM,310273413716178360148335691119592078,73711858861931447340082911063057393,AmZ,126835145878976837325345511675402240,7009085724950667861296654911329792,12016186156895857737505171839980544]⟩,⟨[AmE,AA,DV,DN,AP,Bn,Ay,Be,Fb,BP,BN,AS,MD,E3,EP,C9,Ub],[5,105907486024206542979143173585550270,AoS,AoT,37962501805977252076918236117497856,AoU,68902742878543082087886323111214080,45211861992908560530274751955727360,33756066140972958538166725222460370,469736519602752348569080180274176,-4609723888968073519839045302709248,15502047659497708407116894956708864,Anl,6035002687374614545193936582932455,AoV,39192928545132229964728466112195584,Anl]⟩,⟨[AmE,AA,DV,DN,AP,Bn,Be,Fb,BN,AS,MD,E3,EP,AX,Cs,Ab,A6],[3,Avi,AmX,AmY,127486774815999920837597173644650496,Ano,Ann,Avj,AuB,66747091096392565592859079235655680,AmM,ApM,AmZ,5785403902127894174289288292590592,AoZ,-166681887467805133772770756637580288,46720114168232802697017126169021440]⟩,⟨[AmE,DV,DN,AP,Av,Au,Bn,Be,Fb,Ah,BP,Bl,MD,Em,E3,EP,Cq],[3,AmX,AmY,74988380743744207011251332422882304,75549498349088705702128640079950336,11680384741963449826502310204247552,Ano,Ann,Anm,150050718434671160275623532265611776,5005675632324193267216402280681984,30034053793945159603298413684091904,AmM,43228057345768233417214788258218638,23640854542479548577997741776549873,AmZ,AmM]⟩,⟨[AmE,DV,DN,AP,Ag,Bn,Be,Fb,BP,AS,Bl,MD,Em,E3,EP,Cq,Cs],[1395,516707715383288949827337938196336495,975963092465488177596342589351640190,10922820266493223496298394720751549440,38829303027470399509425856635810800640,11721165997906899591663882267081538560,6206154408316981753773227746305024000,38966131054085080923329461767434968560,2643254712329638966932394947419048960,547997461808778332400786534050664960,10029300200876940671641278312884067840,930923161247547263065984161945753600,3092445239356437972727868791589290990,7803884594798154357592010973255245505,1253279033387115290853902929387319580,293100607756580116830596371377664512,318911276745483573117693895284044544]⟩,⟨[AmE,AA,DV,DN,AP,Av,Bn,AB,Be,Fb,BN,AS,MD,EP,E4,BC,Cr],[87,490204276742259353501899583239738858,AuF,AuD,2745812442441199525397413942338583040,211497936145966766819556783042795520,730997449331828146576887281172827136,7335599244198818029986315104610816,AuE,1939941530931863972899292656019646278,579736963489246986192192440033735680,593008329656964487362727164106744320,AuG,AuH,358618918025118510774222928508431437,713177582205505845621384018052943360,25360987126480021768784843196540672]⟩,⟨[AmE,DV,DN,Ag,Au,Bn,AB,AQ,Be,Fb,BP,Bl,MD,EP,E4,Cq,Cr],[36768,13618859698360407245341621011901720608,25723448733886071192732848978696133696,913086953368898563252753398627466608640,58598292069037894880938674544102134736,308934646172789164291252776484626530304,4982191872176363211273263285158193520,66602309682067280595631359302256788528,163575545007167587901601460771428761600,1027029897201863982357690071874587042304,41467712560570535970901785387583430912,215764747601963232195576805924593503600,24536331751075138185240219115714314240,33032662006865559149904159790475244672,182078948781795536904726819883226714798,7985850725084739303070781734838802022,Avg]⟩,⟨[AmE,AA,DV,DN,Ag,Au,Bn,AB,Be,Fb,BP,Bl,MD,EP,E4,Cq,Cs],[8361,4184552096581744620613401625527754774,3096912694135970544449012545705784541,5849482018712506561206466229081766042,223315371963395548556679233664637657600,18455482063708489962055380122441326080,70251375561648449810682236297540318208,1553372944241846576127383102237221888,37196886744041780962937603718176563200,229360839834031417816632211161227637434,17067346685268471914591888568790266880,55656149641896652304654700224797939200,5579533011606267144440640557726484480,7511588529139549065827585944521418644,42513096375033412295431390737272665011,2458112908876695802278360541169340160,784023579243862383017448457159961216]⟩,⟨[AmE,DV,DN,AP,Bn,Af,AB,Bb,Be,CX,BN,AS,Bl,MD,En,Ba,Gd],[75,Aos,Aot,Avk,Avl,Avm,Avn,Avo,Avp,Avq,Avr,Avs,Avt,Aou,-2071412505353067308302662530417850450,-2094953282477692522759648482120159600,Aov]⟩,⟨[AmE,DV,DN,AP,Bn,Af,AB,Bb,Be,Fb,CX,BN,AS,Bl,MD,E1,Gd],[75,Aos,Aot,Avk,Avl,Avm,Avn,Avo,Avp,23540777124625214456985951702309150,Avq,Avr,Avs,Avt,Aou,2071412505353067308302662530417850450,Aov]⟩]
theorem Av9:WidePrice73.allOkay73 16 Av8=true:=by decide +kernel
@[reducible] def Awa:List FQ.C:=[⟨[Ags,AO,Ao,AA,Ax,AgD,AgE,AgF,AgG,Agz,Yw,Gc,AgH,Aq,GC,AgI,AgJ,AgK],[785,12423212813544890004278732002362996180,11142165282206649051439764321086302340,1377529114450825346709764001585651012,49992306369782799797264218164069258032,391910158448296562178475511145166360,5571082641103324525719882160543151170,-5168956381368479328655703229727266990,4414750777360680991543518294871016440,1536336398087453698558294889977861120,1114809521436058494667315917084141430,1784301034541629903196192062940635120,1197468484185378744374632196349474505,241212666143480580629361816946549025,298958311261791301650479549397603340,11513528063655555509018489408435232830,158807283636628351848530888392210108,35549878846727032130683816258386746056]⟩,⟨[Ags,WG,AO,Ag,At,Ao,AA,AgD,AkX,Ak0,Af2,Agz,AkY,Aq,Nz,AkT,Sp,S3],[119475,Aq0,Aq1,Aq2,665084107186526029244102694814272896000,AoL,Aq3,Aq4,AoL,Aq5,Aq6,Aq7,Aq8,Aq9,Ara,Arb,Arc,Ard]⟩,⟨[Ags,WG,AO,Ao,Aid,AA,Agu,Agv,Ahp,Aa4,Af2,Agz,AkW,Aq,Nz,Ak3,BD,Ak4],[6450,2456409054316629166427507125623619800,95385024272278622798599099487621338300,Arq,Arq,9631631980460150475294513410145898050,2991768997455870359993387278207228350,16781170582797418933666644368580630100,162577266984999713681521190265257632600,27479699668519403658359952860609091300,11952154154604124077941234913609901196,671246823311896757346665774743225204,15121425083931902581199971373258251225,1981938467038789484152081171089479250,14660817417571353981675718224161906400,37891092934006882833792601272795561750,40882861931462753193785988551002790100,150600272450444591043669219203344271750]⟩,⟨[Ags,WG,AO,Ag,Ao,AA,AgD,AkX,Ak0,Af2,Agz,AkY,Aq,Nz,AkT,Bq,Sp,S3],[119475,Aq0,Aq1,Aq2,AoL,Aq3,Aq4,AoL,Aq5,Aq6,Aq7,Aq8,Aq9,Ara,Arb,-665084107186526029244102694814272896000,Arc,Ard]⟩,⟨[Ags,Bi,AO,Ag,At,Ao,AkP,AA,AkQ,AgD,Wk,Agx,Af2,Ak8,Ak9,Qh,Nr,Ala],[177,AnH,AnS,AnI,An8,An9,An9,AnT,AnU,AnD,Aom,Apn,Anw,Anu,Anv,Arx,Anx,Apo]⟩,⟨[Ags,Bi,AO,Ag,At,Ao,AkP,AA,AkQ,AgD,Wk,Agx,Af2,Ak9,Kp,I3,Ald,Ala],[177,AnH,AnS,AnI,An8,An9,An9,AnT,AnU,AnD,Aom,Apn,Anw,Anv,812454836166676758937530482935598964,Anu,Anx,Apo]⟩,⟨[Ags,Bi,AO,Ag,At,Ao,AkP,AA,AkQ,AgD,Wk,Agx,Af2,Ak8,Ak9,Kr,AgB,Ala],[177,AnH,AnS,AnI,An8,An9,An9,AnT,AnU,AnD,Aom,Apn,Anw,Anu,Anv,Arx,Anx,Apo]⟩,⟨[Ags,AO,Ag,AA,AgD,Aln,Aa4,Alo,Af2,Agz,Sn,AgA,AgB,AK,Alp,ZM,Alq],[2125,79250154392675085514399258710082816000,5309267066126610557522678639090092800,3603437723030433147690016691761049600,2777173460872287187896264574334592000,50733771039826691508784687652379776000,9053389425674997329304635632371212250,28516383352848394005614571057703040000,4070002864456977395256589140249261056,88869550747913190012680466378706944,22355142325534812624546645806995436250,809282052778734415295884130534913500,4830114265478934451327271507960318000,101101321439429990269062794789382835200,53510944500698978696680952226714368000,652964223636810488964832943963588125,555434692174457437579252914866918400]⟩,⟨[Ags,AO,Ao,Aid,AA,Agu,Agw,Aa4,Agx,Agy,Af2,Sn,OJ,AgA,AgB,Ais,A6,Alr],[153,5882442654190043906395380755260634752,ArR,ArR,275913862629385193969490490459795072,ArS,1550871320260515058758384252577265664,651844038648599807709933765530727282,417784548224621886096708306248752128,2131555064089003241589558459575584640,299438813894752122139387411677213696,1797623943845907929789230385965184790,47013424101850355205467971965378345,58268307800068877901303657398513772,347768227114483280495563548573142896,ArT,1527346368995148130588487331359847040,ArT]⟩,⟨[Ags,Bi,Aah,WG,AO,Ag,At,Ao,AA,AgD,Wk,AgE,Ak0,AgF,Af2,Agz,AlC,WO],[19125,81480504831074975963741720691340910250,5876678012731294400683496495672293125,7283538475008609737662957174814221500,558912898633886619175194339580524211200,71382060874867394928982695503304723200,6271205906973492264772133017026176000,358666104096079470290930739958464921600,37342346538142059561403350184995532800,193975588630833656619491466605033113600,452976195359880300872062420265594491800,179333052048039735145465369979232460800,29168399567318568673358758218726400,-379579846585846884029728969601291750400,37401850073259389441497002051761734656,28001663584625825926424407889977344,89374842028346681885999097407428966400,43471028389310410061945443571642862000]⟩,⟨[Ags,Aah,WG,Ay,Av,Ag,Aw,Eb,Aa4,Ajf,AgF,Af2,Ah6,Sn,AlT,Nz,AlU],[75,An4,An5,ArY,ArZ,Ar0,AoQ,AoQ,An3,Ar1,Ar2,Aol,Apv,Ar3,Apw,An6,An7]⟩,⟨[Ags,Aah,WG,AO,Av,Agl,Aa4,Aie,AlA,Af2,Sn,AlT,Nz,P8,AlX,AlY,AlZ],[5,Ar5,Ar6,1472164712080026754565917985773176576,2636418341100902890664256597517735936,AoR,21302092766294111363069730899696970,2355273559724775867515138199658724096,883108847644749112949220213885547520,AnG,1824963575807338354322925080907212190,345051685171142353295438903078753280,Ar7,AoR,538057162473606759653781310806794240,34505168517114235329543890307875328,Ar8]⟩,⟨[Ags,Aah,WG,Agl,Aa4,AlA,Af2,Sn,AlT,Nz,P8,Al0,AlY,Al1,Al2,AK,D6],[21,6452822915940244832123054975640165,7997610874519257751159325525286204,Ar9,89468789618435267724892869778727274,639195227540133954076728068645469696,Aol,1525123153255196447536291680462631422,170057842941235535633267814885628160,47732893917674175754293036078666672,Ar9,213065075846711318025576022881823232,Asa,1023688080517061824730614135339595264,7087876456130635127772160194256640,1079032000609414893319584234380686080,256072308752187100417884230878018304]⟩,⟨[Ags,Bi,Aah,WG,AO,Agl,Aa4,AlA,Af2,AlT,Nz,P8,AlX,Al2,AK,HO,Al3],[1,1654281176044010139195586954356218,AmT,AmU,Ao7,AmN,2606137377214812133418359225583176,-6701728639806017912046258790789824,AmL,528050441890060941757835055576816,AmV,AmN,Asa,AmL,34376691925372393737605801100993664,23707512933929571475373040279352640,2112201767560243767031340222307264]⟩,⟨[Ags,Bi,Aah,WG,AO,An,Agl,AlA,Af2,Nz,Al4,P8,AlY,Al2,AK,HO,Al5],[1,AmQ,AmT,AmU,Aop,18891939325492928625249719600997010,AmN,-8004797328413423978755438403581412,AmL,AmV,4049162803792678965751155219761785,AmN,359991172922718535747710556574491,1237134084839217321572470466440650,AnR,11604709057640609336232543969326322,30596298132079457292913043142026780]⟩,⟨[Ags,Aah,WG,AO,Agl,Aa4,Aie,AlA,Af2,Sn,AlT,Nz,P8,AlX,AlY,Al1,Ab],[1,AmT,AmU,16076594476220917052566480380963584,AmN,AmQ,Aqm,28559882326936825855473235982603264,AmL,68868940757441677395843402592429958,AnG,AmV,AmN,18774300173513553890133778084655104,Aoi,29612377440402599346874161358901248,-12028300757175349497240911858665472]⟩,⟨[Ags,Aah,WG,AO,Ag,At,AgD,Aa4,Ajf,Aja,Af2,Ah6,Sn,AlT,Nz,Ajh,AlU],[75,An4,An5,2090176879514608063891895987430425600,4883554479669838807055925635023153920,1077617263794887234221674870309404160,Ao8,An3,204883511320122657746575036606481920,1884282595917548332024840158762654720,Aol,Apv,7598784546157304623480330285666448450,Apw,An6,1300820694879868895904491522662571520,An7]⟩,⟨[Ags,Aah,WG,AO,Agl,Aa4,Al6,AlA,Af2,Sn,AlT,Nz,P8,Al7,AK,CI,AI],[3,Ane,Anf,160905886781816460994422817911924736,Ans,Anp,72324385440741446404656121500277760,Asb,AmR,Apx,Ank,Ang,Ans,Apy,212860921579027473694834495156358400,Apa,120809799849536981013211350308225280]⟩,⟨[Ags,Aah,WG,AO,Ag,Agl,Aa4,AlA,Af2,Sn,AlT,Nz,P8,Ajh,F3,AlX,Al8],[3,Ane,Anf,68854765052325968312799673063791616,109852828895122529729637325373369600,Ans,Anp,Apz,AmR,Apx,Ank,Ang,Ans,41640678197577948844115073217566720,Ar8,85935277960943261017275495612866560,Apy]⟩,⟨[Ags,Bi,Aah,WG,AO,Agl,Al6,AlA,Af2,Sn,AlT,Nz,P8,Ajh,AK,Al9,Ama],[1,AmQ,AmT,AmU,127867583331973350088482624284033664,AmN,25563642986906731880541795920367616,AoI,AmL,47565716323793767787915552852001736,AnG,AmV,AmN,22318238401578871454019858181783424,93271878927921362685631356567236224,Aoi,Aqo]⟩,⟨[Ags,Aah,WG,AO,An,Agl,Aa4,Aie,AlA,Af2,Sn,AlT,Nz,P8,Al9,AcO,Amb],[1,AmT,AmU,4048293719045567555325568522298112,103008092683904943965197169782988800,AmN,AmQ,70953640526342491231611498385452800,AoI,AmL,145559869718161873037468790353532806,AnG,AmV,AmN,Aoi,76690928960720195641625387761102848,ApA]⟩,⟨[Ags,Aah,WG,AO,Ag,Agl,Aa4,AlA,AgG,Af2,Sn,AlT,Nz,P8,Al7,Ab,A6],[3,Ane,Anf,233230272222557907399078939412202496,48485414408795534608555228807947520,Ans,Anp,Apz,ApA,AmR,Apx,Ank,Ang,Ans,Apy,-414219576355699632150969705653811200,85424016000677694115563920282753024]⟩,⟨[Ags,Aah,WG,AO,Agl,Aa4,Aie,Al6,AgG,Aja,Af2,Agd,Sn,AlT,Nz,Amf,Al7],[775,Aso,Asp,Asq,Asr,Ass,Ast,Asu,Asv,Asw,Asx,Asy,Asz,AsA,AsB,AsC,AsD]⟩,⟨[Ags,Aah,WG,Ay,Av,Ag,Aw,Eb,Aa4,Ajf,AgF,Af2,Ah6,Sn,Nz,Amg,AlU],[75,An4,An5,ArY,ArZ,Ar0,AoQ,AoQ,An3,Ar1,Ar2,Aol,Apv,Ar3,An6,Apw,An7]⟩,⟨[Ags,Aah,WG,AO,Agl,Aa4,Aie,Al6,AgG,Aja,Af2,Agd,Sn,Nz,Amg,Amf,Al7],[775,Aso,Asp,Asq,Asr,Ass,Ast,Asu,Asv,Asw,Asx,Asy,Asz,AsB,AsA,AsC,AsD]⟩,⟨[Ags,Ay,Ag,Ao,Aid,AA,Ah3,Amv,Af2,Sr,Yw,Gc,Amo,Aq,GC,AgI,D6,Amw],[3,23384123669671040250104466923425792,41844350225087426328595354118092032,AsQ,AsQ,AmR,Ans,AsR,AmR,-40027716022408348709900925687104812,AmQ,Ang,14037884804175051946775299206322176,Ane,Anf,AsS,Ans,AsS]⟩,⟨[Ags,AO,AA,Agu,Agv,AlA,Af2,Yw,Gc,Amo,Aq,GC,AK,Fi,F3,AlX,Amx],[136,867439924068171159667345250566367118,255920656894013410908324325629462020,3119282020183839824247645795939154,AsT,-895513462249825718085574062729819504,266167834573112997457233254824189952,193138974414399943025165560157252528,309127312990651804884945376509460352,-41878042334946413271801708585822198,41789710312755871293749308413669640,51794051377839002578936584354234464,4798421877582110406199170935259477360,AsT,3123867110833926718260788422439906468,2189594888269338426727660296920203920,3563947829457873362330641699394389]⟩,⟨[Ags,AO,An,Ao,Aid,AA,Ah3,Amy,Af2,Sr,Yw,Gc,Amo,Aq,GC,AK,D6,DI],[1,Aop,5935798979897003233102964564481280,AsU,AsU,AmL,AmN,-19883915721592812009301415937178624,AmL,-26598515821864657576167919187154020,1420139517752940757537982059979798,AmV,4679294934725017315591766402107392,AmT,AmU,13948116741695808776198451372697344,AmN,AsR]⟩,⟨[AmE,AA,DV,DN,AP,Au,AH,Bn,Af,AB,Be,EK,Vo,MD,YF,AG,Mb,BV],[155475,4342838154576256599680751303435090850800,57587908279008494246885566982849760975,108772660789298763019205278909997317950,3632458676955683619116991407796664704000,705320977411238599521159536489641523200,59216669640936335007188532907113344000,345514206408702192646047316109446707200,960828649164470003779717626883027993600,90469537101935876712816040959997132800,709397053010823337000453953005400473600,1434686627227454897985120237999688644450,4427783569357673288125569997448038400,99502215583425530220592203754791131136,4250672226583366356600547197550116864,168014780276891179897494748939694876675,139679969688789784835491439388167391900,1414718030422061936521613489495041996800]⟩,⟨[AmE,AA,DV,DN,AP,Bn,Af,AB,Bb,YA,Ai,Be,Fb,Ex,MD,YF,Zd,EP],[2925,AtU,AtV,AtW,AtX,AtY,AtZ,At0,Ao0,At1,At2,Ao0,At3,At4,At5,At6,At7,At8]⟩,⟨[AmE,AA,DN,AP,Bn,Af,AB,Bb,YA,Ai,Be,Fb,MD,YF,Ef,Ar,EP,XV],[2925,AtU,AtW,AtX,AtY,AtZ,At0,Ao0,At1,At2,Ao0,At3,At5,At6,At7,AtV,At8,At4]⟩,⟨[AmE,AA,AP,An,Ag,Au,AH,Bn,AB,Be,EK,Bk,MD,Ka,Kb,Kt,AmG,Cj],[60,1675962625982154018207718785696127680,1401817144990133572259330982265958400,510361834661044386078377222886659324,525048547275947627055652129702655408,290297684129075569328820199260852404,72420032248495374542327238995189460,504136171952984928673715366326087680,Ant,266931372400730398011751731023872000,576204593091770555015690221981741968,241243963608925366103561428502643348,Ant,22223987758421030100100556481562860,41976907202816695810595380187167320,75106369171213765924447045902450921,53904474554284528638877545349992240,139307264132451491835142982571181101]⟩]
theorem Awb:WidePrice73.allOkay73 17 Awa=true:=by decide +kernel
@[reducible] def Awc:List FQ.C:=[⟨[AmE,AA,AP,AH,Bn,CH,AB,Ai,Be,EK,Bk,AF,MD,Ka,Kb,Kt,AmG,BG],[12,335192525196430803641543757139225536,280363428998026714451866196453191680,Aux,100827234390596985734743073265217536,Auy,Auz,154430680027140291168690866717761086,Auy,105547471296860849519987967072241884,11100188953131342064674157014880376,75325168922522127961411181435641766,Auz,4444797551684206020020111296312572,8395381440563339162119076037433464,40459364830359736181130486363699777,10780894910856905727775509069998448,53299543822607281363269673697445813]⟩,⟨[AmE,AA,AP,Av,Au,Bn,Af,Bb,Fb,Ah,Ac,MD,Jn,Je,AmG,BG,AN,AcZ],[3,AnV,159078887048079265429913700935245824,75242192926576229970968071403592704,AmM,ApP,ApQ,AmM,AnK,AuA,Ao3,AmM,AmX,AmY,AmZ,Aod,Ant,Aod]⟩,⟨[AmE,AA,AP,Av,Ag,Au,Bn,Af,Bb,Ai,Fb,Ac,MD,Jn,Je,AmG,BG,AcZ],[3,AnV,At9,115281898786685789672730831057173504,AuA,AmM,ApP,ApQ,AmM,Ant,AnK,Ao3,AmM,AmX,AmY,AmZ,Aod,Aod]⟩,⟨[AmE,AA,AP,Bn,AB,Be,AM,Fb,Ac,MD,YF,Je,AmG,AK,AW,F2,ZP,AmH],[25,511085440436665316226111405431113450,516837411118990949985148802610064000,Atw,3232597582999375517819995188841600,67253065960231371789572440000752000,1057463053101085785734900858840000000,187232320389232191360438088608939750,398738471671742520514442607175334900,14531112664318245978468165108967936,2152098110727403897266318080024064,Atv,Atx,664811839919926748827781549473040000,1060064167401329647168073395063920000,64651951659987510356399903776832000,Atu,13450613192046274357914488000150400]⟩,⟨[AmE,AP,An,Ag,Ax,Au,A3,Bn,AB,Be,Fb,Bk,Ar,DW,MD,EV,AmI,Cj],[3,AoX,30561301111064638825056245484866128,24995973737033313962442412451426608,9292437803819221943423843307145716,8215221201677291554963431588803296,Aux,Ano,AmM,Ann,Anm,12376311587137285152763119933558708,AmX,AmY,AmM,100009034944143254838215293635414834,AmZ,5390447455428452863887754534999224]⟩,⟨[AmE,DN,AP,Ag,Bn,Af,CH,AB,Bb,Be,Fb,Bk,Ar,AF,MD,EV,AmI,BG],[87,AuD,2022880246846628561501281105407839575,73667258983138298263455213255267884,481960902254931087305143012575577282,249036547076897059271744268597249854,377295876591993958842291191106814295,48302960108093743292807182619892055,9754613389065118274748818877800105,AuE,2430145807674123326401192239259385136,80476369910202229968887638357882726,AuF,384408227775177863702684516154191778,AuG,2274970108550453858097263989367120202,AuH,156322976207425133052744881514977496]⟩,⟨[AmE,DN,AP,Ag,Au,Bn,AB,Be,Fb,BP,CX,Bl,MD,YF,Ej,Ar,EQ,Vj],[175000,Au0,Au1,Au2,Au3,Au4,Au5,Au6,Au7,Au8,Au9,Ava,Avb,Avc,-906242971091966947382414857057809571875,Avd,Ave,Avf]⟩,⟨[AmE,AA,DN,AP,Bn,AB,Om,Fb,BQ,AS,Bl,MD,YE,Ej,Ar,EQ,AX,Ct],[7,82257516251486211311068494129539338,Aud,214171361827283438231803500060918960,58815886727848241678600126071376896,2195812860172671382965707209534096,46712990170127819652056552929177600,113271456779765090813165364201675558,4125810261400184303733246805639440,60660870660732844426096334254598800,16744613457279416766782190063916880,2802779410207669179123393175750656,1868519606805112786082262117167104,-20826434546525013274471251633023757,Auc,Aue,12910447428085998109126739131896800,1237743078420055291119974041691832]⟩,⟨[AmE,DV,DN,AP,Ag,Au,Bn,AB,Be,Fb,BP,Bl,MD,YF,Em,E3,EP,Vj],[5925,2194618791144076722384929952554332425,4145219586278148711296293793482772850,17979933933601668889503290625195142400,156965330820566985176359660139973312000,31887886408696122998612412632877369600,49783446980357261706529392424701158400,1006294608223327802436898093803513600,16534051873030489409953235365315392000,165501309315737709298012230087492608400,11227935518138052106001591962751603200,47241720944361756587271589900439347200,1831629984952825343508306931960038912,2122290968732993677040765583831065088,31706367485981444869031308473794418050,36627741639163830417176559070650863175,5323066862235597203089157603311733700,2947626345462491218112174421987590400]⟩,⟨[AmE,AA,DV,DN,AP,Bn,Om,Fb,BQ,BO,MD,E3,EP,D6,AX,Ct,AK],[3,Avi,AmX,AmY,144173547590098062235811943453564416,Ano,Am9,Avj,33373545548196282796429539617827840,90110710179561458463847928940088320,AmM,ApM,AmZ,Am9,22472176676226035572504058101504512,AoZ,130339818311899789897467916665149952]⟩,⟨[AmE,DV,DN,AP,Ag,Au,Bn,AB,Be,Fb,BP,CX,Bl,MD,YF,EP,E4,Vj],[175000,Avd,Au0,Au1,Au2,Au3,Au4,Au5,Au6,Au7,Au8,Au9,Ava,Avb,Avc,Ave,906242971091966947382414857057809571875,Avf]⟩,⟨[AmE,AA,DV,DN,AP,Ag,Bn,AB,Om,Fb,BQ,AS,Bl,MD,YE,EP,E4,Ct],[31,142961330346536111078273517455443354,11482393675184198885051954182140811,21688068721455292835474279763369782,790781280220633392407938900873044480,413134317698751939492055652220697600,260470355509042213148086272601811968,1424740748423688768695228200288768,206871813610566058459107591543500800,722952693077576798329047855154222614,32104067687721528462025884923435520,171812642929743325211404651066854400,143317827961269549837500087061079040,12412308816633963507546455492610048,8274872544422642338364303661740032,27850645186380339796753398430829324,133729219724887195566280061584487781,9631220306316458538607765477030656]⟩,⟨[AmE,DV,DN,AP,Bn,AB,Bb,YA,Be,BP,CX,BN,AS,MD,YF,Eo,Bj,Gd],[10725,3972537811817759130392974471079361225,7503372162503484376143924208456158450,198209274312282034585106311948554977100,26576139115382194213244106015569033700,5687362602052125173012775808870233600,1469734820442458623677317479207334400,18695101950637437752412919653284966400,35250581516205600142992008818327142400,19126704723654951938980525794668182950,31769100810606930893591257857609569550,-8169833335405216595964371812724828700,37932214965988627506871955308872836850,6409293344469086286593576501946169344,747804078025497510096516786131398656,-196352548467385281502404164202025006750,99859439798103343584876577647727607600,9635424826578359494199361231311112900]⟩]
theorem Awd:WidePrice73.allOkay73 17 Awc=true:=by decide +kernel
@[reducible] def Awe:List FQ.C:=[⟨[Ags,AO,Agt,AA,Agu,Agv,Agw,Aa4,Agx,Agy,Af2,Agz,Sn,OJ,AgA,AgB,AgC,Ac7],[249,ArC,ArD,ArE,Aoo,ArF,Aoo,ArB,ArG,ArH,ArI,ArJ,2925544849788438395539335726178634070,ArK,ArL,ArM,Aon,Aon]⟩,⟨[Ags,Bi,AO,Ag,Ao,Aid,AA,Agu,Agv,Agw,Wk,Agx,Af2,Agz,Alb,Alc,G1,Nr,AgC],[225,958594174483235011338137890486363650,8560972005350943211067274498154476800,6990834937940164301446800896685260800,Ary,Ary,316076723644092163382141755800300800,Arz,3234627967155321193497470370979977600,Arz,11310777993408568216536114671272332600,614389041506796891318688685659929600,310966078217834390700376790568468096,129385118686212847739898814839199104,69137388385074051772747017596144625,85688687941277761619564202056637900,3573408121472300438351704268568209475,511423863403651883081711100842857200,3728234197798652251744015488220992000]⟩,⟨[Ags,Bi,AO,Ao,Aid,AA,Agu,Agv,Agw,Wk,Agx,Agy,Af2,Agz,Alc,G3,I3,Ald,AgC],[1545,6582346664784880411188546848006363730,59251396765939154336091738280439758080,Aon,Aon,2636449164885443808653826782941082880,ArA,22910195534927221958827309970397705600,ArA,21740662717884187341973580235921264120,4218804751680005320388328974864849920,27963339751760657205787203586741043200,2107337064010702158936800091650073216,916407821397088878353092398815908224,588395657196773963121007520788913580,11030475958473642895960963704958043220,474743400244175155506196187493526425,3511777195371742930494416225787619440,11618871615670416859081971225746956800]⟩,⟨[Ags,Bi,AO,Agt,AA,Agu,Agv,Agw,Wk,Agx,Agy,Af2,Agz,Alb,Alc,Ku,AgB,AgC],[249,ArB,ArC,ArD,ArE,Aoo,ArF,Aoo,2210342458807670516756842995414833784,ArG,ArH,ArI,ArJ,ArK,ArL,1377842024288226241056771747017181579,ArM,Aon]⟩,⟨[Ags,AO,Ao,Aid,Ale,AA,Agu,Agv,Agw,Aa4,Agx,Agy,Af2,Agz,Alb,Alc,Yn,Alv,AgC],[5475,209797076977964674012389852398359857375,ArU,ArU,17660890837429909397329675329446389575,9171291789764631852051622334408241375,1543920668233850949995084063844993825,54438081549605535427073192114577920100,19204811505663760347324759393291383400,23325791579092051942561355335168182150,14950133343332057688754758017724953600,88805490865503352585170376596055314500,8537689196014261384963778713670118396,2177523261984221417082927684583116804,1682343117370135259803510761506185875,2085091406571092199409395583378188900,50300177671307535785280691159565421450,12444647342822195821654970120509525200,28656729209585619102522846585903425175]⟩,⟨[Ags,Aah,WG,AO,Agl,Fc,Aa4,AlA,Aja,Af2,Sn,Amc,Nz,P8,AK,Amd,XH,AI],[9,Apq,Apr,410393274904707936578612332235496448,Asc,Asd,App,-121095733141742150959987846234385408,ApA,AoO,Ase,Aoa,Aps,Asc,638582764737082421084503485469075200,Asf,Asd,434753784989352389444290172424953600]⟩,⟨[AmE,AA,AP,Au,AH,Bn,Af,AB,Be,AaT,EK,Bk,MD,YF,Aby,AbA,G2,Gg,OO],[295800,Auf,Aug,Auh,Aui,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Auq,Aur,Aus,Aut,401359094467125219038564119394146067025,Auu,Auv]⟩,⟨[AmE,AA,AP,Ag,Bn,Af,AB,Bb,YA,Be,EK,Bk,MD,YF,Aby,AbA,G2,Gg,Cp],[4200,117317383818750781274540314998728937600,97324901375548294465835394298866227950,53252342440387330560066230757693811150,21941532426875370201963164344496173000,13347999609833574805196911298329964600,2000480636446613586805618715999795950,Auw,26824345941435108402757270067880269925,Auw,102481171307328514905477509157956073200,3885066133595969722635954955208131600,1729805572550264843013102373035445203,1072973837657404336110290802715210797,1555679143089472107007038953709400200,2938383504197168706741676613101712400,30545666778982712056766100397962775400,3773313218799917004721428174499456800,35039729426269352870514815964773888000]⟩,⟨[AmE,AA,AP,Au,AH,Bn,Af,AB,Be,AaT,EK,Bk,MD,YF,AbA,G4,I7,AmF,OO],[295800,Auf,Aug,Auh,Aui,Auj,Auk,Aul,Aum,Aun,Auo,Aup,Auq,Aur,Aut,510923354116140897432059862848250966825,Aus,Auu,Auv]⟩,⟨[AmE,AA,AP,Av,Ag,Bn,Af,Bb,YA,Be,EK,Bk,MD,YF,AbA,G4,I7,AmF,Cp],[15,418990656495538504551929696424031920,340444359782506003139392055653094400,400096127289322717361123743199959190,468825311649304501591019145291735190,49784321003888985195502462430346390,76249721984357246972926379151175530,AoW,85084374952732814366245864263859200,AoW,366004183240458981805276818421271690,13875236191414177580842696268600470,6606551466918077350790855342840832,3403374998109312574649834570554368,10494226800704173952648845046791830,114647664007400657727761211970257770,5555996939605257525025139120390715,13476118638571132159719386337498060,ApG]⟩,⟨[AmE,AA,AP,Av,Ag,AH,Bn,CH,AB,Be,Fb,AaT,Bk,MD,YF,Aby,AbA,AmG,OO],[4350,119720429263555547322517866433224015300,101631743011784683988801496214281984000,46837480501505493974423104839538666525,111542361878398355839618853638670021825,11256121621722574455465112376965030600,36549872466591407328844364058641356800,3136532673776677262208733885224485700,1101177889745945138033883809940469575,21754792212535617776310555519156237900,1786861120150618997541745529745241500,600566928370665980114638754981379475,10229905008429758336478322462538053700,2326334423622103737467746870102483704,576544251235839340910053204782124296,1611239112485524682257290344913307350,3043325772204210446268165063569630700,3908074405185628326318622037874437400,4654564884689735128525455408482938050]⟩]
theorem Awf:WidePrice73.allOkay73 18 Awe=true:=by decide +kernel
@[reducible] def Awg:List FQ.C:=[⟨[Ags,AO,Ag,Ao,Aid,Ale,AA,Alf,Agw,Iu,Aa4,Alg,Agx,Af2,Alh,Ali,Alj,Sn,AgB,Alk],[3825,147649190136385270864131941911951334400,65974119957846598080313786282856503200,ArN,ArN,29956755030566720024292920581266456700,6201111436684477903976827389512322300,ArO,40484928220758643334970083517655668400,ArO,16296100966214995192748344138268182050,428286303561441716502619300806006700,13954004769012854922643428635015207100,7074815495949819005642170763156575968,411154851418984047842514528773766432,1175335602546258880136699299134458625,1456707695001721947532591434962844300,23884252215763851623376433776351196350,8694205677862082012389088714328572400,2632043297547980827669290734097302925]⟩]
theorem Awh:WidePrice73.allOkay73 19 Awg=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.Pay73J5
open ProximityPrize.SubmissionBinaryLower.Pay73J5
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
theorem P128Price73x294m0:RulesB72 .p 128 ⟨38105312,38105312,-24986880,0,18236576,-18236576,-4504032,0,2407198,24986880,925248,0,-6981426,0,0,230308,1048417⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hX
  have x:=h.limit
  have d:=h.pay.pos
  have u3:=h.q.he.2
  have u4:=h.q.he.1
  have u5:=h.pay.floor
  have u6:=h.q.hv.1
  have u7:=h.q.hi
  have u9:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,s,k0,w0⟩|⟨o,s,k0,w0,z0⟩|⟨o,s⟩|⟨o,s,k0⟩|⟨o,s⟩|⟨o,s,k0⟩|⟨o,s,k0⟩|⟨o,s⟩
  ·exact q12 AvH 0 J m u7 d re un ezr erz boost0 k0 w0
  ·exact q12 AvH 1 J m u7 d re un ezr erz boost0 k0 z0
  ·rcases h.noGPay with j|⟨j,e0⟩|j
   ·exact q15 AvN 2 J m n u6 u9 d ut ez az hz.hw boost0 boost1 o s j
   ·exact q15 AvN 0 J m n h.q.ha x d ez ezr erz az boost0 boost1 o s e0
   ·rcases h.zeros60 with ⟨y,g0⟩|⟨y,g0⟩|⟨y,g0,j0,t⟩|⟨y,g0,j0,t⟩|⟨y,g0,j0,t⟩|⟨y,g0,j0,t⟩|⟨y,g0,j0,t⟩
    ·exact q15 AvN 0 J m n h.q.ha x d ez ezr erz az boost0 boost1 o s g0
    ·exact q14 AvL 0 J m n u3 x d u5 ezr erz boost0 o s j g0
    ·rcases h.zero67plus with l|l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 1 y l;exact q14 AvL 1 J m n u3 u9 x u5 ezr erz boost0 o s j l;exact q14 AvL 2 J m n x re av erz az boost0 o s j0 t l;rcases step53 r (21) with c0|c0;rcases splitGap53 h.q.hp (by decide) (10) with f0|f0;exact q15 AvN 3 J m n u4 u7 u6 x ut erz boost0 o s y l f0;exact q2 Avv 0 u4 c0 f0;rcases splitGap53 (remAeps73 a) (by decide) (21) with f0|f0;exact q16 AvR 0 J m n u5 ut ay erz az boost0 o s y t l c0 f0;rcases step53 a (44) with m0|m0;rcases step53 p (138) with r0|r0;rcases step53 k (31) with y0|y0;exact q15 AvN 4 J m n u4 u6 ut erz boost0 o s y l c0 m0 y0;exact q15 AvN 5 J m n u3 u7 u5 ut erz boost0 o s y l c0 y0;rcases step53 k (31) with y0|y0;exact q14 AvL 3 J m n u4 u6 ut erz boost0 o s y c0 r0 y0;exact q16 AvR 1 J m n u6 u5 ut ya erz boost0 o s y l c0 f0 y0;exact q15 AvN 6 J m n u4 u6 u5 ut ez erz boost0 o s y c0 m0;exact q14 AvL 4 J m n u4 u7 u6 h.q.hr x um erz boost0 o s l0;exact q15 AvN 7 J m n u4 x d ut erz az boost0 boost1 o s j0 l;exact q15 AvN 8 J m n u4 x d ut erz az boost0 boost1 o s t l;exact q15 AvN 9 J m n u4 x ut erz az boost0 boost1 o s j0 t l
    ·exact q15 AvN 10 J m n u3 x h.oddLimit yn ez ezr erz boost0 o s j t
    ·exact q15 AvN 11 J m n u3 x d ut erz az boost0 boost1 o s j0 t
    ·rcases h.vCases with l|⟨l,l0,q0,o0,t0,a1⟩
     ·rcases h.zero67 with c0|c0|c0|⟨c0,p0⟩|c0|c0|c0;exact q1 Afw 1 y c0;exact q14 AvL 0 J m n u3 x d u5 ezr erz boost0 o s j c0;exact q15 AvN 12 J m n x d uv rb erz boost0 boost1 o s j t c0;exact q15 AvN 13 J m n u4 x ut ezr erz boost0 boost1 o s j t p0;exact q15 AvN 14 J m n u4 x d ut ur erz boost0 boost1 o s t c0;exact q15 AvN 15 J m n u4 x d ut av erz boost0 boost1 o s t c0;exact q15 AvN 16 J m n u4 x d ut av erz boost0 boost1 o s t c0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact q14 AvL 5 J m n u7 u9 ezr boost0 o s j t l0 ve vr
    ·rcases h.vCases with l|⟨l,l0,q0,o0,t0,a1⟩
     ·exact q15 AvN 17 J m n u3 x ut ez ezr boost0 o s j y t l
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact q15 AvN 18 J m n ue rb ez ezr erz boost0 boost1 o s t l0 vr
  ·exact q15 AvN 19 J m n u3 x d u5 rb ezr erz az boost0 boost1 o k0
  ·rcases h.noGPay with j|⟨j,e0⟩|j;exact q15 AvN 20 J m n u6 u9 x d ut ez az boost0 boost1 o s j;exact q15 AvN 1 J m n x d re rb ezr erz az boost0 boost1 o s e0;rcases h.zeros60 with ⟨y,g0⟩|⟨y,g0⟩|⟨y,g0,j0,t⟩|⟨y,g0,j0,t⟩|⟨y,g0,j0,t⟩|⟨y,g0,j0,t⟩|⟨y,g0,j0,t⟩;exact q15 AvN 1 J m n x d re rb ezr erz az boost0 boost1 o s g0;exact q14 AvL 6 J m n u3 h.b0 h.so x d ez ezr boost0 o s j g0;exact q15 AvN 21 J m n u3 x d u5 ut erz az boost0 boost1 o s t;exact q15 AvN 22 J m n u3 h.q.ha x rb ezr erz boost0 boost1 o s j t;exact q15 AvN 23 J m n u3 h.q.hs d ut erz az boost0 boost1 o s j0 t;exact q15 AvN 24 J m n u3 x uv rb ez ezr boost0 boost1 o s j t;exact q14 AvL 7 J m n u3 x uv ez ezr erz boost0 o s j t
  ·exact q14 AvL 8 J m u3 h.q.hs h.b0 h.so d u5 av ezr kwz boost0 o s k0
  ·exact q15 AvN 25 J m n h.q.hs h.b0 h.so d u5 ut av ez kwz boost0 boost1 o k0
  ·exact q13 AvJ 0 J m n u3 u7 d uv uk ez kwz boost0 o s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.1
  have m:=h.pay.pos
  have n:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨o,s⟩|⟨o,s,k0⟩|⟨o,s,k0⟩|⟨o,s⟩;exact q16 AvR 2 J h.q.hc h.q.hX l h.q.hK h.b0 h.so m n ut uv av hg gr boost0 boost1 s;exact q16 AvR 3 J h.q.hc h.q.hX l h.b0 h.so m n ut uv av hg gr boost0 boost1 s k0;rcases hf with j|j;exact q15 AvN 26 J h.q.hc h.q.hX l h.q.hs h.b0 h.so m n uv av hg boost0 o k0 j;exact q15 AvN 27 J h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.so m av hg ie hw boost0 o k0 j;exact q15 AvN 28 J h.q.hX l h.q.ha h.b0 n uv cm ie ef gr her hw boost0 o s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.1
  have m:=h.pay.pos
  have n:=h.pay.floor
  have s:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;exact q16 AvR 4 J s l h.q.ha h.q.hs h.b0 h.so m n av hg hs boost0 xmu wax0 wax1 j;exact q17 AvT 0 J s l h.b0 h.so m n ut av hg hs rv boost0 boost1 xmu wax0 wax1 j;rcases nu with j|j;exact q16 AvR 5 J s l h.q.ha h.q.hs h.b0 h.so m n av hg hs boost0 xmu wax0 wax3 j;exact q17 AvT 1 J s l h.b0 h.so m n ut av hg hs rv boost0 boost1 xmu wax0 wax3 j;rcases nu with j|j;exact q17 AvT 2 J s l h.q.ha h.q.hs h.b0 h.so m av rb hg hs boost0 boost1 xmu wax0 wax3 j;exact q17 AvT 3 J s l h.b0 h.so m n ut av hg hs rv boost0 boost1 xmu wax0 wax3 j;exact q13 AvJ 1 J l h.q.hi m ur cm ie hs rv boost0 g0x0 wax1 wax2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact q16 AvR 6 J l h.q.ha h.q.hs h.b0 h.so m n av cm hs hX boost0 xmu g0x0 y j;exact q17 AvT 4 J l h.b0 h.so h.limit m n av cm rb hs rv boost0 boost1 xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=high.eq
  have x:=h.pay.pos
  have o:=h.q.he.1
  have d:=high.w2
  have u2:=high.w5
  have u3:=h.q.hi
  have u5:=h.q.ha
  have u6:=h.q.hc
  have u7:=h.pay.floor
  have v1:=h.q.hv.1
  have v2:=h.q.he.2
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
   ·exact q15 AvN 29 J u6 o h.q.hs h.b0 h.so x u7 av hg la t boost0 wax0 wax2 wax3
   ·exact q15 AvN 30 J u6 o u5 h.q.hs h.b0 h.so x u7 av hg t boost0 wax0 wax1 wax2
   ·exact q15 AvN 31 J u6 n v1 u5 h.b0 h.so x av hg ie hw t boost0 wax0 wax2
   ·exact q15 AvP 0 J u6 n o h.q.hs h.b0 h.so x u7 av hg la t boost0 wax0 wax1
   ·rcases step53 r (102) with j|j;exact q15 AvP 1 J u6 v1 u5 h.b0 h.so x av hg ie t boost0 wax0 wax2 wax3 j;rcases h.vCases with a0|⟨a0,g0,j0,d0,s0,v0⟩;rcases h.uCases with l|⟨l,l0,q0,o0,t0⟩;rcases splitGap53 h.q.hp (by decide) (51) with c0|c0;exact q14 AvL 9 J u3 h.b0 h.so x cm boost0 g0x0 wax0 wax2 wax3 j a0 l c0;exact q14 AvL 10 J o u3 h.b0 h.so x cm ie boost0 g0x0 wax0 wax2 wax3 l c0;rcases step53 k (77) with c0|c0;exact q15 AvP 2 J u6 v1 h.b0 h.so x av hg ie t boost0 wax0 wax2 wax3 q0 c0;exact q15 AvP 3 J u6 o u3 x av hg t boost0 wax0 wax2 wax3 a0 q0 c0;rcases splitGap53 h.q.hp (by decide) (51) with l|l;exact q6 AvB 0 v2 hg t wax0 g0 d0 l;exact q15 AvP 4 J o u3 x av cm ie boost0 g0x0 wax0 wax2 wax3 g0 d0 l
   ·rcases step53 r (89) with j|j;exact q15 AvP 5 J u6 o v1 u5 h.b0 x av hg la t boost0 wax0 wax1 wax2 j;rcases h.vCases with a0|⟨a0,g0,j0,d0,s0,v0⟩;rcases h.uCases with l|⟨l,l0,q0,o0,t0⟩;rcases step53 k (83) with c0|c0;exact q14 AvL 11 J o v1 h.b0 h.so x cm boost0 g0x0 wax0 wax1 wax2 j l c0;exact q14 AvL 12 J u3 x cm ie boost0 g0x0 wax0 wax1 wax2 j a0 l c0;exact q15 AvP 6 J u6 o u3 h.b0 h.so x av hg t boost0 wax0 wax1 wax2 a0 q0;exact q15 AvP 7 J u6 u3 h.b0 h.so x un av hg ie t boost0 wax0 wax1 wax2 d0
   ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,i0,s⟩|⟨j,m,i0,s⟩|⟨j,m,i0,s,n0⟩|⟨j,m,i0,s,n0⟩;exact q16 AvR 7 J n o u5 x av cm lm d u2 boost0 boost1 g0x0 wax0 wax2 m;exact q15 AvP 8 J n u3 u7 av cm t d u2 boost0 g0x0 wax0 wax2 m s;exact q16 AvR 8 J n u7 ut cm lm lb d u2 boost0 boost1 g0x0 wax0 wax2 m s;exact q15 AvP 9 J n o x av cm lm d u2 boost0 g0x0 wax0 wax2 s n0;exact q15 AvP 10 J n o x av cm lm d u2 boost0 g0x0 wax0 wax2 s n0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,m⟩|⟨j,m,i0,s⟩|⟨j,m,i0,s⟩|⟨j,m,i0,s,n0⟩|⟨j,m,i0,s,n0⟩;exact q16 AvR 9 J n o u5 x av cm lm d u2 boost0 boost1 g0x0 wax0 wax1 m;rcases splitGap53 h.q.hp (by decide) (42) with a0|a0;exact q15 AvP 11 J n u5 av cm t d boost0 g0x0 wax0 wax1 m i0 s a0;rcases h.vCases with l|⟨l,l0,q0,o0,t0,a1⟩;exact q16 AvR 10 J n o u3 ut cm t boost0 g0x0 wax0 wax1 j m s a0 l;exact q15 AvP 12 J n u3 av cm ie t d boost0 g0x0 wax0 wax1 s l l0;rcases h.vCases with a0|⟨a0,g0,j0,d0,s0,v0⟩;rcases h.highCash64 high with ⟨l,l0⟩|l|⟨l,l0,q0,o0⟩|⟨l,l0,q0,o0⟩;exact q16 AvR 11 J n u5 u7 av cm lb d u2 boost0 boost1 g0x0 wax0 wax1 m l0;rcases splitGap53 h.q.hp (by decide) (42) with c0|c0;exact q15 AvP 13 J u6 n v2 u5 av lm d u2 boost0 wax0 wax1 m s c0;exact q16 AvR 12 J n u3 ut cm t d boost0 g0x0 wax0 wax1 j m s l c0;exact q16 AvR 13 J n u3 ut cm t d boost0 g0x0 wax0 wax1 j m l0 q0 o0;rcases step53 e (0) with c0|c0;exact q3 Avx 0 u3 ie m c0;rcases step53 p (1014) with f0|f0;rcases step53 k (138) with m0|m0;exact q8 AvD 0 v2 h.q.hv.2 lm t g0x0 wax0 m m0;rcases step53 a (3) with r0|r0;exact q16 AvR 14 J n v2 ut cm t boost0 g0x0 wax1 eq7 j a0 o0 f0 m0 r0;exact q16 AvR 15 J n ut cm t u2 boost0 g0x0 wax0 wax1 j m a0 o0 c0 r0;rcases step53 a (2) with m0|m0;exact q16 AvR 16 J n v2 u3 ut cm lm t boost0 g0x0 wax0 wax1 j a0 o0 m0;exact q15 AvP 14 J u6 n u3 ut cm lm t boost0 wax1 j a0 c0 f0 m0;exact q15 AvP 15 J n v2 u3 av cm t d boost0 g0x0 wax0 wax1 s a0 g0;exact q15 AvP 16 J n o u5 av cm ie lm u2 boost0 g0x0 wax0 wax1 s n0;exact q15 AvP 17 J n o v1 h.q.hv.2 av cm d u2 boost0 g0x0 wax0 wax1 s n0
    ·rcases h.mains60 high with ⟨j,m⟩|⟨j,m,i0,s⟩|⟨j,m,i0,s⟩|⟨j,m,i0,s,n0⟩|⟨j,m,i0,s,n0⟩;exact q16 AvR 17 J n o u5 x av cm lm d u2 boost0 boost1 g0x0 wax1 ge8 m;exact q15 AvP 18 J n u3 u7 av cm t d u2 boost0 g0x0 wax1 ge8 m s;exact q16 AvR 18 J n u3 u7 ut cm lm d u2 boost0 boost1 g0x0 wax1 ge8 m s;exact q15 AvP 19 J n o x av cm lm d u2 boost0 g0x0 wax1 ge8 s n0;exact q15 AvP 20 J n o x av cm lm d u2 boost0 g0x0 wax1 ge8 s n0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q15 AvP 21 J n o u5 h.b0 h.so x u7 av t d u2 boost0 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with j|⟨j,m,i0⟩|j;exact q15 AvP 22 J n o u5 h.b0 h.so x u7 av t u2 boost0 g0x0 g0x1 y j;exact q15 AvP 23 J o u3 h.b0 h.so x av lm t d boost0 g0x0 g0x1 y j i0;exact q15 AvP 24 J n o h.b0 h.so x u7 av lm d u2 boost0 g0x0 g0x1 y j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact q15 AvP 25 J n o h.b0 h.so x u7 av cm la t d u2 boost0 g0x1 y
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
theorem P256Price73x342m0:RulesB72 .p 256 ⟨34011568588247107126653562977125632,34011568588247107126653562977125632,-51382476219495947300932582589556480,0,38601095460492881271668481545608192,-38601095460492881271668481545608192,-8191853886757291884249182475465728,0,4260418553258822272613946179939394,0,1957116430684654393067891579589632,0,-16009594656826847957510876807162824,0,307277281711440230101097855982865,380838613072345607198063120251724,2272994948460675035918716003746032⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.limit
  have u0:=h.pay.pos
  have u1:=h.q.hv.2
  have u3:=h.q.hv.1
  have u5:=h.q.he.1
  have u7:=h.q.he.2
  have u8:=h.q.hi
  have v0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,s,k0,w0⟩|⟨o,s,k0,w0,z0⟩|⟨o,s⟩|⟨o,s,k0⟩|⟨o,s⟩|⟨o,s,k0⟩|⟨o,s,k0⟩|⟨o,s⟩
  ·exact w13 AvV 0 J m u8 u0 re un ezr erz boost0 s k0 w0
  ·exact w13 AvV 1 J m u8 u0 re un ezr erz boost0 s k0 z0
  ·rcases h.noGPay with j|⟨j,e0⟩|j;exact w16 Av3 7 J m n t u3 u1 u0 ut ez az hz.hw boost0 boost1 o s j;exact w16 Av3 2 J m n t u1 y u0 re ut ez az boost0 boost1 o s e0;rcases h.zeros60 with ⟨x,g0⟩|⟨x,g0⟩|⟨x,g0,j0,d⟩|⟨x,g0,j0,d⟩|⟨x,g0,j0,d⟩|⟨x,g0,j0,d⟩|⟨x,g0,j0,d⟩;exact w16 Av3 2 J m n t u1 y u0 re ut ez az boost0 boost1 o s g0;exact w15 AvZ 1 J m n t u5 u3 y u0 ez ezr boost0 o s j g0;rcases h.zero67plus with l|l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 1 x l;exact w15 AvZ 2 J m n t u7 u3 u1 y v0 ezr boost0 o s j l;exact w15 AvZ 3 J m n t u1 y re av erz boost0 o s j0 d l;rcases step53 a (87) with c0|c0;rcases step53 r (42) with f0|f0;exact w16 Av3 8 J m n t u5 u3 u1 y ut erz boost0 o s x l f0;exact w16 Av3 9 J m n t u5 u3 u1 ut erz boost0 o s x l c0 f0;exact w16 Av3 10 J m n t u5 u3 y v0 ut ez erz boost0 o s x c0;exact w15 AvZ 4 J m n t u1 y u0 re ezr boost0 o s j0 d l;exact w16 Av3 11 J m n t u5 u3 u1 h.q.hr y ut az boost0 boost1 o s l;exact w16 Av3 12 J m n t u1 y u0 re ut erz boost0 boost1 o s j0 l;exact w16 Av3 13 J m n t u5 u3 u1 y ut erz boost0 boost1 o s d l;exact w16 Av3 14 J m n t u5 y re ut ez ezr boost0 boost1 o s j d;exact w16 Av3 15 J m n t u5 u3 y ut ez az boost0 boost1 o s j0 d;rcases h.zero67 with l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 1 x l;exact w15 AvZ 5 J m n t u7 u3 u1 h.b0 h.so y ezr boost0 o s j l;exact w16 Av3 16 J m n t u1 h.q.ha h.q.hs y ut erz boost0 boost1 o s d l;exact w16 Av3 17 J m n t u1 y re ut ezr boost0 boost1 o s d l l0;exact w16 Av3 18 J m n t u1 y re ut ezr erz boost0 boost1 o s d l;exact w16 Av3 19 J m n t u1 y re ut av erz boost0 boost1 o s d l;exact w16 Av3 20 J m n t u1 y re ut av erz boost0 boost1 o s d l;exact w16 Av3 21 J m n t u5 u3 h.q.hr y ut ez boost0 o s j x d
  ·exact w16 Av3 22 J m n t h.q.ha y u0 ue rb ez ezr az boost0 boost1 o k0
  ·rcases h.noGPay with j|⟨j,e0⟩|j;exact w16 Av3 23 J m n t u3 u1 y u0 ut ez az boost0 boost1 o s j;exact w16 Av3 3 J m n t u1 y u0 re ut ez az boost0 boost1 o s e0;rcases h.zeros60 with ⟨x,g0⟩|⟨x,g0⟩|⟨x,g0,j0,d⟩|⟨x,g0,j0,d⟩|⟨x,g0,j0,d⟩|⟨x,g0,j0,d⟩|⟨x,g0,j0,d⟩;exact w16 Av3 3 J m n t u1 y u0 re ut ez az boost0 boost1 o s g0;exact w15 AvZ 6 J m n t u5 u3 y u0 ez ezr boost0 o s j g0;exact w16 Av3 24 J m n t u3 u1 y u0 ut erz hz.hw boost0 boost1 o s d;exact w16 Av3 25 J m n t u5 h.q.ha y ut ez ezr boost0 boost1 o s j d;exact w16 Av3 26 J m n t u3 u1 u0 ut erz boost0 boost1 o s j0 d;exact w16 Av3 27 J m n t u5 u3 h.q.ha y ut ez boost0 boost1 o s j d;exact w15 AvZ 7 J m n t u5 u3 h.q.hr y um ez boost0 o s j d
  ·exact w14 AvX 0 J m n u7 u8 h.q.hK u0 ez ezr kwz boost0 o s k0
  ·exact w15 AvZ 8 J m n t h.q.hs u0 v0 av ue ez ezr kwz boost0 o k0
  ·rcases h.fix with j|⟨j,e0,i0⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with x|x
    ·exact w15 AvZ 9 J m n t u7 u0 ut uk ez kwz boost0 o s j x
    ·rcases h.neg hz with l|⟨l,l0⟩
     ·rcases h.vCases with c0|⟨c0,p0,b1,c1,e1,g1⟩
      ·exact w15 AvZ 10 J m n t u7 u8 h.b0 h.so u0 ut boost0 s j x l c0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
       exact w15 AvZ 11 J m n t h.b0 h.so u0 v0 av boost0 o s l p0 c1 ve
     ·rcases h.vCases with c0|⟨c0,p0,b1,c1,e1,g1⟩
      ·exact w15 AvZ 12 J m n t u7 u8 u0 ut boost0 s j x l l0 c0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv c0
       exact w16 Av3 28 J m n t u8 u0 v0 ut av kz boost0 o s j l0 ve
   ·rcases h.uCases with x|⟨x,g0,j0,d,s0⟩;rcases splitGap53 h.q.hp (by decide) (63) with l|l;exact q6 AvB 1 u3 ez kwz o l;exact w14 AvX 1 J m n t u7 u8 h.b0 h.so u0 kwz boost0 s e0 x l;rcases h.cash67 with l|⟨l,l0⟩;exact q2 Afy 12 ut x l;exact w16 Av3 29 J m n t u7 h.b0 h.so uk ez kwz boost0 boost1 o s x j0 l0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.q.he.2
  have x:=h.pay.pos
  have y:=h.q.hv.2
  have d:=h.pay.floor
  have u1:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨o,s⟩|⟨o,s,k0⟩|⟨o,s,k0⟩|⟨o,s⟩;rcases hf with j|j;exact w16 Av3 30 J h.q.hc h.q.hL n t y h.q.hK x uv hg lf boost0 boost1 o s j;exact w16 Av3 31 J h.q.hc h.q.hL n t y u1 h.b0 h.so x d av hg boost0 o s j;exact w16 Av5 0 J h.q.hL n t y u1 h.b0 h.so x d uv cm gr her boost0 s k0;rcases hf with j|j;exact w16 Av5 1 J h.q.hc n t h.q.hi h.q.hK x ut ie her boost0 boost1 o s k0 j;rcases h.vCases with a0|⟨a0,g0,j0,d0,s0,v0⟩;rcases h.uCases with l|⟨l,l0,q0,o0,t0⟩;rcases h.bucket hg with m|⟨m,p0⟩|⟨m,p0⟩|⟨m,p0⟩;rcases step53 k (128) with f0|f0;exact w16 Av5 2 J n u1 h.b0 x cm ef her boost0 o s k0 j a0 l m f0;exact w15 AvZ 13 J n t h.q.hi x cm her boost0 o s k0 a0 l m f0;exact w17 Awb 1 J n t y u1 h.b0 x av ef lf boost0 boost1 o s k0 j m p0;exact w16 Av5 3 J n t y u1 h.b0 h.so x d av boost0 o s k0 j m p0;exact w16 Av5 4 J n t y u1 h.b0 x d av ef boost0 o s k0 j m p0;rcases splitGap53 h.q.hp (by decide) (128) with m|m;exact w16 Av5 5 J h.q.hc n t y h.b0 x av hg ef boost0 o s k0 j q0 m;exact w17 Awb 2 J n t h.b0 h.so x d ut uv cm boost0 boost1 o s k0 j q0 m;rcases step53 r (257) with l|l;exact q5 AfE 5 hg o j g0 d0 l;rcases h.bucket hg with m|⟨m,p0⟩|⟨m,p0⟩|⟨m,p0⟩;rcases splitGap53 h.q.hp (by decide) (128) with f0|f0;exact q2 Avv 1 t l f0;exact w16 Av5 6 J n t y h.b0 h.so x d av cm boost0 o s k0 g0 m f0;exact w17 Awb 3 J n t y h.b0 x av ef lf boost0 boost1 o s k0 j g0 m p0;exact w16 Av5 7 J n t y h.b0 h.so x d av boost0 o s k0 j g0 m p0;exact w16 Av5 8 J n t y h.b0 x d av ef boost0 o s k0 j g0 m p0;exact w16 Av5 9 J h.q.hL n t y x d uv av cm gr her hw boost0 o s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have x:=h.pay.floor
  have o:=h.q.hv.2
  have d:=h.q.hc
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
   ·rcases nu with j|j;exact w17 Awb 4 J d m o h.q.ha h.b0 h.so n x av hg hs boost0 lmu xmu wax0 wax1 j;exact w18 Awf 1 J d m o h.b0 h.so n x ut av hg hs boost0 boost1 lmu xmu wax0 wax1 j
   ·rcases nu with j|j;exact w17 Awb 5 J d m o h.q.ha h.b0 h.so n x av hg hs boost0 xmu wax0 wax1 wax3 j;exact w18 Awf 2 J d m h.b0 h.so n x ut av hg hs rv boost0 boost1 xmu wax0 wax1 wax3 j
   ·rcases nu with j|j;exact w17 Awb 6 J d m o h.q.ha h.b0 h.so n x av hg hs boost0 lmu xmu wax0 wax3 j;exact w18 Awf 3 J d m h.q.hs n x ut av hg hs rv boost0 boost1 lmu xmu wax0 wax3 j
   ·rcases nu with j|j
    ·exact w19 Awh 0 J m o h.b0 h.so h.limit n h.oddLimit av yn cm rb hs boost0 boost1 lmu xmu g0x0 wax2 j
    ·rcases h.vCases with a0|⟨a0,g0,j0,d0,s0,v0⟩
     ·rcases h.uCases with l|⟨l,l0,q0,o0,t0⟩;rcases nearDiv53 nuq with s|⟨s,p0⟩;exact w18 Awf 0 J m h.q.hs n x ut av cm hs rv boost0 boost1 g0x0 wax0 wax1 wax2 j s;rcases step53 k (0) with f0|f0;exact w15 AvZ 14 J h.q.hs h.b0 h.so n re cm ie hk boost0 g0x0 wax0 wax1 wax2 l f0;exact w15 AvZ 15 J m h.q.hi n ue cm hk boost0 g0x0 wax0 wax1 wax2 a0 f0;rcases nearDiv53 nuq with s|⟨s,p0⟩;exact w18 Awf 0 J m h.q.hs n x ut av cm hs rv boost0 boost1 g0x0 wax0 wax1 wax2 j s;rcases h.cash67 with f0|⟨f0,u0⟩;exact q1 Afw 0 l0 f0;exact w17 Awb 7 J m o n av uk cm hk boost0 boost1 g0x0 wax1 wax2 a0 o0 s u0
     ·have vr:=hv a0
      rcases nearDiv53 nuq with l|⟨l,l0⟩;exact w17 Awb 8 J m h.b0 h.so n x av cm hs rv boost0 g0x0 wax0 wax1 wax2 j g0 l;rcases splitGap53 h.q.hp (by decide) (0) with s|s;exact q2 Afy 1 m vr s;exact w16 Av5 10 J m o h.b0 h.so n x av cm hk boost0 g0x0 wax1 wax2 g0 l s
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact w16 Av5 11 J m h.q.hi o h.q.hr h.q.ha n um cm hs hL hX boost0 g0x0 y j;exact w18 Awf 4 J m h.b0 h.so h.limit n x ut av cm hs rv boost0 boost1 lmu xmu g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=high.eq
  have x:=h.q.hL
  have o:=h.pay.pos
  have d:=h.q.hX
  have u2:=h.q.hv.2
  have u5:=h.q.ha
  have u6:=h.q.hv.1
  have u8:=high.w2
  have u9:=high.w5
  have v1:=h.q.hc
  have v2:=h.q.hi
  have v3:=h.pay.floor
  have v5:=h.q.hp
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
   ·exact w16 Av5 12 J v1 m u2 u5 h.q.hs o av hg hw n boost0 wax0 wax1 wax2 wax3
   ·exact q8 AfK 5 u6 u2 u5 h.b0 h.so hg hw n wax0
   ·rcases step53 r (255) with j|j;exact q8 AfM 0 u6 u2 u5 h.b0 h.so hg n wax0 j;rcases h.uCases with t|⟨t,g0,j0,d0,s0⟩;rcases splitGap53 v5 (by decide) (127) with l|l;exact q2 Avv 2 m j l;exact w16 Av5 13 J v1 d u6 u2 h.b0 h.so o av hg hw n boost0 wax0 wax1 wax2 l;exact q8 AfM 1 u6 u2 h.b0 h.so hg hw n wax0 j0
   ·exact w17 Awb 9 J v1 x d m u2 u5 h.b0 o av hg la lb n boost0 boost1 wax0 wax1
   ·rcases splitGap53 v5 (by decide) (101) with j|j;exact q9 AvF 0 m u6 u2 u5 h.b0 h.so hg n wax0 j;rcases h.vCases with t|⟨t,g0,j0,d0,s0,v0⟩;rcases h.uCases with l|⟨l,l0,q0,o0,t0⟩;exact w16 Av5 14 J v1 m v2 u5 h.b0 o la n boost0 wax0 wax1 wax2 wax3 j t l;exact w16 Av5 15 J v1 m u2 h.b0 h.so o v3 av hg n boost0 wax0 wax1 wax2 wax3 q0;rcases splitGap53 v5 (by decide) (102) with l|l;exact q6 AvB 2 m hg n wax0 g0 d0 l;exact w15 AvZ 16 J m v2 o av cm ie n boost0 g0x0 wax1 wax2 wax3 g0 l
   ·rcases step53 r (178) with j|j;exact q8 AfK 20 u6 u2 u5 h.b0 h.so hg n wax0 j;rcases h.vCases with t|⟨t,g0,j0,d0,s0,v0⟩;rcases h.uCases with l|⟨l,l0,q0,o0,t0⟩;rcases step53 i (0) with c0|c0;rcases step53 r (179) with f0|f0;exact w16 Av5 16 J v1 x u6 u5 h.b0 o av hg la n boost0 wax0 wax1 wax2 c0 f0;exact w15 AvZ 17 J x m v2 h.b0 h.so o cm boost0 g0x0 wax0 wax1 wax2 t l f0;rcases step53 k (165) with f0|f0;exact q8 AfK 19 u6 u2 u5 h.b0 h.so hg n wax0 f0;exact w15 AvZ 18 J x m o cm boost0 g0x0 wax0 wax1 wax2 j t l c0 f0;exact w16 Av5 17 J v1 x m h.b0 h.so o v3 av hg n boost0 wax0 wax1 wax2 t q0;rcases step53 r (180) with l|l;exact q5 AfE 1 hg n wax0 g0 d0 l;exact w16 Av5 18 J x m v2 u2 o ut cm n boost0 g0x0 wax1 wax2 g0 s0 l
   ·exact w16 Av5 19 J d m u6 u2 u5 v3 av cm lm n boost0 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,s⟩|⟨j,s,i0,h0⟩|⟨j,s,i0,h0⟩|⟨j,s,i0,h0,n0⟩|⟨j,s,i0,h0,n0⟩;exact w17 Awb 10 J x d h.q.he.1 u6 u2 h.q.hr um cm lm n boost0 boost1 g0x0 wax0 wax1 s;rcases splitGap53 v5 (by decide) (84) with t|t;exact w16 Av5 20 J v1 x d m u2 u5 av n u8 boost0 wax0 wax1 s h0 t;rcases step53 p (2078) with l|l;exact w17 Awb 11 J x d m u6 ut cm ie n boost0 g0x0 wax0 wax1 j i0 h0 l;rcases h.vCases with c0|⟨c0,p0,b1,c1,e1,g1⟩;rcases step53 a (0) with f0|f0;exact w17 Awb 12 J x d ut cm n boost0 g0x0 wax0 wax1 j s h0 t l c0 f0;rcases step53 k (277) with m0|m0;exact w17 Awb 13 J v1 x d m ut cm n boost0 wax0 wax1 j i0 l c0 f0 m0;exact w17 Awb 14 J v1 x d m v2 ut n boost0 wax1 eq7 j h0 l c0 f0 m0;exact w17 Awb 15 J x d m ut cm ie n boost0 g0x0 wax0 wax1 j i0 h0 t c0;rcases h.vCases with t|⟨t,g0,j0,d0,s0,v0⟩;rcases h.highCash64 high with ⟨l,l0⟩|l|⟨l,l0,q0,o0⟩|⟨l,l0,q0,o0⟩;exact w17 Awb 16 J x d m u2 u5 av cm lm u9 boost0 boost1 g0x0 wax0 wax1 s l0;rcases step53 b (0) with c0|c0;rcases step53 i (0) with f0|f0;exact w17 Awb 17 J x d m ut cm lm n boost0 g0x0 wax0 wax1 j h0 t l f0;exact q3 AfA 10 m u2 s f0;exact q4 AfC 1 m u2 h.bi s c0;exact w17 Awb 18 J x d m u2 ut cm n boost0 g0x0 wax0 wax1 j s l0 q0 o0;rcases step53 a (3) with c0|c0;rcases splitGap53 v5 (by decide) (85) with f0|f0;exact w17 Awb 19 J v1 x d m ut lm n boost0 g0x0 wax0 wax1 j s t o0 f0;exact w17 Awb 20 J x d m v2 ut cm ie n boost0 g0x0 wax0 wax1 j o0 c0 f0;rcases splitGap53 (remAeps73 a) (by decide) (1) with f0|f0;exact q2 Avv 3 ay c0 f0;rcases step53 b (0) with m0|m0;rcases step53 i (0) with r0|r0;exact w18 Awf 5 J x d m ut ya cm n u9 boost0 g0x0 wax0 wax1 j t o0 f0 r0;exact q3 AfA 3 m s t r0;exact q4 AfC 0 m h.bi s t m0;exact w17 Awb 21 J x d m u2 ut cm n u8 boost0 g0x0 wax0 wax1 j h0 t g0;exact w16 Av5 21 J x d m u6 u5 av cm ie lm u9 boost0 g0x0 wax0 wax1 h0;exact w17 Awb 22 J x d m ut cm ie lm u8 u9 boost0 boost1 g0x0 wax0 wax1 h0 n0
    ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,i0,h0⟩|⟨j,s,i0,h0⟩|⟨j,s,i0,h0,n0⟩|⟨j,s,i0,h0,n0⟩;exact w17 Awb 23 J x d h.q.he.1 u6 u2 h.q.hr um cm lm n boost0 boost1 g0x0 wax1 ge8 s;exact w16 Av5 22 J x d u6 u2 u5 av cm n boost0 g0x0 wax1 ge8 s i0 h0;exact w16 Av5 23 J x d m v2 u2 um av cm lm u9 boost0 g0x0 wax1 ge8 h0;exact w16 Av5 24 J x d m u6 u5 av cm ie lm u9 boost0 g0x0 wax1 ge8 h0;exact w17 Awb 24 J x d m ut cm ie lm u8 u9 boost0 boost1 g0x0 wax1 ge8 h0 n0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 Av5 25 J x d m u5 h.b0 o v3 av la n u8 u9 boost0 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with j|⟨j,s,i0⟩|j;exact w16 Av5 26 J x d m h.b0 h.so o av la n u8 boost0 g0x0 g0x1 y j;rcases h.vCases with t|⟨t,g0,j0,d0,s0,v0⟩;rcases splitGap53 v5 (by decide) (255) with l|l;exact w15 AvZ 19 J m u2 u5 o av lm u9 boost0 g0x0 g0x1 y s i0 l;rcases h.uCases with c0|⟨c0,p0,b1,c1,e1⟩;rcases h.highCash64 high with ⟨f0,u0⟩|f0|⟨f0,u0,h1,i1⟩|⟨f0,u0,h1,i1⟩;rcases splitGap53 h.modT (by decide) (0) with m0|m0;exact q2 Afy 0 c0 f0 m0;exact w17 Awb 0 J m h.b0 o un av la n u8 boost1 g0x1 y j s i0 l u0 m0;rcases h.mains60 high with ⟨m0,x0⟩|⟨m0,x0,d1,f1⟩|⟨m0,x0,d1,f1⟩|⟨m0,x0,d1,f1,j1⟩|⟨m0,x0,d1,f1,j1⟩;rcases splitGap53 h.modT (by decide) (0) with r0|r0;exact q4 Avz 0 u6 av f0 m0 r0;exact w17 Awb 0 J m h.b0 o un av la n u8 boost1 g0x1 y j s i0 l x0 r0;rcases step53 r (512) with r0|r0;exact w16 Av5 27 J v2 u5 h.b0 h.so o cm lm boost0 y j s i0 t l c0 r0;exact w15 AvZ 20 J v2 o cm n boost0 g0x0 y s i0 t l c0 d1 r0;rcases step53 k (512) with r0|r0;exact w16 Av5 28 J m h.b0 h.so o ut boost0 g0x0 g0x1 y j s i0 l m0 x0 r0;exact w15 AvZ 21 J m v2 o cm boost0 g0x0 y j s i0 t l c0 r0;exact q9 AvF 1 m u6 h.b0 h.so ie lm g0x0 j f0 x0;exact w17 Awb 25 J h.q.he.1 u2 h.b0 h.so o ut lm boost0 g0x0 g0x1 y j s i0 l m0 x0;exact w17 Awb 26 J m o v3 ut n boost0 g0x1 y j s i0 t f0 u0 h1 i1;exact w17 Awb 27 J m v2 h.b0 h.so o ut n boost0 g0x0 g0x1 y j s i0 t f0 u0;rcases splitGap53 v5 (by decide) (256) with f0|f0;exact w15 AvZ 22 J m u2 o av lm u9 boost0 g0x0 g0x1 y s i0 b1 f0;exact w16 Av5 29 J m h.b0 h.so o v3 uv u8 boost0 g0x0 g0x1 y j s i0 b1 f0;rcases splitGap53 v5 (by decide) (256) with l|l;exact w15 AvZ 23 J m o av n u8 boost0 g0x0 g0x1 y s i0 t g0 l;exact w16 Av5 30 J u2 o v3 av n u8 boost0 g0x0 g0x1 y j s i0 g0 l;exact w16 Av5 31 J x d m u2 u5 o v3 av lm u9 boost0 g0x0 g0x1 y j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 Av7 0 J x d m u5 h.q.hs o v3 av cm n u8 u9 boost0 g0x1 y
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
theorem P512Price73x352m0:RulesB72 .p 512 ⟨27461692394263833887684802983152640,19059422861714085076456213544384512,-29282596235206324824694159578951680,4828002149899691636155149266345964,18535616933269201234833700438086676,-23363619083168892870988849704432640,-5189048313232681334246113886893076,0,27932710433035900303461979761602128,0,667328431001825995029379327559680,0,-8970891999464022994424227309795114,0,370399795973683835001675941359381,699615120046944930176589669786122,898407909238075477314625755833204⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have d:=h.limit
  have u2:=h.q.hv.2
  have u3:=h.q.he.1
  have u5:=h.q.hr
  have u6:=h.q.hv.1
  have u7:=h.pay.pos
  have u9:=hz.hw
  have v0:=h.q.ha
  have v2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,s,k0,w0⟩|⟨o,s,k0,w0,z0⟩|⟨o,s⟩|⟨o,s,k0⟩|⟨o,s⟩|⟨o,s,k0⟩|⟨o,s,k0⟩|⟨o,s⟩
  ·exact w14 AvX 2 J m h.q.hi u6 h.bi u7 re ezr erz boost0 o s k0 w0
  ·exact w14 AvX 3 J m h.q.hi u6 h.bi u7 re ezr erz boost0 o s k0 z0
  ·rcases h.noGPay with j|⟨j,e0⟩|j
   ·exact w16 Av7 1 J m n t u3 u6 h.so d u7 ut ez az boost0 boost1 o s j
   ·exact w16 Av3 4 J m n t u3 u6 v0 h.bi d ut ez az boost0 boost1 o s e0
   ·rcases h.zeros60 with ⟨x,g0⟩|⟨x,g0⟩|⟨x,g0,j0,y⟩|⟨x,g0,j0,y⟩|⟨x,g0,j0,y⟩|⟨x,g0,j0,y⟩|⟨x,g0,j0,y⟩
    ·exact w16 Av3 4 J m n t u3 u6 v0 h.bi d ut ez az boost0 boost1 o s g0
    ·exact w15 AvZ 24 J m n t v0 h.bi d u7 ez ezr erz boost0 o s j g0
    ·rcases h.zero67plus with l|l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 1 x l;exact w15 AvZ 25 J m n t v2 h.bi d u7 ez ezr erz boost0 o s y l;exact w16 Av7 2 J m n t u3 u6 h.bi re ut ez erz boost0 o s x y l;exact w16 Av3 0 J m n t u3 u6 u2 h.bi d ut erz boost0 o s x l;exact w15 AvZ 26 J m n t u3 u2 h.bi d re un ezr erz boost0 o s l;exact w16 Av7 3 J m n t u2 h.bi re ut erz u9 boost0 o s x j0 y l;exact w16 Av7 4 J m n t u3 u6 u2 u5 h.bi d ut erz boost0 o s x l;exact w16 Av3 1 J m n t u2 u5 h.bi d re ut erz u9 boost0 o s x l
    ·rcases h.zero67plus with l|l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 1 x l;exact w15 AvZ 27 J m n t v2 u6 u2 h.bi d ezr boost0 o s j l;exact w15 AvZ 28 J m n t u3 h.bi d re un ezr az boost0 o s y l;exact w16 Av7 5 J m n t u3 u6 h.bi d ut ez erz boost0 o s x l;exact w15 AvZ 0 J m n t u3 u2 h.bi d re ezr erz boost0 o s l l0;exact w15 AvZ 29 J m n t u3 u5 h.bi ez ezr erz u9 boost0 o s y l;exact w16 Av7 6 J m n t u3 u6 u5 h.bi d ut ez erz boost0 o s x l;exact w16 Av7 7 J m n t u3 u6 u2 u5 h.bi d ut erz boost0 o s x l
    ·exact w16 Av7 8 J m n t u3 u6 h.bi ut ez ezr erz boost0 o s x j0 y
    ·rcases h.vCases with l|⟨l,l0,q0,o0,t0,a1⟩
     ·rcases h.alignedZero73 x g0 with ⟨c0,alignedPay⟩|⟨⟨c0,p0⟩,alignedPay⟩|⟨c0,alignedPay⟩|⟨c0,alignedPay⟩|⟨c0,alignedPay⟩;rcases alignedPay with f0|f0;exact w15 AvZ 30 J m n t u3 u5 h.bi ezr erz u9 boost0 o s y c0 f0;exact w16 Av3 0 J m n t u3 u6 u2 h.bi d ut erz boost0 o s x f0;rcases alignedPay with f0|⟨f0,u0⟩;exact w15 AvZ 31 J m n t u2 u5 h.bi ezr erz boost0 o s y c0 p0 f0;exact w16 Av7 9 J m n t u3 u6 u2 h.bi d re ut erz boost0 o s x u0;exact w16 Av7 10 J m n t u2 u5 h.bi re ut erz u9 boost0 o s x y c0;rcases alignedPay with f0|f0;exact w15 Av1 0 J m n t u2 u5 h.bi re ezr erz boost0 o s y c0 f0;exact w16 Av3 5 J m n t u2 u5 h.bi d re ut erz u9 boost0 o s x f0;rcases alignedPay with f0|f0;exact w15 Av1 1 J m n t u2 u5 h.bi re ezr erz boost0 o s y c0 f0;exact w16 Av3 1 J m n t u2 u5 h.bi d re ut erz u9 boost0 o s x f0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      rcases h.zero67 with c0|c0|c0|⟨c0,p0⟩|c0|c0|c0;exact q1 Afw 1 x c0;exact w15 Av1 2 J m n t h.bi h.so d u7 av ez boost0 o s j l0 c0;exact w15 Av1 3 J m n t u3 u2 h.bi av erz boost0 o s y l0 vr c0;exact w15 Av1 4 J m n t u2 h.bi av erz boost0 o s y l0 ve vr p0;exact w15 Av1 5 J m n t u2 h.bi av erz boost0 o s y l0 ve vr c0;exact w15 Av1 6 J m n t u2 h.bi av erz boost0 o s y l0 ve vr c0;exact w15 Av1 7 J m n t u2 h.bi av erz boost0 o s y l0 ve vr c0
    ·rcases h.vCases with l|⟨l,l0,q0,o0,t0,a1⟩
     ·rcases h.alignedZero73 x g0 with ⟨c0,alignedPay⟩|⟨⟨c0,p0⟩,alignedPay⟩|⟨c0,alignedPay⟩|⟨c0,alignedPay⟩|⟨c0,alignedPay⟩;rcases alignedPay with f0|f0;exact w15 Av1 8 J m n t u5 h.bi d ue ezr erz boost0 o s y c0 f0;exact w16 Av3 0 J m n t u3 u6 u2 h.bi d ut erz boost0 o s x f0;rcases alignedPay with f0|⟨f0,u0⟩;exact w16 Av7 11 J m n t u3 u5 h.bi ut ez erz boost0 o s x y p0 f0;exact w15 AvZ 0 J m n t u3 u2 h.bi d re ezr erz boost0 o s f0 u0;exact w16 Av7 12 J m n t u2 u5 h.bi re ut erz u9 boost0 o s x y c0;rcases alignedPay with f0|f0;exact w15 Av1 9 J m n t u2 u5 h.bi re ezr erz boost0 o s y c0 f0;exact w16 Av3 5 J m n t u2 u5 h.bi d re ut erz u9 boost0 o s x f0;rcases alignedPay with f0|f0;exact w15 Av1 10 J m n t u2 u5 h.bi re ezr erz boost0 o s y c0 f0;exact w16 Av3 1 J m n t u2 u5 h.bi d re ut erz u9 boost0 o s x f0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact w15 Av1 11 J m n t h.q.hi u2 h.bi ezr boost0 o s j y l0 ve vr
  ·exact w16 Av7 13 J m n t v0 h.bi d u7 ut rb ez ezr az boost0 boost1 o k0
  ·rcases h.noGPay with j|⟨j,e0⟩|j;exact w16 Av7 14 J m n t u3 u6 h.so d u7 ut ez az boost0 boost1 o s j;exact w16 Av3 6 J m n t u3 v0 h.bi d u7 ut ez az boost0 boost1 o s e0;rcases h.zeros60 with ⟨x,g0⟩|⟨x,g0⟩|⟨x,g0,j0,y⟩|⟨x,g0,j0,y⟩|⟨x,g0,j0,y⟩|⟨x,g0,j0,y⟩|⟨x,g0,j0,y⟩;exact w16 Av3 6 J m n t u3 v0 h.bi d u7 ut ez az boost0 boost1 o s g0;exact w15 Av1 12 J m n t v0 h.bi d u7 ez ezr erz boost0 o s j g0;exact w16 Av7 15 J m n t u3 h.bi d ut ez erz az boost0 boost1 o s y;exact w15 Av1 13 J m n t v2 h.q.hi u2 h.bi d re ezr az boost0 o s y;exact w16 Av7 16 J m n t h.bi d u7 ut ez erz az boost0 boost1 o s j0 y;exact w16 Av7 17 J m n t h.bi d u7 rb ez ezr erz boost0 boost1 o s j y;exact w16 Av7 18 J m n t h.bi d u7 rb ez ezr erz boost0 boost1 o s j y
  ·exact w16 Av7 19 J m n h.q.hs h.bi h.so u7 h.pay.floor ut av ez kwz boost0 boost1 o s k0
  ·exact w15 Av1 14 J m n t v2 h.bi h.so u7 rb ez ezr kwz boost0 boost1 o k0
  ·exact w15 Av1 15 J m n t v2 h.bi h.so u7 ut uv ez kwz boost0 boost1 o s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hc
  have x:=h.q.hX
  have y:=h.pay.pos
  have d:=h.pay.floor
  have u0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have boost0:0≤25*max (T-2) 0:=by omega
  have boost1:25*(T-2)≤25*max (T-2) 0:=by omega
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases costs53 cost hp with ⟨o,s⟩|⟨o,s,k0⟩|⟨o,s,k0⟩|⟨o,s⟩;rcases hf with j|j;exact w16 Av7 20 J t h.q.hL x n u0 h.q.ha h.q.hK h.bi y d uv hg boost0 o s j;exact w17 Awb 28 J t h.q.hL x n h.q.ha h.q.hs h.bi h.so y av hg lf boost0 boost1 o s j;exact w17 Awb 29 J t h.q.hL x n h.bi h.so y d ut uv av cm her boost0 boost1 s k0;rcases hf with j|j;exact w16 Av7 21 J t x n h.q.hv.1 u0 h.bi h.so h.limit d av hg boost0 o s k0 j;rcases h.vCases with a0|⟨a0,g0,j0,d0,s0,v0⟩;rcases h.uCases with l|⟨l,l0,q0,o0,t0⟩;rcases step53 k (256) with m|m;exact w16 Av7 22 J t x h.bi y av cm ie ef her boost0 o s k0 j l m;exact w15 Av1 16 J t x n h.q.hi h.bi y cm her boost0 o s k0 a0 l m;rcases splitGap53 h.q.hp (by decide) (256) with m|m;exact q5 AfE 6 n hg hw j q0 m;exact w17 Awb 30 J t x n h.bi h.so y d ut uv av cm boost0 boost1 o s k0 m;rcases step53 r (513) with l|l;exact q5 AfE 7 hg o j g0 d0 l;rcases splitGap53 h.q.hp (by decide) (256) with m|m;exact q2 Afy 14 n l m;exact w16 Av7 23 J t x n h.q.hi u0 h.bi h.so y av cm boost0 o s k0 g0 m;exact w16 Av7 24 J t h.q.hL x n u0 h.bi d uv av cm ef her hw boost0 o s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.q.hc
  have s:=h.pay.pos
  have o:=h.q.hv.2
  have u1:=h.q.ha
  have u2:=h.pay.floor
  have u3:=h.q.hv.1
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
   ·rcases nu with j|j;exact w18 Awf 6 J n m u1 h.q.hs h.bi h.so s av rb hg hs boost0 boost1 lmu xmu wax0 wax1 j;exact w18 Awf 7 J n m o h.bi h.so s u2 ut av hg hs boost0 boost1 lmu xmu wax0 wax1 j
   ·rcases nu with j|j;exact w18 Awf 8 J n m u1 h.q.hs h.bi h.so s av rb hg hs boost0 boost1 xmu wax0 wax1 wax3 j;exact w18 Awf 9 J n m u3 o h.bi h.so u2 ut av hg hs boost0 boost1 xmu wax0 wax1 wax3 j
   ·rcases nu with j|j;exact w17 Awb 31 J n m h.q.hi o u1 h.q.hs h.bi s av hg hs boost0 lmu xmu wax0 wax3 j;exact w17 Awd 0 J n m h.q.hs h.bi h.limit s uv av hg hs rv boost0 lmu xmu wax0 wax3 j
   ·rcases nu with j|j
    ·exact w18 Awf 10 J n m u3 o h.q.hs h.bi h.limit s av cm rb hs boost0 boost1 lmu xmu wax2 j
    ·rcases h.vCases with d|⟨d,g0,j0,d0,s0,v0⟩
     ·rcases h.uCases with l|⟨l,l0,q0,o0,t0⟩;rcases nearDiv53 nuq with x|⟨x,p0⟩;exact w17 Awd 1 J n m u3 u1 h.bi h.so u2 cm ie hk boost0 wax0 wax1 wax2 j l x;rcases step53 k (0) with f0|f0;rcases step53 i (0) with m0|m0;exact w15 Av1 17 J n u3 h.b0 h.so s re uk cm hk boost0 wax0 wax1 wax2 f0 m0;exact w15 Av1 18 J n m o h.bi h.so s re cm hk boost0 wax0 wax1 wax2 l m0;exact w15 Av1 19 J n m h.q.hi h.bi s ue cm hk boost0 wax0 wax1 wax2 d f0;rcases nearDiv53 nuq with x|⟨x,p0⟩;exact w17 Awd 2 J n m u3 o u1 h.bi h.so u2 uv cm hk boost0 wax0 wax1 wax2 j x;rcases h.cash67 with f0|⟨f0,u0⟩;exact q1 Afw 0 l0 f0;exact w17 Awd 3 J n m h.bi s av uk cm hk boost0 boost1 wax1 wax2 d l o0 x u0
     ·have vr:=hv d
      rcases nearDiv53 nuq with l|⟨l,l0⟩;exact w16 Av7 25 J n m h.bi h.so s uv cm ie hk boost0 wax0 wax1 wax2 j d l;rcases splitGap53 h.q.hp (by decide) (0) with x|x;exact q2 Afy 1 m vr x;exact w16 Av7 26 J n m o h.bi h.so s u2 av cm hs boost0 wax0 wax1 wax2 g0 x
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with j|j;exact w17 Awd 4 J m h.q.hi o h.q.hr u1 h.q.hK h.bi s av cm hs hL hX boost0 g0x0 y j;exact w17 Awd 5 J h.q.hX m o h.bi h.so h.limit s u2 av cm hs hL rv boost0 g0x0 y j
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.pay.pos
  have x:=h.q.hX
  have o:=high.eq
  have d:=h.q.hL
  have u2:=h.q.hc
  have u3:=h.q.ha
  have u4:=h.q.hv.2
  have u5:=h.q.hv.1
  have u6:=high.w5
  have u7:=high.w2
  have u8:=h.pay.floor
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
   ·exact w16 Av7 27 J u2 n u3 h.q.hs h.so t av hg la hw o boost0 wax0 wax1 wax2 wax3
   ·exact w16 Av7 28 J u2 d n h.q.hi u5 u3 h.so t av hg hw o boost0 wax0 wax1 wax2
   ·rcases h.uCases with j|⟨j,s,i0,m,n0⟩;rcases step53 r (511) with a0|a0;exact q8 AfM 2 u5 u4 u3 h.b0 h.so hg o wax0 a0;rcases splitGap53 h.q.hp (by decide) (255) with l|l;exact q2 Afy 15 n a0 l;exact w15 Av1 20 J u2 x n u5 h.b0 h.so t hw boost0 g0x0 wax0 wax1 wax2 j l;exact q8 AfM 3 u5 u4 h.b0 h.so hg hw o wax0 i0
   ·exact w16 Av7 29 J u2 d x n u5 h.b0 h.so t u8 av hg la o boost0 wax0 wax1
   ·rcases h.uCases with j|⟨j,s,i0,m,n0⟩;rcases splitGap53 h.q.hp (by decide) (204) with a0|a0;exact w16 Av7 30 J u2 n u5 h.b0 t av hg la o boost0 wax0 wax1 wax2 wax3 j a0;exact w15 Av1 21 J u2 n h.q.hi u4 h.bi h.so t cm boost0 wax0 wax1 wax2 wax3 j a0;exact w16 Av7 31 J u2 n u5 h.bi h.so t u8 av hg o boost0 wax0 wax1 wax2 wax3 i0
   ·rcases h.uCases with j|⟨j,s,i0,m,n0⟩;rcases step53 r (358) with a0|a0;rcases splitGap53 h.q.hp (by decide) (178) with l|l;exact q9 AfO 13 n u5 u4 u3 h.b0 hg la o wax0 l;exact w16 Av9 0 J u2 d u3 h.bi h.so t u8 av ie o boost0 wax0 wax1 wax2 a0 l;rcases h.vCases with l|⟨l,l0,q0,o0,t0,a1⟩;exact w15 Av1 22 J u2 d n h.q.hi h.bi h.so t cm boost0 wax0 wax1 wax2 j a0 l;rcases splitGap53 h.q.hp (by decide) (179) with c0|c0;exact q6 AfG 12 n hg o wax0 l0 o0 c0;exact w16 Av9 1 J u2 d n h.bi u8 av cm ie la o boost0 wax0 wax1 wax2 l0 c0;exact w16 Av9 2 J u2 d n u5 h.bi h.so t u8 av hg o boost0 wax0 wax1 wax2 i0
   ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,i0,m⟩|⟨j,s,i0,m⟩|⟨j,s,i0,m,n0⟩|⟨j,s,i0,m,n0⟩;exact w17 Awd 6 J x n u4 u3 h.bi t av cm lm la u6 boost0 boost1 wax0 wax1 wax2 s;exact w16 Av9 3 J u2 x n u3 h.bi t av cm o u7 boost0 wax0 wax1 wax2 s m;exact w17 Awd 7 J u2 x n h.bi t ut cm lm u7 u6 boost0 boost1 wax0 wax1 wax2 s m;exact w16 Av9 4 J x u5 u4 u3 h.bi t av cm lm u6 boost0 wax0 wax1 wax2 m n0;exact w16 Av9 5 J x u4 u3 h.bi t re av cm lm u6 boost0 wax0 wax1 wax2 m n0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨j,s⟩|⟨j,s,i0,m⟩|⟨j,s,i0,m⟩|⟨j,s,i0,m,n0⟩|⟨j,s,i0,m,n0⟩;exact w17 Awd 8 J d x n u4 u3 h.bi t av cm lm u6 boost0 boost1 g0x0 wax0 wax1 s;rcases step53 p (4213) with a0|a0;exact w16 Av9 6 J d x u5 u4 h.bi av cm ie o boost0 g0x0 wax0 wax1 i0 m a0;exact w16 Av9 7 J u2 d x n h.bi un av cm lm o u7 boost0 wax0 wax1 i0 a0;rcases h.vCases with a0|⟨a0,g0,j0,d0,s0,v0⟩;exact w17 Awd 9 J u2 d x n h.bi ut cm lm o boost0 wax0 wax1 j s m a0;exact w16 Av9 8 J u2 d x n h.bi av cm o u7 boost0 wax0 wax1 s m a0 g0;exact w16 Av9 9 J d x n u5 u3 h.bi av cm ie lm u6 boost0 g0x0 wax0 wax1 m;exact w16 Av9 10 J d x n u4 h.bi av cm lm u7 u6 boost0 g0x0 wax0 wax1 m n0
    ·rcases h.mains60 high with ⟨j,s⟩|⟨j,s,i0,m⟩|⟨j,s,i0,m⟩|⟨j,s,i0,m,n0⟩|⟨j,s,i0,m,n0⟩;exact w17 Awd 10 J d x n u4 u3 h.bi t av cm lm la u6 boost0 boost1 wax1 ge8 s;exact w16 Av9 11 J u2 d x n u5 h.bi t av cm o u7 boost0 wax1 ge8 s m;exact w17 Awd 11 J u2 d x n u4 h.bi t ut cm lm u7 u6 boost0 boost1 wax1 ge8 m;exact w16 Av9 12 J d x u4 u3 h.bi t re av cm lm u6 boost0 wax1 ge8 m n0;exact w16 Av9 13 J u2 d x u4 u3 h.bi t av cm lm u6 boost0 wax1 ge8 m n0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 Av9 14 J d x n h.bi h.so t u8 av la o u7 u6 boost0 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w17 Awd 12 J d x n h.bi t u8 ut av lm la o u7 boost0 boost1 g0x0 g0x1 y
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact w16 Av9 15 J d x n h.bi h.so t u8 av cm la o u7 u6 boost0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
