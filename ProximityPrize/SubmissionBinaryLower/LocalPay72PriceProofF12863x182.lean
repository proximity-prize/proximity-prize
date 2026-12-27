import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofF12863x182
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp7cf9f36424r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp7cf9f36424r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp7cf9f36424r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp7cf9f36424r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp7cf9f36424r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp7cf9f36424r5:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp7cf9f36424r6:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp7cf9f36424r7:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp7cf9f36424r8:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp7cf9f36424r9:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp7cf9f36424r10:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp7cf9f36424r11:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def lp7cf9f36424r12:FQ.R:=.le (.v 3) (.k 116)
private noncomputable def lp7cf9f36424r13:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp7cf9f36424r14:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 1))
private noncomputable def lp7cf9f36424r15:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp7cf9f36424r16:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp7cf9f36424r17:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp7cf9f36424r18:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp7cf9f36424r19:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp7cf9f36424r20:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp7cf9f36424r21:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp7cf9f36424r22:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp7cf9f36424r23:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp7cf9f36424r24:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp7cf9f36424r25:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp7cf9f36424r26:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp7cf9f36424r27:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp7cf9f36424r28:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp7cf9f36424r29:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp7cf9f36424r30:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp7cf9f36424r31:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp7cf9f36424r32:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp7cf9f36424r33:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp7cf9f36424r34:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp7cf9f36424r35:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp7cf9f36424r36:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (954453284) (.v 3))) (.mul (21684791066) (.sub (.v 4) (.v 5)))) (.mul (-22639228350) (.v 6))) (.mul (954445284) (.sub (.v 7) (.v 5)))) (.mul (6923144721) (.v 8))) (.mul (1120851987) (.v 9))) (.mul (10651896764) (.v 10))) (.mul (100) (.v 11))) (.mul (760334483) (.v 12))) (.mul (97732247) (.v 13))) (.mul (387333936) (.v 14))) (.k 0)
private noncomputable def lp7cf9f36424r37:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp7cf9f36424r38:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp7cf9f36424r39:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp7cf9f36424r40:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp7cf9f36424r41:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp7cf9f36424r42:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp7cf9f36424r43:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp7cf9f36424r44:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp7cf9f36424r45:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp7cf9f36424r46:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp7cf9f36424r47:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp7cf9f36424r48:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp7cf9f36424r49:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp7cf9f36424r50:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp7cf9f36424r51:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lp7cf9f36424r52:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp7cf9f36424r53:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp7cf9f36424r54:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp7cf9f36424r55:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp7cf9f36424r56:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp7cf9f36424r57:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp7cf9f36424r58:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp7cf9f36424r59:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp7cf9f36424r60:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp7cf9f36424r61:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp7cf9f36424r62:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp7cf9f36424r63:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp7cf9f36424r64:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp7cf9f36424r65:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp7cf9f36424r66:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp7cf9f36424r67:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp7cf9f36424r68:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp7cf9f36424r69:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp7cf9f36424r70:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7cf9f36424r71:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp7cf9f36424r72:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp7cf9f36424r73:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp7cf9f36424r74:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp7cf9f36424r75:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp7cf9f36424r76:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp7cf9f36424r77:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp7cf9f36424r78:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp7cf9f36424r79:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp7cf9f36424r80:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp7cf9f36424r81:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp7cf9f36424r82:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp7cf9f36424r83:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp7cf9f36424r84:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp7cf9f36424r85:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp7cf9f36424r86:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp7cf9f36424r87:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp7cf9f36424r88:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp7cf9f36424r89:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp7cf9f36424r90:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp7cf9f36424r91:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (954453284) (.v 3))) (.mul (21684791066) (.sub (.v 4) (.v 5)))) (.mul (-22639228350) (.v 6))) (.mul (954445284) (.sub (.v 7) (.v 5)))) (.mul (6923144721) (.v 8))) (.mul (5000) (.v 6))) (.mul (1120851987) (.v 9))) (.mul (10651896764) (.v 10))) (.mul (-14954546748) (.v 11))) (.mul (100) (.v 12))) (.mul (760334483) (.v 13))) (.mul (97732247) (.v 14))) (.mul (387333936) (.v 15))) (.k 0)
private noncomputable def lp7cf9f36424r92:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp7cf9f36424r93:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp7cf9f36424r94:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp7cf9f36424r95:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp7cf9f36424r96:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lp7cf9f36424r97:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp7cf9f36424r98:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp7cf9f36424r99:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp7cf9f36424r100:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp7cf9f36424r101:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7cf9f36424r102:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r103:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp7cf9f36424r104:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp7cf9f36424r105:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp7cf9f36424r106:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp7cf9f36424r107:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r108:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7cf9f36424r109:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp7cf9f36424r110:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp7cf9f36424r111:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lp7cf9f36424r112:FQ.R:=.le (.mul (30) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r113:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp7cf9f36424r114:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp7cf9f36424r115:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7cf9f36424r116:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp7cf9f36424r117:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r118:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def lp7cf9f36424r119:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp7cf9f36424r120:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp7cf9f36424r121:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp7cf9f36424r122:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp7cf9f36424r123:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lp7cf9f36424r124:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lp7cf9f36424r125:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r126:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp7cf9f36424r127:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lp7cf9f36424r128:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r129:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def lp7cf9f36424r130:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def lp7cf9f36424r131:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lp7cf9f36424r132:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp7cf9f36424r133:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp7cf9f36424r134:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp7cf9f36424r135:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp7cf9f36424r136:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp7cf9f36424r137:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp7cf9f36424r138:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp7cf9f36424r139:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp7cf9f36424r140:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp7cf9f36424r141:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp7cf9f36424r142:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp7cf9f36424r143:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp7cf9f36424r144:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp7cf9f36424r145:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp7cf9f36424r146:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp7cf9f36424r147:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r148:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp7cf9f36424r149:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp7cf9f36424r150:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r151:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp7cf9f36424r152:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp7cf9f36424r153:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp7cf9f36424r154:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp7cf9f36424r155:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r156:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp7cf9f36424r157:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp7cf9f36424r158:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp7cf9f36424r159:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp7cf9f36424r160:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp7cf9f36424r161:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def lp7cf9f36424r162:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def lp7cf9f36424r163:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp7cf9f36424r164:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp7cf9f36424r165:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp7cf9f36424r166:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp7cf9f36424r167:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp7cf9f36424r168:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7cf9f36424r169:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r170:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7cf9f36424r171:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp7cf9f36424r172:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp7cf9f36424r173:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp7cf9f36424r174:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp7cf9f36424r175:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp7cf9f36424r176:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp7cf9f36424r177:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lp7cf9f36424r178:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp7cf9f36424r179:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp7cf9f36424r180:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp7cf9f36424r181:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp7cf9f36424c0:List FQ.C:=[⟨[lp7cf9f36424r0,lp7cf9f36424r1],[1,1]⟩,⟨[lp7cf9f36424r2,lp7cf9f36424r3],[1,1]⟩]
private theorem lp7cf9f36424k0:FQ.allOk 1 lp7cf9f36424c0=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c1:List FQ.C:=[⟨[lp7cf9f36424r4,lp7cf9f36424r5,lp7cf9f36424r6],[1,1,1]⟩]
private theorem lp7cf9f36424k1:FQ.allOk 2 lp7cf9f36424c1=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c2:List FQ.C:=[⟨[lp7cf9f36424r7,lp7cf9f36424r8],[1,1]⟩]
private theorem lp7cf9f36424k2:FQ.allOk 3 lp7cf9f36424c2=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c3:List FQ.C:=[⟨[lp7cf9f36424r9,lp7cf9f36424r10,lp7cf9f36424r11,lp7cf9f36424r12,lp7cf9f36424r13,lp7cf9f36424r14],[12,-6,1,10,-6,2]⟩]
private theorem lp7cf9f36424k3:FQ.allOk 5 lp7cf9f36424c3=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c4:List FQ.C:=[⟨[lp7cf9f36424r4,lp7cf9f36424r15,lp7cf9f36424r16,lp7cf9f36424r17,lp7cf9f36424r18,lp7cf9f36424r19],[2,1,1,1,-3,1]⟩]
private theorem lp7cf9f36424k4:FQ.allOk 6 lp7cf9f36424c4=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c5:List FQ.C:=[⟨[lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r21,lp7cf9f36424r22,lp7cf9f36424r23,lp7cf9f36424r24,lp7cf9f36424r25,lp7cf9f36424r26,lp7cf9f36424r27],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp7cf9f36424r20,lp7cf9f36424r28,lp7cf9f36424r29,lp7cf9f36424r22,lp7cf9f36424r30,lp7cf9f36424r31,lp7cf9f36424r32,lp7cf9f36424r33,lp7cf9f36424r34],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp7cf9f36424r20,lp7cf9f36424r28,lp7cf9f36424r29,lp7cf9f36424r22,lp7cf9f36424r30,lp7cf9f36424r31,lp7cf9f36424r32,lp7cf9f36424r33,lp7cf9f36424r35],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp7cf9f36424k5:FQ.allOk 8 lp7cf9f36424c5=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c6:List FQ.C:=[⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r39,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r43,lp7cf9f36424r44,lp7cf9f36424r45,lp7cf9f36424r46,lp7cf9f36424r47,lp7cf9f36424r48,lp7cf9f36424r49],[3,20769434163,67082247450,8000,8000,300,3362555961,31955690292,44999955500,22917705550,44999979500,32000,-2863311852,2281003449,293196741,1162001808]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r53,lp7cf9f36424r39,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r55,lp7cf9f36424r56,lp7cf9f36424r57,lp7cf9f36424r58,lp7cf9f36424r59],[2,13846289442,1520668966,195464494,45278456700,14721517300,12607606056,200,2241703974,21303793528,2670885644,29999997000,2321048941,774667872,45278472700]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r39,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r61,lp7cf9f36424r57,lp7cf9f36424r58,lp7cf9f36424r62,lp7cf9f36424r63],[2,13846289442,1520668966,195464494,33227837044,72050625656,200,2241703974,21303793528,2670885644,12050619656,2321048941,774667872,16000,45278488700]⟩]
private theorem lp7cf9f36424k6:FQ.allOk 15 lp7cf9f36424c6=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c7:List FQ.C:=[⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r67,lp7cf9f36424r68,lp7cf9f36424r44,lp7cf9f36424r69,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r72],[18,124616604978,13686020694,1759180446,464991289483,1650833703670,508621772926,100055303915,1800,9523439002,62782922822,56319259097,753395217864,67112787790,6972010848,10651896764]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r73,lp7cf9f36424r39,lp7cf9f36424r68,lp7cf9f36424r69,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r74,lp7cf9f36424r72],[27,186924907467,20529031041,2638770669,736812752605,2706455841383,877213927413,5999308470,821374915,2700,150493643330,1244374094820,119716059689,10458016272,4761719501,15977845146]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r39,lp7cf9f36424r75,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r61,lp7cf9f36424r44,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r74,lp7cf9f36424r76],[1,6923144721,760334483,97732247,14420632362,12218771177,100,16812787805,10651896764,222196610,9340425225,11430716480,6093043122,387333936,373617329,22417047740]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r39,lp7cf9f36424r75,lp7cf9f36424r54,lp7cf9f36424r44,lp7cf9f36424r69,lp7cf9f36424r77,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r78,lp7cf9f36424r79],[2,13846289442,1520668966,195464494,17632712854,20701353064,200,11208519870,22194843130,444393220,39229803545,28021331675,4713735664,774667872,891049602,1120851987]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r39,lp7cf9f36424r75,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r61,lp7cf9f36424r44,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r74,lp7cf9f36424r80],[9,62308302489,6843010347,879590223,129785691258,48322059308,900,84063947025,95867070876,136502055930,11208421870,170127591540,15607554553,3486005424,1120851187,3362557161]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r54,lp7cf9f36424r61,lp7cf9f36424r69,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r78,lp7cf9f36424r81,lp7cf9f36424r82],[2,13846289442,1520668966,195464494,27952510284,14652731909,6048653155,200,22639236350,6048621155,33625575610,4713735664,774667872,1335442822,16812779805,1120851987]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r75,lp7cf9f36424r54,lp7cf9f36424r69,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r78,lp7cf9f36424r83],[2,13846289442,1520668966,195464494,78015277870,72786589764,20701353064,444393220,200,11208519870,22639236350,67251135220,4713735664,774667872,1335442822,1120851987]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r75,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r44,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r84,lp7cf9f36424r85],[4,27692578884,3041337932,390928988,27201374626,18985650388,17632752854,400,44834095480,42607587056,10457392212,50507168806,9427471328,1549335744,1120852787,1120851187]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r41,lp7cf9f36424r54,lp7cf9f36424r44,lp7cf9f36424r77,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r86,lp7cf9f36424r87],[22,152309183862,16727358626,2150109434,200045855858,194089324094,18520457607,2200,218265433911,16076294897,232955304953,336255772100,51851092304,8521346592,3362555961,8966815896]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r75,lp7cf9f36424r41,lp7cf9f36424r54,lp7cf9f36424r44,lp7cf9f36424r77,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r88],[4,27692578884,3041337932,390928988,23465193336,41402706128,6424224984,400,14944693160,36627755292,5979831764,39298640936,44834111480,9427471328,1549335744,373617329]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r75,lp7cf9f36424r54,lp7cf9f36424r69,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r78,lp7cf9f36424r89],[8,55385157768,6082675864,781857976,87890714080,81920654816,82805412256,91445731840,800,14944693160,90556945400,119557609280,18854942656,3098671488,5341771288,373617329]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r41,lp7cf9f36424r54,lp7cf9f36424r44,lp7cf9f36424r77,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r90,lp7cf9f36424r87],[20,138462894420,15206689660,1954644940,152819612935,207013530640,32121124920,2000,183138776460,29899158820,196493204680,336255756100,47137356640,7746678720,3362555961,7845963909]⟩,⟨[lp7cf9f36424r36,lp7cf9f36424r37,lp7cf9f36424r50,lp7cf9f36424r51,lp7cf9f36424r64,lp7cf9f36424r65,lp7cf9f36424r66,lp7cf9f36424r39,lp7cf9f36424r75,lp7cf9f36424r54,lp7cf9f36424r69,lp7cf9f36424r77,lp7cf9f36424r70,lp7cf9f36424r71,lp7cf9f36424r78,lp7cf9f36424r89],[8,55385157768,6082675864,781857976,46930386672,82805412256,91445731840,800,14944693160,90556945400,78597281872,40960327408,18854942656,3098671488,5341771288,373617329]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r65,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r94,lp7cf9f36424r95,lp7cf9f36424r57,lp7cf9f36424r96,lp7cf9f36424r97],[3,2281003449,293196741,67917670050,108075898484,85993630534,8000,8000,300,3362555961,31955690292,4006328466,20769434163,111741228019,20461002674,1162001808,67917717050]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r94,lp7cf9f36424r98,lp7cf9f36424r99,lp7cf9f36424r100,lp7cf9f36424r101,lp7cf9f36424r102],[3,2281003449,293196741,110087789615,175993615534,8000,8000,300,3362555961,31955690292,4006328466,20769434163,85993630534,24094206081,43823510969,715835963,1162001808]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r20,lp7cf9f36424r65,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r98,lp7cf9f36424r103,lp7cf9f36424r104,lp7cf9f36424r105,lp7cf9f36424r106,lp7cf9f36424r107,lp7cf9f36424r108],[3,20769434163,175993615534,85993583534,8000,8000,300,3362555961,31955690292,4006328466,47000,-2863343852,44863640244,2281003449,293196741,1162001808,67917717050]⟩]
private theorem lp7cf9f36424k7:FQ.allOk 16 lp7cf9f36424c7=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c8:List FQ.C:=[⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r20,lp7cf9f36424r66,lp7cf9f36424r109,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r54,lp7cf9f36424r43,lp7cf9f36424r103,lp7cf9f36424r104,lp7cf9f36424r110,lp7cf9f36424r111,lp7cf9f36424r112,lp7cf9f36424r113],[3,20769434163,22082314950,43000,4000,300,3362555961,31955670792,19500,67917670050,-2863343852,44863640244,2281003449,293196741,1162001808,89999991000]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r98,lp7cf9f36424r103,lp7cf9f36424r104,lp7cf9f36424r110,lp7cf9f36424r111,lp7cf9f36424r112,lp7cf9f36424r13,lp7cf9f36424r114,lp7cf9f36424r115],[3,20769434163,90000032000,8000,8000,300,3362555961,31955690292,47000,-2863343852,44863640244,2281003449,293196741,1162001808,89999912000,67917709050,67917717050]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r65,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r104,lp7cf9f36424r116,lp7cf9f36424r117,lp7cf9f36424r118],[3,20769434163,2281003449,293196741,67917670050,175993615534,85993630534,8000,8000,300,3362555961,31955690292,4006328466,44863640244,-715835963,1162001808,67917717050]⟩]
private theorem lp7cf9f36424k8:FQ.allOk 16 lp7cf9f36424c8=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c9:List FQ.C:=[⟨[lp7cf9f36424r91,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r65,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r94,lp7cf9f36424r95,lp7cf9f36424r96,lp7cf9f36424r120,lp7cf9f36424r121],[5,3801672415,488661235,113196116750,96818005910,24019943724,17997154468,17997154468,500,5604259935,53259483820,48778088462,53991423404,34615723605,114246815493,1936669680,23210489410,53991423404]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r122,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r94,lp7cf9f36424r95,lp7cf9f36424r57,lp7cf9f36424r96,lp7cf9f36424r121],[2,1520668966,195464494,45278446700,32832903180,3389896580,9055700940,9055700940,200,2241703974,21303793528,26053098020,23777190240,13846289442,38271369586,2321048941,774667872,27167086820]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r95,lp7cf9f36424r98,lp7cf9f36424r103,lp7cf9f36424r48,lp7cf9f36424r123,lp7cf9f36424r124,lp7cf9f36424r125,lp7cf9f36424r126],[3,20769434163,153911300584,108075898484,8000,8000,300,3362555961,31955690292,4006328466,90971793856,85993630534,-2863343852,2281003449,293196741,33958858525,1162001808,33958858525]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r95,lp7cf9f36424r98,lp7cf9f36424r103,lp7cf9f36424r127,lp7cf9f36424r105,lp7cf9f36424r49,lp7cf9f36424r128,lp7cf9f36424r126],[3,20769434163,153911300584,108075898484,8000,8000,300,3362555961,31955690292,4006328466,90971793856,85993630534,-2863343852,33958858525,2281003449,293196741,1162001808,33958858525]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r52,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r95,lp7cf9f36424r98,lp7cf9f36424r103,lp7cf9f36424r129,lp7cf9f36424r105,lp7cf9f36424r106,lp7cf9f36424r107,lp7cf9f36424r126,lp7cf9f36424r130],[3,20769434163,261987199068,8000,8000,300,3362555961,31955690292,4006328466,307123590824,85993630534,-2863343852,87996807767,2281003449,293196741,1162001808,87996807767,108075898484]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r65,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r60,lp7cf9f36424r94,lp7cf9f36424r103,lp7cf9f36424r131,lp7cf9f36424r132,lp7cf9f36424r133,lp7cf9f36424r134,lp7cf9f36424r126,lp7cf9f36424r135],[3,67917670050,108075898484,85993630534,8000,8000,300,3362555961,31955690292,4006328466,20769434163,-2863343852,2281003449,293196741,9442630839,1162001808,33958858525,25574649295]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r54,lp7cf9f36424r43,lp7cf9f36424r103,lp7cf9f36424r136,lp7cf9f36424r132,lp7cf9f36424r133,lp7cf9f36424r134,lp7cf9f36424r137,lp7cf9f36424r138,lp7cf9f36424r139],[3,44999932500,67082247450,8000,8000,300,3362555961,9455704542,22499985750,22917737550,-2863343852,44999979500,293196741,9442630839,1162001808,2281003449,6103205781,-20769434163]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r20,lp7cf9f36424r66,lp7cf9f36424r109,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r54,lp7cf9f36424r43,lp7cf9f36424r103,lp7cf9f36424r132,lp7cf9f36424r134,lp7cf9f36424r137,lp7cf9f36424r138,lp7cf9f36424r140,lp7cf9f36424r141,lp7cf9f36424r113],[3,22082314950,43000,4000,300,3362555961,31955670792,19500,67917670050,-2863343852,293196741,1162001808,2281003449,6103205781,-2519486118,6923144721,89999991000]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r98,lp7cf9f36424r103,lp7cf9f36424r132,lp7cf9f36424r134,lp7cf9f36424r137,lp7cf9f36424r138,lp7cf9f36424r140,lp7cf9f36424r141,lp7cf9f36424r13,lp7cf9f36424r114,lp7cf9f36424r115],[3,90000032000,8000,8000,300,3362555961,31955690292,47000,-2863343852,293196741,1162001808,2281003449,6103205781,-2519486118,6923144721,89999912000,67917709050,67917717050]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r54,lp7cf9f36424r43,lp7cf9f36424r94,lp7cf9f36424r103,lp7cf9f36424r136,lp7cf9f36424r132,lp7cf9f36424r134,lp7cf9f36424r137,lp7cf9f36424r138,lp7cf9f36424r142],[3,44999932500,67082247450,8000,8000,300,3362555961,9455704542,22499985750,22917737550,11326803324,-2863343852,44999979500,293196741,1162001808,2281003449,6103205781,9442630839]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r29,lp7cf9f36424r122,lp7cf9f36424r15,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r119,lp7cf9f36424r95,lp7cf9f36424r143,lp7cf9f36424r144,lp7cf9f36424r145,lp7cf9f36424r146,lp7cf9f36424r48,lp7cf9f36424r147],[3,20769434163,293196741,45417667800,22639254350,69617050,45000004500,300,3362555961,31955690292,22639236350,45554071056,22500002250,22291127100,-45208855650,10534161162,2281003449,1162001808]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r122,lp7cf9f36424r15,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r54,lp7cf9f36424r119,lp7cf9f36424r95,lp7cf9f36424r143,lp7cf9f36424r145,lp7cf9f36424r116,lp7cf9f36424r117,lp7cf9f36424r113],[3,20769434163,2281003449,293196741,54334118640,35665803360,25831635998,27167102820,300,3362555961,31955690292,1335442822,36637620216,13583551410,-40750630230,6075935742,1162001808,34330342538]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r95,lp7cf9f36424r143,lp7cf9f36424r145,lp7cf9f36424r148,lp7cf9f36424r48,lp7cf9f36424r123,lp7cf9f36424r128],[1,6923144721,20944275060,14721503300,6222798760,2832902180,100,1120851987,10651896764,13026549010,11888595120,12212540072,1694948290,-13583543410,2025311914,760334483,97732247,387333936]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r92,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r95,lp7cf9f36424r143,lp7cf9f36424r145,lp7cf9f36424r149,lp7cf9f36424r49,lp7cf9f36424r150],[1,6923144721,760334483,20944275060,14721503300,6222798760,2832902180,100,1120851987,10651896764,13026549010,11888595120,12212540072,1694948290,-13583543410,2025311914,97732247,387333936]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r47,lp7cf9f36424r151,lp7cf9f36424r119,lp7cf9f36424r152,lp7cf9f36424r145,lp7cf9f36424r153,lp7cf9f36424r104,lp7cf9f36424r154,lp7cf9f36424r48,lp7cf9f36424r155,lp7cf9f36424r156],[27,186924907467,2638770669,162255059694,647438948112,819251918486,2700,14285158503,150493643330,354829586523,1008169500472,121923326324,1000793417048,-194791328133,20529031041,10458016272,15977845146]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r47,lp7cf9f36424r54,lp7cf9f36424r98,lp7cf9f36424r145,lp7cf9f36424r104,lp7cf9f36424r154,lp7cf9f36424r48,lp7cf9f36424r155,lp7cf9f36424r78,lp7cf9f36424r157,lp7cf9f36424r158,lp7cf9f36424r159],[1,6923144721,97732247,333922794090,182808839290,100,11319618175,113196226750,113196205750,241346958248,-45517094021,760334483,387333936,667721411,67917725050,4527848070,7934844153]⟩]
private theorem lp7cf9f36424k9:FQ.allOk 17 lp7cf9f36424c9=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c10:List FQ.C:=[⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r29,lp7cf9f36424r122,lp7cf9f36424r47,lp7cf9f36424r54,lp7cf9f36424r152,lp7cf9f36424r153,lp7cf9f36424r104,lp7cf9f36424r154,lp7cf9f36424r48,lp7cf9f36424r155,lp7cf9f36424r78,lp7cf9f36424r157,lp7cf9f36424r160,lp7cf9f36424r161],[14,96924026094,1368251458,16077535000,198063013700,1400,158474654450,15835380100,71380154900,146022134072,-58824815569,10644682762,5422675104,9348099754,150556873400,15691927818,221936916300]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r122,lp7cf9f36424r47,lp7cf9f36424r54,lp7cf9f36424r145,lp7cf9f36424r104,lp7cf9f36424r154,lp7cf9f36424r48,lp7cf9f36424r155,lp7cf9f36424r78,lp7cf9f36424r157,lp7cf9f36424r158,lp7cf9f36424r113,lp7cf9f36424r162],[16,110770315536,1563715952,258833793232,117294176932,1600,181113890800,24070872212,287414492392,-22759721735,12165351728,6197342976,10683542576,51696890184,8966815896,428303061816,282905001444]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r65,lp7cf9f36424r47,lp7cf9f36424r41,lp7cf9f36424r145,lp7cf9f36424r153,lp7cf9f36424r104,lp7cf9f36424r154,lp7cf9f36424r48,lp7cf9f36424r155,lp7cf9f36424r158,lp7cf9f36424r13,lp7cf9f36424r163,lp7cf9f36424r114],[2,13846289442,195464494,45278446700,17113305514,200,21303793528,14796567420,30037528060,59502228336,-11685746512,1520668966,774667872,1120851987,-77263423754,3588047550,45278472700]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r122,lp7cf9f36424r47,lp7cf9f36424r54,lp7cf9f36424r152,lp7cf9f36424r145,lp7cf9f36424r104,lp7cf9f36424r154,lp7cf9f36424r48,lp7cf9f36424r155,lp7cf9f36424r78,lp7cf9f36424r164,lp7cf9f36424r165,lp7cf9f36424r113],[2,13846289442,195464494,95270566791,222196610,200,22639236350,26227283900,67251135220,59502228336,-11685746512,1520668966,774667872,1335442822,10461774837,1120851987,92878808577]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r29,lp7cf9f36424r65,lp7cf9f36424r47,lp7cf9f36424r54,lp7cf9f36424r98,lp7cf9f36424r152,lp7cf9f36424r145,lp7cf9f36424r104,lp7cf9f36424r154,lp7cf9f36424r48,lp7cf9f36424r155,lp7cf9f36424r78,lp7cf9f36424r166,lp7cf9f36424r167],[1,6923144721,97732247,48046191972,16251182947,100,11319618175,61795006025,28169433415,78681843700,59640500488,-11447133191,760334483,387333936,667721411,11430716480,1120851987]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r29,lp7cf9f36424r47,lp7cf9f36424r54,lp7cf9f36424r98,lp7cf9f36424r152,lp7cf9f36424r145,lp7cf9f36424r104,lp7cf9f36424r154,lp7cf9f36424r48,lp7cf9f36424r155,lp7cf9f36424r78,lp7cf9f36424r166,lp7cf9f36424r167],[1,6923144721,97732247,16251182947,48046191972,100,11319618175,78046188972,28169433415,78681843700,59640500488,-11447133191,760334483,387333936,667721411,11430716480,1120851987]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r29,lp7cf9f36424r122,lp7cf9f36424r47,lp7cf9f36424r151,lp7cf9f36424r54,lp7cf9f36424r119,lp7cf9f36424r98,lp7cf9f36424r152,lp7cf9f36424r153,lp7cf9f36424r104,lp7cf9f36424r168,lp7cf9f36424r169],[3,20769434163,2281003449,293196741,123850631970,134386550110,9085507976,300,3362555961,31955690292,1335442822,61648316160,2352798279,40350695532,35452447128,7440951885,1162001808]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r29,lp7cf9f36424r122,lp7cf9f36424r47,lp7cf9f36424r151,lp7cf9f36424r54,lp7cf9f36424r119,lp7cf9f36424r98,lp7cf9f36424r152,lp7cf9f36424r153,lp7cf9f36424r104,lp7cf9f36424r102,lp7cf9f36424r170],[3,20769434163,2281003449,293196741,123850631970,134386550110,9085507976,300,3362555961,31955690292,1335442822,61648316160,2352798279,40350695532,35452447128,1162001808,7440951885]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r152,lp7cf9f36424r143,lp7cf9f36424r145,lp7cf9f36424r153,lp7cf9f36424r171,lp7cf9f36424r139,lp7cf9f36424r172],[21,15967024143,2052377187,445546270612,428285530836,20043518964,2100,23537891727,223689832044,69588572250,181670845200,19855660256,10021759482,-132125623914,102060513468,-175014446285,-145386039141,8134012656]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r152,lp7cf9f36424r143,lp7cf9f36424r145,lp7cf9f36424r153,lp7cf9f36424r140,lp7cf9f36424r141,lp7cf9f36424r172],[21,15967024143,2052377187,445546270612,428285530836,20043518964,2100,23537891727,223689832044,69588572250,181670845200,19855660256,10021759482,-132125623914,102060513468,-126552433238,48462013047,8134012656]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r92,lp7cf9f36424r93,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r152,lp7cf9f36424r143,lp7cf9f36424r145,lp7cf9f36424r153,lp7cf9f36424r173,lp7cf9f36424r142,lp7cf9f36424r172],[21,15967024143,2052377187,445546270612,428285530836,20043518964,2100,23537891727,223689832044,69588572250,181670845200,19855660256,10021759482,-132125623914,102060513468,29628407144,145386039141,8134012656]⟩]
private theorem lp7cf9f36424k10:FQ.allOk 17 lp7cf9f36424c10=true:=by decide +kernel
@[reducible] private noncomputable def lp7cf9f36424c11:List FQ.C:=[⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r122,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r95,lp7cf9f36424r103,lp7cf9f36424r48,lp7cf9f36424r123,lp7cf9f36424r174,lp7cf9f36424r125,lp7cf9f36424r175],[2,13846289442,45278446700,32832903180,3389896580,9055700940,9055700940,200,2241703974,21303793528,26053098020,23777190240,24425080144,16202495312,1520668966,195464494,6791771705,774667872,6791771705]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r122,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r95,lp7cf9f36424r103,lp7cf9f36424r176,lp7cf9f36424r105,lp7cf9f36424r49,lp7cf9f36424r128,lp7cf9f36424r175],[2,13846289442,45278446700,32832903180,3389896580,9055700940,9055700940,200,2241703974,21303793528,26053098020,23777190240,24425080144,16202495312,6791771705,1520668966,195464494,774667872,6791771705]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r37,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r122,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r95,lp7cf9f36424r103,lp7cf9f36424r177,lp7cf9f36424r105,lp7cf9f36424r106,lp7cf9f36424r107,lp7cf9f36424r175],[2,13846289442,45278446700,32832903180,3389896580,9055700940,9055700940,200,2241703974,21303793528,26053098020,23777190240,24425080144,16202495312,6791771705,1520668966,195464494,774667872,6791771705]⟩,⟨[lp7cf9f36424r91,lp7cf9f36424r52,lp7cf9f36424r20,lp7cf9f36424r15,lp7cf9f36424r38,lp7cf9f36424r47,lp7cf9f36424r40,lp7cf9f36424r41,lp7cf9f36424r42,lp7cf9f36424r119,lp7cf9f36424r43,lp7cf9f36424r94,lp7cf9f36424r178,lp7cf9f36424r136,lp7cf9f36424r179,lp7cf9f36424r180,lp7cf9f36424r133,lp7cf9f36424r181,lp7cf9f36424r175],[1,20589450320,16771276330,477226642,477226642,100,1120851987,10651896764,12947373600,11178945640,2049773030,6923144721,3249091238,1957889920,760334483,97732247,14326489253,387333936,2794736410]⟩]
private theorem lp7cf9f36424k11:FQ.allOk 18 lp7cf9f36424c11=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x182:Rules53 .f 128 ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7cf9f36424k6 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr kwz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp7cf9f36424k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz av erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit ut ezr erz hz.hw t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7cf9f36424k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7cf9f36424k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 un ezr t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 ut ezr hz.hw t0 y0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr hz.hw t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7cf9f36424k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7cf9f36424k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 un ezr t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pole.1 ut ezr hz.hw t0 y0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr hz.hw t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7cf9f36424k6 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.cz h.pay.pos ut uk kz tf y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7cf9f36424k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos ut uv ez tf y0 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie gr her z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7cf9f36424k11 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7cf9f36424k11 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7cf9f36424k11 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk wax0 wax1 wax2 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 4 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k7 15 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax2 wax3 d1x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k8 0 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ut ue hk g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp7cf9f36424k1 0 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k8 1 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7cf9f36424k11 3 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs rv lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 5 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp7cf9f36424k0 1 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 7 ζ h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ut ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp7cf9f36424k1 0 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 8 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu y d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 lp7cf9f36424k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp7cf9f36424k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (116) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d1x0
     ·exact False.elim (FQ.f5 lp7cf9f36424k3 0 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7cf9f36424k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k9 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (106) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 0 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.cz ut lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp7cf9f36424k4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.cz h.pay.floor ut av ie lm high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.cz h.pay.floor ut av ie lm high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7cf9f36424k10 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x182

section ProofsLocalPay71PriceProofF12863x170
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp9a03214a83r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp9a03214a83r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp9a03214a83r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp9a03214a83r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp9a03214a83r4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp9a03214a83r5:FQ.R:=.le (.v 1) (.k 21)
private noncomputable def lp9a03214a83r6:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lp9a03214a83r7:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp9a03214a83r8:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp9a03214a83r9:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lp9a03214a83r10:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp9a03214a83r11:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp9a03214a83r12:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp9a03214a83r13:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp9a03214a83r14:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp9a03214a83r15:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp9a03214a83r16:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp9a03214a83r17:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp9a03214a83r18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp9a03214a83r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 128))
private noncomputable def lp9a03214a83r20:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lp9a03214a83r21:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 15))
private noncomputable def lp9a03214a83r22:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def lp9a03214a83r23:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lp9a03214a83r24:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp9a03214a83r25:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp9a03214a83r26:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 16))
private noncomputable def lp9a03214a83r27:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp9a03214a83r28:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp9a03214a83r29:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lp9a03214a83r30:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp9a03214a83r31:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp9a03214a83r32:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp9a03214a83r33:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp9a03214a83r34:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp9a03214a83r35:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp9a03214a83r36:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp9a03214a83r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9a03214a83r38:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp9a03214a83r39:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp9a03214a83r40:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp9a03214a83r41:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp9a03214a83r42:FQ.R:=.le (.sub (.mul (2) (.v 3)) (.mul (2) (.v 2))) (.v 4)
private noncomputable def lp9a03214a83r43:FQ.R:=.le (.v 3) (.add (.v 5) (.v 2))
private noncomputable def lp9a03214a83r44:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp9a03214a83r45:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 7)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 3))) (.v 4)) (.v 0)))) (.mul (15) (.sub (.k 1) (.v 0)))) (.mul (42) (.v 2))) (.k 21)) (.mul (15) (.v 4))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 0))) (.v 1)) (.mul (2) (.v 2)))))
private noncomputable def lp9a03214a83r46:FQ.R:=.le (.v 7) (.k 135)
private noncomputable def lp9a03214a83r47:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def lp9a03214a83r48:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp9a03214a83r49:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp9a03214a83r50:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9a03214a83r51:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp9a03214a83r52:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp9a03214a83r53:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp9a03214a83r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp9a03214a83r55:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp9a03214a83r56:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1147651343) (.v 3))) (.mul (22252393467) (.sub (.v 4) (.v 5)))) (.mul (-21104726124) (.v 6))) (.mul (-1147659343) (.sub (.v 7) (.v 5)))) (.mul (1864944459) (.v 8))) (.mul (1601268140) (.v 9))) (.mul (13942260869) (.v 10))) (.mul (100) (.v 11))) (.mul (702463411) (.v 12))) (.mul (1641301515) (.v 13))) (.mul (143457266) (.v 14))) (.k 0)
private noncomputable def lp9a03214a83r57:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp9a03214a83r58:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp9a03214a83r59:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp9a03214a83r60:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp9a03214a83r61:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp9a03214a83r62:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp9a03214a83r63:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp9a03214a83r64:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp9a03214a83r65:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp9a03214a83r66:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp9a03214a83r67:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp9a03214a83r68:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp9a03214a83r69:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp9a03214a83r70:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp9a03214a83r71:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lp9a03214a83r72:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp9a03214a83r73:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp9a03214a83r74:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp9a03214a83r75:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp9a03214a83r76:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp9a03214a83r77:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 2)))
private noncomputable def lp9a03214a83r78:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp9a03214a83r79:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9a03214a83r80:FQ.R:=.le (.mul (128) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9a03214a83r81:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp9a03214a83r82:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp9a03214a83r83:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp9a03214a83r84:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp9a03214a83r85:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp9a03214a83r86:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp9a03214a83r87:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp9a03214a83r88:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp9a03214a83r89:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp9a03214a83r90:FQ.R:=.le (.mul (2) (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9a03214a83r91:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp9a03214a83r92:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp9a03214a83r93:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp9a03214a83r94:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp9a03214a83r95:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp9a03214a83r96:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9a03214a83r97:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp9a03214a83r98:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp9a03214a83r99:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp9a03214a83r100:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp9a03214a83r101:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp9a03214a83r102:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp9a03214a83r103:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp9a03214a83r104:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp9a03214a83r105:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp9a03214a83r106:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r107:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp9a03214a83r108:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp9a03214a83r109:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lp9a03214a83r110:FQ.R:=.le (.v 9) (.k 135)
private noncomputable def lp9a03214a83r111:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 15)
private noncomputable def lp9a03214a83r112:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def lp9a03214a83r113:FQ.R:=.le (.add (.k 135) (.k 1)) (.v 9)
private noncomputable def lp9a03214a83r114:FQ.R:=.le (.v 15) (.k 44)
private noncomputable def lp9a03214a83r115:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp9a03214a83r116:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp9a03214a83r117:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp9a03214a83r118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp9a03214a83r119:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp9a03214a83r120:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp9a03214a83r121:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp9a03214a83r122:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp9a03214a83r123:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r125:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r126:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r127:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (-1147651343) (.v 3))) (.mul (22252393467) (.sub (.v 4) (.v 5)))) (.mul (-21104726124) (.v 6))) (.mul (-1147659343) (.sub (.v 7) (.v 5)))) (.mul (1864944459) (.v 8))) (.mul (5000) (.v 6))) (.mul (1601268140) (.v 9))) (.mul (13942260869) (.v 10))) (.mul (-12037470168) (.v 11))) (.mul (100) (.v 12))) (.mul (702463411) (.v 13))) (.mul (1641301515) (.v 14))) (.mul (143457266) (.v 15))) (.k 0)
private noncomputable def lp9a03214a83r128:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp9a03214a83r129:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp9a03214a83r130:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp9a03214a83r131:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp9a03214a83r132:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lp9a03214a83r133:FQ.R:=.le (.mul (30) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r134:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp9a03214a83r135:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9a03214a83r136:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp9a03214a83r137:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 21))
private noncomputable def lp9a03214a83r138:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp9a03214a83r139:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp9a03214a83r140:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp9a03214a83r141:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp9a03214a83r142:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp9a03214a83r143:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp9a03214a83r144:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lp9a03214a83r145:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp9a03214a83r146:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp9a03214a83r147:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp9a03214a83r148:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp9a03214a83r149:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp9a03214a83r150:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp9a03214a83r151:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp9a03214a83r152:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r153:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lp9a03214a83r154:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lp9a03214a83r155:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r156:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp9a03214a83r157:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lp9a03214a83r158:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp9a03214a83r159:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r160:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def lp9a03214a83r161:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp9a03214a83r162:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r163:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lp9a03214a83r164:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp9a03214a83r165:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp9a03214a83r166:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp9a03214a83r167:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp9a03214a83r168:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp9a03214a83r169:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp9a03214a83r170:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp9a03214a83r171:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp9a03214a83r172:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp9a03214a83r173:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp9a03214a83r174:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp9a03214a83r175:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp9a03214a83r176:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp9a03214a83r177:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp9a03214a83r178:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp9a03214a83r179:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp9a03214a83r180:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r181:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp9a03214a83r182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp9a03214a83r183:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp9a03214a83r185:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp9a03214a83r186:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r187:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp9a03214a83r188:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp9a03214a83r189:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp9a03214a83r190:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r191:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp9a03214a83r192:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp9a03214a83r193:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r194:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp9a03214a83r195:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp9a03214a83r196:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def lp9a03214a83r197:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def lp9a03214a83r198:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp9a03214a83r199:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp9a03214a83r200:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r201:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp9a03214a83r202:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp9a03214a83r203:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r204:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9a03214a83r205:FQ.R:=.le (.v 7) (.k 172)
private noncomputable def lp9a03214a83r206:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp9a03214a83r207:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 7)
private noncomputable def lp9a03214a83r208:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp9a03214a83r209:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp9a03214a83r210:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9a03214a83r211:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r212:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9a03214a83r213:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp9a03214a83r214:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp9a03214a83r215:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 128))
private noncomputable def lp9a03214a83r216:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 128))
private noncomputable def lp9a03214a83r217:FQ.R:=.le (.mul (11) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9a03214a83r218:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp9a03214a83r219:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp9a03214a83r220:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp9a03214a83r221:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp9a03214a83r222:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lp9a03214a83r223:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp9a03214a83r224:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp9a03214a83r225:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp9a03214a83c0:List FQ.C:=[⟨[lp9a03214a83r0,lp9a03214a83r1],[1,1]⟩,⟨[lp9a03214a83r2,lp9a03214a83r3],[1,1]⟩]
private theorem lp9a03214a83k0:FQ.allOk 1 lp9a03214a83c0=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c1:List FQ.C:=[⟨[lp9a03214a83r4,lp9a03214a83r5,lp9a03214a83r6],[1,1,1]⟩,⟨[lp9a03214a83r7,lp9a03214a83r8,lp9a03214a83r9],[1,1,1]⟩,⟨[lp9a03214a83r10,lp9a03214a83r11,lp9a03214a83r12],[1,1,1]⟩]
private theorem lp9a03214a83k1:FQ.allOk 2 lp9a03214a83c1=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c2:List FQ.C:=[⟨[lp9a03214a83r13,lp9a03214a83r14],[1,1]⟩,⟨[lp9a03214a83r10,lp9a03214a83r15,lp9a03214a83r16,lp9a03214a83r17],[3,1,1,2]⟩]
private theorem lp9a03214a83k2:FQ.allOk 3 lp9a03214a83c2=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c3:List FQ.C:=[⟨[lp9a03214a83r10,lp9a03214a83r18,lp9a03214a83r19,lp9a03214a83r20,lp9a03214a83r21],[4,4,1,4,4]⟩,⟨[lp9a03214a83r22,lp9a03214a83r23,lp9a03214a83r24,lp9a03214a83r25,lp9a03214a83r26],[1,4,-4,4,4]⟩]
private theorem lp9a03214a83k3:FQ.allOk 5 lp9a03214a83c3=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c4:List FQ.C:=[⟨[lp9a03214a83r4,lp9a03214a83r27,lp9a03214a83r28,lp9a03214a83r29,lp9a03214a83r30],[4,4,4,1,4]⟩,⟨[lp9a03214a83r10,lp9a03214a83r18,lp9a03214a83r31,lp9a03214a83r32,lp9a03214a83r33,lp9a03214a83r34],[2,1,1,1,-3,1]⟩]
private theorem lp9a03214a83k4:FQ.allOk 6 lp9a03214a83c4=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c5:List FQ.C:=[⟨[lp9a03214a83r4,lp9a03214a83r18,lp9a03214a83r35,lp9a03214a83r36,lp9a03214a83r37,lp9a03214a83r38,lp9a03214a83r39,lp9a03214a83r40,lp9a03214a83r41],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp9a03214a83r4,lp9a03214a83r18,lp9a03214a83r35,lp9a03214a83r42,lp9a03214a83r43,lp9a03214a83r44,lp9a03214a83r45,lp9a03214a83r46,lp9a03214a83r47],[50,42,62,10,40,10,1,2,20]⟩,⟨[lp9a03214a83r4,lp9a03214a83r48,lp9a03214a83r49,lp9a03214a83r36,lp9a03214a83r50,lp9a03214a83r51,lp9a03214a83r52,lp9a03214a83r53,lp9a03214a83r54],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp9a03214a83r4,lp9a03214a83r48,lp9a03214a83r49,lp9a03214a83r36,lp9a03214a83r50,lp9a03214a83r51,lp9a03214a83r52,lp9a03214a83r53,lp9a03214a83r55],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp9a03214a83k5:FQ.allOk 8 lp9a03214a83c5=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c6:List FQ.C:=[⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r58,lp9a03214a83r4,lp9a03214a83r59,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r63,lp9a03214a83r64,lp9a03214a83r65,lp9a03214a83r66,lp9a03214a83r67,lp9a03214a83r68,lp9a03214a83r69],[1,1864944459,16000,23895251376,100,1601268140,13942260869,14999990500,6104743624,14999990500,8000,1147651343,702463411,1641301515,143457266]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r59,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r73,lp9a03214a83r74,lp9a03214a83r75,lp9a03214a83r76,lp9a03214a83r77],[4,7459777836,2809853644,6565206060,84418904496,35581043504,400,6405072560,55769043476,32000,84418968496,573829064,84418936496,119999988000,15940273763]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r4,lp9a03214a83r59,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r73,lp9a03214a83r74,lp9a03214a83r75,lp9a03214a83r79,lp9a03214a83r76,lp9a03214a83r80],[4,7459777836,2809853644,6565206060,119999948000,400,6405072560,13559607228,42209436248,64000,573829064,32000,84418904496,119999988000,5164452361]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r4,lp9a03214a83r59,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r81,lp9a03214a83r74,lp9a03214a83r75,lp9a03214a83r82,lp9a03214a83r83,lp9a03214a83r84,lp9a03214a83r85],[4,7459777836,2809853644,6565206060,120000012000,400,6405072560,55769043476,15940273763,573829064,126628420744,119999988000,42209484248,84418936496,84418904496]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r59,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r86,lp9a03214a83r74,lp9a03214a83r87,lp9a03214a83r76,lp9a03214a83r77],[4,7459777836,2809853644,6565206060,84418904496,35581043504,400,6405072560,13559575228,42209468248,84418968496,573829064,32000,119999988000,15940273763]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r4,lp9a03214a83r59,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r86,lp9a03214a83r74,lp9a03214a83r87,lp9a03214a83r79,lp9a03214a83r76,lp9a03214a83r80],[4,7459777836,2809853644,6565206060,119999948000,400,6405072560,13559575228,42209468248,64000,573829064,32000,84418904496,119999988000,5164452361]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r4,lp9a03214a83r59,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r88,lp9a03214a83r74,lp9a03214a83r89,lp9a03214a83r82,lp9a03214a83r84,lp9a03214a83r85,lp9a03214a83r90],[1,1864944459,702463411,1641301515,29999995000,100,1601268140,13942260869,8000,143457266,5164460361,24835520639,21104734124,5164452361,15940273763]⟩]
private theorem lp9a03214a83k6:FQ.allOk 15 lp9a03214a83c6=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c7:List FQ.C:=[⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r92,lp9a03214a83r93,lp9a03214a83r59,lp9a03214a83r94,lp9a03214a83r95,lp9a03214a83r65,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r98],[108,201414001572,75866048388,177260563620,4318856302296,15040556933306,5618400390798,249106405488,26626008892,10800,89283393906,480925211084,6090615503712,844675391139,15493384728,83653565214]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r59,lp9a03214a83r99,lp9a03214a83r64,lp9a03214a83r65,lp9a03214a83r100,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r101,lp9a03214a83r98],[108,201414001572,75866048388,177260563620,3913217819140,14343577381950,6332667542046,10800,342892244868,549941694192,5075513063760,864684795600,963719916347,15493384728,29761131302,83653565214]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r92,lp9a03214a83r59,lp9a03214a83r102,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r103,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r101,lp9a03214a83r104],[12,22379333508,8429560932,19695618180,163900109280,302668722592,61104632688,1200,288228361200,40678725684,126628404744,221231350688,141190499243,1721487192,6405072560,384304449600]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r59,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r64,lp9a03214a83r65,lp9a03214a83r105,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r106,lp9a03214a83r107],[4,7459777836,2809853644,6565206060,31319001952,78557269360,400,33927786124,21841257352,20368210896,48038012200,144114196600,25713249881,573829064,3202536280,32025362800]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r59,lp9a03214a83r102,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r65,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r108,lp9a03214a83r109],[4,7459777836,2809853644,6565206060,224177603600,310836336160,110582632160,400,32025362800,13559575228,42209468248,192152208800,25713249881,573829064,3202536280,43682514704]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r49,lp9a03214a83r59,lp9a03214a83r61,lp9a03214a83r94,lp9a03214a83r78,lp9a03214a83r103,lp9a03214a83r65,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r110,lp9a03214a83r111],[4,7459777836,2809853644,6565206060,977446258448,1174017282308,400,13559575228,21104734124,42209468248,787503587332,253256841488,35897355329,573829064,14699661564,21104734124]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r49,lp9a03214a83r59,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r65,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r108,lp9a03214a83r112,lp9a03214a83r113,lp9a03214a83r114],[124,231253112916,87105462964,203521387860,3983013852624,2280001356000,12400,420346832068,1308493515688,3600000392000,404324399511,17788700984,59999990000,1416987231376,78557269360,599999900000]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r91,lp9a03214a83r59,lp9a03214a83r61,lp9a03214a83r94,lp9a03214a83r78,lp9a03214a83r65,lp9a03214a83r97,lp9a03214a83r112,lp9a03214a83r113,lp9a03214a83r76,lp9a03214a83r115,lp9a03214a83r111],[8,14919555672,5619707288,13130412120,31420895517,800,27119150456,6312112919,84418936496,75745419028,1147658128,143589421316,6498032201,57088242427,86780277045,6312112919]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r59,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r105,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r108,lp9a03214a83r112,lp9a03214a83r113,lp9a03214a83r76,lp9a03214a83r116],[124,231253112916,87105462964,203521387860,383013460624,12400,420346832068,1308493515688,3600000392000,404324399511,17788700984,59999990000,216987431376,78557269360,4919999428000,599999900000]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r91,lp9a03214a83r92,lp9a03214a83r59,lp9a03214a83r102,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r64,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r117,lp9a03214a83r118],[4,7459777836,2809853644,6565206060,32378551224,78557253360,31672222376,400,64050741600,34280942548,21488100928,20721367320,25713249881,573829064,1601268940,1601267340]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r59,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r100,lp9a03214a83r105,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r119,lp9a03214a83r120],[4,7459777836,2809853644,6565206060,75707909504,45922310768,165922298768,400,13559575228,42209468248,55339666608,40736453792,25713249881,573829064,20368210896,3202536280]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r91,lp9a03214a83r92,lp9a03214a83r59,lp9a03214a83r102,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r64,lp9a03214a83r105,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r121],[12,22379333508,8429560932,19695618180,81122948272,331747896480,46978598928,1200,64050725600,54804759444,112502370984,14126033760,192152272800,77139749643,1721487192,1601268140]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r91,lp9a03214a83r92,lp9a03214a83r59,lp9a03214a83r102,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r64,lp9a03214a83r105,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r122],[12,22379333508,8429560932,19695618180,81122948272,331747896480,46978598928,1200,32025362800,54804759444,112502370984,14126033760,256202998400,77139749643,1721487192,800634070]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r59,lp9a03214a83r102,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r103,lp9a03214a83r64,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r101,lp9a03214a83r123],[12,22379333508,8429560932,19695618180,286109374656,246346995680,1200,160126878000,167307130428,125155422288,21350111200,189206115888,66464634043,1721487192,2135023120,6405074160]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r59,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r103,lp9a03214a83r100,lp9a03214a83r105,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r119,lp9a03214a83r124],[4,7459777836,2809853644,6565206060,45922310768,97516075672,400,13559575228,42209468248,68406223096,55339666608,40736453792,25713249881,573829064,20368210896,3202536280]⟩,⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r92,lp9a03214a83r59,lp9a03214a83r102,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r103,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r101,lp9a03214a83r125],[12,22379333508,8429560932,19695618180,48608774400,193782461872,61104632688,1200,249797916240,40678725684,126628404744,214826276528,57924535163,1721487192,3843042896,3843044496]⟩]
private theorem lp9a03214a83k7:FQ.allOk 16 lp9a03214a83c7=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c8:List FQ.C:=[⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r92,lp9a03214a83r59,lp9a03214a83r102,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r103,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r101,lp9a03214a83r126],[12,22379333508,8429560932,19695618180,67823996880,214598952892,61104632688,1200,288228361200,40678725684,126628404744,213225007988,61127072243,1721487192,3202535480,4803805620]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r4,lp9a03214a83r92,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r63,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r130,lp9a03214a83r131,lp9a03214a83r132,lp9a03214a83r133,lp9a03214a83r76],[3,5594833377,26685821628,47000,300,4803804420,41826763107,19500,63314163372,3442954029,8000,36112410504,2107390233,4923904545,430371798,89999959000]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r134,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r130,lp9a03214a83r131,lp9a03214a83r132,lp9a03214a83r133,lp9a03214a83r82,lp9a03214a83r84,lp9a03214a83r135],[3,5594833377,90000032000,300,4803804420,41826782607,47000,3442954029,8000,36112410504,2107390233,4923904545,430371798,89999912000,63314202372,63314210372]⟩]
private theorem lp9a03214a83k8:FQ.allOk 16 lp9a03214a83c8=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c9:List FQ.C:=[⟨[lp9a03214a83r56,lp9a03214a83r57,lp9a03214a83r70,lp9a03214a83r71,lp9a03214a83r58,lp9a03214a83r59,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r136,lp9a03214a83r103,lp9a03214a83r65,lp9a03214a83r100,lp9a03214a83r96,lp9a03214a83r97,lp9a03214a83r108,lp9a03214a83r112,lp9a03214a83r137],[4,7459777836,2809853644,6565206060,207011900984,400,13559575228,42209468248,101728106140,78557269360,52746722120,69702743340,25713249881,573829064,3202536280,159773697576,101728106140]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r140,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r141,lp9a03214a83r78,lp9a03214a83r73,lp9a03214a83r142,lp9a03214a83r143,lp9a03214a83r144,lp9a03214a83r145],[4,2809853644,6565206060,79254424135,45832922575,165832910575,5164460361,400,1240612199,44546353394,5164460361,11222690082,61973556332,7459777836,86832087268,573829064,63761095052]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r91,lp9a03214a83r18,lp9a03214a83r146,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r147,lp9a03214a83r142,lp9a03214a83r143,lp9a03214a83r81,lp9a03214a83r144,lp9a03214a83r148],[20,14049268220,32826030300,422094422480,355810155040,9067096528,84419000496,84419000496,2000,32025362800,278845217380,337675841984,253256841488,37298889180,303063168796,16387158443,2869145320,253256841488]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r141,lp9a03214a83r78,lp9a03214a83r147,lp9a03214a83r142,lp9a03214a83r134,lp9a03214a83r149,lp9a03214a83r150,lp9a03214a83r151,lp9a03214a83r152],[16,11239414576,26260824240,647350760716,886550314048,1600,23324987554,57681254941,2295302686,165394918963,2295302686,29839111344,477704649314,162760411344,165734123896,27543760232,2295316256]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r143,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r68,lp9a03214a83r153,lp9a03214a83r154,lp9a03214a83r155,lp9a03214a83r156],[3,5594833377,63314163372,116685733628,89999959000,300,4803804420,10169681421,31657101186,90516010240,3442954029,8000,2107390233,4923904545,31657105186,430371798,31657105186]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r143,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r157,lp9a03214a83r158,lp9a03214a83r69,lp9a03214a83r159,lp9a03214a83r156],[3,5594833377,63314163372,116685733628,89999959000,300,4803804420,10169681421,31657101186,90516010240,3442954029,8000,31657105186,2107390233,4923904545,430371798,31657105186]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r143,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r160,lp9a03214a83r158,lp9a03214a83r161,lp9a03214a83r162,lp9a03214a83r156],[3,5594833377,63314163372,116685733628,89999959000,300,4803804420,10169681421,31657101186,90516010240,3442954029,8000,31657105186,2107390233,4923904545,430371798,31657105186]⟩,⟨[lp9a03214a83r127,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r142,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r163,lp9a03214a83r164,lp9a03214a83r165,lp9a03214a83r166,lp9a03214a83r156,lp9a03214a83r167],[3,63314163372,116685733628,89999959000,300,4803804420,10169681421,31657101186,5594833377,3442954029,8000,2107390233,4923904545,6215037945,430371798,31657105186,22473951418]⟩,⟨[lp9a03214a83r127,lp9a03214a83r4,lp9a03214a83r92,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r63,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r164,lp9a03214a83r165,lp9a03214a83r166,lp9a03214a83r168,lp9a03214a83r169,lp9a03214a83r170,lp9a03214a83r76],[3,26685821628,47000,300,4803804420,41826763107,19500,63314163372,3442954029,8000,4923904545,6215037945,430371798,2107390233,7075763535,-5594833377,89999959000]⟩,⟨[lp9a03214a83r127,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r134,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r164,lp9a03214a83r165,lp9a03214a83r166,lp9a03214a83r168,lp9a03214a83r169,lp9a03214a83r170,lp9a03214a83r82,lp9a03214a83r84,lp9a03214a83r135],[3,90000032000,300,4803804420,41826782607,47000,3442954029,8000,4923904545,6215037945,430371798,2107390233,7075763535,-5594833377,89999912000,63314202372,63314210372]⟩,⟨[lp9a03214a83r127,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r63,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r171,lp9a03214a83r164,lp9a03214a83r166,lp9a03214a83r168,lp9a03214a83r169,lp9a03214a83r172,lp9a03214a83r173],[3,44999932500,71685754128,300,4803804420,19326796857,22499985750,18314230872,3442954029,8000,44999979500,4923904545,430371798,2107390233,7075763535,-4350093486,1864944459]⟩,⟨[lp9a03214a83r127,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r63,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r171,lp9a03214a83r164,lp9a03214a83r166,lp9a03214a83r168,lp9a03214a83r169,lp9a03214a83r174,lp9a03214a83r175],[3,44999932500,71685754128,300,4803804420,19326796857,22499985750,18314230872,3442954029,8000,44999979500,4923904545,430371798,2107390233,7075763535,620204568,5594833377]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r49,lp9a03214a83r140,lp9a03214a83r18,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r143,lp9a03214a83r176,lp9a03214a83r177,lp9a03214a83r178,lp9a03214a83r179,lp9a03214a83r68,lp9a03214a83r180],[4,7459777836,6565206060,54418881496,24000,27209466748,60000006000,400,6405072560,13559575228,42209468248,66269058824,30000003000,32790507252,-57209469748,16147652843,2809853644,573829064]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r18,lp9a03214a83r146,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r181,lp9a03214a83r147,lp9a03214a83r143,lp9a03214a83r178,lp9a03214a83r182,lp9a03214a83r183],[20,37298889180,14049268220,32826030300,422094422480,346743058512,84419000496,84419000496,2000,32025362800,278845217380,346742938512,9067096528,253256841488,265764279616,-253256841488,47947756963,2869145320]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r18,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r181,lp9a03214a83r147,lp9a03214a83r143,lp9a03214a83r176,lp9a03214a83r178,lp9a03214a83r184,lp9a03214a83r68,lp9a03214a83r153,lp9a03214a83r159],[20,37298889180,337675421984,262324058016,168838000992,2000,32025362800,278845217380,177904937520,93486097024,168837840992,265764279616,84419000496,-253256841488,47947756963,14049268220,32826030300,2869145320]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r138,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r18,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r181,lp9a03214a83r147,lp9a03214a83r143,lp9a03214a83r176,lp9a03214a83r178,lp9a03214a83r185,lp9a03214a83r69,lp9a03214a83r186],[20,37298889180,14049268220,337675421984,262324058016,168838000992,2000,32025362800,278845217380,177904937520,93486097024,168837840992,265764279616,84419000496,-253256841488,47947756963,32826030300,2869145320]⟩]
private theorem lp9a03214a83k9:FQ.allOk 17 lp9a03214a83c9=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c10:List FQ.C:=[⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r141,lp9a03214a83r147,lp9a03214a83r134,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r191],[108,201414001572,177260563620,4042133610078,5442989352806,10800,89283393906,480925211084,148785029100,1920543690516,5788257080440,302358423272,5194386176960,-984115853691,75866048388,15493384728,83653565214]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r134,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r192,lp9a03214a83r193,lp9a03214a83r194],[20,37298889180,32826030300,6144449107152,3367690367312,2000,67797876140,211047341240,2110474312400,2110473892400,4461697188160,-838451268245,14049268220,2869145320,1266284367440,84418952496,136812542192]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r140,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r187,lp9a03214a83r188,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r192,lp9a03214a83r195,lp9a03214a83r196],[28,52218444852,45956442420,339055515200,328607929456,2800,94917026596,295466277736,13256733488,222554425552,284022230752,-119814423235,19668975508,4016803448,288837728992,44835507920,511391930544]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r91,lp9a03214a83r140,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r193,lp9a03214a83r76,lp9a03214a83r197],[4,7459777836,6565206060,84418884496,14506511760,10184105448,400,13559575228,42209468248,21841257352,91832395376,-4312654995,2809853644,573829064,3202536280,105493476240,106260225848]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r193,lp9a03214a83r82,lp9a03214a83r198,lp9a03214a83r84],[12,22379333508,19695618180,253256653488,256039986976,1200,167307130428,171783997904,212520451696,488017637824,-92633134371,8429560932,1721487192,9607608840,-746121829760,75707909504,253256809488]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r199,lp9a03214a83r200,lp9a03214a83r76,lp9a03214a83r201],[12,22379333508,19695618180,834560879476,1200,40678725684,126628404744,202336314248,576456626400,488017637824,-92633134371,8429560932,1721487192,133112062212,9607608840,685264203012,65523772056]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r199,lp9a03214a83r76,lp9a03214a83r202,lp9a03214a83r192,lp9a03214a83r203],[12,22379333508,19695618180,531056408104,1200,40678725684,126628404744,171783997904,488017637824,-92633134371,8429560932,1721487192,234280219336,381759731640,136812542192,212520451696,9607608840]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r199,lp9a03214a83r76,lp9a03214a83r204,lp9a03214a83r205],[12,22379333508,19695618180,758116478744,1200,40678725684,126628404744,180495056896,445409082288,313287579008,-92633134371,8429560932,1721487192,100350176184,652502316984,9607608840,131047544112]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r178,lp9a03214a83r206,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r76,lp9a03214a83r204,lp9a03214a83r207,lp9a03214a83r0],[4,7459777836,6565206060,122272807248,400,13559575228,42209468248,-32025362800,45123764224,164594211968,-30877711457,2809853644,573829064,184050713600,3202536280,1441249520,112023881680]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r134,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r189,lp9a03214a83r68,lp9a03214a83r190,lp9a03214a83r208,lp9a03214a83r209],[12,22379333508,19695618180,862565905056,253093738064,1200,40678725684,126628404744,969472130992,393015444592,1214017789488,1000423442624,-188709222771,8429560932,1721487192,61104632688,19215217680]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r141,lp9a03214a83r147,lp9a03214a83r134,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r130,lp9a03214a83r210,lp9a03214a83r211,lp9a03214a83r191],[108,201414001572,75866048388,177260563620,4042133610078,5442989352806,10800,89283393906,480925211084,148785029100,1920543690516,5788257080440,302358423272,5194386176960,984115853691,15493384728,83653565214]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r140,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r134,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r210,lp9a03214a83r211,lp9a03214a83r192,lp9a03214a83r193],[12,22379333508,8429560932,19695618180,321080926368,296776188768,136812542192,1200,40678725684,126628404744,171784249904,171783997904,488017637824,92633134371,1721487192,212520451696,9607608840]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r181,lp9a03214a83r134,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r206,lp9a03214a83r130,lp9a03214a83r210,lp9a03214a83r211,lp9a03214a83r200],[12,22379333508,8429560932,19695618180,701448817264,1200,145115849764,22191280664,208874248160,331747896480,-96076088400,2882499040,133930043152,488017637824,92633134371,1721487192,9607608840]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r134,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r210,lp9a03214a83r211,lp9a03214a83r208,lp9a03214a83r209],[12,22379333508,8429560932,19695618180,862565905056,253093738064,1200,40678725684,126628404744,969472130992,393015444592,1214017789488,1000423442624,188709222771,1721487192,61104632688,19215217680]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r49,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r134,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r210,lp9a03214a83r211,lp9a03214a83r208,lp9a03214a83r209],[12,22379333508,8429560932,19695618180,253093738064,862565905056,1200,40678725684,126628404744,1222565869056,393015444592,1214017789488,1000423442624,188709222771,1721487192,61104632688,19215217680]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r49,lp9a03214a83r140,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r141,lp9a03214a83r78,lp9a03214a83r134,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r130,lp9a03214a83r152,lp9a03214a83r212],[12,22379333508,8429560932,19695618180,682233599584,194452425624,107413187064,1200,40678725684,19215217680,126628404744,554452389624,106260225848,230582708160,180574154944,1721487192,34987481331]⟩]
private theorem lp9a03214a83k10:FQ.allOk 17 lp9a03214a83c10=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c11:List FQ.C:=[⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r18,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r181,lp9a03214a83r147,lp9a03214a83r176,lp9a03214a83r178,lp9a03214a83r213,lp9a03214a83r170,lp9a03214a83r214,lp9a03214a83r215],[20,14049268220,32826030300,337675421984,262324058016,168838000992,2000,32025362800,278845217380,177904937520,93486097024,168837840992,84419000496,-253256841488,-303063168796,-37298889180,2869145320,47947756963]⟩,⟨[lp9a03214a83r127,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r18,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r181,lp9a03214a83r147,lp9a03214a83r176,lp9a03214a83r178,lp9a03214a83r213,lp9a03214a83r170,lp9a03214a83r214,lp9a03214a83r216,lp9a03214a83r68],[20,32826030300,337675421984,262324058016,168838000992,2000,32025362800,278845217380,177904937520,93486097024,168837840992,84419000496,-253256841488,-303063168796,-37298889180,2869145320,47947756963,14049268220]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r141,lp9a03214a83r147,lp9a03214a83r134,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r213,lp9a03214a83r170,lp9a03214a83r214,lp9a03214a83r217,lp9a03214a83r191],[108,75866048388,177260563620,4042133610078,5442989352806,10800,89283393906,480925211084,148785029100,1920543690516,5788257080440,302358423272,4992972175388,-201414001572,15493384728,984115853691,83653565214]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r213,lp9a03214a83r170,lp9a03214a83r214,lp9a03214a83r217,lp9a03214a83r218,lp9a03214a83r193],[12,8429560932,19695618180,328964562992,367582282240,180332077472,1200,40678725684,126628404744,171783997904,136812542192,465638304316,-22379333508,1721487192,92633134371,75707909504,9607608840]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r181,lp9a03214a83r134,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r206,lp9a03214a83r213,lp9a03214a83r170,lp9a03214a83r214,lp9a03214a83r217,lp9a03214a83r200],[12,8429560932,19695618180,701448817264,1200,145115849764,22191280664,208874248160,331747896480,-96076088400,2882499040,133930043152,465638304316,-22379333508,1721487192,92633134371,9607608840]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r49,lp9a03214a83r91,lp9a03214a83r67,lp9a03214a83r61,lp9a03214a83r78,lp9a03214a83r134,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r213,lp9a03214a83r170,lp9a03214a83r214,lp9a03214a83r217,lp9a03214a83r208,lp9a03214a83r209],[12,8429560932,19695618180,862565905056,253093738064,1200,40678725684,126628404744,969472130992,393015444592,1214017789488,978044109116,-22379333508,1721487192,188709222771,61104632688,19215217680]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r141,lp9a03214a83r62,lp9a03214a83r147,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r172,lp9a03214a83r173,lp9a03214a83r214],[168,118013853048,275738654520,3320409945688,2749259759802,16800,244912369317,2342299825992,24100678203,289937414184,1278510915672,201082524941,-651162662646,940372145082,-293234216240,104436889704,24100820688]⟩,⟨[lp9a03214a83r127,lp9a03214a83r138,lp9a03214a83r139,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r141,lp9a03214a83r62,lp9a03214a83r147,lp9a03214a83r187,lp9a03214a83r178,lp9a03214a83r188,lp9a03214a83r174,lp9a03214a83r175,lp9a03214a83r214],[168,118013853048,275738654520,3320409945688,2749259759802,16800,244912369317,2342299825992,24100678203,289937414184,1278510915672,201082524941,-651162662646,940372145082,84360436832,313310669112,24100820688]⟩]
private theorem lp9a03214a83k11:FQ.allOk 17 lp9a03214a83c11=true:=by decide +kernel
@[reducible] private noncomputable def lp9a03214a83c12:List FQ.C:=[⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r147,lp9a03214a83r143,lp9a03214a83r134,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r68,lp9a03214a83r153,lp9a03214a83r219,lp9a03214a83r155,lp9a03214a83r220],[5,9324722295,107790379752,88952538760,500,8006340700,69711304345,84418960496,63314210372,66441069904,2266774132,5738256715,21104750124,3512317055,8206507575,15828552593,717286330,15828552593]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r147,lp9a03214a83r143,lp9a03214a83r134,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r221,lp9a03214a83r158,lp9a03214a83r69,lp9a03214a83r159,lp9a03214a83r220],[5,9324722295,107790379752,88952538760,500,8006340700,69711304345,84418960496,63314210372,66441069904,2266774132,5738256715,21104750124,15828552593,3512317055,8206507575,717286330,15828552593]⟩,⟨[lp9a03214a83r127,lp9a03214a83r57,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r147,lp9a03214a83r143,lp9a03214a83r134,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r222,lp9a03214a83r158,lp9a03214a83r161,lp9a03214a83r162,lp9a03214a83r220],[5,9324722295,107790379752,88952538760,500,8006340700,69711304345,84418960496,63314210372,66441069904,2266774132,5738256715,21104750124,15828552593,3512317055,8206507575,717286330,15828552593]⟩,⟨[lp9a03214a83r127,lp9a03214a83r72,lp9a03214a83r4,lp9a03214a83r67,lp9a03214a83r60,lp9a03214a83r61,lp9a03214a83r62,lp9a03214a83r181,lp9a03214a83r147,lp9a03214a83r142,lp9a03214a83r128,lp9a03214a83r129,lp9a03214a83r171,lp9a03214a83r223,lp9a03214a83r224,lp9a03214a83r165,lp9a03214a83r225,lp9a03214a83r220],[3,63314163372,53267369928,300,4803804420,41826782607,46987796172,104153328,36732615072,5594833377,3442954029,12244213024,2093185252,2107390233,4923904545,42947653017,430371798,9183153768]⟩]
private theorem lp9a03214a83k12:FQ.allOk 18 lp9a03214a83c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x170

section ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp7a94305bd3r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp7a94305bd3r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp7a94305bd3r2:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp7a94305bd3r3:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp7a94305bd3r4:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp7a94305bd3r5:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def lp7a94305bd3r6:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def lp7a94305bd3r7:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lp7a94305bd3r8:FQ.R:=.eq (.v 1) (.k 0)
private noncomputable def lp7a94305bd3r9:FQ.R:=.le (.v 0) (.add (.v 2) (.v 3))
private noncomputable def lp7a94305bd3r10:FQ.R:=.le (.sub (.add (.v 2) (.v 3)) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp7a94305bd3r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp7a94305bd3r12:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp7a94305bd3r13:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp7a94305bd3r14:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 1)) (.mul (2) (.neg (.k 1)))
private noncomputable def lp7a94305bd3r15:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp7a94305bd3r16:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp7a94305bd3r17:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp7a94305bd3r18:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp7a94305bd3r19:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp7a94305bd3r20:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp7a94305bd3r21:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp7a94305bd3r22:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp7a94305bd3r23:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp7a94305bd3r24:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp7a94305bd3r25:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp7a94305bd3r26:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lp7a94305bd3r27:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lp7a94305bd3r28:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lp7a94305bd3r29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lp7a94305bd3r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lp7a94305bd3r31:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (4233361094) (.sub (.v 0) (.v 1))) (.mul (8692877693) (.v 1))) (.mul (-13484026484) (.v 2))) (.mul (3083557330) (.v 3))) (.mul (3658457812) (.sub (.v 4) (.v 5)))) (.mul (-6742014742) (.v 6))) (.mul (-1149800964) (.sub (.v 7) (.v 5)))) (.mul (1175932804) (.v 8))) (.mul (418109641) (.v 9))) (.mul (10) (.v 10))) (.mul (182922881) (.v 11))) (.mul (65329600) (.v 12))) (.k 0)
private noncomputable def lp7a94305bd3r32:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp7a94305bd3r33:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp7a94305bd3r34:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp7a94305bd3r35:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp7a94305bd3r36:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lp7a94305bd3r37:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp7a94305bd3r38:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp7a94305bd3r39:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp7a94305bd3r40:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp7a94305bd3r41:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp7a94305bd3r42:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp7a94305bd3r43:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def lp7a94305bd3r44:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp7a94305bd3r45:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp7a94305bd3r46:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def lp7a94305bd3r47:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def lp7a94305bd3r48:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def lp7a94305bd3r49:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp7a94305bd3r50:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp7a94305bd3r51:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp7a94305bd3r52:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lp7a94305bd3r53:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp7a94305bd3r54:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp7a94305bd3r55:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp7a94305bd3r56:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp7a94305bd3r57:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp7a94305bd3r58:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp7a94305bd3r59:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp7a94305bd3r60:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp7a94305bd3r61:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp7a94305bd3r62:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lp7a94305bd3r63:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp7a94305bd3r64:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp7a94305bd3r65:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp7a94305bd3r66:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp7a94305bd3r67:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp7a94305bd3r68:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp7a94305bd3r69:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp7a94305bd3r70:FQ.R:=.le (.add (.sub (.v 14) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp7a94305bd3r71:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lp7a94305bd3r72:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (4233361094) (.sub (.v 0) (.v 1))) (.mul (8692877693) (.v 1))) (.mul (-13484026484) (.v 2))) (.mul (3083557330) (.v 3))) (.mul (3658457812) (.sub (.v 4) (.v 5)))) (.mul (-6742014742) (.v 6))) (.mul (-1149800964) (.sub (.v 7) (.v 5)))) (.mul (1175932804) (.v 8))) (.mul (9093880470) (.v 6))) (.mul (418109641) (.v 9))) (.mul (-2691579329) (.v 10))) (.mul (10) (.v 11))) (.mul (182922881) (.v 12))) (.mul (65329600) (.v 13))) (.k 0)
private noncomputable def lp7a94305bd3r73:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lp7a94305bd3r74:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp7a94305bd3r75:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp7a94305bd3r76:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp7a94305bd3r77:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def lp7a94305bd3r78:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp7a94305bd3r79:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def lp7a94305bd3r80:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.v 14))) (.v 13)
private noncomputable def lp7a94305bd3r81:FQ.R:=.le (.sub (.add (.mul (2) (.v 10)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp7a94305bd3r82:FQ.R:=.le (.sub (.v 10) (.v 14)) (.v 8)
private noncomputable def lp7a94305bd3r83:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lp7a94305bd3r84:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def lp7a94305bd3r85:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7a94305bd3r86:FQ.R:=.le (.mul (-15) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r87:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp7a94305bd3r88:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp7a94305bd3r89:FQ.R:=.eq (.v 10) (.v 14)
private noncomputable def lp7a94305bd3r90:FQ.R:=.le (.mul (2) (.v 14)) (.v 12)
private noncomputable def lp7a94305bd3r91:FQ.R:=.le (.mul (6) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r92:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7a94305bd3r93:FQ.R:=.le (.v 14) (.mul (16) (.k 8))
private noncomputable def lp7a94305bd3r94:FQ.R:=.le (.mul (2) (.add (.k 35) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7a94305bd3r95:FQ.R:=.le (.v 14) (.mul (16) (.k 9))
private noncomputable def lp7a94305bd3r96:FQ.R:=.le (.mul (2) (.add (.k 39) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7a94305bd3r97:FQ.R:=.le (.v 14) (.mul (16) (.k 10))
private noncomputable def lp7a94305bd3r98:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7a94305bd3r99:FQ.R:=.le (.v 14) (.mul (16) (.k 11))
private noncomputable def lp7a94305bd3r100:FQ.R:=.le (.mul (2) (.add (.k 47) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7a94305bd3r101:FQ.R:=.le (.v 14) (.mul (16) (.k 12))
private noncomputable def lp7a94305bd3r102:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp7a94305bd3r103:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp7a94305bd3r104:FQ.R:=.le (.mul (4) (.v 14)) (.v 12)
private noncomputable def lp7a94305bd3r105:FQ.R:=.le (.mul (30) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r106:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp7a94305bd3r107:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp7a94305bd3r108:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def lp7a94305bd3r109:FQ.R:=.le (.v 13) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7a94305bd3r110:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def lp7a94305bd3r111:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def lp7a94305bd3r112:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lp7a94305bd3r113:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul (2) (.k 0))
private noncomputable def lp7a94305bd3r114:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp7a94305bd3r115:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp7a94305bd3r116:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lp7a94305bd3r117:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 10))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp7a94305bd3r118:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp7a94305bd3r119:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 12)
private noncomputable def lp7a94305bd3r120:FQ.R:=.le (.v 15) (.v 14)
private noncomputable def lp7a94305bd3r121:FQ.R:=.le (.mul (-10) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r122:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp7a94305bd3r123:FQ.R:=.le (.v 15) (.mul (2) (.v 14))
private noncomputable def lp7a94305bd3r124:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r125:FQ.R:=.le (.v 15) (.mul (3) (.v 14))
private noncomputable def lp7a94305bd3r126:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def lp7a94305bd3r127:FQ.R:=.le (.mul (16) (.add (.k 8) (.k 1))) (.v 14)
private noncomputable def lp7a94305bd3r128:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 35))
private noncomputable def lp7a94305bd3r129:FQ.R:=.le (.mul (16) (.add (.k 9) (.k 1))) (.v 14)
private noncomputable def lp7a94305bd3r130:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 39))
private noncomputable def lp7a94305bd3r131:FQ.R:=.le (.mul (16) (.add (.k 10) (.k 1))) (.v 14)
private noncomputable def lp7a94305bd3r132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def lp7a94305bd3r133:FQ.R:=.le (.mul (16) (.add (.k 11) (.k 1))) (.v 14)
private noncomputable def lp7a94305bd3r134:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 47))
private noncomputable def lp7a94305bd3r135:FQ.R:=.le (.mul (16) (.add (.k 12) (.k 1))) (.v 14)
private noncomputable def lp7a94305bd3r136:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 51))
private noncomputable def lp7a94305bd3r137:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7a94305bd3r138:FQ.R:=.le (.mul (2) (.v 14)) (.v 10)
private noncomputable def lp7a94305bd3r139:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul (5) (.v 15))) (.v 13)
private noncomputable def lp7a94305bd3r140:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 10)) (.v 14))
private noncomputable def lp7a94305bd3r141:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def lp7a94305bd3r142:FQ.R:=.le (.mul (4) (.v 10)) (.v 15)
private noncomputable def lp7a94305bd3r143:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def lp7a94305bd3r144:FQ.R:=.eq (.v 10) (.mul (3) (.v 14))
private noncomputable def lp7a94305bd3r145:FQ.R:=.le (.mul (4) (.v 14)) (.v 8)
private noncomputable def lp7a94305bd3r146:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lp7a94305bd3r147:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def lp7a94305bd3r148:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def lp7a94305bd3r149:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp7a94305bd3r150:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def lp7a94305bd3r151:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp7a94305bd3r152:FQ.R:=.le (.mul (0) (.v 15)) (.v 13)
private noncomputable def lp7a94305bd3r153:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lp7a94305bd3r154:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 14))
private noncomputable def lp7a94305bd3r155:FQ.R:=.le (.mul (-13) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r156:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 15))
private noncomputable def lp7a94305bd3r157:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def lp7a94305bd3r158:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 14))
private noncomputable def lp7a94305bd3r159:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r160:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def lp7a94305bd3r161:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp7a94305bd3r162:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def lp7a94305bd3r163:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def lp7a94305bd3r164:FQ.R:=.le (.mul (-12) (.v 15)) (.v 13)
private noncomputable def lp7a94305bd3r165:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 14))
private noncomputable def lp7a94305bd3r166:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r167:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lp7a94305bd3r168:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp7a94305bd3r169:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp7a94305bd3r170:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp7a94305bd3r171:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp7a94305bd3r172:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp7a94305bd3r173:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def lp7a94305bd3r174:FQ.R:=.le (.mul (7) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7a94305bd3r175:FQ.R:=.le (.mul (-9) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r176:FQ.R:=.le (.mul (8) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7a94305bd3r177:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp7a94305bd3r178:FQ.R:=.eq (.v 10) (.mul (2) (.v 14))
private noncomputable def lp7a94305bd3r179:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def lp7a94305bd3r180:FQ.R:=.le (.mul (4) (.v 14)) (.v 10)
private noncomputable def lp7a94305bd3r181:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 12)
private noncomputable def lp7a94305bd3r182:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def lp7a94305bd3r183:FQ.R:=.le (.mul (-10) (.v 15)) (.v 13)
private noncomputable def lp7a94305bd3r184:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp7a94305bd3r185:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def lp7a94305bd3r186:FQ.R:=.le (.mul (2) (.v 15)) (.v 12)
private noncomputable def lp7a94305bd3r187:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def lp7a94305bd3r188:FQ.R:=.le (.mul (6) (.v 15)) (.v 13)
private noncomputable def lp7a94305bd3r189:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 8)
private noncomputable def lp7a94305bd3r190:FQ.R:=.le (.mul (2) (.v 15)) (.v 10)
private noncomputable def lp7a94305bd3r191:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (5) (.v 16))) (.v 13)
@[reducible] private noncomputable def lp7a94305bd3c0:List FQ.C:=[⟨[lp7a94305bd3r0,lp7a94305bd3r1],[1,1]⟩]
private theorem lp7a94305bd3k0:FQ.allOk 1 lp7a94305bd3c0=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c1:List FQ.C:=[⟨[lp7a94305bd3r1,lp7a94305bd3r2,lp7a94305bd3r3],[2,1,1]⟩,⟨[lp7a94305bd3r4,lp7a94305bd3r5,lp7a94305bd3r6],[1,1,1]⟩]
private theorem lp7a94305bd3k1:FQ.allOk 2 lp7a94305bd3c1=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c2:List FQ.C:=[⟨[lp7a94305bd3r7,lp7a94305bd3r8,lp7a94305bd3r9,lp7a94305bd3r10],[-1,1,1,1]⟩]
private theorem lp7a94305bd3k2:FQ.allOk 4 lp7a94305bd3c2=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c3:List FQ.C:=[⟨[lp7a94305bd3r11,lp7a94305bd3r12,lp7a94305bd3r13,lp7a94305bd3r14],[1,1,1,1]⟩]
private theorem lp7a94305bd3k3:FQ.allOk 5 lp7a94305bd3c3=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c4:List FQ.C:=[⟨[lp7a94305bd3r15,lp7a94305bd3r16,lp7a94305bd3r17,lp7a94305bd3r18,lp7a94305bd3r19,lp7a94305bd3r20],[2,1,1,1,-3,1]⟩]
private theorem lp7a94305bd3k4:FQ.allOk 6 lp7a94305bd3c4=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c5:List FQ.C:=[⟨[lp7a94305bd3r11,lp7a94305bd3r21,lp7a94305bd3r22,lp7a94305bd3r23,lp7a94305bd3r24,lp7a94305bd3r25,lp7a94305bd3r26,lp7a94305bd3r27,lp7a94305bd3r28,lp7a94305bd3r29],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lp7a94305bd3r11,lp7a94305bd3r21,lp7a94305bd3r22,lp7a94305bd3r23,lp7a94305bd3r24,lp7a94305bd3r25,lp7a94305bd3r26,lp7a94305bd3r27,lp7a94305bd3r28,lp7a94305bd3r30],[14,6,1,2,2,1,2,5,-1,1]⟩]
private theorem lp7a94305bd3k5:FQ.allOk 9 lp7a94305bd3c5=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c6:List FQ.C:=[⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r33,lp7a94305bd3r16,lp7a94305bd3r34,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r37,lp7a94305bd3r38,lp7a94305bd3r39,lp7a94305bd3r40,lp7a94305bd3r41,lp7a94305bd3r42],[1,1175932804,1300,80,4459516599,10,3344874790,418109641,1500,2508655428,4233357814,-3083557010,182922881,65329600]⟩]
private theorem lp7a94305bd3k6:FQ.allOk 13 lp7a94305bd3c6=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c7:List FQ.C:=[⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r44,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r34,lp7a94305bd3r46,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r49,lp7a94305bd3r50,lp7a94305bd3r51,lp7a94305bd3r52],[3,3527798412,548768643,8466715388,8400,17611908091,4233358294,30,39197916,587966559,195988800,23518646276,11759328838,5017312698,1254328923]⟩,⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r53,lp7a94305bd3r16,lp7a94305bd3r34,lp7a94305bd3r54,lp7a94305bd3r46,lp7a94305bd3r55,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r49,lp7a94305bd3r50,lp7a94305bd3r51,lp7a94305bd3r56],[1,1175932804,182922881,4233358294,4459516599,10,418109641,13065972,2800,195988853,65329600,13484026484,2508654048,2508656848,4233360694]⟩,⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r34,lp7a94305bd3r54,lp7a94305bd3r46,lp7a94305bd3r55,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r49,lp7a94305bd3r50,lp7a94305bd3r51,lp7a94305bd3r57],[1,1175932804,182922881,4233360694,4459516599,10,418109641,13065972,400,195988853,65329600,13484026484,6742014742,2508656848,4233358294]⟩,⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r44,lp7a94305bd3r22,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r34,lp7a94305bd3r54,lp7a94305bd3r46,lp7a94305bd3r58,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r51,lp7a94305bd3r59],[1,1175932804,182922881,862353123,5879665419,7830524170,3371007571,10,418109641,13065972,5879661619,195988853,65329600,2508656848,5879664419]⟩,⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r44,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r34,lp7a94305bd3r60,lp7a94305bd3r46,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r49,lp7a94305bd3r50,lp7a94305bd3r61,lp7a94305bd3r62],[1,1175932804,182922881,4233357894,2800,4459516599,10,4233358294,13065972,195988853,65329600,13484026484,2508656848,1724701446,418109641]⟩,⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r34,lp7a94305bd3r54,lp7a94305bd3r46,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r63,lp7a94305bd3r64,lp7a94305bd3r51,lp7a94305bd3r65,lp7a94305bd3r66],[1,1175932804,182922881,4233361094,4459516599,10,418109641,13065972,195988853,65329600,13484026484,3371007571,2508656848,6742014742,5879664419]⟩,⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r67,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r34,lp7a94305bd3r54,lp7a94305bd3r46,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r63,lp7a94305bd3r51,lp7a94305bd3r68,lp7a94305bd3r69],[1,1175932804,182922881,400,4233361094,4459516599,10,418109641,13065972,195988853,65329600,13484026484,2508656848,4233358294,6742015142]⟩]
private theorem lp7a94305bd3k7:FQ.allOk 14 lp7a94305bd3c7=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c8:List FQ.C:=[⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r44,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r34,lp7a94305bd3r54,lp7a94305bd3r46,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r49,lp7a94305bd3r51,lp7a94305bd3r70,lp7a94305bd3r71],[6,7055596824,1097537286,40452088452,16800,35223816182,8466716588,60,2508657846,5958060251,7055597537,391977600,47037292552,15051941088,47037315352,23518657676]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r73,lp7a94305bd3r11,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r79,lp7a94305bd3r80,lp7a94305bd3r81],[6,7055596824,1097537286,13484026280,22891472788,35223816182,8466716588,60,2508657846,10034625396,30966235629,30887839378,14111194368,7055597537,391977600,23518657676]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r73,lp7a94305bd3r44,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r79,lp7a94305bd3r80,lp7a94305bd3r81],[6,7055596824,1097537286,22891472788,13484026280,35223816182,8466716588,60,2508657846,10034625396,30966235629,30887839378,37002667156,7055597537,391977600,23518657676]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r73,lp7a94305bd3r44,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r82,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r83,lp7a94305bd3r84,lp7a94305bd3r85,lp7a94305bd3r86],[6,1097537286,8466694262,37002683956,35223816182,8466716588,60,2508657846,10034625396,7055596824,391980416,37002667156,9093879150,14424778526,391977701,391977600]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r89,lp7a94305bd3r90,lp7a94305bd3r91,lp7a94305bd3r92,lp7a94305bd3r93],[3,3527798412,18814934422,17611908091,4233358294,30,313592444,1254328923,4703720254,18814926022,-783955402,8074737987,548768643,195988800,11759328838,5801267901]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r89,lp7a94305bd3r90,lp7a94305bd3r91,lp7a94305bd3r94,lp7a94305bd3r95],[3,3527798412,18814934422,17611908091,4233358294,30,313592444,1254328923,4703720254,18814926022,-783955402,8074737987,548768643,195988800,11759328838,5801267901]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r89,lp7a94305bd3r90,lp7a94305bd3r91,lp7a94305bd3r96,lp7a94305bd3r97],[3,3527798412,18814934422,17611908091,4233358294,30,313592444,1254328923,4703720254,18814926022,-783955402,8074737987,548768643,195988800,11759328838,5801267901]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r89,lp7a94305bd3r90,lp7a94305bd3r91,lp7a94305bd3r98,lp7a94305bd3r99],[3,3527798412,18814934422,17611908091,4233358294,30,313592444,1254328923,4703720254,18814926022,-783955402,8074737987,548768643,195988800,11759328838,5801267901]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r89,lp7a94305bd3r90,lp7a94305bd3r91,lp7a94305bd3r100,lp7a94305bd3r101],[3,3527798412,18814934422,17611908091,4233358294,30,313592444,1254328923,4703720254,18814926022,-783955402,8074737987,548768643,195988800,11759328838,5801267901]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r60,lp7a94305bd3r102,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r103,lp7a94305bd3r89,lp7a94305bd3r104,lp7a94305bd3r105],[3,3527798412,5566097178,16932476129,3553926332,30,1254328923,2038295886,1489508406,585,7055597184,-104523440,9590388470,8074737987,548768643,195988800]⟩]
private theorem lp7a94305bd3k8:FQ.allOk 15 lp7a94305bd3c8=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c9:List FQ.C:=[⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r34,lp7a94305bd3r106,lp7a94305bd3r107,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r108,lp7a94305bd3r46,lp7a94305bd3r38,lp7a94305bd3r39,lp7a94305bd3r109,lp7a94305bd3r110],[2,2351865608,365845762,4800,8919033198,20,400,3000,6689744660,836219282,400,103,5017309896,8466716588,365845865,130659200]⟩,⟨[lp7a94305bd3r31,lp7a94305bd3r32,lp7a94305bd3r43,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r34,lp7a94305bd3r54,lp7a94305bd3r111,lp7a94305bd3r46,lp7a94305bd3r47,lp7a94305bd3r48,lp7a94305bd3r49,lp7a94305bd3r50,lp7a94305bd3r51,lp7a94305bd3r112,lp7a94305bd3r113,lp7a94305bd3r114],[1,1175932804,182922881,4233361094,4459516599,10,418109641,4233358294,13065972,195988853,65329600,13484026484,10975373436,2508656848,4233358294,4233358294,4233358694]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r73,lp7a94305bd3r44,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r115,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r80,lp7a94305bd3r116,lp7a94305bd3r117],[5,5879664020,914614405,5487669082,3919772060,32489001019,10191418024,50,19860199976,2090548205,9407462602,7382248274,13196582679,17246997722,326648000,3919777060,9407462602]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r73,lp7a94305bd3r11,lp7a94305bd3r118,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r115,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r79,lp7a94305bd3r80,lp7a94305bd3r117],[5,5879664020,914614405,13802,18802,33272956431,10975373436,50,26915742278,2090548205,11759310036,5226370891,10060761031,11759328640,979944265,326648000,11759328838]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r120,lp7a94305bd3r121,lp7a94305bd3r122],[3,3527798412,4703723254,17611908091,4233358294,30,6742013140,1254328923,11759325838,7604367270,15443919689,7055597184,-783955402,548768643,5330895776,195988800,5879664419]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r123,lp7a94305bd3r90,lp7a94305bd3r124,lp7a94305bd3r122],[3,3527798412,6742013140,11445736394,17611908091,4233358294,30,1254328923,5017312698,4390150537,15443919689,7055597184,-783955402,5879664419,548768643,195988800,5879664419]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r44,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r125,lp7a94305bd3r91,lp7a94305bd3r122,lp7a94305bd3r126],[3,3527798412,4703728654,23518646276,17611908091,4233358294,30,5017312698,1254328923,5958059437,38962571365,-783955402,548768643,11210558695,195988800,11759327338,11759325838]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r44,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r77,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r125,lp7a94305bd3r91,lp7a94305bd3r122,lp7a94305bd3r127,lp7a94305bd3r128],[3,3527798412,4703728654,23518646276,17611908091,4233358294,30,5017312698,1254328923,38962571365,-783955402,548768643,11210558695,195988800,11759327338,5958059437,11759325838]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r44,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r77,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r125,lp7a94305bd3r91,lp7a94305bd3r122,lp7a94305bd3r129,lp7a94305bd3r130],[3,3527798412,4703728654,23518646276,17611908091,4233358294,30,5017312698,1254328923,38962571365,-783955402,548768643,11210558695,195988800,11759327338,5958059437,11759325838]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r44,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r77,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r125,lp7a94305bd3r91,lp7a94305bd3r122,lp7a94305bd3r131,lp7a94305bd3r132],[3,3527798412,4703728654,23518646276,17611908091,4233358294,30,5017312698,1254328923,38962571365,-783955402,548768643,11210558695,195988800,11759327338,5958059437,11759325838]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r44,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r77,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r125,lp7a94305bd3r91,lp7a94305bd3r122,lp7a94305bd3r133,lp7a94305bd3r134],[3,3527798412,4703728654,23518646276,17611908091,4233358294,30,5017312698,1254328923,38962571365,-783955402,548768643,11210558695,195988800,11759327338,5958059437,11759325838]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r44,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r87,lp7a94305bd3r36,lp7a94305bd3r77,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r125,lp7a94305bd3r91,lp7a94305bd3r122,lp7a94305bd3r135,lp7a94305bd3r136],[3,3527798412,4703728654,23518646276,17611908091,4233358294,30,5017312698,1254328923,38962571365,-783955402,548768643,11210558695,195988800,11759327338,5958059437,11759325838]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r125,lp7a94305bd3r91,lp7a94305bd3r122,lp7a94305bd3r137],[3,3527798412,6898806176,11288943358,17611908091,4233358294,30,1254328923,5017312698,15130333617,7212390220,-783955402,548768643,5252499258,195988800,5801267901,156793036]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r11,lp7a94305bd3r74,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r82,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r119,lp7a94305bd3r138,lp7a94305bd3r139,lp7a94305bd3r122,lp7a94305bd3r140],[3,6742013140,11445736394,17611908091,4233358294,30,1254328923,5017312698,3527798412,2234273915,7055597184,-783955402,548768643,1567910997,195988800,5879664419,4350951776]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r102,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r103,lp7a94305bd3r138,lp7a94305bd3r139,lp7a94305bd3r122,lp7a94305bd3r141,lp7a94305bd3r142,lp7a94305bd3r143],[6,7055602584,35223816182,8466716588,60,2508657846,5017312698,3919778388,14111194368,-1567910804,16463049092,3135821994,391977600,1019147943,1097537286,940740057,-7055596824]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r102,lp7a94305bd3r82,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r103,lp7a94305bd3r139,lp7a94305bd3r122,lp7a94305bd3r141,lp7a94305bd3r142,lp7a94305bd3r144],[6,7055602584,35223816182,8466716588,60,2508657846,5017312698,7055596824,3558,14111194368,-1567910804,16463049092,391977600,1019147943,1097537286,940740057,-3135821994]⟩]
private theorem lp7a94305bd3k9:FQ.allOk 16 lp7a94305bd3c9=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c10:List FQ.C:=[⟨[lp7a94305bd3r72,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r102,lp7a94305bd3r82,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r103,lp7a94305bd3r139,lp7a94305bd3r122,lp7a94305bd3r141,lp7a94305bd3r142,lp7a94305bd3r145],[6,7055602584,35223816182,8466716588,60,2508657846,5017312698,3919774830,6271647546,14111194368,-1567910804,16463049092,391977600,1019147943,1097537286,940740057,3135821994]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r22,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r146,lp7a94305bd3r147,lp7a94305bd3r148,lp7a94305bd3r78,lp7a94305bd3r149,lp7a94305bd3r150,lp7a94305bd3r151,lp7a94305bd3r42,lp7a94305bd3r152],[6,7055596824,47406,39927553238,13170453644,60,32298966702,2508657846,14111197366,8153137104,12072918758,14111194368,13802,-14111197366,1959890827,1097537286,391977600]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r73,lp7a94305bd3r67,lp7a94305bd3r22,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r115,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r153,lp7a94305bd3r154,lp7a94305bd3r155],[10,11759328040,1829228810,27604,10000,66545912862,21950746872,100,53831597368,4181096410,23518657676,4919,20121522062,23518629676,-23518657676,3266480111,653296000]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r67,lp7a94305bd3r22,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r146,lp7a94305bd3r147,lp7a94305bd3r148,lp7a94305bd3r78,lp7a94305bd3r150,lp7a94305bd3r156,lp7a94305bd3r42,lp7a94305bd3r157],[10,11759328040,27604,10000,66545912862,21950746872,100,53831597368,4181096410,23518657676,5749009618,20121522062,23518629676,-23518657676,3266480111,1829228810,653296000]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r73,lp7a94305bd3r11,lp7a94305bd3r118,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r115,lp7a94305bd3r76,lp7a94305bd3r77,lp7a94305bd3r78,lp7a94305bd3r153,lp7a94305bd3r158,lp7a94305bd3r159],[10,11759328040,1829228810,27604,37604,66545912862,21950746872,100,53831484556,4181096410,23518620072,4697,20121522062,23518657280,-23518657676,3266480111,653296000]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r67,lp7a94305bd3r16,lp7a94305bd3r41,lp7a94305bd3r146,lp7a94305bd3r147,lp7a94305bd3r78,lp7a94305bd3r160,lp7a94305bd3r150,lp7a94305bd3r161,lp7a94305bd3r162,lp7a94305bd3r163,lp7a94305bd3r42,lp7a94305bd3r164,lp7a94305bd3r62,lp7a94305bd3r49],[6,7055596824,17560614060,26757099594,60,5017313696,3012,5017296896,8466716588,20382836068,5017313696,23048281758,-4625335995,1097537286,391977600,2508657846,50800293528]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r67,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r153,lp7a94305bd3r161,lp7a94305bd3r89,lp7a94305bd3r165,lp7a94305bd3r42,lp7a94305bd3r166,lp7a94305bd3r167,lp7a94305bd3r168],[2,2351865608,1254336164,4599201856,8919033198,20,2508656848,1004,2299594328,1149800964,6167114660,7682760586,-1541778665,365845762,130659200,1672437566,1149800964]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r169,lp7a94305bd3r16,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r147,lp7a94305bd3r160,lp7a94305bd3r150,lp7a94305bd3r162,lp7a94305bd3r163,lp7a94305bd3r42,lp7a94305bd3r164,lp7a94305bd3r167,lp7a94305bd3r170,lp7a94305bd3r49],[6,7055596824,9198424792,7525970544,26757099594,60,7525970544,3012,10975373436,25400149764,23048281758,-4625335995,1097537286,391977600,5017312698,8362189268,89266348172]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r171,lp7a94305bd3r153,lp7a94305bd3r89,lp7a94305bd3r165,lp7a94305bd3r42,lp7a94305bd3r166,lp7a94305bd3r167,lp7a94305bd3r172,lp7a94305bd3r173],[2,2351865608,8623511309,8919033198,20,2508656848,1004,24198079679,6167114660,13484030284,7682760586,-1541778665,365845762,130659200,1672437566,5017313696,2769973289]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r73,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r115,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r171,lp7a94305bd3r153,lp7a94305bd3r161,lp7a94305bd3r89,lp7a94305bd3r174,lp7a94305bd3r175],[2,2351865608,365845762,5853538020,8919033198,20,836219282,2578338676,255512152,1567911507,6109044572,1405313116,3960427196,4506289392,7682760586,1541778665,130659200]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r73,lp7a94305bd3r11,lp7a94305bd3r16,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r75,lp7a94305bd3r115,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r171,lp7a94305bd3r153,lp7a94305bd3r161,lp7a94305bd3r89,lp7a94305bd3r86,lp7a94305bd3r176],[2,2351865608,365845762,5853538020,8919033198,20,836219282,2578338676,255512152,2325734972,6109044572,1405313116,3960427196,4506289392,7682760586,130659200,1541778665]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r73,lp7a94305bd3r67,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r115,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r171,lp7a94305bd3r177,lp7a94305bd3r153,lp7a94305bd3r161,lp7a94305bd3r178,lp7a94305bd3r143,lp7a94305bd3r179],[3,548768643,2613192370,20773861940,1855359847,30,1254328923,1672437566,6951072263,7212381462,500,2769976148,-4442412214,3266479111,-4337886853,-3527798412,195988800]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r73,lp7a94305bd3r67,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r115,lp7a94305bd3r82,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r171,lp7a94305bd3r177,lp7a94305bd3r153,lp7a94305bd3r161,lp7a94305bd3r144,lp7a94305bd3r179],[3,548768643,2613192370,20773861940,1855359847,30,1254328923,1672437566,3527798412,7761160704,7212381462,500,2769976148,-4442412214,3266479111,-4337886853,195988800]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r73,lp7a94305bd3r67,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r36,lp7a94305bd3r115,lp7a94305bd3r76,lp7a94305bd3r78,lp7a94305bd3r171,lp7a94305bd3r177,lp7a94305bd3r153,lp7a94305bd3r161,lp7a94305bd3r180,lp7a94305bd3r145,lp7a94305bd3r179],[3,548768643,2613192370,20773861940,1855359847,30,1254328923,1672437566,15626845969,7212381462,500,2769976148,-4442412214,3266479111,810088441,3527798412,195988800]⟩]
private theorem lp7a94305bd3k10:FQ.allOk 16 lp7a94305bd3c10=true:=by decide +kernel
@[reducible] private noncomputable def lp7a94305bd3c11:List FQ.C:=[⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r169,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r146,lp7a94305bd3r147,lp7a94305bd3r148,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r181,lp7a94305bd3r182,lp7a94305bd3r183,lp7a94305bd3r184],[10,11759328040,27604,37604,66545912862,21950746872,100,53831484556,4181096410,23518620072,7708897643,20121522062,23518657280,13065920444,1829228810,4050435609,653296000,5879664419]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r169,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r146,lp7a94305bd3r147,lp7a94305bd3r148,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r185,lp7a94305bd3r186,lp7a94305bd3r157,lp7a94305bd3r184],[10,11759328040,27604,37604,66545912862,21950746872,100,53831484556,4181096410,23518620072,10714058844,20121522062,23518657280,13065920444,5879664419,1829228810,653296000,5879664419]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r32,lp7a94305bd3r11,lp7a94305bd3r169,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r146,lp7a94305bd3r147,lp7a94305bd3r148,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r181,lp7a94305bd3r187,lp7a94305bd3r188,lp7a94305bd3r184],[10,11759328040,27604,37604,66545912862,21950746872,100,53831484556,4181096410,23518620072,10060762425,20121522062,23518657280,13065920444,1829228810,4050435609,653296000,5879664419]⟩,⟨[lp7a94305bd3r72,lp7a94305bd3r67,lp7a94305bd3r33,lp7a94305bd3r16,lp7a94305bd3r45,lp7a94305bd3r41,lp7a94305bd3r35,lp7a94305bd3r36,lp7a94305bd3r146,lp7a94305bd3r189,lp7a94305bd3r147,lp7a94305bd3r78,lp7a94305bd3r88,lp7a94305bd3r103,lp7a94305bd3r181,lp7a94305bd3r190,lp7a94305bd3r191,lp7a94305bd3r184],[3,940755012,300,19650191015,6271641218,30,13327239018,1254328923,6114850572,3527798412,10113023283,6114842172,3292611646,1567910918,548768643,7682761569,195988800,1528712643]⟩]
private theorem lp7a94305bd3k11:FQ.allOk 17 lp7a94305bd3c11=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71ScoreCaseF128x60x445gen71s0r1 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp7a94305bd3k6 0 ζ h.q.hc h.q.hi h.q.hs h.b0 h.cz un ut ue ezr erz t0 l0 y0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.oddLimit re un ut yn hmin ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exact False.elim (FQ.f5 lp7a94305bd3k3 0 h.q.hv.1 ez kwz d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp7a94305bd3k1 0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7a94305bd3k7 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz hmin tf y0 d0x0 d1x0 d2x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7a94305bd3k7 1 ζ h.q.hc h.q.hL h.q.hK h.b0 h.cz h.pay.pole.1 hmin kwz tf y0 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ay hmin tf y0 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7a94305bd3k7 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 hmin kwz tf y0 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7a94305bd3k7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 hmin ez tf y0 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin tf y0 d0x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin tf y0 d0x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin tf y0 d0x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin tf y0 d0x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin tf y0 d0x0 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7a94305bd3k7 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz uk hmin tf y0 d0x0 d1x0 d2x0 d2x1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7a94305bd3k7 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 hmin tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
     ·exact False.elim (FQ.f4 lp7a94305bd3k2 0 d0x0 ve d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7a94305bd3k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 hmin tf y0 d0x0 d0x5 d1x0 d2x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av hmin hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 3 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.so h.cz un ut av hmin hg ie z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv hmin hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv cm hmin ie gr her z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7a94305bd3k11 0 ζ h.q.hc h.q.hi h.q.ha h.b0 h.so h.cz un ut av hmin hg ie hk lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 4 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz un ut uv hmin hg ie hk lmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7a94305bd3k11 1 ζ h.q.hc h.q.hi h.q.ha h.b0 h.so h.cz un ut av hmin hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 5 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7a94305bd3k11 2 ζ h.q.hc h.q.hi h.q.ha h.b0 h.so h.cz un ut av hmin hg ie hk lmu wax0 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz um ut hmin hg hk lmu wax0 wax3 d0x0 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 d0x0 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 d3x0 d4x0
        ·rcases splitGap53 h.q.hp (by decide) (39) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 d0x0 d4x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 d0x0 d6x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 d7x0 d8x0
            ·rcases splitGap53 h.q.hp (by decide) (47) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 d0x0 d8x0 d9x0
             ·rcases splitMultiple53 h.hd (by decide) (12) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 8 ζ h.q.hc h.q.hi h.b0 h.so h.cz um ut uv ie hk g0x0 wax1 wax3 d9x0 d10x0
              ·rcases splitGap53 h.q.hp (by decide) (51) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz um ut hg hk lmu wax0 wax3 d0x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 12 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hg ie hk lmu wax0 wax3 d0x0 d11x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7a94305bd3k8 9 ζ h.q.hc h.q.hi h.b0 h.so h.cz ut uk ur hmin ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7a94305bd3k11 3 ζ h.q.he.1 h.q.hs h.b0 h.so h.cz un ut av cm hmin ie hk rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 13 ζ h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv cm hmin ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f2 lp7a94305bd3k1 1 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 14 ζ h.q.hi h.b0 h.so h.cz ut ur hmin ie hk rv g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k9 15 ζ h.q.hi h.b0 h.so h.cz ut ur cm hmin ie hk rv y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 0 ζ h.q.hi h.b0 h.so h.cz ut ur cm hmin ie hk rv y d0x0 d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f9 lp7a94305bd3k5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lp7a94305bd3k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 1 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz un ut av hmin hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av hmin hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 3 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut av hmin hg ie high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 4 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.so h.cz un ut av hmin hg ie high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 5 ζ h.q.hc h.q.he.1 h.b0 h.cz av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact False.elim (FQ.f1 lp7a94305bd3k0 0 d0x0 d1x4)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut hmin ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 7 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0
     ·exact False.elim (FQ.f6 lp7a94305bd3k4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 8 ζ h.q.hc h.q.hi h.b0 h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 8 ζ h.q.hc h.q.hi h.b0 h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut uv av hmin ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut uv av hmin ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 11 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz ut av hmin ie lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 12 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz ut av cm hmin ie lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp7a94305bd3k10 13 ζ h.q.hL h.q.he.1 h.b0 h.so h.cz ut av hmin ie lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1

section ProofsLocalPay71PriceProofF12863x66y0r11
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp857fbd392er0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp857fbd392er1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp857fbd392er2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp857fbd392er3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp857fbd392er4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp857fbd392er5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp857fbd392er6:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp857fbd392er7:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp857fbd392er8:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def lp857fbd392er9:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp857fbd392er10:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 1))
private noncomputable def lp857fbd392er11:FQ.R:=.le (.v 3) (.k 116)
private noncomputable def lp857fbd392er12:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp857fbd392er13:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp857fbd392er14:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp857fbd392er15:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lp857fbd392er16:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp857fbd392er17:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp857fbd392er18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp857fbd392er19:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp857fbd392er20:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp857fbd392er21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp857fbd392er22:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp857fbd392er23:FQ.R:=.le (.v 3) (.k 85)
private noncomputable def lp857fbd392er24:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp857fbd392er25:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp857fbd392er26:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp857fbd392er27:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp857fbd392er28:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp857fbd392er29:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp857fbd392er30:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp857fbd392er31:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp857fbd392er32:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp857fbd392er33:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp857fbd392er34:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp857fbd392er35:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp857fbd392er36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp857fbd392er37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp857fbd392er38:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp857fbd392er39:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp857fbd392er40:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp857fbd392er41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp857fbd392er42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp857fbd392er43:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp857fbd392er44:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def lp857fbd392er45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 128))
private noncomputable def lp857fbd392er46:FQ.R:=.le (.v 7) (.k 115)
private noncomputable def lp857fbd392er47:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp857fbd392er48:FQ.R:=.le (.v 7) (.k 114)
private noncomputable def lp857fbd392er49:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000003000) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-9398112841) (.v 2))) (.mul (2111823569) (.v 3))) (.mul (5564380600) (.sub (.v 4) (.v 5)))) (.mul (-3751021171) (.v 6))) (.mul (-435316256) (.sub (.v 7) (.v 5)))) (.mul (1805253344) (.v 8))) (.mul (139567346) (.v 9))) (.mul (10240736040) (.v 10))) (.mul (10) (.v 11))) (.mul (276279973) (.v 12))) (.mul (100291852) (.v 13))) (.k 0)
private noncomputable def lp857fbd392er50:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp857fbd392er51:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp857fbd392er52:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp857fbd392er53:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp857fbd392er54:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp857fbd392er55:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp857fbd392er56:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp857fbd392er57:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp857fbd392er58:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp857fbd392er59:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp857fbd392er60:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp857fbd392er61:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp857fbd392er62:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp857fbd392er63:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp857fbd392er64:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp857fbd392er65:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp857fbd392er66:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp857fbd392er67:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp857fbd392er68:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp857fbd392er69:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp857fbd392er70:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 2)))
private noncomputable def lp857fbd392er71:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp857fbd392er72:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp857fbd392er73:FQ.R:=.le (.mul (128) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp857fbd392er74:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp857fbd392er75:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp857fbd392er76:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp857fbd392er77:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp857fbd392er78:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp857fbd392er79:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp857fbd392er80:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp857fbd392er81:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp857fbd392er82:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp857fbd392er83:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp857fbd392er84:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp857fbd392er85:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp857fbd392er86:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp857fbd392er87:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp857fbd392er88:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lp857fbd392er89:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp857fbd392er90:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp857fbd392er91:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp857fbd392er92:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp857fbd392er93:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp857fbd392er94:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp857fbd392er95:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp857fbd392er96:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lp857fbd392er97:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp857fbd392er98:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp857fbd392er99:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp857fbd392er100:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp857fbd392er101:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def lp857fbd392er102:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp857fbd392er103:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp857fbd392er104:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp857fbd392er105:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000003000) (.sub (.v 0) (.v 1))) (.mul (9790651988) (.v 1))) (.mul (-9398112841) (.v 2))) (.mul (2111823569) (.v 3))) (.mul (5564380600) (.sub (.v 4) (.v 5)))) (.mul (-3751021171) (.v 6))) (.mul (-435316256) (.sub (.v 7) (.v 5)))) (.mul (1805253344) (.v 8))) (.mul (120) (.v 6))) (.mul (139567346) (.v 9))) (.mul (10240736040) (.v 10))) (.mul (-4113875264) (.v 11))) (.mul (10) (.v 12))) (.mul (276279973) (.v 13))) (.mul (100291852) (.v 14))) (.k 0)
private noncomputable def lp857fbd392er106:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp857fbd392er107:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp857fbd392er108:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp857fbd392er109:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 14)
private noncomputable def lp857fbd392er110:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp857fbd392er111:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp857fbd392er112:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def lp857fbd392er113:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp857fbd392er114:FQ.R:=.le (.mul (-15) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er115:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp857fbd392er116:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp857fbd392er117:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp857fbd392er118:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp857fbd392er119:FQ.R:=.le (.mul (6) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er120:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp857fbd392er121:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp857fbd392er122:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp857fbd392er123:FQ.R:=.le (.mul (30) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er124:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp857fbd392er125:FQ.R:=.le (.mul (-13) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er126:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp857fbd392er127:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 4)
private noncomputable def lp857fbd392er128:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 4)
private noncomputable def lp857fbd392er129:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp857fbd392er130:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er131:FQ.R:=.le (.mul (2) (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp857fbd392er132:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp857fbd392er133:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def lp857fbd392er134:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp857fbd392er135:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp857fbd392er136:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp857fbd392er137:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp857fbd392er138:FQ.R:=.le (.v 15) (.k 128)
private noncomputable def lp857fbd392er139:FQ.R:=.le (.mul (-10) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er140:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp857fbd392er141:FQ.R:=.le (.v 15) (.mul (2) (.k 128))
private noncomputable def lp857fbd392er142:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er143:FQ.R:=.le (.v 15) (.mul (3) (.k 128))
private noncomputable def lp857fbd392er144:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def lp857fbd392er145:FQ.R:=.le (.sub (.v 15) (.k 128)) (.v 13)
private noncomputable def lp857fbd392er146:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp857fbd392er147:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 15))) (.v 14)
private noncomputable def lp857fbd392er148:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp857fbd392er149:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp857fbd392er150:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp857fbd392er151:FQ.R:=.le (.mul (4) (.v 11)) (.v 15)
private noncomputable def lp857fbd392er152:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp857fbd392er153:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp857fbd392er154:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp857fbd392er155:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp857fbd392er156:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp857fbd392er157:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp857fbd392er158:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lp857fbd392er159:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp857fbd392er160:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er161:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp857fbd392er162:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def lp857fbd392er163:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp857fbd392er164:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 44))
private noncomputable def lp857fbd392er165:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp857fbd392er166:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp857fbd392er167:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp857fbd392er168:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er169:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp857fbd392er170:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp857fbd392er171:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lp857fbd392er172:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lp857fbd392er173:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def lp857fbd392er174:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp857fbd392er175:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp857fbd392er176:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp857fbd392er177:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp857fbd392er178:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def lp857fbd392er179:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp857fbd392er180:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp857fbd392er181:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp857fbd392er182:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp857fbd392er183:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er184:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp857fbd392er185:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp857fbd392er186:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def lp857fbd392er187:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp857fbd392er188:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp857fbd392er189:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lp857fbd392er190:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp857fbd392er191:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lp857fbd392er192:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def lp857fbd392er193:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lp857fbd392er194:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 16))) (.v 14)
@[reducible] private noncomputable def lp857fbd392ec0:List FQ.C:=[⟨[lp857fbd392er0,lp857fbd392er1],[1,1]⟩,⟨[lp857fbd392er2,lp857fbd392er3],[1,1]⟩]
private theorem lp857fbd392ek0:FQ.allOk 1 lp857fbd392ec0=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec1:List FQ.C:=[⟨[lp857fbd392er4,lp857fbd392er5],[1,1]⟩]
private theorem lp857fbd392ek1:FQ.allOk 3 lp857fbd392ec1=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec2:List FQ.C:=[⟨[lp857fbd392er6,lp857fbd392er7,lp857fbd392er8,lp857fbd392er9,lp857fbd392er10,lp857fbd392er11],[12,-6,1,-6,2,10]⟩]
private theorem lp857fbd392ek2:FQ.allOk 5 lp857fbd392ec2=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec3:List FQ.C:=[⟨[lp857fbd392er12,lp857fbd392er13,lp857fbd392er14,lp857fbd392er15,lp857fbd392er16],[4,4,4,1,4]⟩,⟨[lp857fbd392er17,lp857fbd392er18,lp857fbd392er19,lp857fbd392er20,lp857fbd392er21,lp857fbd392er22,lp857fbd392er23],[7,6,8,2,3,3,12]⟩,⟨[lp857fbd392er17,lp857fbd392er18,lp857fbd392er24,lp857fbd392er25,lp857fbd392er26,lp857fbd392er27],[2,1,1,1,-3,1]⟩]
private theorem lp857fbd392ek3:FQ.allOk 6 lp857fbd392ec3=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec4:List FQ.C:=[⟨[lp857fbd392er12,lp857fbd392er18,lp857fbd392er28,lp857fbd392er29,lp857fbd392er30,lp857fbd392er31,lp857fbd392er32,lp857fbd392er33,lp857fbd392er34],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp857fbd392er12,lp857fbd392er35,lp857fbd392er36,lp857fbd392er29,lp857fbd392er37,lp857fbd392er38,lp857fbd392er39,lp857fbd392er40,lp857fbd392er41],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp857fbd392er12,lp857fbd392er35,lp857fbd392er36,lp857fbd392er29,lp857fbd392er37,lp857fbd392er38,lp857fbd392er39,lp857fbd392er40,lp857fbd392er42],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp857fbd392er12,lp857fbd392er18,lp857fbd392er36,lp857fbd392er43,lp857fbd392er38,lp857fbd392er44,lp857fbd392er45,lp857fbd392er46,lp857fbd392er47],[8,6,2,2,12,-6,1,10,6]⟩,⟨[lp857fbd392er12,lp857fbd392er35,lp857fbd392er36,lp857fbd392er29,lp857fbd392er37,lp857fbd392er38,lp857fbd392er40,lp857fbd392er45,lp857fbd392er48],[14,6,6,2,2,12,-6,1,10]⟩]
private theorem lp857fbd392ek4:FQ.allOk 8 lp857fbd392ec4=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec5:List FQ.C:=[⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er12,lp857fbd392er51,lp857fbd392er18,lp857fbd392er52,lp857fbd392er53,lp857fbd392er54,lp857fbd392er55,lp857fbd392er56,lp857fbd392er57,lp857fbd392er58,lp857fbd392er59,lp857fbd392er60,lp857fbd392er61],[6,10831520064,42234796936,10880156574,3838173578,5094279650,60,837404076,61444416240,4500347803,5237172382,18005779223,2482382114,1657679838,601751112]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er63,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er66,lp857fbd392er67,lp857fbd392er68,lp857fbd392er69,lp857fbd392er70],[4,7221013376,1105119892,15004084684,8457791276,837404048,40,558269384,36659110969,4303833191,11908590994,18796225682,401167408,20516257376,1151539112]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er71,lp857fbd392er67,lp857fbd392er68,lp857fbd392er69,lp857fbd392er72,lp857fbd392er73],[1,1805253344,276279973,5865468990,209351012,10,139567346,7676203868,2564532172,515915615,4441098613,100291852,1893958788,3235105556,520891611]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er63,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er71,lp857fbd392er74,lp857fbd392er68,lp857fbd392er75,lp857fbd392er76],[1,1805253344,276279973,2029112499,11512560660,209351012,10,139567346,7676203868,2564532172,1721908672,287884778,100291852,2547139825,7676204169]⟩]
private theorem lp857fbd392ek5:FQ.allOk 14 lp857fbd392ec5=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec6:List FQ.C:=[⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er36,lp857fbd392er78,lp857fbd392er51,lp857fbd392er79,lp857fbd392er64,lp857fbd392er53,lp857fbd392er58,lp857fbd392er80,lp857fbd392er81,lp857fbd392er82,lp857fbd392er83,lp857fbd392er84],[4,7221013376,1105119892,38938766344,69232671240,4522114388,1884087928,2791346920,837404048,40,7466781768,43684722340,4084010737,401167408,30914095248,558269384]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er78,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er57,lp857fbd392er86,lp857fbd392er87,lp857fbd392er71,lp857fbd392er58,lp857fbd392er81,lp857fbd392er82,lp857fbd392er88],[6,10831520064,1657679838,8073063320,1256106072,60,32030920470,54745183632,5711788876,11783182156,279134692,8479822482,14026304544,8551052383,601751112,32030920470]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er36,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er81,lp857fbd392er82,lp857fbd392er89],[4,7221013376,1105119892,13328229596,8876350828,10698136436,9350869696,837404048,40,2791346920,30704815472,10258128688,26936640820,1292663817,401167408,279134692]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er90,lp857fbd392er81,lp857fbd392er82,lp857fbd392er91],[4,7221013376,1105119892,20540222518,8876350828,9350869696,837404048,40,2791346920,30704815472,10258128688,21587572602,5349068218,1292663817,401167408,279134692]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er57,lp857fbd392er58,lp857fbd392er80,lp857fbd392er90,lp857fbd392er81,lp857fbd392er82,lp857fbd392er92],[4,7221013376,1105119892,12166181758,8876350828,837404048,40,2791346920,40962944160,9350869696,14933563536,3862662146,11908590994,1292663817,401167408,279134692]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er55,lp857fbd392er57,lp857fbd392er58,lp857fbd392er80,lp857fbd392er90,lp857fbd392er81,lp857fbd392er82,lp857fbd392er93,lp857fbd392er94],[4,7221013376,1105119892,11468345028,11667697748,837404048,40,40962944160,14933563536,17724910456,1071315226,14699937914,1292663817,401167408,139567346,139567346]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er57,lp857fbd392er58,lp857fbd392er80,lp857fbd392er90,lp857fbd392er81,lp857fbd392er82,lp857fbd392er95],[12,21663040128,3315359676,39289892194,26629052484,2512212144,120,5582693840,122888832480,28052609088,44800690608,11587986438,35725772982,3877991451,1203502224,139567346]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er79,lp857fbd392er64,lp857fbd392er53,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er96,lp857fbd392er90,lp857fbd392er81,lp857fbd392er82,lp857fbd392er97],[4,7221013376,1105119892,5187814458,502310068,7466781768,837404048,40,30704815472,10258128688,18796225682,907258992,6325897154,1292663817,401167408,279134692]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er36,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er81,lp857fbd392er82,lp857fbd392er91],[4,7221013376,1105119892,25889290736,8876350828,10698136436,9350869696,837404048,40,2791346920,30704815472,10258128688,26936640820,1292663817,401167408,279134692]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er81,lp857fbd392er82,lp857fbd392er98,lp857fbd392er92],[4,7221013376,1105119892,9141209216,8876350828,14933563536,837404048,40,2791346920,30704815472,10258128688,15771253140,1292663817,401167408,6049945084,279134692]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er81,lp857fbd392er82,lp857fbd392er99,lp857fbd392er98,lp857fbd392er94],[44,79431147136,12156318812,146610525556,106013899868,164269198896,9211444528,440,337752970192,112839415568,195814559900,14219301987,4412841488,837404076,21887845204,2233077536]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er81,lp857fbd392er82,lp857fbd392er98,lp857fbd392er95],[12,21663040128,3315359676,30214974568,26629052484,44800690608,2512212144,120,5582693840,92114446416,30774386064,47313759420,3877991451,1203502224,18149835252,139567346]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er81,lp857fbd392er82,lp857fbd392er98,lp857fbd392er100],[12,21663040128,3315359676,35797668408,26629052484,44800690608,2512212144,120,2791346920,92114446416,30774386064,52896453260,3877991451,1203502224,6984447572,69783673]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er55,lp857fbd392er87,lp857fbd392er81,lp857fbd392er82,lp857fbd392er99,lp857fbd392er9,lp857fbd392er101,lp857fbd392er22,lp857fbd392er102,lp857fbd392er103],[60,108315200640,16576798380,351236658896,12561060720,600,598701309072,655952222,16110196145,6017511120,3203092047,563886770460,256247363760,315615287304,209045810025,716819613900]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er12,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er85,lp857fbd392er55,lp857fbd392er56,lp857fbd392er65,lp857fbd392er90,lp857fbd392er81,lp857fbd392er82,lp857fbd392er98,lp857fbd392er92],[4,7221013376,1105119892,8876350828,8303519612,837404048,40,2791346920,30704815472,6630043924,10258128688,15771253140,1292663817,401167408,37592451364,279134692]⟩,⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er51,lp857fbd392er64,lp857fbd392er53,lp857fbd392er55,lp857fbd392er65,lp857fbd392er80,lp857fbd392er81,lp857fbd392er82,lp857fbd392er104,lp857fbd392er98,lp857fbd392er94],[20,36105066880,5525599460,68734658170,44381754140,74667817680,4187020240,200,153524077360,51290643440,92813000300,6463319085,2005837040,418702038,2336256220,976971422]⟩]
private theorem lp857fbd392ek6:FQ.allOk 15 lp857fbd392ec6=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec7:List FQ.C:=[⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er55,lp857fbd392er87,lp857fbd392er81,lp857fbd392er82,lp857fbd392er104,lp857fbd392er9,lp857fbd392er101,lp857fbd392er22,lp857fbd392er102,lp857fbd392er103],[16,28884053504,4420479568,106760196520,3349616192,160,163070313936,32560946,5007850538,1604669632,1067697349,150369805456,74738814430,82455760856,54677851991,208235054624]⟩,⟨[lp857fbd392er105,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er107,lp857fbd392er108,lp857fbd392er74,lp857fbd392er109,lp857fbd392er110],[12,3315359676,45012252612,89720143564,72023116892,7676347156,10188559300,120,1674808152,92114446416,30774386064,21663040128,115771199816,21388950193,1203502224,71737331428]⟩,⟨[lp857fbd392er105,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er107,lp857fbd392er111,lp857fbd392er112,lp857fbd392er113,lp857fbd392er114],[12,3315359676,978384224,161457474992,72023116892,7676347156,10188559300,120,1674808152,92114446416,30774386064,21663040128,27703463040,44033868388,1241191057,1203502224]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er12,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er115,lp857fbd392er116,lp857fbd392er117,lp857fbd392er118,lp857fbd392er119,lp857fbd392er120],[3,5415760032,40364368748,11324509519,1919086789,2547139825,30,418702038,23028611604,7693596516,6681269704,-1241191057,12341625792,828839919,300875556,17934332857]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er12,lp857fbd392er51,lp857fbd392er121,lp857fbd392er64,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er56,lp857fbd392er65,lp857fbd392er66,lp857fbd392er117,lp857fbd392er122,lp857fbd392er123,lp857fbd392er98],[2,3610506688,14487024326,3191402842,435316256,418702024,20,279134692,16593598793,7502042102,3887873287,2482382114,8227750528,552559946,200583704,18796225682]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er116,lp857fbd392er117,lp857fbd392er122,lp857fbd392er123,lp857fbd392er9,lp857fbd392er22,lp857fbd392er103],[3,5415760032,11253063153,22358589525,1919086789,2547139825,30,418702038,30722208120,-1241191057,12341625792,828839919,300875556,18005779223,15387193032,17934332857]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er106,lp857fbd392er63,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er57,lp857fbd392er65,lp857fbd392er117,lp857fbd392er124,lp857fbd392er125,lp857fbd392er126,lp857fbd392er127],[12,21663040128,3315359676,45012252612,72023116892,7676347156,10188559300,120,1674808152,184228892832,122888832480,49366503168,-1241191057,1203502224,161457474992,71737331428]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er117,lp857fbd392er124,lp857fbd392er125,lp857fbd392er128,lp857fbd392er98],[12,21663040128,3315359676,45012252612,89434358100,7676347156,10188559300,120,1674808152,92114446416,30774386064,49366503168,-1241191057,1203502224,71737331428,72023116892]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er106,lp857fbd392er12,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er115,lp857fbd392er117,lp857fbd392er129,lp857fbd392er130,lp857fbd392er131],[12,21663040128,3315359676,161457474992,45298038076,7676347156,10188559300,120,1674808152,92114446416,30774386064,26725078816,49366503168,-1241191057,1203502224,71737331428]⟩]
private theorem lp857fbd392ek7:FQ.allOk 15 lp857fbd392ec7=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec8:List FQ.C:=[⟨[lp857fbd392er49,lp857fbd392er50,lp857fbd392er62,lp857fbd392er77,lp857fbd392er12,lp857fbd392er64,lp857fbd392er53,lp857fbd392er55,lp857fbd392er132,lp857fbd392er57,lp857fbd392er133,lp857fbd392er58,lp857fbd392er80,lp857fbd392er90,lp857fbd392er81,lp857fbd392er82,lp857fbd392er100],[12,21663040128,3315359676,39289892194,23837705564,2512212144,120,122888832480,2791346920,28052609088,2791346920,44800690608,11587986438,41308466822,3877991451,1203502224,69783673]⟩,⟨[lp857fbd392er105,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er134,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er57,lp857fbd392er135,lp857fbd392er107,lp857fbd392er108,lp857fbd392er109,lp857fbd392er136,lp857fbd392er137],[5,1381399865,18755105255,17026904794,3776370844,8025049822,9071804882,50,697836730,51203680200,6464712311,10703344677,9026266720,28931712562,501459260,5757695560,14479715521]⟩,⟨[lp857fbd392er105,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er134,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er135,lp857fbd392er107,lp857fbd392er108,lp857fbd392er74,lp857fbd392er109,lp857fbd392er137],[10,2762799730,37510210510,38659966036,23674289256,18353177868,20446687988,100,1395673460,95053603367,7353757033,12194376458,18052533440,48651112228,2878847780,1002918520,35868665714]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er108,lp857fbd392er116,lp857fbd392er61,lp857fbd392er138,lp857fbd392er139,lp857fbd392er140],[6,10831520064,22506126306,44860071782,36011558446,3838173578,5094279650,60,837404076,46057223208,15387193032,47054079844,-2482382114,1657679838,17934332857,601751112,17934332857]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er108,lp857fbd392er116,lp857fbd392er141,lp857fbd392er118,lp857fbd392er142,lp857fbd392er140],[6,10831520064,22506126306,44860071782,36011558446,3838173578,5094279650,60,837404076,46057223208,15387193032,47054079844,-2482382114,17934332857,1657679838,601751112,17934332857]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er108,lp857fbd392er116,lp857fbd392er143,lp857fbd392er118,lp857fbd392er119,lp857fbd392er140,lp857fbd392er144],[3,5415760032,33683099044,18005779223,1919086789,2547139825,30,418702038,23028611604,7693596516,68387111704,-1241191057,20182184374,828839919,300875556,20182184374,22430035891]⟩,⟨[lp857fbd392er105,lp857fbd392er63,lp857fbd392er12,lp857fbd392er78,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er107,lp857fbd392er116,lp857fbd392er145,lp857fbd392er146,lp857fbd392er147,lp857fbd392er140,lp857fbd392er148],[6,22506126306,44860071782,36011558446,3838173578,5094279650,60,837404076,46057223208,15387193032,10831520064,-2482382114,1657679838,4814010072,601751112,17934332857,13267897459]⟩,⟨[lp857fbd392er105,lp857fbd392er63,lp857fbd392er12,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er56,lp857fbd392er65,lp857fbd392er116,lp857fbd392er149,lp857fbd392er146,lp857fbd392er147,lp857fbd392er150,lp857fbd392er151,lp857fbd392er152],[6,4643239815,44717179050,3838173578,5094279650,60,837404076,46057223208,17862886491,15387193032,-2482382114,18005779223,4814010072,601751112,1657679838,3008755560,-10831520064]⟩,⟨[lp857fbd392er105,lp857fbd392er12,lp857fbd392er51,lp857fbd392er121,lp857fbd392er64,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er56,lp857fbd392er65,lp857fbd392er66,lp857fbd392er147,lp857fbd392er150,lp857fbd392er151,lp857fbd392er153,lp857fbd392er154,lp857fbd392er98],[6,43461072978,9574208526,1305948768,1256106072,60,837404076,49780796379,22506126306,11663619861,7447146342,601751112,1657679838,3008755560,-1203503384,3610506688,56388677046]⟩,⟨[lp857fbd392er105,lp857fbd392er63,lp857fbd392er12,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er116,lp857fbd392er147,lp857fbd392er150,lp857fbd392er151,lp857fbd392er153,lp857fbd392er154,lp857fbd392er9,lp857fbd392er22,lp857fbd392er103],[3,11253063153,22358589525,1919086789,2547139825,30,418702038,30722208120,-1241191057,300875556,828839919,1504377780,-601751692,1805253344,18005779223,15387193032,17934332857]⟩,⟨[lp857fbd392er105,lp857fbd392er63,lp857fbd392er12,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er56,lp857fbd392er65,lp857fbd392er107,lp857fbd392er116,lp857fbd392er149,lp857fbd392er147,lp857fbd392er150,lp857fbd392er151,lp857fbd392er155],[6,4643239815,44717179050,3838173578,5094279650,60,837404076,46057223208,17862886491,15387193032,6017509992,-2482382114,18005779223,601751112,1657679838,3008755560,4814010072]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er36,lp857fbd392er134,lp857fbd392er18,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er108,lp857fbd392er156,lp857fbd392er157,lp857fbd392er158,lp857fbd392er159,lp857fbd392er61,lp857fbd392er160],[4,7221013376,5004081204,2407560636,5258127188,19162601952,40,558269384,30704815472,10258128688,14060759320,10000003000,4553319512,-15258130188,2888177931,1105119892,401167408]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er64,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er158,lp857fbd392er117,lp857fbd392er124,lp857fbd392er125,lp857fbd392er9,lp857fbd392er161,lp857fbd392er22,lp857fbd392er162],[4,7221013376,1105119892,15004084204,39162607952,837404048,40,558269384,40962944160,10188559300,36832619656,-2111823569,401167408,37592451364,10188559300,20516257376,40893375976]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er134,lp857fbd392er18,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er135,lp857fbd392er108,lp857fbd392er156,lp857fbd392er158,lp857fbd392er163,lp857fbd392er61,lp857fbd392er142],[20,36105066880,34127045044,36426556096,6455202536,77599731712,200,2791346920,190107206734,14707514066,24388752916,61197157576,40893375976,-71737331428,9887570143,5525599460,2005837040]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er106,lp857fbd392er63,lp857fbd392er36,lp857fbd392er134,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er108,lp857fbd392er158,lp857fbd392er129,lp857fbd392er130,lp857fbd392er164],[12,21663040128,3315359676,122332184684,47222693908,89434358100,37487799856,40000012000,120,1674808152,92114446416,30774386064,129502213032,-89434358100,13664535293,1203502224,77319932072]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er78,lp857fbd392er64,lp857fbd392er60,lp857fbd392er86,lp857fbd392er135,lp857fbd392er115,lp857fbd392er165,lp857fbd392er158,lp857fbd392er166,lp857fbd392er117,lp857fbd392er167,lp857fbd392er61,lp857fbd392er168,lp857fbd392er83,lp857fbd392er169],[12,21663040128,15870702372,2512212144,120,5994556824,12935377928,2256977960,38895189812,112124232268,18929934752,118034208456,-23083552227,3315359676,1203502224,92742285744,1674808152]⟩]
private theorem lp857fbd392ek8:FQ.allOk 16 lp857fbd392ec8=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec9:List FQ.C:=[⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er36,lp857fbd392er78,lp857fbd392er64,lp857fbd392er60,lp857fbd392er55,lp857fbd392er65,lp857fbd392er158,lp857fbd392er117,lp857fbd392er167,lp857fbd392er61,lp857fbd392er168,lp857fbd392er170,lp857fbd392er171,lp857fbd392er172,lp857fbd392er173],[20,36105066880,1176517133172,1202929431772,4187020240,200,153524077360,51290643440,665734823900,1413747153080,-266664488105,5525599460,2005837040,248079495420,161549958220,25610537026,48429727132]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er12,lp857fbd392er134,lp857fbd392er60,lp857fbd392er55,lp857fbd392er65,lp857fbd392er165,lp857fbd392er158,lp857fbd392er117,lp857fbd392er167,lp857fbd392er61,lp857fbd392er168,lp857fbd392er171,lp857fbd392er172,lp857fbd392er98,lp857fbd392er174],[36,64989120384,1239887188,86183906696,360,276343339248,92323158192,59105274700,154219781252,220117973208,-44128534401,9946079028,3610506672,37965741568,2512212228,300366320708,7536636432]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er134,lp857fbd392er64,lp857fbd392er60,lp857fbd392er55,lp857fbd392er65,lp857fbd392er165,lp857fbd392er158,lp857fbd392er117,lp857fbd392er167,lp857fbd392er61,lp857fbd392er168,lp857fbd392er98,lp857fbd392er175,lp857fbd392er176],[12,21663040128,24565564624,30774386064,58659972036,120,92114446416,30774386064,20446687988,30565677900,28711107016,-6335470707,3315359676,1203502224,112777354092,1674808152,56147759892]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er64,lp857fbd392er60,lp857fbd392er55,lp857fbd392er158,lp857fbd392er166,lp857fbd392er117,lp857fbd392er167,lp857fbd392er61,lp857fbd392er168,lp857fbd392er172,lp857fbd392er9,lp857fbd392er161,lp857fbd392er22],[12,21663040128,45012252612,30258089008,2512212144,120,122888832480,12003077284,52058763656,73372657736,-14709511467,3315359676,1203502224,837404076,-95457700532,3629036524,61548772128]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er64,lp857fbd392er60,lp857fbd392er55,lp857fbd392er65,lp857fbd392er165,lp857fbd392er158,lp857fbd392er117,lp857fbd392er167,lp857fbd392er61,lp857fbd392er168,lp857fbd392er177,lp857fbd392er98,lp857fbd392er178],[12,21663040128,48780427912,26629052484,2512212144,120,92114446416,30774386064,29727987740,80809922460,92074397128,-14709511467,3315359676,1203502224,837404076,129525435612,28052609088]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er77,lp857fbd392er36,lp857fbd392er64,lp857fbd392er60,lp857fbd392er55,lp857fbd392er65,lp857fbd392er115,lp857fbd392er165,lp857fbd392er158,lp857fbd392er117,lp857fbd392er167,lp857fbd392er61,lp857fbd392er168,lp857fbd392er179,lp857fbd392er180],[4,7221013376,2525537252,5729100240,837404048,40,30704815472,10258128688,43321551604,23586834164,58618285876,39344736152,-7694517409,1105119892,401167408,14933563536,558269384]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er106,lp857fbd392er63,lp857fbd392er36,lp857fbd392er64,lp857fbd392er60,lp857fbd392er55,lp857fbd392er181,lp857fbd392er65,lp857fbd392er135,lp857fbd392er165,lp857fbd392er158,lp857fbd392er166,lp857fbd392er117,lp857fbd392er182,lp857fbd392er183],[12,21663040128,3315359676,29827436972,3957844200,2512212144,120,116984751774,1674808152,5904080706,16580203572,13510007488,25624627044,25038748680,46575727304,9685087011,1203502224]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er106,lp857fbd392er63,lp857fbd392er36,lp857fbd392er64,lp857fbd392er60,lp857fbd392er55,lp857fbd392er181,lp857fbd392er65,lp857fbd392er135,lp857fbd392er165,lp857fbd392er158,lp857fbd392er166,lp857fbd392er117,lp857fbd392er114,lp857fbd392er184],[12,21663040128,3315359676,29827436972,3957844200,2512212144,120,116984751774,1674808152,5904080706,16580203572,13510007488,25624627044,25038748680,46575727304,1203502224,9685087011]⟩,⟨[lp857fbd392er105,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er18,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er135,lp857fbd392er165,lp857fbd392er156,lp857fbd392er158,lp857fbd392er166,lp857fbd392er185,lp857fbd392er152,lp857fbd392er186],[42,11603758866,97415430232,157614796242,79903847394,420,5861828532,422463863271,7647050409,66708867210,15779158961,44348294949,-63719685276,37654673079,-93593885756,-75820640448,4212257784]⟩,⟨[lp857fbd392er105,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er18,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er135,lp857fbd392er165,lp857fbd392er156,lp857fbd392er158,lp857fbd392er166,lp857fbd392er153,lp857fbd392er154,lp857fbd392er186],[42,11603758866,97415430232,157614796242,79903847394,420,5861828532,422463863271,7647050409,66708867210,15779158961,44348294949,-63719685276,37654673079,-68320338940,25273546816,4212257784]⟩,⟨[lp857fbd392er105,lp857fbd392er106,lp857fbd392er63,lp857fbd392er12,lp857fbd392er18,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er135,lp857fbd392er165,lp857fbd392er156,lp857fbd392er158,lp857fbd392er166,lp857fbd392er187,lp857fbd392er155,lp857fbd392er186],[42,11603758866,97415430232,157614796242,79903847394,420,5861828532,422463863271,7647050409,66708867210,15779158961,44348294949,-63719685276,37654673079,17773245308,75820640448,4212257784]⟩]
private theorem lp857fbd392ek9:FQ.allOk 16 lp857fbd392ec9=true:=by decide +kernel
@[reducible] private noncomputable def lp857fbd392ec10:List FQ.C:=[⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er36,lp857fbd392er134,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er135,lp857fbd392er108,lp857fbd392er188,lp857fbd392er61,lp857fbd392er189,lp857fbd392er139,lp857fbd392er190],[60,108315200640,225061263060,231959796216,29415028132,112630707404,50793646350,63354707070,600,8374040760,614444162400,102581286880,183591472728,59325420858,16576798380,53802998571,6017511120,53802998571]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er134,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er135,lp857fbd392er108,lp857fbd392er188,lp857fbd392er191,lp857fbd392er118,lp857fbd392er142,lp857fbd392er190],[20,36105066880,75020421020,77319932072,47348578512,16931215450,21118235690,200,2791346920,190107206734,14707514066,24388752916,61197157576,19775140286,17934332857,5525599460,2005837040,17934332857]⟩,⟨[lp857fbd392er105,lp857fbd392er50,lp857fbd392er63,lp857fbd392er12,lp857fbd392er134,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er65,lp857fbd392er135,lp857fbd392er108,lp857fbd392er188,lp857fbd392er192,lp857fbd392er118,lp857fbd392er119,lp857fbd392er190],[20,36105066880,75020421020,77319932072,47348578512,16931215450,21118235690,200,2791346920,190107206734,14707514066,24388752916,61197157576,19775140286,17934332857,5525599460,2005837040,17934332857]⟩,⟨[lp857fbd392er105,lp857fbd392er63,lp857fbd392er12,lp857fbd392er134,lp857fbd392er18,lp857fbd392er52,lp857fbd392er60,lp857fbd392er54,lp857fbd392er55,lp857fbd392er56,lp857fbd392er57,lp857fbd392er135,lp857fbd392er107,lp857fbd392er188,lp857fbd392er193,lp857fbd392er146,lp857fbd392er194,lp857fbd392er190],[6,17747029912,26051437458,7541838602,5079364635,6335470707,60,837404076,61444416240,4759096394,2597322906,11123902990,10831520064,4980722807,1657679838,23479751664,601751112,4666435398]⟩]
private theorem lp857fbd392ek10:FQ.allOk 17 lp857fbd392ec10=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x66y0r11
