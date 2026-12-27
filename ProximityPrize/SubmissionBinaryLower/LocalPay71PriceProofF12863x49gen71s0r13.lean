import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofF12863x49gen71s0r13
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp76be8a4d62r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp76be8a4d62r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp76be8a4d62r2:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def lp76be8a4d62r3:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def lp76be8a4d62r4:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def lp76be8a4d62r5:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp76be8a4d62r6:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp76be8a4d62r7:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp76be8a4d62r8:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp76be8a4d62r9:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp76be8a4d62r10:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp76be8a4d62r11:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 1)) (.mul (2) (.neg (.k 1)))
private noncomputable def lp76be8a4d62r12:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp76be8a4d62r13:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (3) (.v 4))
private noncomputable def lp76be8a4d62r14:FQ.R:=.le (.mul (4) (.add (.k 7) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp76be8a4d62r15:FQ.R:=.le (.mul (4) (.add (.k 21) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp76be8a4d62r16:FQ.R:=.le (.v 4) (.mul (16) (.k 9))
private noncomputable def lp76be8a4d62r17:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (6) (.v 4))
private noncomputable def lp76be8a4d62r18:FQ.R:=.le (.mul (4) (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp76be8a4d62r19:FQ.R:=.le (.mul (4) (.add (.k 27) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def lp76be8a4d62r20:FQ.R:=.le (.v 4) (.mul (16) (.k 8))
private noncomputable def lp76be8a4d62r21:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp76be8a4d62r22:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp76be8a4d62r23:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp76be8a4d62r24:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp76be8a4d62r25:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp76be8a4d62r26:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp76be8a4d62r27:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp76be8a4d62r28:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp76be8a4d62r29:FQ.R:=.eq (.v 5) (.v 6)
private noncomputable def lp76be8a4d62r30:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 25)))
private noncomputable def lp76be8a4d62r31:FQ.R:=.le (.v 6) (.mul (16) (.k 9))
private noncomputable def lp76be8a4d62r32:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp76be8a4d62r33:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def lp76be8a4d62r34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 5))) (.v 0))
private noncomputable def lp76be8a4d62r35:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp76be8a4d62r36:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp76be8a4d62r37:FQ.R:=.le (.v 4) (.k 85)
private noncomputable def lp76be8a4d62r38:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp76be8a4d62r39:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 2))
private noncomputable def lp76be8a4d62r40:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.mul (4) (.v 6)))
private noncomputable def lp76be8a4d62r41:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp76be8a4d62r42:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 5) (.mul (2) (.v 2))) (.v 1)) (.mul (3) (.v 0)))
private noncomputable def lp76be8a4d62r43:FQ.R:=.eq (.v 3) (.v 7)
private noncomputable def lp76be8a4d62r44:FQ.R:=.le (.sub (.sub (.v 2) (.v 3)) (.v 0)) (.mul (2) (.neg (.k 25)))
private noncomputable def lp76be8a4d62r45:FQ.R:=.le (.v 7) (.mul (16) (.k 9))
private noncomputable def lp76be8a4d62r46:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp76be8a4d62r47:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp76be8a4d62r48:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp76be8a4d62r49:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp76be8a4d62r50:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lp76be8a4d62r51:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lp76be8a4d62r52:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lp76be8a4d62r53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lp76be8a4d62r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lp76be8a4d62r55:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp76be8a4d62r56:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp76be8a4d62r57:FQ.R:=.eq (.v 2) (.v 6)
private noncomputable def lp76be8a4d62r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 1)) (.v 5))) (.mul (6) (.v 6))
private noncomputable def lp76be8a4d62r59:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 4)))
private noncomputable def lp76be8a4d62r60:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp76be8a4d62r61:FQ.R:=.le (.mul (16) (.add (.k 9) (.k 1))) (.v 6)
private noncomputable def lp76be8a4d62r62:FQ.R:=.le (.v 7) (.k 133)
private noncomputable def lp76be8a4d62r63:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp76be8a4d62r64:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp76be8a4d62r65:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def lp76be8a4d62r66:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 8)) (.v 3)) (.v 9))
private noncomputable def lp76be8a4d62r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 9)) (.v 6))) (.mul (3) (.v 7))
private noncomputable def lp76be8a4d62r68:FQ.R:=.le (.mul (4) (.add (.k 8) (.k 1))) (.add (.sub (.sub (.v 6) (.v 9)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp76be8a4d62r69:FQ.R:=.le (.v 7) (.mul (16) (.k 10))
private noncomputable def lp76be8a4d62r70:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5377524355) (.sub (.v 0) (.v 1))) (.mul (4688302098) (.v 1))) (.mul (-4494790355) (.v 2))) (.mul (1685645624) (.v 3))) (.mul (2000109753) (.sub (.v 4) (.v 5)))) (.mul (-1225241017) (.v 6))) (.mul (-628599599) (.sub (.v 7) (.v 5)))) (.mul (642997997) (.v 8))) (.mul (200) (.v 9))) (.mul (10) (.v 10))) (.mul (99912358) (.v 11))) (.mul (35722111) (.v 12))) (.k 0)
private noncomputable def lp76be8a4d62r71:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp76be8a4d62r72:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp76be8a4d62r73:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp76be8a4d62r74:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp76be8a4d62r75:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp76be8a4d62r76:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp76be8a4d62r77:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lp76be8a4d62r78:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp76be8a4d62r79:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp76be8a4d62r80:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp76be8a4d62r81:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp76be8a4d62r82:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def lp76be8a4d62r83:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp76be8a4d62r84:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp76be8a4d62r85:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp76be8a4d62r86:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def lp76be8a4d62r87:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp76be8a4d62r88:FQ.R:=.le (.v 13) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp76be8a4d62r89:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def lp76be8a4d62r90:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp76be8a4d62r91:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp76be8a4d62r92:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def lp76be8a4d62r93:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def lp76be8a4d62r94:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp76be8a4d62r95:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp76be8a4d62r96:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp76be8a4d62r97:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp76be8a4d62r98:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp76be8a4d62r99:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp76be8a4d62r100:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5377524355) (.sub (.v 0) (.v 1))) (.mul (4688302098) (.v 1))) (.mul (-4494790355) (.v 2))) (.mul (1685645624) (.v 3))) (.mul (2000109753) (.sub (.v 4) (.v 5)))) (.mul (-1225241017) (.v 6))) (.mul (-628599599) (.sub (.v 7) (.v 5)))) (.mul (642997997) (.v 8))) (.mul (120) (.v 6))) (.mul (200) (.v 9))) (.mul (-1471312558) (.v 10))) (.mul (10) (.v 11))) (.mul (99912358) (.v 12))) (.mul (35722111) (.v 13))) (.k 0)
private noncomputable def lp76be8a4d62r101:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lp76be8a4d62r102:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp76be8a4d62r103:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp76be8a4d62r104:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp76be8a4d62r105:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp76be8a4d62r106:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def lp76be8a4d62r107:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def lp76be8a4d62r108:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.v 14))) (.v 13)
private noncomputable def lp76be8a4d62r109:FQ.R:=.le (.sub (.add (.mul (2) (.v 10)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp76be8a4d62r110:FQ.R:=.le (.sub (.v 10) (.v 14)) (.v 8)
private noncomputable def lp76be8a4d62r111:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp76be8a4d62r112:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lp76be8a4d62r113:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def lp76be8a4d62r114:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp76be8a4d62r115:FQ.R:=.le (.mul (-15) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r116:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp76be8a4d62r117:FQ.R:=.eq (.v 10) (.v 14)
private noncomputable def lp76be8a4d62r118:FQ.R:=.le (.mul (2) (.v 14)) (.v 12)
private noncomputable def lp76be8a4d62r119:FQ.R:=.le (.mul (6) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r120:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp76be8a4d62r121:FQ.R:=.le (.v 14) (.mul (16) (.k 8))
private noncomputable def lp76be8a4d62r122:FQ.R:=.le (.mul (2) (.add (.k 35) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp76be8a4d62r123:FQ.R:=.le (.v 14) (.mul (16) (.k 9))
private noncomputable def lp76be8a4d62r124:FQ.R:=.le (.mul (2) (.add (.k 39) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp76be8a4d62r125:FQ.R:=.le (.v 14) (.mul (16) (.k 10))
private noncomputable def lp76be8a4d62r126:FQ.R:=.le (.mul (2) (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp76be8a4d62r127:FQ.R:=.le (.v 14) (.mul (16) (.k 11))
private noncomputable def lp76be8a4d62r128:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp76be8a4d62r129:FQ.R:=.le (.mul (4) (.v 14)) (.v 12)
private noncomputable def lp76be8a4d62r130:FQ.R:=.le (.mul (30) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r131:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp76be8a4d62r132:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lp76be8a4d62r133:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 10))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp76be8a4d62r134:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp76be8a4d62r135:FQ.R:=.le (.v 15) (.v 14)
private noncomputable def lp76be8a4d62r136:FQ.R:=.le (.mul (-10) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r137:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp76be8a4d62r138:FQ.R:=.le (.v 15) (.mul (2) (.v 14))
private noncomputable def lp76be8a4d62r139:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r140:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 12)
private noncomputable def lp76be8a4d62r141:FQ.R:=.le (.v 15) (.mul (3) (.v 14))
private noncomputable def lp76be8a4d62r142:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def lp76be8a4d62r143:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp76be8a4d62r144:FQ.R:=.le (.mul (16) (.add (.k 8) (.k 1))) (.v 14)
private noncomputable def lp76be8a4d62r145:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 35))
private noncomputable def lp76be8a4d62r146:FQ.R:=.le (.mul (16) (.add (.k 9) (.k 1))) (.v 14)
private noncomputable def lp76be8a4d62r147:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 39))
private noncomputable def lp76be8a4d62r148:FQ.R:=.le (.mul (16) (.add (.k 10) (.k 1))) (.v 14)
private noncomputable def lp76be8a4d62r149:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 43))
private noncomputable def lp76be8a4d62r150:FQ.R:=.le (.mul (16) (.add (.k 11) (.k 1))) (.v 14)
private noncomputable def lp76be8a4d62r151:FQ.R:=.le (.mul (2) (.v 14)) (.v 10)
private noncomputable def lp76be8a4d62r152:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul (5) (.v 15))) (.v 13)
private noncomputable def lp76be8a4d62r153:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 10)) (.v 14))
private noncomputable def lp76be8a4d62r154:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def lp76be8a4d62r155:FQ.R:=.le (.mul (4) (.v 10)) (.v 15)
private noncomputable def lp76be8a4d62r156:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def lp76be8a4d62r157:FQ.R:=.eq (.v 10) (.mul (3) (.v 14))
private noncomputable def lp76be8a4d62r158:FQ.R:=.le (.mul (4) (.v 14)) (.v 8)
private noncomputable def lp76be8a4d62r159:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lp76be8a4d62r160:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def lp76be8a4d62r161:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def lp76be8a4d62r162:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def lp76be8a4d62r163:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp76be8a4d62r164:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def lp76be8a4d62r165:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp76be8a4d62r166:FQ.R:=.le (.mul (0) (.v 15)) (.v 13)
private noncomputable def lp76be8a4d62r167:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp76be8a4d62r168:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lp76be8a4d62r169:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 14))
private noncomputable def lp76be8a4d62r170:FQ.R:=.le (.mul (-13) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r171:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 15)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 44)))
private noncomputable def lp76be8a4d62r172:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 7))
private noncomputable def lp76be8a4d62r173:FQ.R:=.le (.mul (4) (.add (.k 7) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp76be8a4d62r174:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 21))
private noncomputable def lp76be8a4d62r175:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 8))
private noncomputable def lp76be8a4d62r176:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 15)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 61)))
private noncomputable def lp76be8a4d62r177:FQ.R:=.le (.mul (2) (.add (.neg (.k 61)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 15)) (.mul (3) (.v 6)))
private noncomputable def lp76be8a4d62r178:FQ.R:=.le (.mul (2) (.add (.neg (.k 44)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 15)) (.mul (3) (.v 6)))
private noncomputable def lp76be8a4d62r179:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lp76be8a4d62r180:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp76be8a4d62r181:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 15))
private noncomputable def lp76be8a4d62r182:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def lp76be8a4d62r183:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 14))
private noncomputable def lp76be8a4d62r184:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r185:FQ.R:=.le (.mul (4) (.add (.k 21) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lp76be8a4d62r186:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def lp76be8a4d62r187:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp76be8a4d62r188:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def lp76be8a4d62r189:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def lp76be8a4d62r190:FQ.R:=.le (.mul (-12) (.v 15)) (.v 13)
private noncomputable def lp76be8a4d62r191:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp76be8a4d62r192:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp76be8a4d62r193:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp76be8a4d62r194:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lp76be8a4d62r195:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def lp76be8a4d62r196:FQ.R:=.le (.v 15) (.mul (16) (.k 8))
private noncomputable def lp76be8a4d62r197:FQ.R:=.le (.mul (16) (.add (.k 9) (.k 1))) (.v 15)
private noncomputable def lp76be8a4d62r198:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 14)) (.mul (3) (.v 6))) (.mul (2) (.k 1))
private noncomputable def lp76be8a4d62r199:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp76be8a4d62r200:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def lp76be8a4d62r201:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 14)) (.mul (3) (.v 6)))
private noncomputable def lp76be8a4d62r202:FQ.R:=.le (.mul (16) (.add (.k 8) (.k 1))) (.v 15)
private noncomputable def lp76be8a4d62r203:FQ.R:=.le (.mul (2) (.add (.neg (.k 25)) (.k 1))) (.sub (.sub (.v 4) (.v 10)) (.v 6))
private noncomputable def lp76be8a4d62r204:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 14))
private noncomputable def lp76be8a4d62r205:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r206:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lp76be8a4d62r207:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp76be8a4d62r208:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 21))
private noncomputable def lp76be8a4d62r209:FQ.R:=.le (.mul (4) (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lp76be8a4d62r210:FQ.R:=.le (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6))) (.mul (4) (.k 27))
private noncomputable def lp76be8a4d62r211:FQ.R:=.le (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6))) (.mul (4) (.k 30))
private noncomputable def lp76be8a4d62r212:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def lp76be8a4d62r213:FQ.R:=.le (.mul (4) (.add (.k 30) (.k 1))) (.add (.add (.v 3) (.v 14)) (.mul (2) (.v 6)))
private noncomputable def lp76be8a4d62r214:FQ.R:=.le (.v 15) (.mul (16) (.k 9))
private noncomputable def lp76be8a4d62r215:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def lp76be8a4d62r216:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp76be8a4d62r217:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp76be8a4d62r218:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp76be8a4d62r219:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp76be8a4d62r220:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def lp76be8a4d62r221:FQ.R:=.le (.mul (7) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp76be8a4d62r222:FQ.R:=.le (.mul (-9) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r223:FQ.R:=.le (.mul (8) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp76be8a4d62r224:FQ.R:=.eq (.v 10) (.mul (2) (.v 14))
private noncomputable def lp76be8a4d62r225:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def lp76be8a4d62r226:FQ.R:=.le (.mul (4) (.v 14)) (.v 10)
private noncomputable def lp76be8a4d62r227:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def lp76be8a4d62r228:FQ.R:=.le (.mul (-10) (.v 15)) (.v 13)
private noncomputable def lp76be8a4d62r229:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp76be8a4d62r230:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def lp76be8a4d62r231:FQ.R:=.le (.mul (2) (.v 15)) (.v 12)
private noncomputable def lp76be8a4d62r232:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 12)
private noncomputable def lp76be8a4d62r233:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def lp76be8a4d62r234:FQ.R:=.le (.mul (6) (.v 15)) (.v 13)
private noncomputable def lp76be8a4d62r235:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 8)
private noncomputable def lp76be8a4d62r236:FQ.R:=.le (.mul (2) (.v 15)) (.v 10)
private noncomputable def lp76be8a4d62r237:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (5) (.v 16))) (.v 13)
private noncomputable def lp76be8a4d62r238:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 16))
private noncomputable def lp76be8a4d62r239:FQ.R:=.le (.v 16) (.k 508)
private noncomputable def lp76be8a4d62r240:FQ.R:=.le (.add (.k 133) (.k 1)) (.v 3)
private noncomputable def lp76be8a4d62r241:FQ.R:=.le (.v 15) (.mul (16) (.k 10))
private noncomputable def lp76be8a4d62r242:FQ.R:=.le (.mul (16) (.add (.k 10) (.k 1))) (.v 15)
@[reducible] private noncomputable def lp76be8a4d62c0:List FQ.C:=[⟨[lp76be8a4d62r0,lp76be8a4d62r1],[1,1]⟩]
private theorem lp76be8a4d62k0:FQ.allOk 1 lp76be8a4d62c0=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c1:List FQ.C:=[⟨[lp76be8a4d62r2,lp76be8a4d62r3,lp76be8a4d62r4],[1,1,1]⟩]
private theorem lp76be8a4d62k1:FQ.allOk 2 lp76be8a4d62c1=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c2:List FQ.C:=[⟨[lp76be8a4d62r5,lp76be8a4d62r6,lp76be8a4d62r7,lp76be8a4d62r8],[2,1,1,3]⟩]
private theorem lp76be8a4d62k2:FQ.allOk 3 lp76be8a4d62c2=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c3:List FQ.C:=[⟨[lp76be8a4d62r5,lp76be8a4d62r9,lp76be8a4d62r10,lp76be8a4d62r11],[1,1,1,1]⟩]
private theorem lp76be8a4d62k3:FQ.allOk 5 lp76be8a4d62c3=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c4:List FQ.C:=[⟨[lp76be8a4d62r12,lp76be8a4d62r13,lp76be8a4d62r14,lp76be8a4d62r15,lp76be8a4d62r16],[16,1,4,4,3]⟩,⟨[lp76be8a4d62r12,lp76be8a4d62r17,lp76be8a4d62r18,lp76be8a4d62r19,lp76be8a4d62r20],[16,1,4,4,6]⟩,⟨[lp76be8a4d62r12,lp76be8a4d62r21,lp76be8a4d62r22,lp76be8a4d62r23,lp76be8a4d62r24,lp76be8a4d62r25],[2,1,1,1,-3,1]⟩]
private theorem lp76be8a4d62k4:FQ.allOk 6 lp76be8a4d62c4=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c5:List FQ.C:=[⟨[lp76be8a4d62r12,lp76be8a4d62r21,lp76be8a4d62r26,lp76be8a4d62r27,lp76be8a4d62r28,lp76be8a4d62r29,lp76be8a4d62r30,lp76be8a4d62r31],[5,3,3,3,1,2,6,2]⟩,⟨[lp76be8a4d62r12,lp76be8a4d62r21,lp76be8a4d62r32,lp76be8a4d62r33,lp76be8a4d62r34,lp76be8a4d62r35,lp76be8a4d62r36,lp76be8a4d62r37],[7,6,8,8,2,3,3,12]⟩,⟨[lp76be8a4d62r12,lp76be8a4d62r21,lp76be8a4d62r38,lp76be8a4d62r39,lp76be8a4d62r40,lp76be8a4d62r41,lp76be8a4d62r42],[80,24,7,14,3,12,17]⟩]
private theorem lp76be8a4d62k5:FQ.allOk 7 lp76be8a4d62c5=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c6:List FQ.C:=[⟨[lp76be8a4d62r12,lp76be8a4d62r21,lp76be8a4d62r38,lp76be8a4d62r39,lp76be8a4d62r40,lp76be8a4d62r43,lp76be8a4d62r41,lp76be8a4d62r44,lp76be8a4d62r45],[80,24,7,-3,3,17,12,51,17]⟩]
private theorem lp76be8a4d62k6:FQ.allOk 8 lp76be8a4d62c6=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c7:List FQ.C:=[⟨[lp76be8a4d62r5,lp76be8a4d62r46,lp76be8a4d62r47,lp76be8a4d62r27,lp76be8a4d62r48,lp76be8a4d62r49,lp76be8a4d62r50,lp76be8a4d62r51,lp76be8a4d62r52,lp76be8a4d62r53],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lp76be8a4d62r5,lp76be8a4d62r46,lp76be8a4d62r47,lp76be8a4d62r27,lp76be8a4d62r48,lp76be8a4d62r49,lp76be8a4d62r50,lp76be8a4d62r51,lp76be8a4d62r52,lp76be8a4d62r54],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lp76be8a4d62r12,lp76be8a4d62r55,lp76be8a4d62r56,lp76be8a4d62r57,lp76be8a4d62r58,lp76be8a4d62r59,lp76be8a4d62r60,lp76be8a4d62r61,lp76be8a4d62r62],[14,4,12,8,-3,6,6,10,12]⟩]
private theorem lp76be8a4d62k7:FQ.allOk 9 lp76be8a4d62c7=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c8:List FQ.C:=[⟨[lp76be8a4d62r12,lp76be8a4d62r21,lp76be8a4d62r26,lp76be8a4d62r27,lp76be8a4d62r63,lp76be8a4d62r64,lp76be8a4d62r65,lp76be8a4d62r66,lp76be8a4d62r67,lp76be8a4d62r68,lp76be8a4d62r69],[10,14,6,6,2,2,2,-1,1,5,1]⟩]
private theorem lp76be8a4d62k8:FQ.allOk 10 lp76be8a4d62c8=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c9:List FQ.C:=[⟨[lp76be8a4d62r70,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r63,lp76be8a4d62r72,lp76be8a4d62r73,lp76be8a4d62r74,lp76be8a4d62r75,lp76be8a4d62r76,lp76be8a4d62r77,lp76be8a4d62r78,lp76be8a4d62r79,lp76be8a4d62r80,lp76be8a4d62r81],[6,3857987982,17522781940,4402633964,246578452,4135333542,60,2137742121,2198349438,1200,5213703981,856892852,599474148,214332666]⟩]
private theorem lp76be8a4d62k9:FQ.allOk 13 lp76be8a4d62c9=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c10:List FQ.C:=[⟨[lp76be8a4d62r70,lp76be8a4d62r71,lp76be8a4d62r82,lp76be8a4d62r83,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r63,lp76be8a4d62r84,lp76be8a4d62r74,lp76be8a4d62r77,lp76be8a4d62r85,lp76be8a4d62r86,lp76be8a4d62r87,lp76be8a4d62r88,lp76be8a4d62r89],[1,642997997,99912358,2460513960,1002547121,133700091,400,689222257,10,200,1371509754,49,2314245223,99912407,35722111]⟩,⟨[lp76be8a4d62r70,lp76be8a4d62r71,lp76be8a4d62r82,lp76be8a4d62r5,lp76be8a4d62r90,lp76be8a4d62r84,lp76be8a4d62r74,lp76be8a4d62r77,lp76be8a4d62r91,lp76be8a4d62r86,lp76be8a4d62r79,lp76be8a4d62r92,lp76be8a4d62r93,lp76be8a4d62r7,lp76be8a4d62r94],[4,2571991988,399649432,8911150952,3770941876,2756889028,40,800,5486039016,28687437,585076548,428336869,142888444,17979161420,4900964068]⟩,⟨[lp76be8a4d62r70,lp76be8a4d62r71,lp76be8a4d62r82,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r74,lp76be8a4d62r95,lp76be8a4d62r86,lp76be8a4d62r96,lp76be8a4d62r79,lp76be8a4d62r92,lp76be8a4d62r93,lp76be8a4d62r97,lp76be8a4d62r98,lp76be8a4d62r99],[4,2571991988,399649432,4010186884,2756889028,40,800,28687437,9256980892,5486040616,428336869,142888444,-534800364,5486040616,4900964068]⟩]
private theorem lp76be8a4d62k10:FQ.allOk 14 lp76be8a4d62c10=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c11:List FQ.C:=[⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r103,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r107,lp76be8a4d62r108,lp76be8a4d62r109],[3,1928993991,299737074,3675722691,2873922622,112860911,246578452,2314245223,30,600,4114529262,8464828200,8443613696,1928446573,107166333,6428775685]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r76,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r107,lp76be8a4d62r108,lp76be8a4d62r109],[3,1928993991,299737074,3675722691,2761061711,246578452,2314245223,30,112860911,600,4227390173,8464828200,8443613696,1928446573,107166333,6428775685]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r110,lp76be8a4d62r105,lp76be8a4d62r111,lp76be8a4d62r112,lp76be8a4d62r113,lp76be8a4d62r114,lp76be8a4d62r115],[6,310496800,599474148,18605396614,493156904,4628490446,60,1200,8229058524,3547491182,215211884,225721822,5280384166,7577167204,214223213,214332666]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r83,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r117,lp76be8a4d62r118,lp76be8a4d62r119,lp76be8a4d62r120,lp76be8a4d62r121],[3,1928993991,2640192083,9302698307,246578452,2314245223,30,600,4114529262,112860911,-428446426,4413937674,299737074,107166333,6428775685,3171465528]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r83,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r117,lp76be8a4d62r118,lp76be8a4d62r119,lp76be8a4d62r122,lp76be8a4d62r123],[3,1928993991,2640192083,9302698307,246578452,2314245223,30,600,4114529262,112860911,-428446426,4413937674,299737074,107166333,6428775685,3171465528]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r83,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r117,lp76be8a4d62r118,lp76be8a4d62r119,lp76be8a4d62r124,lp76be8a4d62r125],[3,1928993991,2640192083,9302698307,246578452,2314245223,30,600,4114529262,112860911,-428446426,4413937674,299737074,107166333,6428775685,3171465528]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r83,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r117,lp76be8a4d62r118,lp76be8a4d62r119,lp76be8a4d62r126,lp76be8a4d62r127],[3,1928993991,2640192083,9302698307,246578452,2314245223,30,600,4114529262,112860911,-428446426,4413937674,299737074,107166333,6428775685,3171465528]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r83,lp76be8a4d62r5,lp76be8a4d62r63,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r85,lp76be8a4d62r105,lp76be8a4d62r116,lp76be8a4d62r128,lp76be8a4d62r117,lp76be8a4d62r129,lp76be8a4d62r130],[6,3857987982,877613142,10150616268,401102673,493156904,4628490446,60,1200,8229058524,1224,-856892852,4227390173,8827875348,599474148,214332666]⟩]
private theorem lp76be8a4d62k11:FQ.allOk 15 lp76be8a4d62c11=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c12:List FQ.C:=[⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r76,lp76be8a4d62r77,lp76be8a4d62r131,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r108,lp76be8a4d62r132,lp76be8a4d62r133],[5,3214989985,499561790,6126204485,8030946237,4956468227,2125552446,5571663731,50,8573746464,1000,5143765078,4035615941,7214336056,178610555,2141684345,5143765078]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r131,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r107,lp76be8a4d62r108,lp76be8a4d62r133],[4,2571991988,399649432,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2286151641,4400790864,428336869,142888444,5143020548]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r76,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r116,lp76be8a4d62r81,lp76be8a4d62r135,lp76be8a4d62r136,lp76be8a4d62r137],[6,3857987982,7351445382,5522123422,493156904,4628490446,60,225721822,1200,8454780346,8315125047,16887227392,-856892852,599474148,6428775685,214332666,6428775685]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r103,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r116,lp76be8a4d62r138,lp76be8a4d62r118,lp76be8a4d62r139,lp76be8a4d62r137],[6,3857987982,7351445382,5747845244,225721822,493156904,4628490446,60,1200,8229058524,4799958986,16887227392,-856892852,6428775685,599474148,214332666,6428775685]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r103,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r116,lp76be8a4d62r140,lp76be8a4d62r141,lp76be8a4d62r119,lp76be8a4d62r137,lp76be8a4d62r142],[6,3857987982,13099290626,225721822,493156904,4628490446,60,1200,8229058524,2959767251,28382917880,-856892852,599474148,8703224159,214332666,9302698307,5747845244]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r143,lp76be8a4d62r77,lp76be8a4d62r106,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r140,lp76be8a4d62r141,lp76be8a4d62r119,lp76be8a4d62r137,lp76be8a4d62r144,lp76be8a4d62r145],[6,3857987982,29783129496,493156904,4628490446,60,8229058524,1200,44841034928,8454780346,-856892852,599474148,12817753421,214332666,13417227569,7074296513,13976903768]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r143,lp76be8a4d62r77,lp76be8a4d62r106,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r140,lp76be8a4d62r141,lp76be8a4d62r119,lp76be8a4d62r137,lp76be8a4d62r146,lp76be8a4d62r147],[6,3857987982,29783129496,493156904,4628490446,60,8229058524,1200,44841034928,8454780346,-856892852,599474148,12817753421,214332666,13417227569,7074296513,13976903768]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r143,lp76be8a4d62r77,lp76be8a4d62r106,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r140,lp76be8a4d62r141,lp76be8a4d62r119,lp76be8a4d62r137,lp76be8a4d62r148,lp76be8a4d62r149],[6,3857987982,29783129496,493156904,4628490446,60,8229058524,1200,44841034928,8454780346,-856892852,599474148,12817753421,214332666,13417227569,7074296513,13976903768]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r106,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r140,lp76be8a4d62r141,lp76be8a4d62r119,lp76be8a4d62r137,lp76be8a4d62r150],[6,3857987982,7577167204,5747845244,493156904,4628490446,60,1200,8229058524,16887227392,225721822,-856892852,599474148,5829301537,214332666,6428775685,85844629]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r76,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r110,lp76be8a4d62r105,lp76be8a4d62r116,lp76be8a4d62r140,lp76be8a4d62r151,lp76be8a4d62r152,lp76be8a4d62r137,lp76be8a4d62r153],[6,7351445382,5522123422,493156904,4628490446,60,225721822,1200,8454780346,3857987982,2443505173,-856892852,599474148,1714662546,214332666,6428775685,4757638207]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r85,lp76be8a4d62r105,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r128,lp76be8a4d62r151,lp76be8a4d62r152,lp76be8a4d62r137,lp76be8a4d62r154,lp76be8a4d62r155,lp76be8a4d62r156],[3,5094160083,246578452,2314245223,30,600,4114529262,1071664548,438806571,-428446426,1894291801,857331273,107166333,209977311,299737074,325854354,-1928993991]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r85,lp76be8a4d62r110,lp76be8a4d62r105,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r128,lp76be8a4d62r152,lp76be8a4d62r137,lp76be8a4d62r154,lp76be8a4d62r155,lp76be8a4d62r157],[3,5094160083,246578452,2314245223,30,600,4114529262,1928993991,1830,438806571,-428446426,1894291801,107166333,209977311,299737074,325854354,-857331273]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r85,lp76be8a4d62r110,lp76be8a4d62r105,lp76be8a4d62r111,lp76be8a4d62r116,lp76be8a4d62r128,lp76be8a4d62r152,lp76be8a4d62r137,lp76be8a4d62r154,lp76be8a4d62r155,lp76be8a4d62r158],[3,5094160083,246578452,2314245223,30,600,4114529262,1071662718,1714664376,438806571,-428446426,1894291801,107166333,209977311,299737074,325854354,857331273]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r47,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r159,lp76be8a4d62r160,lp76be8a4d62r161,lp76be8a4d62r162,lp76be8a4d62r163,lp76be8a4d62r164,lp76be8a4d62r165,lp76be8a4d62r81,lp76be8a4d62r166],[7,4500985979,1827650970,12928170509,12222357902,3548843083,70,1400,3200189426,5201142856,9599261564,6749035309,4744693880,-9949224735,2199059354,699386506,250054777]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r117,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r98,lp76be8a4d62r171,lp76be8a4d62r121],[24,15431951928,2397896592,14466351648,6719264352,1755231084,40755782268,240,4800,28648558218,-30656197072,-26000892752,4210405365,857330664,32916243696,252407770,173518567]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r104,lp76be8a4d62r106,lp76be8a4d62r111,lp76be8a4d62r168,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r98,lp76be8a4d62r144,lp76be8a4d62r172],[6,3857987982,599474148,23885780780,493156904,4628490446,60,1200,2948674358,4029676022,5506105988,-6428775685,-214223213,214332666,5280386566,1286546855,6428775685]⟩]
private theorem lp76be8a4d62k12:FQ.allOk 16 lp76be8a4d62c12=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c13:List FQ.C:=[⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r106,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r98,lp76be8a4d62r173,lp76be8a4d62r174],[24,15431951928,2397896592,5242859632,21185616000,8988406908,47988958092,240,4800,29869888434,32265146130,-32590694913,5442231070,857330664,32916243696,6356985121,2305873004]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r131,lp76be8a4d62r106,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r98,lp76be8a4d62r146,lp76be8a4d62r175],[4,2571991988,399649432,8060722232,2555382660,2824831812,40,800,1704954420,3669342134,1243719938,-4777296183,348630251,142888444,371177356,366252177,1828621825]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r117,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r98,lp76be8a4d62r176,lp76be8a4d62r127],[24,15431951928,2397896592,14466351648,6719264352,1755231084,40755782268,240,4800,28648558218,-30656197072,-26000892752,4210405365,857330664,32916243696,252407770,173518567]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r106,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r98,lp76be8a4d62r150],[1,642997997,99912358,25240777,577523875,305210125,85755017,1710777983,10,200,1100197716,1200000120,-1285755137,178588654,35722111,1371510154,131953]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r106,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r98,lp76be8a4d62r148,lp76be8a4d62r177],[24,15431951928,2397896592,14466351648,21185616000,8988406908,47988958092,240,4800,35645127184,32265146130,-35478314288,6018699321,857330664,32916243696,4045833997,5775238750]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r98,lp76be8a4d62r178],[24,15431951928,2397896592,14466351648,21185616000,8988406908,47988958092,240,4800,4045833997,35645127184,32265146130,-35478314288,6018699321,857330664,32916243696,5775238750]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r143,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r168,lp76be8a4d62r169,lp76be8a4d62r170,lp76be8a4d62r179,lp76be8a4d62r180],[1,642997997,99912358,1225240897,1777523995,305210125,510777863,1200000120,10,1371510154,131953,1100197716,-1285755137,178588654,35722111,200,1285755137]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r159,lp76be8a4d62r160,lp76be8a4d62r161,lp76be8a4d62r162,lp76be8a4d62r164,lp76be8a4d62r181,lp76be8a4d62r81,lp76be8a4d62r182],[1,642997997,396655678,948938776,762380043,1339363082,371414901,10,200,457169918,314398878,1100197716,828585219,-1285755137,178588654,99912358,35722111]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r183,lp76be8a4d62r184,lp76be8a4d62r98,lp76be8a4d62r174],[48,30863903856,4795793184,26913441136,15457790864,4520093248,82521195616,480,9600,336566341,53011416584,57801931976,-61817209684,8547014615,1714661328,65832487392,504815540]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r76,lp76be8a4d62r104,lp76be8a4d62r168,lp76be8a4d62r117,lp76be8a4d62r183,lp76be8a4d62r184,lp76be8a4d62r185,lp76be8a4d62r121],[24,15431951928,2397896592,80835987008,73518699168,1972627616,18513961784,240,4800,902877688,33819121384,-25715102740,-16118704088,5571882833,857330664,25715102740,16710598661]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r134,lp76be8a4d62r21,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r106,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r183,lp76be8a4d62r184,lp76be8a4d62r98,lp76be8a4d62r144],[1,642997997,99912358,25240777,577523875,305210125,85755017,1710777983,10,200,1100197716,1200000120,-1285755137,178588654,35722111,1371510154,175755]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r143,lp76be8a4d62r105,lp76be8a4d62r106,lp76be8a4d62r168,lp76be8a4d62r183,lp76be8a4d62r184,lp76be8a4d62r179,lp76be8a4d62r180],[1,642997997,99912358,1225240897,1777523995,305210125,510777863,1200000120,10,1371510154,175755,1100197716,-1285755137,178588654,35722111,200,1285755137]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r159,lp76be8a4d62r160,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r187,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r179,lp76be8a4d62r7,lp76be8a4d62r191],[1,642997997,1463061001,689222257,10,910995874,500,324277709,61837253,450481594,2099802604,-421411406,99912358,35722111,680738934,3583794481,680738734]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r47,lp76be8a4d62r192,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r159,lp76be8a4d62r160,lp76be8a4d62r161,lp76be8a4d62r186,lp76be8a4d62r193,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r194,lp76be8a4d62r37],[3,1928993991,1301665816,15658081365,5750660871,2067666771,30,1371509754,11381699138,5082289826,2374056875,6942735669,-1264234218,299737074,107166333,600,17072546457]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r159,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r7,lp76be8a4d62r194,lp76be8a4d62r195,lp76be8a4d62r196],[1,642997997,301435850,1916886957,689222257,10,457169918,923805047,2314245223,2404582816,-421411406,99912358,35722111,4037620437,200,457170318,304779712]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r192,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r159,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r7,lp76be8a4d62r194,lp76be8a4d62r197,lp76be8a4d62r36],[1,642997997,1688301798,228585159,689222257,10,457169918,1000000100,2314245223,2099802604,-421411406,99912358,35722111,4037620437,200,500,225240797]⟩]
private theorem lp76be8a4d62k13:FQ.allOk 16 lp76be8a4d62c13=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c14:List FQ.C:=[⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r7,lp76be8a4d62r194,lp76be8a4d62r197,lp76be8a4d62r198,lp76be8a4d62r199,lp76be8a4d62r98],[3,1928993991,7122170625,2067666771,30,2314245223,5571225515,6299407812,-1264234218,299737074,107166333,13484371065,600,1500,1371510154,2753052994,4114529262]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r143,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r7,lp76be8a4d62r194,lp76be8a4d62r197,lp76be8a4d62r200],[1,642997997,225240797,1688301798,689222257,10,1371509754,1000000100,2314245223,2099802604,-421411406,99912358,35722111,4494790355,200,500,685755077]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r192,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r159,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r7,lp76be8a4d62r194,lp76be8a4d62r197,lp76be8a4d62r201],[1,642997997,3039077127,1916886957,689222257,10,457169918,1562767366,3439779755,2099802604,-421411406,99912358,35722111,4037620437,200,500,1125534532]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r159,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r193,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r7,lp76be8a4d62r194,lp76be8a4d62r202,lp76be8a4d62r203],[1,642997997,1916886957,689222257,10,457169918,884871430,2197444372,116800851,1986346115,-421411406,99912358,35722111,3570417033,200,113456989,340369467]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r83,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r105,lp76be8a4d62r168,lp76be8a4d62r117,lp76be8a4d62r204,lp76be8a4d62r81,lp76be8a4d62r205,lp76be8a4d62r206,lp76be8a4d62r207,lp76be8a4d62r7,lp76be8a4d62r208],[4,2571991988,585077028,18753208392,2756889028,40,2743020308,3371512354,-428775085,5027700062,-1685645624,399649432,142888444,2743019508,4628490446,17979161420,5057265531]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r47,lp76be8a4d62r192,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r164,lp76be8a4d62r193,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r209,lp76be8a4d62r210],[1,642997997,2121342863,14258418037,2374056875,689222257,10,685755077,1658395972,4688302098,4788104502,-869461639,99912358,35722111,685754877,2240251915,1792200932]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r192,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r164,lp76be8a4d62r193,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r202,lp76be8a4d62r211],[24,15431951928,54717318376,123332759384,2260046624,16541334168,240,16458121848,12442844140,57801931976,60197189672,-13789596435,2397896592,857330664,16458117048,12252420970,14702890764]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r212,lp76be8a4d62r7,lp76be8a4d62r213,lp76be8a4d62r214],[16,10287967952,23034055032,37984910000,11027556112,160,10972081232,-1715100340,20110800248,-1685316965,1598597728,571553776,10972078032,18513961784,53402683896,20229062124,16857543770]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r164,lp76be8a4d62r193,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r215,lp76be8a4d62r197,lp76be8a4d62r36],[1,642997997,3002546921,2248230353,689222257,10,685755077,314245023,1685755177,2099802604,-421411406,99912358,35722111,685754877,314245023,500,1539485920]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r192,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r212,lp76be8a4d62r7,lp76be8a4d62r197,lp76be8a4d62r199],[1,642997997,688301698,1685755177,689222257,10,685755077,314245023,2099802604,-421411406,99912358,35722111,685754877,2000000200,2494790155,500,2774759503]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r95,lp76be8a4d62r105,lp76be8a4d62r168,lp76be8a4d62r193,lp76be8a4d62r117,lp76be8a4d62r204,lp76be8a4d62r81,lp76be8a4d62r205,lp76be8a4d62r97,lp76be8a4d62r216,lp76be8a4d62r98],[1,642997997,1225240897,2688301898,689222257,10,200,500,314245023,2000000200,2099802604,-421411406,99912358,35722111,-3505210445,314245023,1371510154]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r7,lp76be8a4d62r195,lp76be8a4d62r196],[3,1928993991,1361477468,7122170625,2067666771,30,2057265231,2314245223,6942735669,9042428120,-1264234218,299737074,107166333,2057264631,13484371065,4114530462,2743018808]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r7,lp76be8a4d62r197,lp76be8a4d62r198,lp76be8a4d62r199],[3,1928993991,7122170625,2067666771,30,2057265231,2314245223,5571225515,6299407812,-1264234218,299737074,107166333,2057264631,13484371065,1500,1371510154,2753052994]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r186,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r217,lp76be8a4d62r7,lp76be8a4d62r202,lp76be8a4d62r203],[9,5786981973,26872617863,6203000313,90,6171795693,6942735669,20828207007,14783692974,-3792702654,899211222,321498999,6171793893,2753052994,43206166189,4114534962,12343591386]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r105,lp76be8a4d62r111,lp76be8a4d62r218,lp76be8a4d62r168,lp76be8a4d62r117,lp76be8a4d62r204,lp76be8a4d62r81,lp76be8a4d62r205,lp76be8a4d62r206,lp76be8a4d62r219,lp76be8a4d62r220],[4,2571991988,8515009925,2756889028,40,2743020308,2000,15316395499,6743020708,14743021508,8399210416,-1685645624,399649432,142888444,2743019508,5486040616,2662765921]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r131,lp76be8a4d62r105,lp76be8a4d62r218,lp76be8a4d62r168,lp76be8a4d62r193,lp76be8a4d62r117,lp76be8a4d62r221,lp76be8a4d62r222],[2,1285995994,199824716,1349439745,4275561747,1378444514,20,400,1325363499,472552003,857331762,1101042049,2830574144,1797916302,4199605208,842822812,71444222]⟩]
private theorem lp76be8a4d62k14:FQ.allOk 16 lp76be8a4d62c14=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c15:List FQ.C:=[⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r104,lp76be8a4d62r131,lp76be8a4d62r105,lp76be8a4d62r218,lp76be8a4d62r168,lp76be8a4d62r193,lp76be8a4d62r117,lp76be8a4d62r115,lp76be8a4d62r223],[2,1285995994,199824716,1349439745,4275561747,1378444514,20,400,1325363499,472552003,1271489242,1101042049,2830574144,1797916302,4199605208,71444222,842822812]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r131,lp76be8a4d62r105,lp76be8a4d62r218,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r193,lp76be8a4d62r224,lp76be8a4d62r156,lp76be8a4d62r225],[24,2397896592,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,30412818224,5144558593,13600929993,-9139332246,3997975134,-18977349400,-15431951928,857330664]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r131,lp76be8a4d62r110,lp76be8a4d62r105,lp76be8a4d62r218,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r193,lp76be8a4d62r157,lp76be8a4d62r225],[24,2397896592,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,15431951928,33958215696,5144558593,13600929993,-9139332246,3997975134,-18977349400,857330664]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r101,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r131,lp76be8a4d62r105,lp76be8a4d62r218,lp76be8a4d62r167,lp76be8a4d62r168,lp76be8a4d62r193,lp76be8a4d62r226,lp76be8a4d62r158,lp76be8a4d62r225],[24,2397896592,10660292942,35344761150,17287343313,6626817495,240,4800,10972078032,68367517024,5144558593,13600929993,-9139332246,3997975134,3545397472,15431951928,857330664]⟩]
private theorem lp76be8a4d62k15:FQ.allOk 16 lp76be8a4d62c15=true:=by decide +kernel
@[reducible] private noncomputable def lp76be8a4d62c16:List FQ.C:=[⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r192,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r159,lp76be8a4d62r160,lp76be8a4d62r161,lp76be8a4d62r116,lp76be8a4d62r81,lp76be8a4d62r227,lp76be8a4d62r228,lp76be8a4d62r229],[4,2571991988,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,1686151287,4400790864,2857418464,399649432,1285755137,142888444,1285755137]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r192,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r159,lp76be8a4d62r160,lp76be8a4d62r161,lp76be8a4d62r116,lp76be8a4d62r230,lp76be8a4d62r231,lp76be8a4d62r182,lp76be8a4d62r229],[4,2571991988,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2342802566,4400790864,2857418464,1285755137,399649432,142888444,1285755137]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r192,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r159,lp76be8a4d62r160,lp76be8a4d62r161,lp76be8a4d62r116,lp76be8a4d62r232,lp76be8a4d62r233,lp76be8a4d62r234,lp76be8a4d62r229],[4,2571991988,4900963588,7110095980,3049520172,3314340876,2043111452,4800000480,40,800,1828679672,2200154981,4400790864,2857418464,399649432,886105705,142888444,1285755137]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r47,lp76be8a4d62r192,lp76be8a4d62r21,lp76be8a4d62r73,lp76be8a4d62r80,lp76be8a4d62r75,lp76be8a4d62r77,lp76be8a4d62r159,lp76be8a4d62r235,lp76be8a4d62r160,lp76be8a4d62r116,lp76be8a4d62r232,lp76be8a4d62r236,lp76be8a4d62r237,lp76be8a4d62r229],[3,2817405266,5847562440,1600486189,1970765202,1360670104,3428336875,30,858317425,600,1371509754,1928993991,5527483395,1799736878,299737074,4199606229,107166333,835568739]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r5,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r164,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r238,lp76be8a4d62r7,lp76be8a4d62r239,lp76be8a4d62r240,lp76be8a4d62r241],[40,25719919880,103870042040,184789063612,27568890280,400,27430203080,-13715101540,31422299240,16572322145,3996494320,1428884440,27430195080,1371510154,207221817280,2743020308,188575519700,148002845390]⟩,⟨[lp76be8a4d62r100,lp76be8a4d62r71,lp76be8a4d62r102,lp76be8a4d62r84,lp76be8a4d62r80,lp76be8a4d62r77,lp76be8a4d62r164,lp76be8a4d62r187,lp76be8a4d62r188,lp76be8a4d62r189,lp76be8a4d62r81,lp76be8a4d62r190,lp76be8a4d62r206,lp76be8a4d62r217,lp76be8a4d62r238,lp76be8a4d62r7,lp76be8a4d62r239,lp76be8a4d62r242],[130,83589739610,676614993549,89598893410,1300,89148160010,-91717959930,188575519700,762136791480,-146501442710,12988606540,4643874430,89148134010,175870958873,9171795993,943629624883,18343591986,61145371620]⟩]
private theorem lp76be8a4d62k16:FQ.allOk 17 lp76be8a4d62c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF12863x49gen71s0r13 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp76be8a4d62k9 0 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.so h.cz re un ut ezr kwz l0 y0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp76be8a4d62k10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ue hmin erz t0 y0
  ·have tf:4*(k-r+w)≤ -H:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exact False.elim (FQ.f5 lp76be8a4d62k3 0 h.q.hv.1 ez kwz d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp76be8a4d62k10 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz ut uk hmin kwz tf y0 d0x0 d1x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>FQ.f14 lp76be8a4d62k10 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin kz kwz tf y0 d0x0 d0x5 ve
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut av hmin hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp76be8a4d62k11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp76be8a4d62k11 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hmin hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp76be8a4d62k11 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz ut uv cm hmin ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp76be8a4d62k16 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp76be8a4d62k16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp76be8a4d62k16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hmin hg hk lmu wax0 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz ut uv hmin hg hk lmu wax0 wax3 d0x0 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp76be8a4d62k11 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 d0x0 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp76be8a4d62k11 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 d3x0 d4x0
        ·rcases splitGap53 h.q.hp (by decide) (39) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 6 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 d0x0 d4x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp76be8a4d62k11 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 7 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz um ut hg ie hk lmu wax0 wax3 d0x0 d6x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp76be8a4d62k11 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv hg ie hk lmu wax0 wax3 d0x0 d8x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp76be8a4d62k11 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz ut ue hmin hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp76be8a4d62k16 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz re ut av cm hmin hk lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv cm hmin hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f2 lp76be8a4d62k1 0 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 10 ζ h.q.hi h.b0 h.so h.cz ut ue hmin ie hk rv g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 11 ζ h.q.hi h.b0 h.so h.cz ut ue cm hmin ie hk rv y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 12 ζ h.q.hi h.b0 h.so h.cz ut ue cm hmin ie hk rv y d0x0 d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f9 lp76be8a4d62k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lp76be8a4d62k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut av hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hgre (by decide) (-44) with d1x0|d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 la high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·rcases splitMultiple53 hgap (by decide) (7) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k12 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pole.1 uv hg ie high.eq wax0 wax1 d0x0 d2x0 d3x0
       ·rcases splitMultiple53 hkpe (by decide) (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 hg la high.eq wax0 wax1 d0x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp76be8a4d62k4 0 h.q.he.2 wax0 d3x0 d4x0 d5x0)
         ·rcases splitMultiple53 hgap (by decide) (8) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pole.1 av hg la high.eq wax0 wax1 d0x0 d5x0 d6x0
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·exact False.elim (FQ.f10 lp76be8a4d62k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d6x0 d7x0)
           ·rcases splitMultiple53 hgre (by decide) (-61) with d8x0|d8x0
            ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 la high.eq g0x0 wax0 wax1 d0x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 hg la high.eq wax0 wax1 d0x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 hg la high.eq wax0 wax1 d0x0 d7x0 d8x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 hmin hg la high.eq wax0 wax1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hmin hg high.eq wax0 wax1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av hmin hg la high.eq wax0 wax1 wax3
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitMultiple53 hkpe (by decide) (21) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 8 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 hmin hg la high.eq wax0 wax2 d0x0 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 un uv high.eq g0x0 wax0 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 hg la high.eq wax0 wax2 d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hmin hg high.eq wax0 wax2 d0x1 d0x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 12 ζ h.q.hc h.q.hi h.bi h.cz av hmin lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 lp76be8a4d62k0 0 d0x0 d3x0)
       ·rcases step53 r (85) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz av hmin hg lm high.w2 wax0 wax1 wax2 d2x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz av lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0
         ·rcases splitMultiple53 hrp (by decide) (-25) with d6x0|d6x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
           ·exact False.elim (FQ.f7 lp76be8a4d62k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d6x0 d7x0)
           ·rcases splitMultiple53 hgre (by decide) (1) with d8x0|d8x0
            ·rcases step53 e (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k13 15 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz av lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d7x0 d9x0
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 0 ζ h.q.hc h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d7x0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz um lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d7x0 d10x2
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 2 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz av lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 3 ζ h.q.hc h.q.hi h.bi h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d2x0 d5x0 d6x0
     ·exact False.elim (FQ.f1 lp76be8a4d62k0 0 d0x0 d1x4)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lp76be8a4d62k4 1 h.q.he.2 wax0 d2x0 d3x0 d4x0)
        ·rcases splitMultiple53 hkpe (by decide) (30) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 6 ζ h.q.hc h.q.hi h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d4x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d5x0 d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 8 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 9 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d6x0 d7x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lp76be8a4d62k5 1 h.q.he.2 h.q.ha hmin hg lm d0x1 d1x0 d2x0)
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases splitMultiple53 hrp (by decide) (-25) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact False.elim (FQ.f8 lp76be8a4d62k6 0 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d0x1 d4x0 d5x0)
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·rcases step53 p (508) with d7x0|d7x0
           ·rcases step53 k (133) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lp76be8a4d62k7 2 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d5x0 d8x0)
            ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp76be8a4d62k16 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp76be8a4d62k16 5 ζ h.q.hc h.q.he.2 h.bi h.cz ut high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d7x0 d9x0
           ·rcases step53 e (0) with d8x0|d8x0
            ·exact False.elim (FQ.f3 lp76be8a4d62k2 0 h.q.hi d0x1 d1x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 12 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d5x0 d6x0 d8x0
          ·exact False.elim (FQ.f7 lp76be8a4d62k5 2 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 13 ζ h.q.hc h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d3x0 d4x0
     ·exact False.elim (FQ.f6 lp76be8a4d62k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 14 ζ h.q.hc h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 14 ζ h.q.hc h.q.hi h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k14 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av hmin lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k15 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k15 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k15 2 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp76be8a4d62k15 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF12863x49gen71s0r13

section ProofsPointG64Skip63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18090258 (.sub (.v 0) (.v 1))) (.mul 17667696 (.v 1))) (.mul (-16594514) (.v 2))) (.mul 3775133 (.v 3))) (.mul 9936409 (.sub (.v 4) (.v 5)))) (.mul (-13710942) (.v 6))) (.mul (-4435557) (.sub (.v 7) (.v 5)))) (.mul 1423834 (.v 8))) (.mul 249455 (.v 9))) (.mul 1593169 (.v 10))) (.mul 196361 (.v 11))) (.mul 352124 (.v 12))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr7:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr10:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr14:FQ.R:=.le (.mul (-2) (.k 64)) (.v 11)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr16:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr17:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr18:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr19:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr20:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 13)
private noncomputable def Bfr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def Bfr22:FQ.R:=.le (.mul (-4) (.k 64)) (.v 12)
private noncomputable def Bfr23:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr24:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr25:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr26:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 13)) (.v 6)) (.v 9)
private noncomputable def Bfr27:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr28:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr29:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def Bfr30:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 13))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr31:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr32:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr33:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def Bfr34:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def Bfr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr36:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.v 13) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def Bfr38:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def Bfr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 13)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr42:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def Bfr43:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr44:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr45:FQ.R:=.le (.v 13) (.k 3)
private noncomputable def Bfr46:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 13)
private noncomputable def Bfr47:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr48:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr49:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def Bfr50:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr51:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def Bfr52:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def Bfr53:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr54:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def Bfr55:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr56:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def Bfr57:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 13)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def Bfr58:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr59:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr60:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def Bfr61:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def Bfr62:FQ.R:=.le (.mul (-8) (.k 64)) (.v 12)
private noncomputable def Bfr63:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr64:FQ.R:=.le (.mul (-12) (.k 64)) (.v 12)
private noncomputable def Bfr65:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr66:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr67:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def Bfr68:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def Bfr69:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18090258 (.sub (.v 0) (.v 1))) (.mul 17667696 (.v 1))) (.mul (-16594514) (.v 2))) (.mul 3775133 (.v 3))) (.mul 9936409 (.sub (.v 4) (.v 5)))) (.mul (-13710942) (.v 6))) (.mul (-4435557) (.sub (.v 7) (.v 5)))) (.mul 1423834 (.v 8))) (.mul 16717046 (.v 6))) (.mul 249455 (.v 9))) (.mul 1593169 (.v 10))) (.mul (-3758147) (.v 13))) (.mul 196361 (.v 11))) (.mul 352124 (.v 12))) (.k 0)
private noncomputable def Bfr70:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr71:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 8)
private noncomputable def Bfr72:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def Bfr73:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr74:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def Bfr75:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def Bfr76:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18090258 (.sub (.v 0) (.v 1))) (.mul 17667696 (.v 1))) (.mul (-16594514) (.v 2))) (.mul 3775133 (.v 3))) (.mul 9936409 (.sub (.v 4) (.v 5)))) (.mul (-13710942) (.v 6))) (.mul (-4435557) (.sub (.v 7) (.v 5)))) (.mul 1423834 (.v 8))) (.mul 16717046 (.v 6))) (.mul 249455 (.v 9))) (.mul 1593169 (.v 10))) (.mul (-3758147) (.v 14))) (.mul 196361 (.v 11))) (.mul 352124 (.v 12))) (.k 0)
private noncomputable def Bfr77:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr78:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 8)
private noncomputable def Bfr79:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def Bfr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr81:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def Bfr82:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def Bfr83:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def Bfr84:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr85:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def Bfr86:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr87:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 12)
private noncomputable def Bfr88:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def Bfr89:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr90:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr91:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr92:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr93:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def Bfr94:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def Bfr95:FQ.R:=.le (.mul (-5) (.k 64)) (.v 12)
private noncomputable def Bfr96:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def Bfr97:FQ.R:=.le (.v 14) (.k 64)
private noncomputable def Bfr98:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def Bfr99:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def Bfr100:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def Bfr101:FQ.R:=.le (.v 14) (.mul 2 (.k 64))
private noncomputable def Bfr102:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def Bfr103:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def Bfr104:FQ.R:=.le (.mul 9 (.k 64)) (.v 12)
private noncomputable def Bfr105:FQ.R:=.le (.v 14) (.mul 3 (.k 64))
private noncomputable def Bfr106:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr107:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr108:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr109:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def Bfr110:FQ.R:=.le (.mul 3 (.k 64)) (.v 11)
private noncomputable def Bfr111:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 11)
private noncomputable def Bfr112:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def Bfr113:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def Bfr114:FQ.R:=.le (.sub (.v 14) (.mul 2 (.k 64))) (.v 11)
private noncomputable def Bfr115:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 14))) (.v 12)
private noncomputable def Bfr116:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr117:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def Bfr118:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr119:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def Bfr121:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def Bfr122:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr123:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def Bfr124:FQ.R:=.le (.mul (-9) (.k 64)) (.v 12)
private noncomputable def Bfr125:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def Bfr126:FQ.R:=.le (.mul (-6) (.k 64)) (.v 12)
private noncomputable def Bfr127:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def Bfr128:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr129:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 64))
private noncomputable def Bfr131:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def Bfr132:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def Bfr133:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr134:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr135:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def Bfr136:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr137:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def Bfr138:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr139:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def Bfr140:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 4 (.k 64))
private noncomputable def Bfr141:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def Bfr142:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def Bfr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def Bfr144:FQ.R:=.le (.mul (-3) (.k 64)) (.v 12)
private noncomputable def Bfr145:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def Bfr146:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def Bfr147:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr148:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def Bfr149:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def Bfr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def Bfr151:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def Bfr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def Bfr153:FQ.R:=.le (.mul 0 (.k 64)) (.v 12)
private noncomputable def Bfr154:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def Bfr155:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def Bfr156:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def Bfr157:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr158:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def Bfr159:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr160:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr161:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def Bfr162:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def Bfr163:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 9) (.v 0))) (.v 5))
private noncomputable def Bfr164:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 10)) (.v 9)) (.v 3))
private noncomputable def Bfr165:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def Bfr166:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def Bfr167:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 9)) (.v 5))) (.mul 18 (.v 8))) (.mul 10 (.v 4))) (.v 7)
private noncomputable def Bfr168:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 21))
private noncomputable def Bfr169:FQ.R:=.le (.v 8) (.k 49)
private noncomputable def Bfr170:FQ.R:=.le (.v 7) (.k 149)
private noncomputable def Bfr171:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr172:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr173:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr174:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def Bfr175:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr176:FQ.R:=.le (.v 2) (.k 68)
private noncomputable def Bfr177:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def Bfr178:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 4))
private noncomputable def Bfr179:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 8)) (.v 2))
private noncomputable def Bfr180:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def Bfr181:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5)))
private noncomputable def Bfr182:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 18 (.v 7))) (.mul 10 (.v 3))) (.v 6)
private noncomputable def Bfr183:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 21))
private noncomputable def Bfr184:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def Bfr185:FQ.R:=.le (.v 7) (.k 49)
private noncomputable def Bfr186:FQ.R:=.le (.v 6) (.k 204)
private noncomputable def Bfr187:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr188:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr189:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def Bfr190:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def Bfr191:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def Bfr192:FQ.R:=.le (.v 1) (.k 69)
private noncomputable def Bfr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def Bfr194:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def Bfr195:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def Bfr196:FQ.R:=.le (.v 10) (.k 49)
private noncomputable def Bfr197:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr198:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def Bfr199:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def Bfr200:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr201:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr202:FQ.R:=.le (.add (.k 49) (.k 1)) (.v 1)
private noncomputable def Bfr203:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 12))
private noncomputable def Bfr204:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 6)) (.v 3)) (.v 5)
private noncomputable def Bfr205:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 2))
private noncomputable def Bfr206:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 7 (.k 64))
private noncomputable def Bfr208:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 1)
private noncomputable def Bfr209:FQ.R:=.le (.v 5) (.k 155)
private noncomputable def Bfr210:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr211:FQ.R:=.le (.add (.k 155) (.k 1)) (.v 9)
private noncomputable def Bfr212:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr213:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def Bfr214:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 8)))
private noncomputable def Bfr215:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr216:FQ.R:=.le (.v 2) (.k 69)
private noncomputable def Bfr217:FQ.R:=.le (.sub (.v 6) (.v 8)) (.mul 2 (.k 1))
private noncomputable def Bfr218:FQ.R:=.le (.sub (.v 4) (.v 6)) (.v 4)
private noncomputable def Bfr219:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr220:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr221:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def Bfr222:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr223:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def Bfr224:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr225:FQ.R:=.le (.v 9) (.k 176)
private noncomputable def Bfr226:FQ.R:=.le (.add (.k 176) (.k 1)) (.v 9)
private noncomputable def Bfr227:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr228:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def Bfr229:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr230:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 11))
private noncomputable def Bfr231:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def Bfr232:FQ.R:=.le (.v 1) (.k 49)
private noncomputable def Bfr233:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def Bfr234:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 4)) (.v 6)
private noncomputable def Bfr235:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def Bfr236:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr237:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def Bfr238:FQ.R:=.le (.v 6) (.k 138)
private noncomputable def Bfr239:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr240:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def Bfr241:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 2)
private noncomputable def Bfr242:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr243:FQ.R:=.le (.add (.k 49) (.k 1)) (.v 10)
private noncomputable def Bfr244:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def Bfr245:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def Bfr246:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 7 (.k 64))
private noncomputable def Bfr247:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def Bfr248:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 0)
private noncomputable def Bfr249:FQ.R:=.le (.v 1) (.k 44)
private noncomputable def Bfr250:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def Bfr251:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def Bfr252:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def Bfr253:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)))) (.mul 2 (.v 9))
private noncomputable def Bfr254:FQ.R:=.le (.v 9) (.k 514)
private noncomputable def Bfr255:FQ.R:=.le (.add (.k 514) (.k 1)) (.v 9)
private noncomputable def Bfr256:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr257:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr258:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 15)))
private noncomputable def Bfr259:FQ.R:=.le (.sub (.v 13) (.v 15)) (.mul 2 (.k 0))
private noncomputable def Bfr260:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def Bfr261:FQ.R:=.le (.v 9) (.k 504)
private noncomputable def Bfr262:FQ.R:=.le (.add (.k 504) (.k 1)) (.v 9)
private noncomputable def Bfr263:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr264:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr265:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 7 (.k 64))
private noncomputable def Bfr266:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr267:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def Bfr268:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 2)
private noncomputable def Bfr269:FQ.R:=.le (.v 6) (.k 514)
private noncomputable def Bfr270:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr271:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr272:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 13)
private noncomputable def Bfr273:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr274:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr275:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def Bfr276:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def Bfr277:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr278:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr279:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr280:FQ.R:=.eq (.v 14) (.mul 2 (.k 64))
private noncomputable def Bfr281:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def Bfr282:FQ.R:=.eq (.v 14) (.mul 3 (.k 64))
private noncomputable def Bfr283:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def Bfr284:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def Bfr285:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def Bfr286:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr287:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def Bfr288:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17947153 (.sub (.v 0) (.v 1))) (.mul 17715423 (.v 1))) (.mul (-16639665) (.v 2))) (.mul 3726858 (.v 3))) (.mul 10021839 (.sub (.v 4) (.v 5)))) (.mul (-13748097) (.v 6))) (.mul (-4268827) (.sub (.v 7) (.v 5)))) (.mul 1024605 (.v 8))) (.mul 250130 (.v 9))) (.mul 1592923 (.v 10))) (.mul 193186 (.v 11))) (.mul 351274 (.v 12))) (.k 0)
private noncomputable def Bfr289:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr290:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def Bfr291:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def Bfr292:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17947153 (.sub (.v 0) (.v 1))) (.mul 17715423 (.v 1))) (.mul (-16639665) (.v 2))) (.mul 3726858 (.v 3))) (.mul 10021839 (.sub (.v 4) (.v 5)))) (.mul (-13748097) (.v 6))) (.mul (-4268827) (.sub (.v 7) (.v 5)))) (.mul 1024605 (.v 8))) (.mul 50 (.v 6))) (.mul 250130 (.v 9))) (.mul 1592923 (.v 10))) (.mul (-3740979) (.v 13))) (.mul 193186 (.v 11))) (.mul 351274 (.v 12))) (.k 0)
private noncomputable def Bfr293:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17947153 (.sub (.v 0) (.v 1))) (.mul 17715423 (.v 1))) (.mul (-16639665) (.v 2))) (.mul 3726858 (.v 3))) (.mul 10021839 (.sub (.v 4) (.v 5)))) (.mul (-13748097) (.v 6))) (.mul (-4268827) (.sub (.v 7) (.v 5)))) (.mul 1024605 (.v 8))) (.mul 50 (.v 6))) (.mul 250130 (.v 9))) (.mul 1592923 (.v 10))) (.mul (-3740979) (.v 14))) (.mul 193186 (.v 11))) (.mul 351274 (.v 12))) (.k 0)
private noncomputable def Bfr294:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr295:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr296:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def Bfr297:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def Bfr298:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr299:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr300:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr301:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 28))
private noncomputable def Bfr302:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr303:FQ.R:=.le (.v 4) (.k 51)
private noncomputable def Bfr304:FQ.R:=.le (.add (.k 51) (.k 1)) (.v 4)
private noncomputable def Bfr305:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def Bfr306:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 12))
private noncomputable def Bfr307:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def Bfr308:FQ.R:=.le (.v 7) (.k 167)
private noncomputable def Bfr309:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def Bfr310:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def Bfr311:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def Bfr312:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 12))
private noncomputable def Bfr313:FQ.R:=.le (.v 9) (.k 167)
private noncomputable def Bfr314:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr315:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def Bfr316:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def Bfr317:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr318:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def Bfr319:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def Bfr320:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def Bfr321:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def Bfr322:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 1)
private noncomputable def Bfr323:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr324:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def Bfr325:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def Bfr326:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr327:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def Bfr328:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def Bfr329:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr330:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def Bfr331:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def Bfr332:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def Bfr333:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def Bfr334:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def Bfr335:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 9)))
private noncomputable def Bfr336:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr337:FQ.R:=.eq (.v 8) (.mul 3 (.k 64))
private noncomputable def Bfr338:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 64))
private noncomputable def Bfr339:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr340:FQ.R:=.le (.sub (.v 7) (.v 9)) (.mul 2 (.k 0))
private noncomputable def Bfr341:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr342:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 6)
private noncomputable def Bfr343:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 7)))
private noncomputable def Bfr344:FQ.R:=.le (.sub (.v 5) (.v 7)) (.mul 2 (.k 0))
private noncomputable def Bfr345:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr346:FQ.R:=.le (.sub (.v 6) (.v 8)) (.v 6)
private noncomputable def Bfr347:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def Bfr348:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 64))
private noncomputable def Bfr349:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 8))
private noncomputable def Bfr350:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def Bfr351:FQ.R:=.le (.sub (.v 13) (.v 15)) (.v 13)
private noncomputable def Bfr352:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 13) (.v 15))
private noncomputable def Bfr353:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def Bfr354:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def Bfr355:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
private noncomputable def Bfr356:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr58,Bfr59],[1,1]⟩,⟨[Bfr59,Bfr58],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr58,Bfr202,Bfr203],[2,1,1]⟩,⟨[Bfr231,Bfr232,Bfr233],[2,1,1]⟩,⟨[Bfr298,Bfr59,Bfr299],[1,1,1]⟩,⟨[Bfr310,Bfr311,Bfr299],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr244,Bfr245,Bfr246,Bfr247,Bfr248,Bfr249],[8,(-4),1,4,4,8]⟩,⟨[Bfr177,Bfr244,Bfr315,Bfr316,Bfr317,Bfr318],[2,2,(-1),1,1,4]⟩,⟨[Bfr245,Bfr319,Bfr320,Bfr321,Bfr295,Bfr322],[4,8,1,4,4,8]⟩]
private theorem Bfrk2:FQ.allOk 5 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr77,Bfr48,Bfr24,Bfr158,Bfr159,Bfr160,Bfr161],[3,2,3,4,1,1,6]⟩,⟨[Bfr212,Bfr77,Bfr48,Bfr158,Bfr160,Bfr191,Bfr213],[5,3,3,4,1,6,3]⟩,⟨[Bfr239,Bfr240,Bfr190,Bfr192,Bfr241,Bfr242,Bfr58],[4,16,5,20,4,8,20]⟩,⟨[Bfr212,Bfr2,Bfr256,Bfr274,Bfr53,Bfr257],[2,1,1,1,(-3),1]⟩,⟨[Bfr212,Bfr77,Bfr48,Bfr24,Bfr158,Bfr160,Bfr305],[5,3,3,3,4,1,6]⟩,⟨[Bfr212,Bfr77,Bfr48,Bfr158,Bfr160,Bfr213,Bfr191],[5,3,3,4,1,3,6]⟩,⟨[Bfr212,Bfr77,Bfr48,Bfr24,Bfr160,Bfr327,Bfr328],[5,3,3,3,1,(-4),6]⟩,⟨[Bfr212,Bfr77,Bfr48,Bfr160,Bfr327,Bfr213,Bfr355],[5,3,3,1,(-4),3,6]⟩]
private theorem Bfrk3:FQ.allOk 6 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr16,Bfr77,Bfr128,Bfr129,Bfr130,Bfr131,Bfr132,Bfr133],[28,4,4,12,(-1),4,12,12]⟩,⟨[Bfr187,Bfr188,Bfr189,Bfr190,Bfr191,Bfr184,Bfr58,Bfr192],[4,12,8,3,4,4,12,12]⟩,⟨[Bfr77,Bfr218,Bfr158,Bfr159,Bfr160,Bfr219,Bfr220,Bfr221],[3,3,4,3,1,2,3,8]⟩,⟨[Bfr77,Bfr171,Bfr227,Bfr189,Bfr175,Bfr216,Bfr228,Bfr229],[20,20,4,16,5,20,4,12]⟩,⟨[Bfr77,Bfr48,Bfr171,Bfr227,Bfr189,Bfr175,Bfr228,Bfr176],[20,12,8,4,16,5,4,20]⟩,⟨[Bfr77,Bfr48,Bfr6,Bfr250,Bfr187,Bfr188,Bfr251,Bfr161],[3,3,5,6,1,(-1),1,9]⟩,⟨[Bfr212,Bfr48,Bfr250,Bfr188,Bfr256,Bfr191,Bfr53,Bfr257],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[Bfr77,Bfr48,Bfr171,Bfr227,Bfr189,Bfr175,Bfr215,Bfr176],[20,8,12,4,16,5,4,20]⟩,⟨[Bfr177,Bfr187,Bfr188,Bfr189,Bfr190,Bfr58,Bfr192],[4,4,12,8,3,12,12]⟩,⟨[Bfr212,Bfr48,Bfr188,Bfr256,Bfr354,Bfr53,Bfr257,Bfr355],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem Bfrk4:FQ.allOk 7 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr24,Bfr48,Bfr49,Bfr50,Bfr51,Bfr52,Bfr53,Bfr54,Bfr55],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Bfr16,Bfr28,Bfr15,Bfr77,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr16,Bfr28,Bfr15,Bfr77,Bfr116,Bfr117,Bfr118,Bfr119,Bfr121],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr16,Bfr28,Bfr15,Bfr77,Bfr116,Bfr117,Bfr119,Bfr140,Bfr141],[56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[Bfr16,Bfr28,Bfr15,Bfr77,Bfr116,Bfr117,Bfr119,Bfr150,Bfr151],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr77,Bfr48,Bfr171,Bfr172,Bfr173,Bfr174,Bfr175,Bfr176],[12,8,4,4,12,8,3,12]⟩,⟨[Bfr204,Bfr205,Bfr206,Bfr174,Bfr207,Bfr191,Bfr208,Bfr209,Bfr58],[3,3,1,10,1,5,28,3,98]⟩,⟨[Bfr263,Bfr172,Bfr173,Bfr174,Bfr175,Bfr264,Bfr197,Bfr216],[14,4,12,8,3,6,6,12]⟩,⟨[Bfr177,Bfr204,Bfr205,Bfr206,Bfr174,Bfr190,Bfr208,Bfr209,Bfr58],[20,4,4,8,40,7,4,4,164]⟩,⟨[Bfr77,Bfr343,Bfr159,Bfr187,Bfr188,Bfr344,Bfr345],[3,1,3,1,2,1,2]⟩]
private theorem Bfrk5:FQ.allOk 8 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr77,Bfr214,Bfr171,Bfr172,Bfr173,Bfr174,Bfr175,Bfr215,Bfr216,Bfr217],[3,1,3,1,4,4,1,2,4,1]⟩,⟨[Bfr77,Bfr48,Bfr234,Bfr171,Bfr235,Bfr236,Bfr237,Bfr175,Bfr228,Bfr238],[210,183,5,27,5,11,54,10,1,5]⟩,⟨[Bfr263,Bfr235,Bfr237,Bfr265,Bfr266,Bfr267,Bfr197,Bfr268,Bfr269,Bfr270],[336,76,152,23,8,8,168,412,16,164]⟩,⟨[Bfr77,Bfr48,Bfr234,Bfr171,Bfr235,Bfr236,Bfr237,Bfr175,Bfr215,Bfr238],[210,182,5,28,5,11,54,10,1,5]⟩,⟨[Bfr16,Bfr77,Bfr116,Bfr346,Bfr119,Bfr347,Bfr348,Bfr349,Bfr350,Bfr58],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩]
private theorem Bfrk6:FQ.allOk 9 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr177,Bfr178,Bfr179,Bfr180,Bfr181,Bfr182,Bfr183,Bfr184,Bfr185,Bfr58,Bfr186],[30,55,180,140,30,3,70,40,54,165,3]⟩,⟨[Bfr16,Bfr77,Bfr128,Bfr335,Bfr336,Bfr337,Bfr338,Bfr339,Bfr340,Bfr341,Bfr342],[5,2,2,13,13,26,1,9,13,3,19]⟩]
private theorem Bfrk7:FQ.allOk 10 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr77,Bfr48,Bfr24,Bfr162,Bfr163,Bfr164,Bfr165,Bfr166,Bfr167,Bfr168,Bfr169,Bfr170],[165,125,30,40,55,180,140,30,3,30,54,3]⟩,⟨[Bfr77,Bfr162,Bfr163,Bfr164,Bfr165,Bfr166,Bfr167,Bfr306,Bfr229,Bfr307,Bfr308,Bfr309],[315,315,105,480,540,80,8,144,208,170,8,125]⟩]
private theorem Bfrk8:FQ.allOk 11 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13],[1,1423834,4042721,422562,249455,1593169,85967,5413685,86567,8210690,600,(-3774533),196361,352124]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr4,Bfr18,Bfr65,Bfr19,Bfr66,Bfr10,Bfr67,Bfr68],[4,5695336,785444,35635120,35033264,1690248,997820,6372676,9258056,19208648,23584704,22003408,5710921,1408496]⟩,⟨[Bfr288,Bfr1,Bfr2,Bfr3,Bfr70,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr11,Bfr12,Bfr13],[2,2049210,8582347,462860,600,500260,3185846,649495,10857729,648895,15989570,(-7452516),386372,702548]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr4,Bfr18,Bfr65,Bfr19,Bfr66,Bfr10,Bfr67,Bfr68],[4,4098420,772744,31861880,38997412,926920,1000520,6371692,10268664,23130508,21714076,23012048,5806551,1405096]⟩]
private theorem Bfrk9:FQ.allOk 13 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr16,Bfr3,Bfr4,Bfr17,Bfr18,Bfr19,Bfr9,Bfr20,Bfr21,Bfr22,Bfr23],[4,5695336,785444,534262984,654586792,1690248,997820,9258056,6372676,435245248,142859800,11001704,(-25778541),1408496,11001704]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr16,Bfr24,Bfr25,Bfr3,Bfr26,Bfr19,Bfr8,Bfr9,Bfr21,Bfr22,Bfr27],[36,51258024,7068996,267380960,781223906,28044098,21725732,15212232,5794042,99871870,83083646,556293624,(-77427661),12676464,3186338]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr16,Bfr28,Bfr25,Bfr3,Bfr29,Bfr8,Bfr9,Bfr21,Bfr22,Bfr30,Bfr27],[108,153774072,21206988,459190640,2502200446,438672618,5384552,45636696,129321148,55269216,1807937880,(-255459151),38029392,5794042,9559014]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr32,Bfr19,Bfr8,Bfr21,Bfr22,Bfr30,Bfr33],[12,17086008,2356332,99251492,5070744,143430180,19118028,9657364,3516340,123466580,36075624,(-60902969),4225488,997820,158397480]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr2,Bfr16,Bfr24,Bfr3,Bfr31,Bfr18,Bfr9,Bfr21,Bfr22,Bfr34,Bfr35],[4,5695336,785444,10428142,1906504,49198464,2047008,1690248,4989100,11001704,62777360,(-8764233),1408496,4629028,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr21,Bfr22,Bfr37],[4,5695336,785444,7481250,205764,1690248,14967300,6372676,10324468,11678940,10324468,22864560,(-8764233),1408496,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr16,Bfr25,Bfr3,Bfr38,Bfr18,Bfr7,Bfr9,Bfr21,Bfr22,Bfr34,Bfr39,Bfr40],[4,5695336,785444,29251664,4800,1690248,2632654,10050852,1901704,47814860,(-8764233),1408496,3678176,7481250,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr3,Bfr31,Bfr18,Bfr19,Bfr21,Bfr22,Bfr34,Bfr41,Bfr42,Bfr43,Bfr44,Bfr45],[116,165164744,22777876,49017192,2103155676,319049416,1426983492,(-436450417),40846384,134241812,32697156,36457532,497980132,1009389320,512616804]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr31,Bfr18,Bfr9,Bfr21,Bfr22,Bfr34,Bfr41,Bfr43,Bfr46],[4,5695336,785444,49441058,883000,1690248,45925404,11001704,2908160,(-8764233),1408496,4629028,498910,60561736,6012604]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr3,Bfr31,Bfr5,Bfr38,Bfr6,Bfr7,Bfr21,Bfr22,Bfr30,Bfr41,Bfr43,Bfr47],[236,336024824,46341196,99724632,334399300,375987884,976131936,851686704,2149887776,(-442258047),83101264,14966340,6986180,3916305304,2416532440]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr2,Bfr16,Bfr3,Bfr31,Bfr5,Bfr6,Bfr8,Bfr9,Bfr21,Bfr22,Bfr41,Bfr56],[4,5695336,785444,37826040,43309160,1690248,2560,6372676,22002128,22002768,32840840,(-3775453),1408496,32,997756]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr19,Bfr8,Bfr9,Bfr21,Bfr22,Bfr57],[4,5695336,785444,10882730,18461424,1690248,34923700,6372676,2047008,16554920,12025208,12886360,(-8764233),1408496,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr2,Bfr3,Bfr31,Bfr18,Bfr32,Bfr60,Bfr19,Bfr8,Bfr61,Bfr62,Bfr34,Bfr33],[12,17086008,2356332,57343052,5070744,158397480,18620088,28461840,997820,158390280,6141024,(-60902969),4225488,23449740,158397480]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr2,Bfr16,Bfr24,Bfr3,Bfr31,Bfr18,Bfr9,Bfr61,Bfr62,Bfr34,Bfr35],[4,5695336,785444,10428142,1906504,49198464,2047008,1690248,4989100,11001704,62777360,(-8764233),1408496,4629028,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr36,Bfr2,Bfr16,Bfr3,Bfr31,Bfr5,Bfr6,Bfr8,Bfr9,Bfr61,Bfr62,Bfr37],[4,5695336,785444,7481250,11884704,23357880,1690248,14967300,6372676,22003408,22003408,22864560,(-8764233),1408496,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr16,Bfr25,Bfr3,Bfr38,Bfr18,Bfr7,Bfr9,Bfr61,Bfr62,Bfr34,Bfr39,Bfr40],[4,5695336,785444,29251664,4800,1690248,2632654,10050852,1901704,47814860,(-8764233),1408496,3678176,7481250,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr19,Bfr8,Bfr9,Bfr61,Bfr62,Bfr41],[4,5695336,785444,904530,43406924,1690248,39912800,6372676,2047008,36511320,12025208,2908160,(-8764233),1408496,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr19,Bfr8,Bfr9,Bfr61,Bfr62,Bfr57],[4,5695336,785444,10882730,18461424,1690248,34923700,6372676,2047008,16554920,12025208,12886360,(-8764233),1408496,498910]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr16,Bfr28,Bfr24,Bfr3,Bfr26,Bfr29,Bfr8,Bfr9,Bfr61,Bfr62,Bfr27],[36,51258024,7068996,134920492,737772442,99871870,60632696,15212232,5794042,21725732,50495048,556293624,(-77427661),12676464,3186338]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr15,Bfr16,Bfr3,Bfr26,Bfr17,Bfr60,Bfr19,Bfr8,Bfr9,Bfr20,Bfr63,Bfr64],[24,34172016,4712664,178363067,446686238,10141488,1207413,83107512,1593169,167481950,34015482,304720830,1207413,40997314,8450976]⟩,⟨[Bfr69,Bfr14,Bfr2,Bfr28,Bfr3,Bfr70,Bfr4,Bfr5,Bfr6,Bfr65,Bfr71,Bfr72,Bfr73,Bfr74,Bfr75],[1,196361,19710392,12748134,212493,210069,249455,1593169,2079631,7580483,1423834,9087529,3006104,352124,5710921]⟩,⟨[Bfr69,Bfr2,Bfr28,Bfr77,Bfr70,Bfr4,Bfr18,Bfr32,Bfr71,Bfr72,Bfr73,Bfr21,Bfr64,Bfr12,Bfr75],[12,59690792,3915712,27772016,32842760,2993460,19118028,27774168,17086008,169694212,36073248,5095981,4225488,2356332,98852984]⟩,⟨[Bfr69,Bfr14,Bfr2,Bfr28,Bfr77,Bfr70,Bfr4,Bfr18,Bfr32,Bfr71,Bfr73,Bfr82,Bfr21,Bfr64,Bfr83],[12,2356332,158543776,3915712,27772016,32842760,2993460,19118028,27774168,17086008,36073248,98852984,5095981,4225488,70841228]⟩,⟨[Bfr69,Bfr14,Bfr2,Bfr77,Bfr4,Bfr18,Bfr32,Bfr71,Bfr72,Bfr73,Bfr84,Bfr82,Bfr85,Bfr86,Bfr87],[2,392722,31897756,3260221,498910,3186338,4629028,2847668,8417356,12138620,4105345,13085982,2021067,1947638,704248]⟩,⟨[Bfr69,Bfr1,Bfr15,Bfr2,Bfr106,Bfr3,Bfr4,Bfr5,Bfr65,Bfr107,Bfr92,Bfr108,Bfr109,Bfr110,Bfr104],[18,25629012,54109872,145379127,4657755,7606116,4490190,28677042,49321374,24846981,23508172,102334282,67646646,3534498,6338232]⟩,⟨[Bfr69,Bfr1,Bfr14,Bfr16,Bfr77,Bfr70,Bfr4,Bfr5,Bfr109,Bfr125,Bfr126,Bfr131,Bfr133,Bfr132,Bfr134],[4,5695336,785444,30103320,22430096,24120344,997820,6372676,15032588,(-1594529),1408496,46123752,22003408,39518272,12024416]⟩,⟨[Bfr69,Bfr1,Bfr14,Bfr15,Bfr2,Bfr3,Bfr4,Bfr5,Bfr109,Bfr125,Bfr126,Bfr131,Bfr43,Bfr133,Bfr135],[4,5695336,785444,12024416,70670784,1690248,997820,6372676,15032588,4435557,1408496,22003408,66378056,22003408,32842760]⟩,⟨[Bfr69,Bfr1,Bfr16,Bfr77,Bfr70,Bfr4,Bfr5,Bfr73,Bfr109,Bfr143,Bfr93,Bfr144,Bfr147,Bfr133,Bfr148],[2,2847668,116810954,25752090,26597214,498910,3186338,43611126,7516294,(-4431525),392722,704248,37598918,11001704,63370262]⟩,⟨[Bfr69,Bfr1,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr73,Bfr109,Bfr143,Bfr93,Bfr144,Bfr147,Bfr133,Bfr149],[20,28476680,467243816,23898992,32350232,4989100,31863380,202489352,75162940,14090227,3927220,7042480,142367272,110017040,67163104]⟩,⟨[Bfr69,Bfr1,Bfr14,Bfr73,Bfr109,Bfr193,Bfr62,Bfr43,Bfr195,Bfr133,Bfr210,Bfr199,Bfr211,Bfr197,Bfr200],[4,5695336,785444,12024416,15032588,4435557,1408496,54353640,22003408,9258056,6372676,32842760,997820,1690248,84385448]⟩,⟨[Bfr69,Bfr1,Bfr14,Bfr3,Bfr109,Bfr193,Bfr62,Bfr43,Bfr194,Bfr195,Bfr133,Bfr210,Bfr199,Bfr211,Bfr201],[4,5695336,785444,72361032,15032588,4435557,1408496,66378056,12024416,34027824,9258056,6372676,32842760,997820,70670784]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr15,Bfr16,Bfr3,Bfr4,Bfr17,Bfr18,Bfr19,Bfr20,Bfr289,Bfr21,Bfr22,Bfr23],[2,2049210,386372,206196858,194660710,463460,500260,5134332,3185846,227940040,5753012,73521490,(-13369453),702548,5753012]⟩]
private theorem Bfrk10:FQ.allOk 14 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr288,Bfr1,Bfr14,Bfr16,Bfr24,Bfr3,Bfr26,Bfr19,Bfr8,Bfr9,Bfr20,Bfr289,Bfr21,Bfr22,Bfr27],[18,18442890,3477348,127944431,37993659,4171140,2909417,45725027,43812493,147054194,10874032,105608456,(-38518925),6322932,1592923]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr16,Bfr3,Bfr6,Bfr19,Bfr8,Bfr9,Bfr20,Bfr289,Bfr21,Bfr22,Bfr30,Bfr27],[54,55328670,10432044,302369617,12513420,88309938,207001089,175592448,321362771,67535100,436625179,(-127194443),18968796,2909417,4778769]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr32,Bfr19,Bfr8,Bfr21,Bfr22,Bfr30,Bfr33],[12,12295260,2318232,99519116,2780760,140971620,19115076,9685816,680872,120954020,39020544,(-60180629),4215288,1000520,155979420]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr15,Bfr2,Bfr16,Bfr24,Bfr3,Bfr31,Bfr18,Bfr9,Bfr21,Bfr22,Bfr34,Bfr35],[2,2049210,386372,4753626,1430116,23716410,1500824,463460,2501300,5753012,30999170,(-4364729),702548,2567166,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr21,Bfr22,Bfr37],[2,2049210,386372,3750750,577587,463460,7503900,3185846,5650895,5855129,5650895,10988770,(-4364729),702548,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr16,Bfr25,Bfr3,Bfr18,Bfr7,Bfr8,Bfr9,Bfr21,Bfr22,Bfr34,Bfr39,Bfr40],[2,2049210,386372,16356326,2400,463460,3718996,1427716,1320158,23497670,(-4364729),702548,533150,3750750,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr3,Bfr31,Bfr18,Bfr19,Bfr21,Bfr22,Bfr34,Bfr41,Bfr42,Bfr43,Bfr44,Bfr45],[58,59427090,11204788,13440340,1054423453,166837348,715425721,(-217967251),20373892,74447814,16392781,18278022,249674849,519817130,256999027]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr3,Bfr31,Bfr5,Bfr38,Bfr6,Bfr7,Bfr21,Bfr22,Bfr30,Bfr41,Bfr43,Bfr47],[118,120903390,22795948,27344140,167651900,187964914,489402372,398987858,1077843274,(-220001911),41450332,7503420,3502540,1963480470,1183543630]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr2,Bfr16,Bfr3,Bfr31,Bfr5,Bfr6,Bfr8,Bfr9,Bfr21,Bfr22,Bfr41,Bfr56],[2,2049210,386372,19438484,21712898,463460,1280,3185846,11505384,11505704,15990410,(-1863589),702548,16,500228]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr2,Bfr3,Bfr31,Bfr5,Bfr18,Bfr7,Bfr19,Bfr8,Bfr9,Bfr21,Bfr22,Bfr57],[2,2049210,386372,12458162,463460,17509100,2572306,613540,2727904,13755950,3775520,5986170,(-4364729),702548,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr2,Bfr3,Bfr31,Bfr18,Bfr32,Bfr60,Bfr19,Bfr8,Bfr61,Bfr62,Bfr34,Bfr33],[12,12295260,2318232,57497276,2780760,155979420,18669312,25693872,1000520,155972220,9004944,(-60180629),4215288,23566716,155979420]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr15,Bfr2,Bfr16,Bfr24,Bfr3,Bfr31,Bfr18,Bfr9,Bfr61,Bfr62,Bfr34,Bfr35],[2,2049210,386372,4753626,1430116,23716410,1500824,463460,2501300,5753012,30999170,(-4364729),702548,2567166,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr36,Bfr2,Bfr16,Bfr3,Bfr31,Bfr5,Bfr6,Bfr8,Bfr9,Bfr61,Bfr62,Bfr37],[2,2049210,386372,3750750,6432716,11710258,463460,7503900,3185846,11506024,11506024,10988770,(-4364729),702548,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr16,Bfr25,Bfr3,Bfr38,Bfr18,Bfr7,Bfr9,Bfr61,Bfr62,Bfr34,Bfr39,Bfr40],[2,2049210,386372,13716010,2400,463460,1320158,5039154,1427716,23497670,(-4364729),702548,1853308,3750750,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr2,Bfr3,Bfr31,Bfr5,Bfr6,Bfr7,Bfr19,Bfr8,Bfr9,Bfr61,Bfr62,Bfr41],[2,2049210,386372,22463362,463460,20010400,3185846,1274220,226604,18758550,6276820,983570,(-4364729),702548,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr2,Bfr3,Bfr31,Bfr5,Bfr18,Bfr7,Bfr19,Bfr8,Bfr9,Bfr61,Bfr62,Bfr57],[2,2049210,386372,12458162,463460,17509100,2572306,613540,2727904,13755950,3775520,5986170,(-4364729),702548,250130]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr15,Bfr16,Bfr28,Bfr24,Bfr25,Bfr3,Bfr26,Bfr8,Bfr9,Bfr61,Bfr62,Bfr27],[18,18442890,3477348,81631493,382657471,45725027,16245595,10874032,4171140,2909417,43812493,274410714,(-38518925),6322932,1592923]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr16,Bfr3,Bfr26,Bfr17,Bfr60,Bfr19,Bfr8,Bfr9,Bfr20,Bfr289,Bfr63,Bfr64],[24,24590520,4636464,96256168,5561520,1224351,77090952,1592923,161851826,40048206,126829945,1224351,172885385,40739080,8430576]⟩,⟨[Bfr292,Bfr14,Bfr36,Bfr2,Bfr3,Bfr70,Bfr4,Bfr5,Bfr6,Bfr32,Bfr65,Bfr71,Bfr72,Bfr74,Bfr75],[1,193186,13748047,3966726,178191,53539,250130,1592923,18507565,16425509,7835068,1024605,8896728,351274,5806551]⟩,⟨[Bfr292,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr6,Bfr32,Bfr71,Bfr72,Bfr21,Bfr64,Bfr12,Bfr75],[3,41244141,4599683,7300495,7995685,750390,4778769,677219,17936255,3073815,42360320,1202699,1053822,579558,25254721]⟩,⟨[Bfr292,Bfr14,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr18,Bfr32,Bfr71,Bfr73,Bfr82,Bfr21,Bfr64,Bfr83],[3,579558,51478898,40089161,7300495,7995685,750390,4778769,7701498,3073815,10234757,25254721,1202699,1053822,17105599]⟩,⟨[Bfr292,Bfr14,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr6,Bfr32,Bfr71,Bfr82,Bfr85,Bfr86,Bfr87],[3,579558,24138542,29854404,7300495,7995685,750390,4778769,677219,17936255,3073815,8149122,17105599,1958767,1053822]⟩,⟨[Bfr292,Bfr1,Bfr16,Bfr77,Bfr70,Bfr4,Bfr5,Bfr6,Bfr7,Bfr294,Bfr109,Bfr110,Bfr104,Bfr295,Bfr58],[1,1024605,15340475,7763305,7995035,250130,1592923,7995035,13748047,(-3726208),3740979,193186,351274,15989420,19785999]⟩,⟨[Bfr292,Bfr1,Bfr36,Bfr77,Bfr70,Bfr4,Bfr5,Bfr38,Bfr294,Bfr109,Bfr110,Bfr104,Bfr43,Bfr133,Bfr200],[3,3073815,15989420,7300495,7995685,750390,4778769,25254721,4810796,11222937,579558,1053822,17936255,17259036,29854404]⟩,⟨[Bfr292,Bfr1,Bfr36,Bfr3,Bfr4,Bfr65,Bfr294,Bfr109,Bfr110,Bfr104,Bfr43,Bfr295,Bfr296,Bfr136,Bfr297],[1,1024605,13748047,231730,250130,11962411,4268827,3740979,193186,351274,16639665,3966726,6209399,1592923,5753012]⟩,⟨[Bfr292,Bfr1,Bfr36,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr294,Bfr109,Bfr110,Bfr104,Bfr43,Bfr242],[1,1024605,7995035,11962411,231730,250130,1592923,5753012,4268827,3740979,193186,351274,16639665,7995685]⟩,⟨[Bfr292,Bfr1,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr92,Bfr109,Bfr110,Bfr104,Bfr138,Bfr133,Bfr300],[3,3073815,15989420,29854404,4895097,5590287,750390,4778769,2405398,11222937,579558,1053822,17936255,17259036,25254721]⟩,⟨[Bfr292,Bfr1,Bfr14,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr6,Bfr32,Bfr109,Bfr125,Bfr126,Bfr302],[3,3073815,579558,15989420,29854404,7300495,7995685,750390,4778769,677219,17936255,11222937,1202699,1053822,25254721]⟩,⟨[Bfr292,Bfr1,Bfr14,Bfr36,Bfr109,Bfr193,Bfr62,Bfr43,Bfr210,Bfr314,Bfr133,Bfr199,Bfr211,Bfr197,Bfr200],[4,4098420,772744,31980140,14963916,4268827,1405096,66558660,6371692,23012048,10268664,31982740,1000520,926920,71788612]⟩,⟨[Bfr292,Bfr1,Bfr14,Bfr36,Bfr3,Bfr109,Bfr193,Bfr62,Bfr43,Bfr210,Bfr314,Bfr133,Bfr199,Bfr211,Bfr201],[4,4098420,772744,31980140,71788612,14963916,4268827,1405096,66558660,6371692,23012048,10268664,31982740,1000520,70861692]⟩,⟨[Bfr292,Bfr2,Bfr16,Bfr3,Bfr4,Bfr5,Bfr278,Bfr330,Bfr331,Bfr144,Bfr285,Bfr93,Bfr133,Bfr329,Bfr332],[2,19439476,30686150,463460,500260,3185846,15991370,6115818,683070,702548,(-1863429),386372,11506024,27496094,31981440]⟩,⟨[Bfr292,Bfr36,Bfr77,Bfr70,Bfr4,Bfr5,Bfr330,Bfr331,Bfr144,Bfr285,Bfr93,Bfr133,Bfr329,Bfr43,Bfr200],[3,15989420,7300495,7995685,750390,4778769,9173727,1024605,1053822,1202699,579558,17259036,25254721,17936255,29854404]⟩]
private theorem Bfrk11:FQ.allOk 14 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr292,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr32,Bfr330,Bfr331,Bfr144,Bfr285,Bfr93,Bfr296,Bfr136,Bfr356],[3,15989420,29854404,7300495,7995685,750390,17936255,9173727,1024605,1053822,1202699,579558,677219,4778769,25254721]⟩]
private theorem Bfrk12:FQ.allOk 14 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr76,Bfr14,Bfr15,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr78,Bfr79,Bfr80,Bfr74,Bfr81],[60,11781660,180366240,296215128,166613336,186541912,237713064,263066784,14967300,95590140,110017040,85430040,453059124,11524077,21127440,296558952]⟩,⟨[Bfr76,Bfr15,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr78,Bfr79,Bfr21,Bfr64,Bfr12,Bfr81],[60,180366240,296215128,166613336,186541912,237713064,263066784,14967300,95590140,110017040,85430040,453059124,74906397,21127440,11781660,296558952]⟩,⟨[Bfr76,Bfr14,Bfr2,Bfr28,Bfr3,Bfr26,Bfr18,Bfr32,Bfr29,Bfr78,Bfr73,Bfr88,Bfr85,Bfr89,Bfr90,Bfr22],[4,785444,98854004,37418528,1690248,997820,6372676,6264596,997820,5695336,21697112,9337252,8674876,44816600,5770773,1408496]⟩,⟨[Bfr76,Bfr14,Bfr2,Bfr28,Bfr3,Bfr26,Bfr18,Bfr32,Bfr29,Bfr78,Bfr73,Bfr88,Bfr85,Bfr89,Bfr91,Bfr64],[4,785444,98854004,37418528,1690248,997820,6372676,6264596,997820,5695336,21697112,9337252,8674876,44816600,5770773,1408496]⟩,⟨[Bfr69,Bfr1,Bfr2,Bfr28,Bfr77,Bfr70,Bfr4,Bfr18,Bfr32,Bfr72,Bfr73,Bfr92,Bfr93,Bfr97,Bfr95,Bfr98],[6,8543004,29845396,1957856,8790027,11325399,1496730,9559014,13887084,76304102,18036624,5095981,1178166,24713246,2112744,24713246]⟩,⟨[Bfr69,Bfr1,Bfr2,Bfr28,Bfr77,Bfr70,Bfr4,Bfr18,Bfr32,Bfr72,Bfr73,Bfr92,Bfr101,Bfr12,Bfr100,Bfr98],[6,8543004,29845396,1957856,8790027,11325399,1496730,9559014,13887084,76304102,18036624,5095981,24713246,1178166,2112744,24713246]⟩,⟨[Bfr69,Bfr1,Bfr2,Bfr28,Bfr77,Bfr70,Bfr4,Bfr18,Bfr32,Bfr72,Bfr73,Bfr92,Bfr105,Bfr103,Bfr104,Bfr98],[6,8543004,29845396,1957856,8790027,11325399,1496730,9559014,13887084,76304102,18036624,5095981,24713246,1178166,2112744,24713246]⟩,⟨[Bfr69,Bfr15,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr18,Bfr65,Bfr71,Bfr92,Bfr108,Bfr114,Bfr83,Bfr115,Bfr98],[6,18036624,44244612,63570,2598942,1496730,1782915,7776099,17452914,8543004,8004800,28576058,1178166,16059714,2112744,7516398]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr79,Bfr73,Bfr122,Bfr123,Bfr61,Bfr124],[12,17086008,2356332,196484280,53194428,79314704,84385448,2993460,19118028,22003408,105297908,36073248,79430228,(-75197836),30867325,4225488]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr79,Bfr73,Bfr123,Bfr125,Bfr126,Bfr127],[12,17086008,2356332,196484280,132624656,79314704,84385448,2993460,19118028,22003408,264158364,36073248,(-154628064),30867325,4225488,158860456]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr15,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr17,Bfr79,Bfr123,Bfr125,Bfr126,Bfr136,Bfr137],[20,28476680,3927220,60122080,98738376,18865432,79237688,87688928,4989100,110017040,122543028,(-98852984),24968799,7042480,31863380,98852984]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr79,Bfr73,Bfr123,Bfr125,Bfr126,Bfr138,Bfr139,Bfr133],[20,28476680,3927220,158860456,79237688,87688928,4989100,31863380,122543028,60122080,(-98852984),24968799,7042480,(-78987512),(-98852984),110017040]⟩,⟨[Bfr76,Bfr1,Bfr16,Bfr25,Bfr77,Bfr4,Bfr5,Bfr29,Bfr79,Bfr142,Bfr123,Bfr143,Bfr93,Bfr144,Bfr145,Bfr146],[12,17086008,39952336,29038328,103470804,2993460,19118028,22003408,165527256,54270774,(-105312510),26067105,2356332,4225488,90344022,41028468]⟩,⟨[Bfr76,Bfr1,Bfr15,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr17,Bfr79,Bfr123,Bfr143,Bfr93,Bfr144,Bfr136,Bfr137],[20,28476680,60122080,98738376,18865432,79237688,87688928,4989100,110017040,122543028,(-98852984),24968799,3927220,7042480,31863380,98852984]⟩,⟨[Bfr76,Bfr1,Bfr2,Bfr16,Bfr77,Bfr4,Bfr18,Bfr29,Bfr79,Bfr142,Bfr123,Bfr152,Bfr12,Bfr153,Bfr154,Bfr155],[12,17086008,1510424,25696560,102715592,2993460,19118028,9258056,81204684,53893168,(-63151224),15621185,2356332,4225488,89966416,83567360]⟩,⟨[Bfr76,Bfr1,Bfr15,Bfr2,Bfr77,Bfr70,Bfr4,Bfr18,Bfr29,Bfr73,Bfr123,Bfr156,Bfr152,Bfr12,Bfr153,Bfr157],[36,51258024,220005424,466373272,92574104,107786336,8980380,57354084,27774168,138482992,(-27774168),79744956,19916971,7068996,12676464,250268672]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr2,Bfr25,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr194,Bfr195,Bfr133,Bfr196,Bfr197,Bfr198],[4,5695336,785444,72361032,4989100,15032588,9424657,1408496,997820,66378056,17013516,19060524,12025208,11588084,1690248,92711960]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr73,Bfr123,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr195,Bfr133,Bfr196,Bfr199,Bfr197,Bfr200],[2,2847668,392722,8506758,2494550,12505394,4088691,704248,498910,24682270,6012604,6012604,5794042,43861430,845124,44687274]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr3,Bfr123,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr194,Bfr195,Bfr133,Bfr196,Bfr199,Bfr201],[2,2847668,392722,36180516,2494550,12505394,4088691,704248,498910,33189028,8506758,14519362,6012604,5794042,43861430,35335392]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr26,Bfr73,Bfr123,Bfr156,Bfr193,Bfr62,Bfr43,Bfr195,Bfr133,Bfr210,Bfr199,Bfr197,Bfr200],[2,2847668,392722,498910,6511118,498910,8514114,2591961,704248,26677910,10003884,4629028,3186338,21909390,845124,27225424]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr3,Bfr26,Bfr123,Bfr156,Bfr193,Bfr62,Bfr43,Bfr194,Bfr195,Bfr133,Bfr210,Bfr199,Bfr201],[2,2847668,392722,20714306,498910,498910,8514114,2591961,704248,33189028,6511118,16515002,4629028,3186338,21909390,19869182]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr2,Bfr25,Bfr26,Bfr156,Bfr193,Bfr62,Bfr43,Bfr194,Bfr195,Bfr133,Bfr210,Bfr197,Bfr198],[4,5695336,785444,41428612,997820,997820,15032588,5433377,1408496,66378056,13022236,31034364,9258056,6372676,1690248,44816600]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr3,Bfr26,Bfr73,Bfr123,Bfr222,Bfr156,Bfr91,Bfr62,Bfr27,Bfr43,Bfr133,Bfr223,Bfr155],[216,307548144,42413976,91273392,34764252,3125141776,130354392,1172734460,5763406376,1128632203,76058784,19118028,459273248,997003752,2656264948,2100209708]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr3,Bfr26,Bfr73,Bfr123,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr224,Bfr133,Bfr225,Bfr198],[2304,3280513536,452415744,973582848,1852711564,16727686900,2872339724,14403450136,4709135625,811293696,203925632,21506073356,6929283560,10634706688,1481892876,50513166724]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr16,Bfr3,Bfr73,Bfr123,Bfr222,Bfr156,Bfr91,Bfr62,Bfr27,Bfr133,Bfr226,Bfr223,Bfr155],[108,153774072,21206988,100623770,45636696,1892831282,47795070,760188490,3542223976,794629271,38029392,9559014,498501876,17382126,2388442160,1258690366]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr15,Bfr2,Bfr3,Bfr26,Bfr123,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr224,Bfr133,Bfr198],[18,25629012,3534498,142262342,228210877,7606116,2897021,10862866,89372378,28107156,6338232,1593169,298701252,77289604,83083646,267283946]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr28,Bfr3,Bfr17,Bfr123,Bfr222,Bfr156,Bfr91,Bfr62,Bfr27,Bfr43,Bfr155,Bfr134,Bfr230],[4,5695336,785444,17052076,1690248,35201376,4989100,17544572,95189076,13753333,1408496,997820,49325980,29569780,52102660,11588084]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr26,Bfr17,Bfr123,Bfr156,Bfr193,Bfr62,Bfr43,Bfr155,Bfr134,Bfr243,Bfr199,Bfr197,Bfr200],[2,2847668,392722,498910,11001704,498910,8514114,2591961,704248,33189028,10003884,6511118,3186338,21909390,845124,20714306]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr3,Bfr26,Bfr17,Bfr123,Bfr156,Bfr193,Bfr62,Bfr43,Bfr155,Bfr134,Bfr243,Bfr199,Bfr201],[2,2847668,392722,20714306,498910,11001704,498910,8514114,2591961,704248,33189028,10003884,6511118,3186338,21909390,19869182]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr2,Bfr3,Bfr26,Bfr17,Bfr123,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr198,Bfr155,Bfr154],[18,25629012,3534498,228210877,7606116,2897021,83083646,10862866,89372378,28107156,6338232,1593169,298701252,267283946,142262342,64972738]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr15,Bfr2,Bfr3,Bfr26,Bfr17,Bfr123,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr198,Bfr157],[18,25629012,3534498,142262342,228210877,7606116,2897021,83083646,10862866,89372378,28107156,6338232,1593169,298701252,267283946,77289604]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr3,Bfr18,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr252,Bfr253,Bfr194,Bfr195,Bfr43,Bfr223],[4,5695336,785444,1690248,11001704,29847382,74727352,9240859,1408496,4629028,24858282,498910,61740980,98624470,41519774,1906504]⟩]
private theorem Bfrk13:FQ.allOk 15 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr76,Bfr1,Bfr14,Bfr36,Bfr25,Bfr3,Bfr18,Bfr156,Bfr193,Bfr62,Bfr34,Bfr253,Bfr194,Bfr43,Bfr254,Bfr198],[28,39867352,5498108,232943792,117784640,11831736,77011928,105228116,31048899,9859472,32403196,11778464,317114704,464646392,16572188,701037880]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr25,Bfr3,Bfr18,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr252,Bfr194,Bfr195,Bfr43,Bfr255],[4,5695336,785444,37828024,1690248,11001704,(-2492632),10047324,3775133,1408496,4629028,35335392,82695200,64377952,31042664,997820]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr3,Bfr18,Bfr73,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr260,Bfr253,Bfr224,Bfr43,Bfr261],[124,176555416,24348764,52397688,341052824,7876464,1817795380,4101600988,640522163,43663376,143499868,1294302340,52349304,929421908,2049843272,73766188]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr15,Bfr2,Bfr3,Bfr18,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr260,Bfr224,Bfr43,Bfr262],[4,5695336,785444,34027824,70670784,1690248,11001704,16421380,47875348,3775133,1408496,4629028,16421380,38424788,66378056,997820]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr2,Bfr3,Bfr5,Bfr73,Bfr123,Bfr156,Bfr91,Bfr62,Bfr253,Bfr224,Bfr138,Bfr139,Bfr133],[4,5695336,785444,169386308,1690248,6372676,119669744,52799160,120630908,8764233,1408496,498910,107645328,(-53291688),47810060,22003408]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr18,Bfr123,Bfr156,Bfr193,Bfr62,Bfr34,Bfr271,Bfr43,Bfr198,Bfr272],[2,2847668,392722,3965992,34836482,845124,5500852,(-3006302),1503690,4216629,704248,2314514,249455,38178128,34394982,511752]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr2,Bfr25,Bfr3,Bfr18,Bfr79,Bfr123,Bfr193,Bfr62,Bfr34,Bfr273,Bfr43,Bfr198,Bfr255],[4,5695336,785444,82695200,7995600,1690248,11001704,12983028,(-14007808),9440561,1408496,4629028,6012208,72390264,52862776,997820]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr15,Bfr2,Bfr3,Bfr18,Bfr73,Bfr275,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr276,Bfr277],[12,17086008,2356332,104526380,12964032,5070744,33005112,199134168,111773276,314211504,226427668,41259999,4225488,13887084,36075624,2993460]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr2,Bfr3,Bfr26,Bfr32,Bfr29,Bfr73,Bfr275,Bfr123,Bfr278,Bfr156,Bfr64,Bfr279,Bfr27],[972,1383966648,190862892,4818480282,410730264,156439134,493306968,1331069972,8259495980,4750968128,13508429176,1511498672,11665904724,342264528,2090546847,86031126]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr15,Bfr2,Bfr16,Bfr3,Bfr18,Bfr123,Bfr278,Bfr156,Bfr64,Bfr279,Bfr34,Bfr260,Bfr253],[4,5695336,785444,96132,25763072,29435912,1690248,11001704,16917384,23953492,48867356,1408496,8764233,4629028,11928284,498910]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr2,Bfr3,Bfr5,Bfr18,Bfr32,Bfr73,Bfr123,Bfr278,Bfr222,Bfr156,Bfr64,Bfr279,Bfr271],[4,5695336,785444,15881004,1690248,561350,5811326,10380756,13974500,(-4989100),13000250,10953242,48867356,1408496,8764233,498910]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr15,Bfr2,Bfr3,Bfr18,Bfr73,Bfr275,Bfr123,Bfr156,Bfr64,Bfr279,Bfr34,Bfr276,Bfr277],[12,17086008,2356332,104526380,12964032,5070744,33005112,199134168,111773276,314211504,226427668,4225488,41259999,13887084,36075624,2993460]⟩,⟨[Bfr76,Bfr14,Bfr15,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr5,Bfr18,Bfr29,Bfr123,Bfr278,Bfr280,Bfr281,Bfr144],[2,392722,6012208,16532184,18430188,2930009,3775133,498910,2525914,660424,3226952,(-3226952),8322933,(-1785278),(-2847668),704248]⟩,⟨[Bfr76,Bfr14,Bfr15,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr123,Bfr282,Bfr283,Bfr144,Bfr284],[60,11781660,180366240,296215128,166613336,186541912,237713064,263066784,14967300,95590140,110017040,(-296558952),(-424582444),28476680,21127440,74906397]⟩,⟨[Bfr76,Bfr15,Bfr2,Bfr3,Bfr4,Bfr5,Bfr18,Bfr29,Bfr275,Bfr123,Bfr278,Bfr282,Bfr283,Bfr144,Bfr285,Bfr93],[84,393294928,729481776,35495208,20954220,150504,133675692,64906728,140782192,357439848,332258112,387700572,39867352,29578416,(-79277793),16494324]⟩,⟨[Bfr76,Bfr14,Bfr15,Bfr2,Bfr3,Bfr26,Bfr18,Bfr29,Bfr73,Bfr275,Bfr123,Bfr278,Bfr282,Bfr283,Bfr144,Bfr286],[12,2356332,48288432,2348040,5070744,2993460,19118028,9258056,23847344,33069068,92942608,41507192,87316036,5695336,4225488,17312319]⟩,⟨[Bfr76,Bfr14,Bfr15,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr5,Bfr18,Bfr29,Bfr78,Bfr123,Bfr278,Bfr287,Bfr144],[2,392722,6012208,16532184,18430188,2930009,3775133,498910,2525914,660424,3226952,1062390,(-3226952),8322933,1785278,704248]⟩,⟨[Bfr288,Bfr1,Bfr14,Bfr36,Bfr3,Bfr31,Bfr290,Bfr18,Bfr291,Bfr9,Bfr21,Bfr22,Bfr34,Bfr41,Bfr43,Bfr46],[2,2049210,386372,25261974,463460,22582408,679704,5753012,679704,983570,(-4364729),702548,2567166,250130,31312190,3251712]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr78,Bfr79,Bfr80,Bfr74,Bfr81],[30,5795580,412441410,147015714,80205338,93998206,123514392,130466292,7503900,47787690,57530120,30738150,221565432,5667051,10538220,151528326]⟩,⟨[Bfr293,Bfr36,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr78,Bfr79,Bfr21,Bfr64,Bfr12,Bfr81],[30,412441410,147015714,80205338,93998206,123514392,130466292,7503900,47787690,57530120,30738150,221565432,37281711,10538220,5795580,151528326]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr2,Bfr3,Bfr26,Bfr18,Bfr32,Bfr29,Bfr78,Bfr73,Bfr88,Bfr85,Bfr89,Bfr90,Bfr22],[2,386372,52069116,49068304,463460,500260,3185846,3633552,500260,2049210,29145518,5432748,4072236,21994490,2863949,702548]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr2,Bfr3,Bfr26,Bfr18,Bfr32,Bfr29,Bfr78,Bfr73,Bfr88,Bfr85,Bfr89,Bfr91,Bfr64],[2,386372,52069116,49068304,463460,500260,3185846,3633552,500260,2049210,29145518,5432748,4072236,21994490,2863949,702548]⟩,⟨[Bfr292,Bfr1,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr6,Bfr32,Bfr72,Bfr92,Bfr93,Bfr97,Bfr95,Bfr98],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,1159116,25254721,2107644,25254721]⟩,⟨[Bfr292,Bfr1,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr6,Bfr32,Bfr72,Bfr92,Bfr101,Bfr12,Bfr100,Bfr98],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,25254721,1159116,2107644,25254721]⟩,⟨[Bfr292,Bfr1,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr6,Bfr32,Bfr72,Bfr92,Bfr105,Bfr103,Bfr104,Bfr98],[6,6147630,82488282,9199366,9790194,11180574,1500780,9557538,1354438,35872510,78573010,4810796,25254721,1159116,2107644,25254721]⟩,⟨[Bfr292,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr18,Bfr7,Bfr71,Bfr92,Bfr108,Bfr114,Bfr83,Bfr115,Bfr98],[12,129758382,54271242,19580388,22361148,3001560,2206095,16908981,35218182,12295260,9621592,35872510,2318232,27259896,4215288,14964096]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr16,Bfr77,Bfr70,Bfr4,Bfr18,Bfr29,Bfr79,Bfr142,Bfr122,Bfr123,Bfr61,Bfr124],[14,14344470,2704604,132328944,33846702,120604970,3561762,3501820,22300922,11980108,91873938,60143714,7053016,(-72123822),18808735,4917836]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr79,Bfr123,Bfr125,Bfr126,Bfr133,Bfr301],[3,3073815,579558,65746760,21869617,29854404,17251963,17947153,750390,4778769,48485871,(-29854404),6178433,1053822,17259036,24502619]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr17,Bfr79,Bfr123,Bfr125,Bfr126,Bfr136,Bfr137],[10,10246050,1931860,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,3512740,15929230,50509442]⟩,⟨[Bfr293,Bfr1,Bfr36,Bfr16,Bfr25,Bfr77,Bfr4,Bfr5,Bfr79,Bfr142,Bfr123,Bfr143,Bfr93,Bfr144,Bfr133,Bfr303],[8,8196840,74090070,10459904,7823132,69934772,2001040,12743384,57507044,35894306,(-43717438),10493437,1545488,2810192,46024096,5516474]⟩,⟨[Bfr293,Bfr1,Bfr36,Bfr2,Bfr77,Bfr4,Bfr5,Bfr29,Bfr79,Bfr142,Bfr123,Bfr143,Bfr93,Bfr144,Bfr133,Bfr304],[3,3073815,28926466,4570759,23940160,750390,4778769,648295,14709003,12317675,(-12965970),3363694,579558,1053822,15314151,3644771]⟩,⟨[Bfr293,Bfr1,Bfr36,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr17,Bfr79,Bfr123,Bfr143,Bfr93,Bfr144,Bfr136,Bfr137],[10,10246050,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,1931860,3512740,15929230,50509442]⟩]
private theorem Bfrk14:FQ.allOk 15 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr293,Bfr1,Bfr36,Bfr2,Bfr16,Bfr25,Bfr77,Bfr4,Bfr5,Bfr79,Bfr142,Bfr123,Bfr152,Bfr12,Bfr153,Bfr133],[10,10246050,93991706,5516474,7558406,7020678,84660228,2501300,15929230,63609094,43488764,(-50509442),12427237,1931860,3512740,57530120]⟩,⟨[Bfr293,Bfr1,Bfr36,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr17,Bfr79,Bfr123,Bfr152,Bfr12,Bfr153,Bfr136,Bfr137],[10,10246050,137480470,49005238,7558406,41171464,43488764,2501300,57530120,63609094,(-50509442),12427237,1931860,3512740,15929230,50509442]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr123,Bfr222,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr312,Bfr133,Bfr313,Bfr199],[200,204921000,38637200,402765900,46346000,929609660,708616920,5441882800,24877445,70254800,185921932,3327933000,3028010176,5347403432,135895932,8281758660]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr275,Bfr123,Bfr156,Bfr91,Bfr62,Bfr27,Bfr43,Bfr312,Bfr133,Bfr314,Bfr197,Bfr58],[2,2049210,386372,3989480,14501890,46006970,41488338,6866029,702548,500260,33279330,5818834,18141092,6503424,463460,7611364]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr123,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr312,Bfr133,Bfr314,Bfr199,Bfr197,Bfr200],[4,4098420,772744,36982740,5002600,24969116,8020777,1405096,1000520,66558660,11637668,36282184,13006848,87011340,926920,71788612]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr123,Bfr156,Bfr193,Bfr62,Bfr27,Bfr43,Bfr312,Bfr133,Bfr314,Bfr199,Bfr201],[4,4098420,772744,36982740,71788612,5002600,24969116,8020777,1405096,1000520,66558660,11637668,36282184,13006848,87011340,70861692]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr28,Bfr3,Bfr17,Bfr73,Bfr123,Bfr222,Bfr156,Bfr91,Bfr62,Bfr27,Bfr43,Bfr224,Bfr230],[2,2049210,386372,462792,463460,18141092,7612032,2501300,8701134,47289094,6866029,702548,500260,25204506,15204558,5818834]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr26,Bfr17,Bfr123,Bfr222,Bfr156,Bfr91,Bfr62,Bfr27,Bfr43,Bfr224,Bfr243,Bfr197,Bfr58],[14,14344470,2704604,2378760,69311568,7994060,39974850,228261226,29032123,4917836,1123060,232955310,104528898,2085842,3244220,22355668]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr26,Bfr17,Bfr123,Bfr156,Bfr193,Bfr62,Bfr43,Bfr224,Bfr243,Bfr199,Bfr197,Bfr200],[4,4098420,772744,32980660,1000520,23012048,1000520,16964956,5019217,1405096,66558660,21011008,6371692,42988460,926920,40772492]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr26,Bfr17,Bfr123,Bfr156,Bfr193,Bfr62,Bfr43,Bfr224,Bfr243,Bfr199,Bfr201],[4,4098420,772744,32980660,40772492,1000520,23012048,1000520,16964956,5019217,1405096,66558660,21011008,6371692,42988460,39845572]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr26,Bfr123,Bfr156,Bfr193,Bfr62,Bfr43,Bfr210,Bfr314,Bfr133,Bfr199,Bfr197,Bfr200],[4,4098420,772744,32980660,1000520,1000520,16964956,5019217,1405096,66558660,6371692,21011008,10268664,42988460,926920,40772492]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr26,Bfr123,Bfr156,Bfr193,Bfr62,Bfr43,Bfr210,Bfr314,Bfr133,Bfr199,Bfr201],[4,4098420,772744,32980660,40772492,1000520,1000520,16964956,5019217,1405096,66558660,6371692,21011008,10268664,42988460,39845572]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr2,Bfr25,Bfr26,Bfr79,Bfr123,Bfr193,Bfr62,Bfr43,Bfr210,Bfr133,Bfr197,Bfr198],[4,4098420,772744,53991668,40772492,10505504,1000520,4046052,(-9504984),7645593,1405096,66558660,6371692,10268664,926920,53493964]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr28,Bfr3,Bfr26,Bfr17,Bfr123,Bfr222,Bfr156,Bfr91,Bfr62,Bfr43,Bfr210,Bfr224],[2,2049210,386372,3593792,1571444,463460,500260,5134332,500260,4298846,25677862,2863949,702548,31707886,3185846,14804350]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr18,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr260,Bfr252,Bfr253,Bfr43,Bfr272],[6,6147630,1159116,23818009,1390380,17259036,24495746,71437366,13094187,2107644,7701498,16105885,37388079,750390,62449911,36502118]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr18,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr252,Bfr253,Bfr43,Bfr198,Bfr254],[82,84017610,15841252,901975942,19001860,235873492,404896426,1116553130,41883642,28804468,105253806,112681956,29221447,1251770574,1306925668,37932234]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr2,Bfr25,Bfr3,Bfr18,Bfr79,Bfr123,Bfr193,Bfr62,Bfr34,Bfr43,Bfr198,Bfr255],[4,4098420,772744,54992188,70861692,11506024,926920,11506024,8048132,(-11506024),7145333,1405096,5134332,66558660,43488764,1000520]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr5,Bfr123,Bfr278,Bfr156,Bfr91,Bfr62,Bfr253,Bfr138,Bfr139,Bfr133],[6,6147630,1159116,82488282,21282194,1390380,9557538,24495746,53493964,71437366,13094187,2107644,750390,(-114137866),16991846,34518072]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr18,Bfr123,Bfr156,Bfr193,Bfr62,Bfr34,Bfr271,Bfr43,Bfr198,Bfr272],[4,4098420,772744,75002588,69861172,926920,11506024,(-6503424),1957068,8395983,1405096,5134332,500260,76563860,68501764,1500824]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr18,Bfr73,Bfr275,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr276,Bfr323,Bfr277],[2,2049210,386372,13167830,463460,5753012,32715264,18837506,52510394,37152722,6866029,702548,2567166,6503424,564066,500260]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr28,Bfr3,Bfr18,Bfr73,Bfr275,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr276,Bfr323,Bfr277],[2,2049210,386372,13167830,463460,5753012,19547434,18837506,52510394,37152722,6866029,702548,2567166,6503424,564066,500260]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr26,Bfr32,Bfr29,Bfr73,Bfr275,Bfr123,Bfr278,Bfr156,Bfr64,Bfr279,Bfr27],[162,165986010,31296132,1897784691,37540260,26184753,338065017,150186619,463845574,695378209,2033814296,435882130,1892154354,56906388,346670325,14336307]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr16,Bfr25,Bfr3,Bfr18,Bfr123,Bfr278,Bfr156,Bfr64,Bfr279,Bfr34,Bfr252,Bfr253],[6,6147630,1159116,39923894,50291284,4290348,1390380,17259036,24495746,32211770,71437366,2107644,13094187,7701498,21282194,750390]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr2,Bfr3,Bfr5,Bfr18,Bfr32,Bfr123,Bfr278,Bfr222,Bfr156,Bfr64,Bfr279,Bfr271],[6,6147630,1159116,80504236,4290348,1390380,8716807,840731,32836610,(-7503900),20502295,15999823,71437366,2107644,13094187,750390]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr28,Bfr3,Bfr18,Bfr73,Bfr275,Bfr123,Bfr156,Bfr64,Bfr279,Bfr34,Bfr276,Bfr323,Bfr277],[2,2049210,386372,13167830,463460,5753012,19547434,18837506,52510394,37152722,702548,6866029,2567166,6503424,564066,500260]⟩,⟨[Bfr293,Bfr1,Bfr14,Bfr36,Bfr3,Bfr18,Bfr73,Bfr275,Bfr123,Bfr156,Bfr64,Bfr279,Bfr34,Bfr276,Bfr323,Bfr277],[2,2049210,386372,13167830,463460,5753012,32715264,18837506,52510394,37152722,702548,6866029,2567166,6503424,564066,500260]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr18,Bfr29,Bfr142,Bfr123,Bfr280,Bfr281,Bfr144,Bfr324],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-73855144),(-10246050),3512740,12427237]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr18,Bfr29,Bfr142,Bfr123,Bfr280,Bfr281,Bfr144,Bfr325],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-73855144),(-10246050),3512740,12427237]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr25,Bfr3,Bfr4,Bfr26,Bfr18,Bfr29,Bfr275,Bfr123,Bfr280,Bfr281,Bfr144,Bfr43,Bfr326],[246,47523756,2312575868,456053472,57005580,20472588,41059392,391859058,210507612,1028384302,2459651214,1473993224,(-252052830),86413404,3882849978,311320551]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr2,Bfr77,Bfr70,Bfr4,Bfr5,Bfr123,Bfr278,Bfr280,Bfr281,Bfr144,Bfr138,Bfr139,Bfr133],[3,579558,41244141,24643361,4895097,5590287,750390,4778769,(-5211043),12427237,(-2272964),(-3073815),1053822,(-22151101),(-5211043),17259036]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr2,Bfr16,Bfr77,Bfr70,Bfr4,Bfr18,Bfr29,Bfr142,Bfr123,Bfr282,Bfr283,Bfr144,Bfr284],[10,1931860,95528248,7053016,16115626,83123686,1536542,2501300,15929230,8557220,41952222,(-50509442),(-70439794),3415350,3512740,12427237]⟩,⟨[Bfr293,Bfr2,Bfr3,Bfr4,Bfr5,Bfr123,Bfr282,Bfr283,Bfr144,Bfr285,Bfr93,Bfr133,Bfr329,Bfr43,Bfr273,Bfr334],[2,35433446,463460,500260,3185846,(-1300),6113218,683070,702548,(-1863429),386372,11506024,27498694,33280630,1300,15993970]⟩]
private theorem Bfrk15:FQ.allOk 15 Bfrc15=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr293,Bfr2,Bfr3,Bfr5,Bfr26,Bfr73,Bfr123,Bfr282,Bfr283,Bfr144,Bfr285,Bfr93,Bfr133,Bfr138,Bfr139,Bfr356],[2,46420916,463460,3185846,500260,26498130,21994490,50104798,683070,702548,(-2863949),386372,11506024,6781200,21494230,53493964]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr16,Bfr3,Bfr26,Bfr18,Bfr29,Bfr73,Bfr275,Bfr123,Bfr278,Bfr282,Bfr283,Bfr144,Bfr286],[6,1159116,74713108,136398,1390380,1500780,9557538,5134332,9848664,16123058,44735622,21247848,43326466,2049210,2107644,8591847]⟩,⟨[Bfr293,Bfr14,Bfr36,Bfr2,Bfr77,Bfr4,Bfr6,Bfr18,Bfr29,Bfr78,Bfr275,Bfr142,Bfr123,Bfr278,Bfr287,Bfr144],[21,4056906,227805121,111599661,73397688,5252730,3440961,33451383,19117149,5605957,21771857,39132009,7066413,43446945,15910748,7376754]⟩]
private theorem Bfrk16:FQ.allOk 15 Bfrc16=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc17:List FQ.C:=[⟨[Bfr76,Bfr1,Bfr15,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr79,Bfr92,Bfr93,Bfr94,Bfr95,Bfr96],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,5890830,37069869,10563720,37069869]⟩,⟨[Bfr76,Bfr1,Bfr15,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr79,Bfr92,Bfr99,Bfr12,Bfr100,Bfr96],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,37069869,5890830,10563720,37069869]⟩,⟨[Bfr76,Bfr1,Bfr15,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr79,Bfr92,Bfr102,Bfr103,Bfr104,Bfr96],[30,42715020,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,183814542,74906397,37069869,5890830,10563720,37069869]⟩,⟨[Bfr76,Bfr15,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr78,Bfr92,Bfr93,Bfr111,Bfr112,Bfr113,Bfr96],[30,90183120,148107564,83306668,93270956,43950135,56626995,7483650,47795070,55008520,42715020,74906397,512121,5378709,226529562,10563720,37069869]⟩,⟨[Bfr76,Bfr1,Bfr14,Bfr15,Bfr2,Bfr3,Bfr18,Bfr258,Bfr123,Bfr156,Bfr91,Bfr62,Bfr34,Bfr253,Bfr224,Bfr43,Bfr259],[4,5695336,785444,119669744,49716564,1690248,11001704,47810060,52799160,120630908,8764233,1408496,4629028,498910,107645328,66378056,47810060]⟩,⟨[Bfr293,Bfr1,Bfr36,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr79,Bfr92,Bfr93,Bfr94,Bfr95,Bfr96],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,11591160,75764163,21076440,75764163]⟩,⟨[Bfr293,Bfr1,Bfr36,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr79,Bfr92,Bfr99,Bfr12,Bfr100,Bfr96],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,75764163,11591160,21076440,75764163]⟩,⟨[Bfr293,Bfr1,Bfr36,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr79,Bfr92,Bfr102,Bfr103,Bfr104,Bfr96],[60,61476300,824882820,294031428,160410676,187996412,97901940,111805740,15007800,95575380,115060240,381654564,149126844,75764163,11591160,21076440,75764163]⟩,⟨[Bfr293,Bfr36,Bfr2,Bfr16,Bfr25,Bfr77,Bfr70,Bfr4,Bfr5,Bfr29,Bfr7,Bfr78,Bfr92,Bfr111,Bfr112,Bfr113,Bfr96],[9,122788740,43727241,22992094,27947813,14685291,16770861,2251170,14336307,16944475,943683,9221445,22180290,1738674,65337210,3161466,11223072]⟩,⟨[Bfr293,Bfr2,Bfr77,Bfr70,Bfr4,Bfr258,Bfr123,Bfr282,Bfr283,Bfr144,Bfr285,Bfr93,Bfr133,Bfr329,Bfr43,Bfr259,Bfr136],[1,13149352,1367537,1599267,250130,3197884,3197884,9453677,341535,351274,(-132081),193186,5753012,13748047,10242597,3197884,1592923]⟩,⟨[Bfr293,Bfr36,Bfr2,Bfr3,Bfr4,Bfr5,Bfr258,Bfr123,Bfr282,Bfr283,Bfr144,Bfr285,Bfr93,Bfr133,Bfr43,Bfr259,Bfr333],[2,27496094,35430846,463460,500260,3185846,15991370,15991370,38098558,683070,702548,(-1863429),386372,11506024,33279330,15991370,43488764]⟩,⟨[Bfr293,Bfr36,Bfr2,Bfr3,Bfr4,Bfr5,Bfr351,Bfr123,Bfr282,Bfr283,Bfr144,Bfr285,Bfr93,Bfr133,Bfr43,Bfr352,Bfr353],[4,54992188,70861692,926920,1000520,6371692,11506024,(-11506024),(-10780412),1366140,1405096,7145333,772744,23012048,66558660,11506024,43488764]⟩]
private theorem Bfrk17:FQ.allOk 16 Bfrc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_skip_1_63:MixRules62 .skip 64 ⟨17947153,17715423,-16639665,3726858,10021839,-13748097,-4268827,0,1024605,50,250130,1592923,-3740979,0,0,193186,351274⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 2 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 31 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 0 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 1 ζ h.q.hc h.q.hX h.q.hv.1 h.bi un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (219) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 6 ζ h.q.hc h.q.hX h.bi h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 17 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.limit h.oddLimit ut ay erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 7 ζ h.q.hc h.q.hX h.bi h.limit h.pay.pole.1 re un ue z0x0 z0x1 d0x0 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 0 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d2x0 d3x0 d3x1 vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 8 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 9 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 ut ue ez ezr erz z0x0 z0x1 d1x3
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 10 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi re ut ue erz z0x0 z0x1 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un ue ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 15 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 ut ue ez ezr erz z0x0 z0x1 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.pay.floor ezr erz z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 17 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 18 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un uv uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 18 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 19 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 19 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 20 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv cm ie gr z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 21 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 20 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 21 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk17 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 22 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk17 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk17 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 24 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 22 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ue hk g0x0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 23 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hk g0x0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 24 ζ h.q.hc h.q.he.2 h.bi h.pay.pos uk hk g0x0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ue hk g0x0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk17 8 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ue cm hs xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 25 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue cm hs rv xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos ut av hg la hw high.eq wax0 wax2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (28) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv g0x0 wax0 wax1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 d0x1 d0x2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (51) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 29 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 30 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax2 wax3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk14 31 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax2 wax3 d0x1 d0x2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d0x1 d0x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (12) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
         ·rcases step53 p (167) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 Bfrk8 1 h.q.hv.1 ie lm high.eq g0x0 wax0 d0x1 d2x0 d3x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 3 ay d6x0 d7x0
            ·rcases step53 k (68) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 2 ζ h.q.hc h.q.hX h.q.he.2 h.bi high.eq high.w5 g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d5x0 d8x0
          ·rcases step53 k (68) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 3 ζ h.q.hc h.q.hX h.q.he.2 lm high.eq g0x0 wax0 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 4 ζ h.q.hc h.q.hX h.q.he.2 high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 5 ζ h.q.hc h.q.hX h.q.he.2 h.bi high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 5 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x2 d4x0
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (11) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 6 ζ h.q.hc h.q.hX h.q.hv.2 h.bi um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d4x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 d3x0 d5x0 d6x0
          ·rcases step53 p (138) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 3 h.q.hv.1 h.q.hv.2 h.pay.floor ie high.eq high.w5 g0x0 wax0 d4x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 7 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d4x0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 7 ζ h.q.hc h.q.hX h.pay.floor um high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d4x0 d5x0 d8x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 8 ζ h.q.hc h.q.hX h.q.he.2 h.pay.floor um high.eq g0x0 eq7 y7 d1x0 d4x0 d5x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 9 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.pay.floor um high.eq g0x0 eq7 y7 d1x0 d4x0 d5x0 d7x0 d8x0
       ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 k (68) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0
          ·rcases step53 p (155) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 8 h.q.he.1 h.pay.floor high.eq high.w5 g0x0 wax0 d5x0 d6x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 10 ζ h.q.hc h.q.hX h.q.he.2 h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 11 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·rcases step53 k (69) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 8 h.q.he.1 lm high.eq g0x0 wax0 d8x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.pay.floor hg high.eq eq7 y7 d1x0 d2x0 d4x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 28 ζ h.q.hc h.q.hX h.q.he.2 g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 29 ζ h.q.hc h.q.hX h.q.he.2 h.bi g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 5 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.floor um high.eq high.w5 g0x0 wax0 y7 d1x0 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d1x4
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·rcases step53 r (42) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 1 h.q.ha hg high.eq d0x1 d1x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 2 high.eq g0x0 wax0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 14 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d2x0 d4x0
        ·rcases step53 p (514) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 15 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut high.eq g0x0 wax0 y7 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi ut hg high.eq eq7 y7 d0x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 y7 d0x3 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 7 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·rcases step53 p (514) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 2 h.q.he.2 high.eq g0x0 eq7 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut high.eq g0x0 eq7 y7 d0x0 d0x3 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi ut hg high.eq eq7 y7 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 19 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 20 ζ h.q.hc h.q.hX h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 21 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut uv high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 24 ζ h.q.hc h.q.hX h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 25 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 26 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 27 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 28 ζ h.q.hX h.q.he.2 h.q.ha h.bi h.pay.pos h.pay.floor ut av lm high.eq g0x0 g0x1 y d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 29 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 30 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk17 9 ζ h.q.hi h.b0 h.so h.pay.pos ay high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (128) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 30 ζ h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk17 10 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ay high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d4x0 d6x0
        ·rcases step53 w (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk15 31 ζ h.q.hi h.bi h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk7 1 h.q.hv.1 h.b0 h.so ay high.eq g0x0 d0x0 d2x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 9 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 9 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
       ·rcases step53 k (128) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 4 h.q.hv.1 h.b0 h.so ya high.eq g0x0 d0x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 31 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk17 11 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ya high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 9 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk16 0 ζ h.q.hi h.bi h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d3x1 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 7 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 0 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos uv g0x0 g0x1 y d0x0 d0x2 d1x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk16 1 ζ h.q.hX h.q.he.2 h.q.hv.1 h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk16 2 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos un ut av cm lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointG64Skip63
