import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section
section UnitBranchE256gap67
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def fg73r0:FQ.R:=.le (.add (.mul (4) (.k 0)) (.k 4)) (.v 0)
private noncomputable def fg73r1:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fg73r2:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fg73r4:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fg73r5:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def fg73r6:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def fg73r7:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fg73r8:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fg73r9:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fg73r10:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r11:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fg73r12:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def fg73r13:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fg73r14:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1))
private noncomputable def fg73r15:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r16:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def fg73r17:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def fg73r18:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fg73r19:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r20:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 2))
private noncomputable def fg73r21:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def fg73r22:FQ.R:=.le (.sub (.add (.v 1) (.v 2)) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r23:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r24:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fg73r25:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r26:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def fg73r27:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fg73r28:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def fg73r29:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def fg73r30:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fg73r31:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r32:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fg73r33:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def fg73r34:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def fg73r35:FQ.R:=.le (.sub (.add (.v 1) (.v 2)) (.v 3)) (.mul (2) (.k 0))
private noncomputable def fg73r36:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def fg73r37:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def fg73r38:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def fg73r39:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r40:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fg73r41:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 0)
private noncomputable def fg73r42:FQ.R:=.eq (.v 1) (.k 32)
private noncomputable def fg73r43:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fg73r44:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fg73r45:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r46:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r47:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r48:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def fg73r49:FQ.R:=.le (.sub (.add (.v 3) (.v 4)) (.v 1)) (.mul (2) (.neg (.k 1)))
private noncomputable def fg73r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 32))
private noncomputable def fg73r51:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def fg73r52:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 4))
private noncomputable def fg73r53:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r54:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def fg73r55:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 32))
private noncomputable def fg73r56:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r57:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r58:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r59:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def fg73r60:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def fg73r61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def fg73r62:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 4)
private noncomputable def fg73r63:FQ.R:=.le (.v 3) (.k 22)
private noncomputable def fg73r64:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 32))
private noncomputable def fg73r65:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 8))
private noncomputable def fg73r66:FQ.R:=.le (.k 32) (.v 0)
private noncomputable def fg73r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul (2) (.k 32))
private noncomputable def fg73r68:FQ.R:=.le (.add (.mul (2) (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def fg73r69:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r70:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 1)) (.v 3))
private noncomputable def fg73r71:FQ.R:=.le (.v 2) (.k 33)
private noncomputable def fg73r72:FQ.R:=.le (.mul (2) (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mulr (.v 4) (2))
private noncomputable def fg73r73:FQ.R:=.le (.mul (4) (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r74:FQ.R:=.le (.mul (4) (.add (.k 42) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r75:FQ.R:=.le (.v 4) (.mul (16) (.k 17))
private noncomputable def fg73r76:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r77:FQ.R:=.eq (.v 2) (.mul (3) (.v 5))
private noncomputable def fg73r78:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0))
private noncomputable def fg73r79:FQ.R:=.le (.mul (4) (.add (.k 127) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r80:FQ.R:=.le (.v 5) (.mul (16) (.k 16))
private noncomputable def fg73r81:FQ.R:=.le (.mul (4) (.add (.k 135) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r82:FQ.R:=.le (.v 5) (.mul (16) (.k 17))
private noncomputable def fg73r83:FQ.R:=.le (.mul (4) (.add (.k 143) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r84:FQ.R:=.le (.v 5) (.mul (16) (.k 18))
private noncomputable def fg73r85:FQ.R:=.le (.mul (4) (.add (.k 151) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r86:FQ.R:=.le (.v 5) (.mul (16) (.k 19))
private noncomputable def fg73r87:FQ.R:=.le (.mul (4) (.add (.k 159) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r88:FQ.R:=.le (.v 5) (.mul (16) (.k 20))
private noncomputable def fg73r89:FQ.R:=.le (.mul (4) (.add (.k 167) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def fg73r90:FQ.R:=.le (.v 5) (.mul (16) (.k 21))
private noncomputable def fg73r91:FQ.R:=.le (.mul (4) (.add (.k 25) (.k 1))) (.add (.sub (.sub (.v 3) (.v 2)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r92:FQ.R:=.le (.mul (4) (.add (.k 40) (.k 1))) (.add (.add (.v 1) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r93:FQ.R:=.le (.v 4) (.mul (16) (.k 16))
private noncomputable def fg73r94:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def fg73r95:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def fg73r96:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r97:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def fg73r98:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 5))
private noncomputable def fg73r99:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r100:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 2))
private noncomputable def fg73r101:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fg73r102:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def fg73r103:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def fg73r104:FQ.R:=.le (.sub (.sub (.mul (2) (.v 1)) (.v 2)) (.mul (6) (.v 3))) (.mul (4) (.v 4))
private noncomputable def fg73r105:FQ.R:=.le (.v 5) (.v 2)
private noncomputable def fg73r106:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 5)
private noncomputable def fg73r107:FQ.R:=.eq (.v 4) (.sub (.v 2) (.v 1))
private noncomputable def fg73r108:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fg73r109:FQ.R:=.le (.v 4) (.neg (.k 1))
private noncomputable def fg73r110:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def fg73r111:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def fg73r112:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def fg73r113:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def fg73r114:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def fg73r115:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 32))
private noncomputable def fg73r116:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 14))
private noncomputable def fg73r117:FQ.R:=.le (.k 32) (.v 2)
private noncomputable def fg73r118:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def fg73r119:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r120:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def fg73r121:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 10))
private noncomputable def fg73r122:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def fg73r123:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r124:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fg73r125:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r126:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def fg73r127:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (-2) (.k 64))
private noncomputable def fg73r128:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def fg73r129:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.v 0)) (.k 1)
private noncomputable def fg73r130:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def fg73r131:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def fg73r132:FQ.R:=.eq (.v 5) (.mul (3) (.k 64))
private noncomputable def fg73r133:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 63))
private noncomputable def fg73r134:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (-2) (.k 32))
private noncomputable def fg73r135:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def fg73r136:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def fg73r137:FQ.R:=.le (.mulr (.v 0) (3)) (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 1)))
private noncomputable def fg73r138:FQ.R:=.eq (.v 2) (.v 0)
private noncomputable def fg73r139:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 6))
private noncomputable def fg73r140:FQ.R:=.le (.add (.add (.v 5) (.v 3)) (.mul (2) (.v 6))) (.mul (4) (.k 55))
private noncomputable def fg73r141:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fg73r142:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def fg73r143:FQ.R:=.le (.v 3) (.v 4)
private noncomputable def fg73r144:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 6))
private noncomputable def fg73r145:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 5)) (.k 1)) (.v 0)) (.v 1)) (.k 0)
private noncomputable def fg73r146:FQ.R:=.le (.add (.sub (.sub (.v 5) (.v 6)) (.v 1)) (.mul (2) (.v 0))) (.mul (4) (.k 42))
private noncomputable def fg73r147:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 4))
private noncomputable def fg73r148:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 3)
private noncomputable def fg73r149:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def fg73r150:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def fg73r151:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def fg73r152:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r153:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 6)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def fg73r154:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def fg73r155:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 6)) (.v 3))
private noncomputable def fg73r156:FQ.R:=.le (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mulr (.v 1) (2))
private noncomputable def fg73r157:FQ.R:=.le (.mul (4) (.add (.k 25) (.k 1))) (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r158:FQ.R:=.le (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0))) (.mul (4) (.k 40))
private noncomputable def fg73r159:FQ.R:=.le (.v 5) (.mul (4) (.k 0))
private noncomputable def fg73r160:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fg73r161:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fg73r162:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r163:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def fg73r164:FQ.R:=.le (.v 5) (.mul (4) (.k 1))
private noncomputable def fg73r165:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 5)
private noncomputable def fg73r166:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.k 64)
private noncomputable def fg73r167:FQ.R:=.le (.mul (2) (.add (.k 34) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def fg73r168:FQ.R:=.le (.v 4) (.k 58)
private noncomputable def fg73r169:FQ.R:=.le (.v 3) (.k 28)
private noncomputable def fg73r170:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r171:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mulr (.v 7) (0))
private noncomputable def fg73r172:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 0))
private noncomputable def fg73r173:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 5)
private noncomputable def fg73r174:FQ.R:=.le (.sub (.v 3) (.v 4)) (.v 3)
private noncomputable def fg73r175:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def fg73r176:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 0))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def fg73r177:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r178:FQ.R:=.le (.sub (.sub (.mul (3) (.v 7)) (.mul (2) (.v 6))) (.v 0)) (.mul (2) (.k 3))
private noncomputable def fg73r179:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def fg73r180:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def fg73r181:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def fg73r182:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def fg73r183:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def fg73r184:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fg73r185:FQ.R:=.le (.mul (2) (.add (.neg (.k 5)) (.k 1))) (.add (.sub (.sub (.v 5) (.mul (2) (.v 7))) (.v 1)) (.mul (3) (.v 4)))
private noncomputable def fg73r186:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 6))) (.mul (2) (.v 0))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def fg73r187:FQ.R:=.eq (.v 4) (.v 7)
private noncomputable def fg73r188:FQ.R:=.le (.add (.k 347) (.k 1)) (.v 3)
private noncomputable def fg73r189:FQ.R:=.le (.v 7) (.mul (16) (.k 16))
private noncomputable def fg73r190:FQ.R:=.le (.mul (4) (.add (.k 39) (.k 1))) (.add (.sub (.sub (.v 3) (.v 6)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r191:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r192:FQ.R:=.le (.mul (4) (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 6) (.v 3)) (.v 5)) (.mul (2) (.v 2)))
private noncomputable def fg73r193:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r194:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r195:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 5)
private noncomputable def fg73r196:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 6))
private noncomputable def fg73r197:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (32) (.k 2))
private noncomputable def fg73r198:FQ.R:=.eq (.v 7) (.mul (3) (.k 32))
private noncomputable def fg73r199:FQ.R:=.le (.mul (4) (.k 32)) (.v 7)
private noncomputable def fg73r200:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def fg73r201:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def fg73r202:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def fg73r203:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 0))
private noncomputable def fg73r204:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fg73r205:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def fg73r206:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fg73r207:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def fg73r208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def fg73r209:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fg73r210:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def fg73r211:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def fg73r212:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fg73r213:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 64))
private noncomputable def fg73r214:FQ.R:=.le (.v 7) (.k 52)
private noncomputable def fg73r215:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 32))
private noncomputable def fg73r216:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def fg73r217:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6)))
private noncomputable def fg73r218:FQ.R:=.le (.v 7) (.k 68)
private noncomputable def fg73r219:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 32))
private noncomputable def fg73r220:FQ.R:=.le (.v 7) (.k 31)
private noncomputable def fg73r221:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def fg73r222:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def fg73r223:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fg73r224:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 7))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def fg73r225:FQ.R:=.le (.mulr (.v 1) (3)) (.mul (2) (.add (.sub (.v 8) (.v 7)) (.v 4)))
private noncomputable def fg73r226:FQ.R:=.eq (.v 5) (.v 1)
private noncomputable def fg73r227:FQ.R:=.le (.add (.sub (.sub (.v 4) (.mul (2) (.v 7))) (.v 6)) (.mul (3) (.v 3))) (.mul (2) (.neg (.k 5)))
private noncomputable def fg73r228:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def fg73r229:FQ.R:=.eq (.v 6) (.v 8)
private noncomputable def fg73r230:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fg73r231:FQ.R:=.le (.sub (.sub (.v 7) (.v 6)) (.v 0)) (.mul (2) (.neg (.k 41)))
private noncomputable def fg73r232:FQ.R:=.le (.v 8) (.mul (16) (.k 16))
private noncomputable def fg73r233:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r234:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (32) (.k 2))
private noncomputable def fg73r235:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 4)
private noncomputable def fg73r236:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fg73r237:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fg73r238:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fg73r239:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def fg73r240:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def fg73r241:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def fg73r242:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def fg73r243:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def fg73r244:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r245:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def fg73r246:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fg73r247:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def fg73r248:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 32))
private noncomputable def fg73r249:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def fg73r250:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 32))
private noncomputable def fg73r251:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 5))
private noncomputable def fg73r252:FQ.R:=.le (.v 3) (.k 20)
private noncomputable def fg73r253:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r254:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fg73r255:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def fg73r256:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 11))
private noncomputable def fg73r257:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def fg73r258:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 32))
private noncomputable def fg73r259:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 13))
private noncomputable def fg73r260:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def fg73r261:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def fg73r262:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def fg73r263:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 32))
private noncomputable def fg73r264:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def fg73r265:FQ.R:=.le (.v 8) (.k 28)
private noncomputable def fg73r266:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 14))
private noncomputable def fg73r267:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fg73r268:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fg73r269:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.k 64)
private noncomputable def fg73r270:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 3)) (.add (.v 6) (.v 8))
private noncomputable def fg73r271:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 34))
private noncomputable def fg73r272:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def fg73r273:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def fg73r274:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (139334795) (.sub (.v 0) (.v 1))) (.mul (64661070) (.v 1))) (.mul (-100789928) (.v 2))) (.mul (33977441) (.v 3))) (.mul (25252598) (.sub (.v 4) (.v 5)))) (.mul (-22847613) (.v 6))) (.mul (-33781746) (.sub (.v 7) (.v 5)))) (.mul (-2704093) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (8341254) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r275:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r276:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r277:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r278:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def fg73r279:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r280:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r281:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r282:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r283:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r284:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34845242) (.sub (.v 0) (.v 1))) (.mul (2420213) (.v 1))) (.mul (-30452804) (.v 2))) (.mul (9584708) (.v 3))) (.mul (5642294) (.sub (.v 4) (.v 5)))) (.mul (-15226402) (.v 6))) (.mul (-8904755) (.sub (.v 7) (.v 5)))) (.mul (2052879) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (2583109) (.v 11))) (.mul (5000000000) (.v 10))) (.k 0)
private noncomputable def fg73r285:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r286:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fg73r287:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r288:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r289:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r290:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r291:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fg73r292:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def fg73r293:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fg73r294:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fg73r295:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def fg73r296:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r297:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fg73r298:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r299:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r300:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r301:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def fg73r302:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def fg73r303:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fg73r304:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def fg73r305:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r306:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fg73r307:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r308:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r309:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fg73r310:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fg73r311:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fg73r312:FQ.R:=.le (.k 32) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r313:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r314:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fg73r315:FQ.R:=.le (.k 256) (.v 12)
private noncomputable def fg73r316:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r317:FQ.R:=.le (.v 12) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r318:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 12))
private noncomputable def fg73r319:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (34845242) (.sub (.v 0) (.v 1))) (.mul (2420213) (.v 1))) (.mul (-30452804) (.v 2))) (.mul (9584708) (.v 3))) (.mul (5642294) (.sub (.v 4) (.v 5)))) (.mul (-15226402) (.v 6))) (.mul (-8904755) (.sub (.v 7) (.v 5)))) (.mul (2052879) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (2583109) (.v 11))) (.mul (30452954) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r320:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fg73r321:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r322:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fg73r323:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fg73r324:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r325:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 8)) (.v 4))
private noncomputable def fg73r326:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 1))
private noncomputable def fg73r327:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r328:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def fg73r329:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def fg73r330:FQ.R:=.le (.mul (32) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r331:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 2))
private noncomputable def fg73r332:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def fg73r333:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fg73r334:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 12))
private noncomputable def fg73r335:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fg73r336:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 13))
private noncomputable def fg73r337:FQ.R:=.le (.v 7) (.k 39)
private noncomputable def fg73r338:FQ.R:=.le (.add (.k 39) (.k 1)) (.v 7)
private noncomputable def fg73r339:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r340:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fg73r341:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r342:FQ.R:=.eq (.v 12) (.mul (2) (.k 32))
private noncomputable def fg73r343:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fg73r344:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fg73r345:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r346:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fg73r347:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fg73r348:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def fg73r349:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r350:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r351:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fg73r352:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (7) (.v 0))) (.mul (2) (.v 10)))
private noncomputable def fg73r353:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fg73r354:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r355:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fg73r356:FQ.R:=.le (.v 8) (.mul (4) (.k 0))
private noncomputable def fg73r357:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r358:FQ.R:=.le (.add (.mul (4) (.k 0)) (.k 4)) (.v 8)
private noncomputable def fg73r359:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def fg73r360:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r361:FQ.R:=.le (.add (.mul (4) (.k 1)) (.k 4)) (.v 8)
private noncomputable def fg73r362:FQ.R:=.eq (.v 12) (.mul (3) (.k 32))
private noncomputable def fg73r363:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 11))
private noncomputable def fg73r364:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def fg73r365:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31351801) (.sub (.v 0) (.v 1))) (.mul (15676026) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6142706) (.v 3))) (.mul (6142856) (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-1161566) (.sub (.v 7) (.v 5)))) (.mul (3806295) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (1827018) (.v 10))) (.mul (317628) (.v 11))) (.mul (304500) (.v 12))) (.k 0)
private noncomputable def fg73r366:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def fg73r367:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r368:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31351801) (.sub (.v 0) (.v 1))) (.mul (15676026) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6142706) (.v 3))) (.mul (6142856) (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-1081815) (.sub (.v 7) (.v 5)))) (.mul (3846279) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (1846210) (.v 10))) (.mul (304833) (.v 11))) (.mul (307698) (.v 12))) (.k 0)
private noncomputable def fg73r369:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (35266273) (.sub (.v 0) (.v 1))) (.mul (2633261) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (8111044) (.v 3))) (.mul (7205962) (.sub (.v 4) (.v 5)))) (.mul (-5494010) (.v 6))) (.mul (-1763919) (.sub (.v 7) (.v 5)))) (.mul (4133687) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (1984166) (.v 10))) (.mul (478639) (.v 11))) (.mul (330691) (.v 12))) (.k 0)
private noncomputable def fg73r370:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fg73r371:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r372:FQ.R:=.le (.k 32) (.v 10)
private noncomputable def fg73r373:FQ.R:=.le (.mul (-6) (.k 32)) (.v 12)
private noncomputable def fg73r374:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def fg73r375:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fg73r376:FQ.R:=.le (.mul (-4) (.k 32)) (.v 12)
private noncomputable def fg73r377:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r378:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r379:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fg73r380:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r381:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r382:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r383:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fg73r384:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fg73r385:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r386:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r387:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fg73r388:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r389:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (139334795) (.sub (.v 0) (.v 1))) (.mul (64661070) (.v 1))) (.mul (-100789928) (.v 2))) (.mul (33977441) (.v 3))) (.mul (25252598) (.sub (.v 4) (.v 5)))) (.mul (-22847613) (.v 6))) (.mul (-33781746) (.sub (.v 7) (.v 5)))) (.mul (-2704093) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (8341254) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (50) (.v 12))) (.k 0)
private noncomputable def fg73r390:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fg73r391:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def fg73r392:FQ.R:=.le (.v 13) (.v 12)
private noncomputable def fg73r393:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (-1))
private noncomputable def fg73r394:FQ.R:=.le (.mulr (.v 13) (0)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r395:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (0))
private noncomputable def fg73r396:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fg73r397:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def fg73r398:FQ.R:=.le (.mulr (.v 13) (1)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r399:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fg73r400:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fg73r401:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (2))
private noncomputable def fg73r402:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6)) (.mul (2) (.k 51))
private noncomputable def fg73r403:FQ.R:=.le (.mul (2) (.add (.k 51) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6))
private noncomputable def fg73r404:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 39))
private noncomputable def fg73r405:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 11)
private noncomputable def fg73r406:FQ.R:=.le (.mul (4) (.add (.k 39) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r407:FQ.R:=.le (.v 13) (.mul (16) (.k 16))
private noncomputable def fg73r408:FQ.R:=.le (.mul (16) (.add (.k 16) (.k 1))) (.v 13)
private noncomputable def fg73r409:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 27))
private noncomputable def fg73r410:FQ.R:=.le (.mul (4) (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r411:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 42))
private noncomputable def fg73r412:FQ.R:=.le (.mul (16) (.add (.k 17) (.k 1))) (.v 13)
private noncomputable def fg73r413:FQ.R:=.le (.mulr (.v 13) (3)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r414:FQ.R:=.eq (.v 12) (.v 13)
private noncomputable def fg73r415:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 54))
private noncomputable def fg73r416:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 42))
private noncomputable def fg73r417:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 2))
private noncomputable def fg73r418:FQ.R:=.le (.mul (4) (.add (.k 54) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r419:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def fg73r420:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 55))
private noncomputable def fg73r421:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 8)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 5)))
private noncomputable def fg73r422:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fg73r423:FQ.R:=.le (.mul (4) (.add (.k 55) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r424:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 4))
private noncomputable def fg73r425:FQ.R:=.le (.mul (2) (.add (.neg (.k 41)) (.k 1))) (.sub (.sub (.v 4) (.v 12)) (.v 6))
private noncomputable def fg73r426:FQ.R:=.le (.v 7) (.k 347)
private noncomputable def fg73r427:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 39))
private noncomputable def fg73r428:FQ.R:=.le (.mul (4) (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r429:FQ.R:=.eq (.v 12) (.mul (2) (.v 13))
private noncomputable def fg73r430:FQ.R:=.eq (.v 12) (.mul (3) (.v 13))
private noncomputable def fg73r431:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (7))
private noncomputable def fg73r432:FQ.R:=.le (.mulr (.v 13) (8)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r433:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6)) (.mul (2) (.k 0))
private noncomputable def fg73r434:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r435:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6))
private noncomputable def fg73r436:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (8))
private noncomputable def fg73r437:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6)) (.mul (2) (.k 1))
private noncomputable def fg73r438:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 127))
private noncomputable def fg73r439:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 135))
private noncomputable def fg73r440:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 143))
private noncomputable def fg73r441:FQ.R:=.le (.mul (16) (.add (.k 18) (.k 1))) (.v 13)
private noncomputable def fg73r442:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 151))
private noncomputable def fg73r443:FQ.R:=.le (.mul (16) (.add (.k 19) (.k 1))) (.v 13)
private noncomputable def fg73r444:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 159))
private noncomputable def fg73r445:FQ.R:=.le (.mul (16) (.add (.k 20) (.k 1))) (.v 13)
private noncomputable def fg73r446:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 167))
private noncomputable def fg73r447:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12))) (.v 6))
private noncomputable def fg73r448:FQ.R:=.le (.mul (16) (.add (.k 21) (.k 1))) (.v 13)
private noncomputable def fg73r449:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 177))
private noncomputable def fg73r450:FQ.R:=.le (.mul (4) (.add (.k 177) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r451:FQ.R:=.le (.v 13) (.mul (16) (.k 22))
private noncomputable def fg73r452:FQ.R:=.le (.mul (16) (.add (.k 22) (.k 1))) (.v 13)
private noncomputable def fg73r453:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 185))
private noncomputable def fg73r454:FQ.R:=.le (.mul (4) (.add (.k 185) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r455:FQ.R:=.le (.v 13) (.mul (16) (.k 23))
private noncomputable def fg73r456:FQ.R:=.le (.mul (16) (.add (.k 23) (.k 1))) (.v 13)
private noncomputable def fg73r457:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 193))
private noncomputable def fg73r458:FQ.R:=.le (.mul (4) (.add (.k 193) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r459:FQ.R:=.le (.v 13) (.mul (16) (.k 24))
private noncomputable def fg73r460:FQ.R:=.le (.mul (16) (.add (.k 24) (.k 1))) (.v 13)
private noncomputable def fg73r461:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 201))
private noncomputable def fg73r462:FQ.R:=.le (.mul (4) (.add (.k 201) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r463:FQ.R:=.le (.v 13) (.mul (16) (.k 25))
private noncomputable def fg73r464:FQ.R:=.le (.mul (16) (.add (.k 25) (.k 1))) (.v 13)
private noncomputable def fg73r465:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 209))
private noncomputable def fg73r466:FQ.R:=.le (.mul (4) (.add (.k 209) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r467:FQ.R:=.le (.v 13) (.mul (16) (.k 26))
private noncomputable def fg73r468:FQ.R:=.le (.mul (16) (.add (.k 26) (.k 1))) (.v 13)
private noncomputable def fg73r469:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 217))
private noncomputable def fg73r470:FQ.R:=.le (.mul (4) (.add (.k 217) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def fg73r471:FQ.R:=.le (.v 13) (.mul (16) (.k 27))
private noncomputable def fg73r472:FQ.R:=.le (.mul (16) (.add (.k 27) (.k 1))) (.v 13)
private noncomputable def fg73r473:FQ.R:=.le (.mulr (.v 13) (9)) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r474:FQ.R:=.le (.mul (4) (.v 13)) (.v 11)
private noncomputable def fg73r475:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul (2) (.v 6))) (.mul (4) (.k 25))
private noncomputable def fg73r476:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fg73r477:FQ.R:=.le (.v 13) (.v 10)
private noncomputable def fg73r478:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def fg73r479:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def fg73r480:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fg73r481:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fg73r482:FQ.R:=.le (.mul (2) (.v 13)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r483:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fg73r484:FQ.R:=.le (.mul (2) (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fg73r485:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 13))
private noncomputable def fg73r486:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fg73r487:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul (2) (.v 7)))
private noncomputable def fg73r488:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fg73r489:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 13)
private noncomputable def fg73r490:FQ.R:=.le (.add (.sub (.v 13) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r491:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 13))
private noncomputable def fg73r492:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (35266273) (.sub (.v 0) (.v 1))) (.mul (2633261) (.v 1))) (.mul (-30632811) (.v 2))) (.mul (8111044) (.v 3))) (.mul (7205962) (.sub (.v 4) (.v 5)))) (.mul (-5494010) (.v 6))) (.mul (-1763919) (.sub (.v 7) (.v 5)))) (.mul (4133687) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-6874871) (.v 10))) (.mul (1984166) (.v 11))) (.mul (478639) (.v 12))) (.mul (330691) (.v 13))) (.k 0)
private noncomputable def fg73r493:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def fg73r494:FQ.R:=.le (.sub (.v 10) (.k 32)) (.v 8)
private noncomputable def fg73r495:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r496:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def fg73r497:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r498:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def fg73r499:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fg73r500:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fg73r501:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def fg73r502:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r503:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r504:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def fg73r505:FQ.R:=.eq (.v 10) (.k 32)
private noncomputable def fg73r506:FQ.R:=.le (.mul (4) (.k 32)) (.v 12)
private noncomputable def fg73r507:FQ.R:=.le (.mul (15) (.k 32)) (.v 13)
private noncomputable def fg73r508:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r509:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fg73r510:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def fg73r511:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fg73r512:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 3)
private noncomputable def fg73r513:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (8366787) (.sub (.v 0) (.v 1))) (.mul (16316806) (.v 1))) (.mul (-25316356) (.v 2))) (.mul (5916181) (.v 3))) (.mul (6742597) (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul (1820678) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (395570) (.v 11))) (.mul (76939) (.v 12))) (.mul (103283) (.v 13))) (.k 0)
private noncomputable def fg73r514:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r515:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r516:FQ.R:=.le (.mul (-2) (.k 32)) (.v 12)
private noncomputable def fg73r517:FQ.R:=.le (.k 32) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r518:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r519:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r520:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.neg (.k 2)))
private noncomputable def fg73r521:FQ.R:=.le (.mul (32) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r522:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def fg73r523:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fg73r524:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000450) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-9408920) (.v 2))) (.mul (3667621) (.v 3))) (.mul (4108979) (.sub (.v 4) (.v 5)))) (.mul (-2694100) (.v 6))) (.mul (-2220490) (.sub (.v 7) (.v 5)))) (.mul (128771) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (167500) (.v 11))) (.mul (14751) (.v 12))) (.mul (156964) (.v 13))) (.k 0)
private noncomputable def fg73r525:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fg73r526:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fg73r527:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r528:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fg73r529:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def fg73r530:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fg73r531:FQ.R:=.le (.mul (3) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r532:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fg73r533:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r534:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fg73r535:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000450) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-9408920) (.v 2))) (.mul (3846751) (.v 3))) (.mul (3929849) (.sub (.v 4) (.v 5)))) (.mul (-7776000) (.v 6))) (.mul (-2611683) (.sub (.v 7) (.v 5)))) (.mul (297605) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (44687) (.v 11))) (.mul (76814) (.v 12))) (.mul (220804) (.v 13))) (.k 0)
private noncomputable def fg73r536:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def fg73r537:FQ.R:=.le (.mul (0) (.k 64)) (.v 13)
private noncomputable def fg73r538:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fg73r539:FQ.R:=.le (.mul (2) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r540:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fg73r541:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fg73r542:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fg73r543:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fg73r544:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r545:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 3)))
private noncomputable def fg73r546:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fg73r547:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r548:FQ.R:=.le (.mul (64) (.add (.neg (.k 3)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r549:FQ.R:=.le (.v 4) (.k 32)
private noncomputable def fg73r550:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 4)
private noncomputable def fg73r551:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (55502320) (.sub (.v 0) (.v 1))) (.mul (95342122) (.v 1))) (.mul (-143797368) (.v 2))) (.mul (34764203) (.v 3))) (.mul (37135081) (.sub (.v 4) (.v 5)))) (.mul (-71898684) (.v 6))) (.mul (-20737866) (.sub (.v 7) (.v 5)))) (.mul (2292444) (.v 8))) (.mul (5000000000) (.v 9))) (.mul (20) (.v 10))) (.mul (1728489) (.v 11))) (.mul (518347) (.v 12))) (.mul (1975273) (.v 13))) (.k 0)
private noncomputable def fg73r552:FQ.R:=.le (.mul (0) (.k 32)) (.v 13)
private noncomputable def fg73r553:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def fg73r554:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r555:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.neg (.k 3)))
private noncomputable def fg73r556:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r557:FQ.R:=.le (.mul (32) (.add (.neg (.k 3)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r558:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fg73r559:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r560:FQ.R:=.le (.add (.sub (.v 14) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def fg73r561:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def fg73r562:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31351801) (.sub (.v 0) (.v 1))) (.mul (15676026) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6142706) (.v 3))) (.mul (6142856) (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-1161566) (.sub (.v 7) (.v 5)))) (.mul (3806295) (.v 8))) (.mul (14467114) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-5837957) (.v 10))) (.mul (1827018) (.v 11))) (.mul (317628) (.v 12))) (.mul (304500) (.v 13))) (.k 0)
private noncomputable def fg73r563:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fg73r564:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fg73r565:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def fg73r566:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r567:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fg73r568:FQ.R:=.le (.sub (.v 10) (.v 14)) (.v 8)
private noncomputable def fg73r569:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fg73r570:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 14))
private noncomputable def fg73r571:FQ.R:=.le (.mul (3) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r572:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r573:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r574:FQ.R:=.eq (.v 10) (.v 14)
private noncomputable def fg73r575:FQ.R:=.le (.mul (4) (.v 14)) (.v 12)
private noncomputable def fg73r576:FQ.R:=.le (.mul (15) (.v 14)) (.v 13)
private noncomputable def fg73r577:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def fg73r578:FQ.R:=.le (.mul (7) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r579:FQ.R:=.le (.mul (8) (.v 14)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r580:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (31351801) (.sub (.v 0) (.v 1))) (.mul (15676026) (.v 1))) (.mul (-24569925) (.v 2))) (.mul (6142706) (.v 3))) (.mul (6142856) (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-1081815) (.sub (.v 7) (.v 5)))) (.mul (3846279) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-5834758) (.v 10))) (.mul (1846210) (.v 11))) (.mul (304833) (.v 12))) (.mul (307698) (.v 13))) (.k 0)
private noncomputable def fg73r581:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fg73r582:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r583:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r584:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r585:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fg73r586:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fg73r587:FQ.R:=.le (.v 14) (.k 32)
private noncomputable def fg73r588:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fg73r589:FQ.R:=.le (.v 14) (.mul (2) (.k 32))
private noncomputable def fg73r590:FQ.R:=.le (.mul (2) (.k 32)) (.v 12)
private noncomputable def fg73r591:FQ.R:=.le (.v 14) (.mul (3) (.k 32))
private noncomputable def fg73r592:FQ.R:=.le (.mul (7) (.k 32)) (.v 13)
private noncomputable def fg73r593:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 12)
private noncomputable def fg73r594:FQ.R:=.le (.mul (2) (.k 32)) (.v 10)
private noncomputable def fg73r595:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 14))) (.v 13)
private noncomputable def fg73r596:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def fg73r597:FQ.R:=.eq (.v 10) (.mul (3) (.k 32))
private noncomputable def fg73r598:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def fg73r599:FQ.R:=.le (.v 14) (.sub (.mul (4) (.v 10)) (.k 32))
private noncomputable def fg73r600:FQ.R:=.le (.mul (4) (.v 10)) (.v 12)
private noncomputable def fg73r601:FQ.R:=.le (.mul (4) (.v 10)) (.v 14)
private noncomputable def fg73r602:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def fg73r603:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fg73r604:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 14)) (.v 4))
private noncomputable def fg73r605:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def fg73r606:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def fg73r607:FQ.R:=.le (.mul (3) (.k 32)) (.v 13)
private noncomputable def fg73r608:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fg73r609:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fg73r610:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def fg73r611:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fg73r612:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r613:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r614:FQ.R:=.eq (.v 10) (.mul (2) (.k 32))
private noncomputable def fg73r615:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fg73r616:FQ.R:=.le (.mul (4) (.k 32)) (.v 10)
private noncomputable def fg73r617:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (32402856) (.sub (.v 0) (.v 1))) (.mul (16200099) (.v 1))) (.mul (-25212982) (.v 2))) (.mul (5805843) (.v 3))) (.mul (6801247) (.sub (.v 4) (.v 5)))) (.mul (-12606491) (.v 6))) (.mul (-2361413) (.sub (.v 7) (.v 5)))) (.mul (1178919) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1786060) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (20) (.v 12))) (.mul (558406) (.v 13))) (.mul (99223) (.v 14))) (.k 0)
private noncomputable def fg73r618:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def fg73r619:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r620:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fg73r621:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def fg73r622:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (8366787) (.sub (.v 0) (.v 1))) (.mul (16316806) (.v 1))) (.mul (-25316356) (.v 2))) (.mul (5916181) (.v 3))) (.mul (6742597) (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul (1820678) (.v 8))) (.mul (16010237) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-4911539) (.v 10))) (.mul (20) (.v 11))) (.mul (395570) (.v 12))) (.mul (76939) (.v 13))) (.mul (103283) (.v 14))) (.k 0)
private noncomputable def fg73r623:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 14)
private noncomputable def fg73r624:FQ.R:=.le (.sub (.add (.mul (2) (.v 10)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r625:FQ.R:=.le (.mul (-15) (.k 32)) (.v 14)
private noncomputable def fg73r626:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def fg73r627:FQ.R:=.le (.mul (6) (.k 32)) (.v 14)
private noncomputable def fg73r628:FQ.R:=.le (.mul (30) (.k 32)) (.v 14)
private noncomputable def fg73r629:FQ.R:=.le (.mul (-13) (.k 32)) (.v 14)
private noncomputable def fg73r630:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r631:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def fg73r632:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fg73r633:FQ.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def fg73r634:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def fg73r635:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000450) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-9408920) (.v 2))) (.mul (3667621) (.v 3))) (.mul (4108979) (.sub (.v 4) (.v 5)))) (.mul (-2694100) (.v 6))) (.mul (-2220490) (.sub (.v 7) (.v 5)))) (.mul (128771) (.v 8))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-2114282) (.v 10))) (.mul (20) (.v 11))) (.mul (167500) (.v 12))) (.mul (14751) (.v 13))) (.mul (156964) (.v 14))) (.k 0)
private noncomputable def fg73r636:FQ.R:=.le (.sub (.v 10) (.k 64)) (.v 8)
private noncomputable def fg73r637:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r638:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def fg73r639:FQ.R:=.le (.mul (2) (.add (.k 34) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r640:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fg73r641:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 3)
private noncomputable def fg73r642:FQ.R:=.le (.add (.k 58) (.k 1)) (.v 7)
private noncomputable def fg73r643:FQ.R:=.le (.mul (2) (.k 64)) (.v 10)
private noncomputable def fg73r644:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fg73r645:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fg73r646:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 14)
private noncomputable def fg73r647:FQ.R:=.le (.mul (5) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r648:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fg73r649:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r650:FQ.R:=.le (.mul (4) (.k 64)) (.v 12)
private noncomputable def fg73r651:FQ.R:=.le (.mul (3) (.k 64)) (.v 13)
private noncomputable def fg73r652:FQ.R:=.le (.mul (9) (.k 64)) (.v 14)
private noncomputable def fg73r653:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def fg73r654:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fg73r655:FQ.R:=.le (.mul (2) (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r656:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10002246) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-9390837) (.v 2))) (.mul (3883132) (.v 3))) (.mul (3899354) (.sub (.v 4) (.v 5)))) (.mul (9237464) (.v 6))) (.mul (-1811685) (.sub (.v 7) (.v 5)))) (.mul (727739) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1053748) (.v 11))) (.mul (5000000000) (.v 10))) (.mul (361264) (.v 12))) (.mul (265927) (.v 13))) (.mul (58539) (.v 14))) (.k 0)
private noncomputable def fg73r657:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fg73r658:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10000450) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-9408920) (.v 2))) (.mul (3846751) (.v 3))) (.mul (3929849) (.sub (.v 4) (.v 5)))) (.mul (-7776000) (.v 6))) (.mul (-2611683) (.sub (.v 7) (.v 5)))) (.mul (297605) (.v 8))) (.mul (5818668) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-1723971) (.v 10))) (.mul (20) (.v 11))) (.mul (44687) (.v 12))) (.mul (76814) (.v 13))) (.mul (220804) (.v 14))) (.k 0)
private noncomputable def fg73r659:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r660:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fg73r661:FQ.R:=.le (.mul (6) (.k 64)) (.v 14)
private noncomputable def fg73r662:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def fg73r663:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fg73r664:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fg73r665:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 7)
private noncomputable def fg73r666:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (55502320) (.sub (.v 0) (.v 1))) (.mul (95342122) (.v 1))) (.mul (-143797368) (.v 2))) (.mul (34764203) (.v 3))) (.mul (37135081) (.sub (.v 4) (.v 5)))) (.mul (-71898684) (.v 6))) (.mul (-20737866) (.sub (.v 7) (.v 5)))) (.mul (2292444) (.v 8))) (.mul (64318174) (.v 6))) (.mul (5000000000) (.v 9))) (.mul (-20320583) (.v 10))) (.mul (20) (.v 11))) (.mul (1728489) (.v 12))) (.mul (518347) (.v 13))) (.mul (1975273) (.v 14))) (.k 0)
private noncomputable def fg73r667:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r668:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def fg73r669:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 4)
private noncomputable def fg73r670:FQ.R:=.le (.mul (0) (.k 32)) (.v 14)
private noncomputable def fg73r671:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fg73r672:FQ.R:=.le (.mul (17) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r673:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fg73r674:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul (2) (.k 0))
private noncomputable def fg73r675:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r676:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fg73r677:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fg73r678:FQ.R:=.le (.v 15) (.v 14)
private noncomputable def fg73r679:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fg73r680:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fg73r681:FQ.R:=.le (.v 15) (.mul (2) (.v 14))
private noncomputable def fg73r682:FQ.R:=.le (.mul (2) (.v 14)) (.v 12)
private noncomputable def fg73r683:FQ.R:=.le (.mul (0) (.v 14)) (.v 13)
private noncomputable def fg73r684:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 12)
private noncomputable def fg73r685:FQ.R:=.le (.v 15) (.mul (3) (.v 14))
private noncomputable def fg73r686:FQ.R:=.le (.mul (7) (.v 14)) (.v 13)
private noncomputable def fg73r687:FQ.R:=.le (.mul (2) (.v 14)) (.v 10)
private noncomputable def fg73r688:FQ.R:=.le (.add (.mul (-4) (.v 14)) (.mul (2) (.v 15))) (.v 13)
private noncomputable def fg73r689:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 10)) (.v 14))
private noncomputable def fg73r690:FQ.R:=.le (.mul (4) (.v 10)) (.v 15)
private noncomputable def fg73r691:FQ.R:=.eq (.v 10) (.mul (3) (.v 14))
private noncomputable def fg73r692:FQ.R:=.le (.mul (4) (.v 14)) (.v 8)
private noncomputable def fg73r693:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fg73r694:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def fg73r695:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 14))
private noncomputable def fg73r696:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def fg73r697:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def fg73r698:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 15))
private noncomputable def fg73r699:FQ.R:=.le (.mul (3) (.v 15)) (.v 13)
private noncomputable def fg73r700:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 14))
private noncomputable def fg73r701:FQ.R:=.eq (.v 10) (.v 15)
private noncomputable def fg73r702:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def fg73r703:FQ.R:=.le (.mul (-6) (.v 15)) (.v 13)
private noncomputable def fg73r704:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 14))
private noncomputable def fg73r705:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fg73r706:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fg73r707:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fg73r708:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fg73r709:FQ.R:=.eq (.v 10) (.mul (2) (.v 14))
private noncomputable def fg73r710:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fg73r711:FQ.R:=.le (.mul (4) (.v 14)) (.v 10)
private noncomputable def fg73r712:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fg73r713:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fg73r714:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r715:FQ.R:=.le (.v 15) (.mul (2) (.k 32))
private noncomputable def fg73r716:FQ.R:=.le (.v 15) (.mul (3) (.k 32))
private noncomputable def fg73r717:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 12)
private noncomputable def fg73r718:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 15))) (.v 13)
private noncomputable def fg73r719:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (32402856) (.sub (.v 0) (.v 1))) (.mul (16200099) (.v 1))) (.mul (-25212982) (.v 2))) (.mul (5805843) (.v 3))) (.mul (6801247) (.sub (.v 4) (.v 5)))) (.mul (-12606491) (.v 6))) (.mul (-2361413) (.sub (.v 7) (.v 5)))) (.mul (1178919) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1786060) (.v 11))) (.mul (27570969) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-5210257) (.v 12))) (.mul (20) (.v 13))) (.mul (558406) (.v 14))) (.mul (99223) (.v 15))) (.k 0)
private noncomputable def fg73r720:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def fg73r721:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 15)
private noncomputable def fg73r722:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def fg73r723:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 12))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r724:FQ.R:=.le (.sub (.add (.mul (2) (.v 12)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r725:FQ.R:=.le (.mul (-15) (.k 32)) (.v 15)
private noncomputable def fg73r726:FQ.R:=.le (.add (.mul (2) (.v 12)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fg73r727:FQ.R:=.le (.mul (4) (.k 32)) (.v 14)
private noncomputable def fg73r728:FQ.R:=.le (.mul (30) (.k 32)) (.v 15)
private noncomputable def fg73r729:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def fg73r730:FQ.R:=.le (.mul (-13) (.k 32)) (.v 15)
private noncomputable def fg73r731:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 14))
private noncomputable def fg73r732:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fg73r733:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def fg73r734:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fg73r735:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def fg73r736:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fg73r737:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fg73r738:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fg73r739:FQ.R:=.le (.mul (-12) (.k 32)) (.v 15)
private noncomputable def fg73r740:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fg73r741:FQ.R:=.le (.mul (-9) (.k 32)) (.v 15)
private noncomputable def fg73r742:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def fg73r743:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 10))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r744:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r745:FQ.R:=.le (.mul (-10) (.k 32)) (.v 14)
private noncomputable def fg73r746:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 7))
private noncomputable def fg73r747:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 32))) (.v 13)
private noncomputable def fg73r748:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 15))) (.v 14)
private noncomputable def fg73r749:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 10)) (.k 32))
private noncomputable def fg73r750:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def fg73r751:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fg73r752:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def fg73r753:FQ.R:=.eq (.v 10) (.mul (2) (.k 64))
private noncomputable def fg73r754:FQ.R:=.eq (.v 10) (.mul (3) (.k 64))
private noncomputable def fg73r755:FQ.R:=.le (.mul (4) (.k 64)) (.v 10)
private noncomputable def fg73r756:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def fg73r757:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fg73r758:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def fg73r759:FQ.R:=.le (.v 15) (.mul (2) (.k 64))
private noncomputable def fg73r760:FQ.R:=.le (.mul (2) (.k 64)) (.v 12)
private noncomputable def fg73r761:FQ.R:=.le (.mul (2) (.k 64)) (.v 14)
private noncomputable def fg73r762:FQ.R:=.le (.v 15) (.mul (3) (.k 64))
private noncomputable def fg73r763:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fg73r764:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 12)
private noncomputable def fg73r765:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 64))) (.v 13)
private noncomputable def fg73r766:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) (.v 15))) (.v 14)
private noncomputable def fg73r767:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def fg73r768:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fg73r769:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def fg73r770:FQ.R:=.le (.mul (0) (.k 64)) (.v 14)
private noncomputable def fg73r771:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def fg73r772:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r773:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fg73r774:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def fg73r775:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r776:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 64))
private noncomputable def fg73r777:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 64))
private noncomputable def fg73r778:FQ.R:=.le (.mul (11) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r779:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 64))
private noncomputable def fg73r780:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 64))
private noncomputable def fg73r781:FQ.R:=.le (.mul (17) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r782:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10002246) (.sub (.v 0) (.v 1))) (.mul (350) (.v 1))) (.mul (-9390837) (.v 2))) (.mul (3883132) (.v 3))) (.mul (3899354) (.sub (.v 4) (.v 5)))) (.mul (9237464) (.v 6))) (.mul (-1811685) (.sub (.v 7) (.v 5)))) (.mul (727739) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1053748) (.v 11))) (.mul (50) (.v 6))) (.mul (5000000000) (.v 10))) (.mul (-2819822) (.v 12))) (.mul (361264) (.v 13))) (.mul (265927) (.v 14))) (.mul (58539) (.v 15))) (.k 0)
private noncomputable def fg73r783:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def fg73r784:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fg73r785:FQ.R:=.le (.mul (1) (.k 64)) (.v 14)
private noncomputable def fg73r786:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def fg73r787:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def fg73r788:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 64))
private noncomputable def fg73r789:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def fg73r790:FQ.R:=.le (.mul (2) (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r791:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fg73r792:FQ.R:=.le (.add (.k 33) (.k 1)) (.v 4)
private noncomputable def fg73r793:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def fg73r794:FQ.R:=.le (.mul (1) (.k 32)) (.v 14)
private noncomputable def fg73r795:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def fg73r796:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 32))
private noncomputable def fg73r797:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 32))
private noncomputable def fg73r798:FQ.R:=.le (.mul (11) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r799:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 32))
private noncomputable def fg73r800:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 32))
private noncomputable def fg73r801:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def fg73r802:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def fg73r803:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 14) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r804:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def fg73r805:FQ.R:=.le (.mul (2) (.v 15)) (.v 12)
private noncomputable def fg73r806:FQ.R:=.le (.mul (0) (.v 15)) (.v 13)
private noncomputable def fg73r807:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def fg73r808:FQ.R:=.le (.mul (7) (.v 15)) (.v 13)
private noncomputable def fg73r809:FQ.R:=.le (.sub (.v 10) (.v 15)) (.v 8)
private noncomputable def fg73r810:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 12)
private noncomputable def fg73r811:FQ.R:=.le (.mul (2) (.v 15)) (.v 10)
private noncomputable def fg73r812:FQ.R:=.le (.add (.mul (-4) (.v 15)) (.mul (2) (.v 16))) (.v 13)
private noncomputable def fg73r813:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fg73r814:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fg73r815:FQ.R:=.le (.k 128) (.v 16)
private noncomputable def fg73r816:FQ.R:=.eq (.v 10) (.v 16)
private noncomputable def fg73r817:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 16))
private noncomputable def fg73r818:FQ.R:=.le (.mul (-6) (.v 16)) (.v 13)
private noncomputable def fg73r819:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fg73r820:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fg73r821:FQ.R:=.le (.mul (-10) (.k 32)) (.v 15)
private noncomputable def fg73r822:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 8) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r823:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r824:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def fg73r825:FQ.R:=.le (.mul (2) (.k 32)) (.v 14)
private noncomputable def fg73r826:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def fg73r827:FQ.R:=.le (.mul (6) (.k 32)) (.v 15)
private noncomputable def fg73r828:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 14)
private noncomputable def fg73r829:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def fg73r830:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 12)) (.k 32))
private noncomputable def fg73r831:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def fg73r832:FQ.R:=.le (.mul (4) (.v 12)) (.v 16)
private noncomputable def fg73r833:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r834:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 12)
private noncomputable def fg73r835:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 32))) (.v 13)
private noncomputable def fg73r836:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 16))) (.v 14)
private noncomputable def fg73r837:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fg73r838:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fg73r839:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fg73r840:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fg73r841:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def fg73r842:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def fg73r843:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def fg73r844:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul (3) (.v 16))) (.v 14)
private noncomputable def fg73r845:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 28))
private noncomputable def fg73r846:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 13)
private noncomputable def fg73r847:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def fg73r848:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (2) (.v 16))) (.v 14)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩,⟨[fg73r0,fg73r4],[1,1]⟩,⟨[fg73r5,fg73r6],[1,1]⟩,⟨[fg73r7,fg73r4],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r8,fg73r4,fg73r9],[1,1,1]⟩,⟨[fg73r10,fg73r11,fg73r12],[1,1,1]⟩,⟨[fg73r13,fg73r3,fg73r12],[1,1,1]⟩,⟨[fg73r13,fg73r0,fg73r14],[1,1,1]⟩,⟨[fg73r15,fg73r16,fg73r17],[1,1,1]⟩,⟨[fg73r1,fg73r18,fg73r19],[1,1,1]⟩,⟨[fg73r8,fg73r9,fg73r4],[1,1,1]⟩,⟨[fg73r13,fg73r7,fg73r12],[1,1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 2 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r1,fg73r20,fg73r21,fg73r22],[2,1,3,2]⟩,⟨[fg73r23,fg73r24],[1,1]⟩,⟨[fg73r25,fg73r26,fg73r27,fg73r28],[2,5,2,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 3 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r1,fg73r29,fg73r30,fg73r31,fg73r32],[3,2,1,1,2]⟩,⟨[fg73r33,fg73r4,fg73r34,fg73r35],[1,-1,1,1]⟩,⟨[fg73r1,fg73r29,fg73r31,fg73r30,fg73r32],[3,2,1,1,2]⟩]
private theorem fg73k3:WidePrice73.allOkay73 4 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r1,fg73r36,fg73r37,fg73r38,fg73r39],[1,2,2,1,1]⟩,⟨[fg73r40,fg73r41,fg73r42,fg73r43,fg73r44,fg73r45],[1,1,2,1,1,1]⟩,⟨[fg73r46,fg73r47,fg73r48,fg73r49],[1,1,1,1]⟩,⟨[fg73r50,fg73r51,fg73r52,fg73r53,fg73r54],[1,4,4,-4,4]⟩,⟨[fg73r55,fg73r51,fg73r53,fg73r54,fg73r52],[1,4,-4,4,4]⟩,⟨[fg73r46,fg73r56,fg73r57,fg73r44,fg73r30,fg73r58],[4,1,1,1,2,3]⟩,⟨[fg73r46,fg73r59,fg73r60,fg73r61,fg73r62,fg73r63],[4,8,-4,1,4,8]⟩,⟨[fg73r64,fg73r53,fg73r54,fg73r51,fg73r65],[1,-4,4,4,4]⟩,⟨[fg73r66,fg73r67,fg73r68,fg73r69,fg73r70,fg73r71],[12,1,6,-6,2,10]⟩]
private theorem fg73k4:WidePrice73.allOkay73 5 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r1,fg73r72,fg73r73,fg73r74,fg73r75],[8,1,2,2,2]⟩,⟨[fg73r1,fg73r76,fg73r77,fg73r78,fg73r79,fg73r80],[4,3,2,2,3,6]⟩,⟨[fg73r1,fg73r76,fg73r77,fg73r78,fg73r81,fg73r82],[4,3,2,2,3,6]⟩,⟨[fg73r1,fg73r76,fg73r77,fg73r78,fg73r83,fg73r84],[4,3,2,2,3,6]⟩,⟨[fg73r1,fg73r76,fg73r77,fg73r78,fg73r85,fg73r86],[4,3,2,2,3,6]⟩,⟨[fg73r1,fg73r76,fg73r77,fg73r78,fg73r87,fg73r88],[4,3,2,2,3,6]⟩,⟨[fg73r1,fg73r76,fg73r77,fg73r78,fg73r89,fg73r90],[4,3,2,2,3,6]⟩,⟨[fg73r1,fg73r72,fg73r91,fg73r92,fg73r93],[8,1,2,2,2]⟩,⟨[fg73r1,fg73r56,fg73r94,fg73r95,fg73r69,fg73r96],[2,1,1,1,-3,1]⟩,⟨[fg73r46,fg73r97,fg73r98,fg73r27,fg73r99,fg73r100,fg73r101],[1,1,-1,-1,1,1,3]⟩,⟨[fg73r46,fg73r47,fg73r48,fg73r102,fg73r103],[4,4,4,1,4]⟩,⟨[fg73r46,fg73r104,fg73r105,fg73r106,fg73r107,fg73r108,fg73r109],[6,1,6,6,-7,5,11]⟩,⟨[fg73r1,fg73r59,fg73r110,fg73r111,fg73r112,fg73r53,fg73r113],[10,12,-6,1,10,-6,2]⟩,⟨[fg73r46,fg73r47,fg73r48,fg73r114,fg73r103],[4,4,4,1,4]⟩,⟨[fg73r1,fg73r59,fg73r110,fg73r115,fg73r53,fg73r113,fg73r116],[10,12,-6,1,-6,2,10]⟩,⟨[fg73r1,fg73r59,fg73r110,fg73r111,fg73r53,fg73r113,fg73r112],[10,12,-6,1,-6,2,10]⟩,⟨[fg73r1,fg73r56,fg73r117,fg73r118,fg73r119,fg73r120,fg73r121],[19,6,8,2,3,3,12]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r123,fg73r124,fg73r125,fg73r126],[5,3,3,3,4,1,6]⟩,⟨[fg73r46,fg73r47,fg73r48,fg73r127,fg73r128],[4,4,4,1,4]⟩,⟨[fg73r46,fg73r56,fg73r57,fg73r129,fg73r44,fg73r130,fg73r30],[7,1,1,3,1,3,2]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r123,fg73r131,fg73r132,fg73r133],[5,3,3,3,1,-4,6]⟩,⟨[fg73r46,fg73r47,fg73r48,fg73r134,fg73r135],[4,4,4,1,4]⟩]
private theorem fg73k5:WidePrice73.allOkay73 6 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r136,fg73r76,fg73r137,fg73r138,fg73r139,fg73r140,fg73r141],[5,6,3,4,4,6,16]⟩,⟨[fg73r46,fg73r142,fg73r143,fg73r144,fg73r145,fg73r146,fg73r147,fg73r148],[8,4,2,-1,2,3,4,2]⟩,⟨[fg73r46,fg73r149,fg73r150,fg73r151,fg73r152,fg73r153],[3,3,1,2,1,2]⟩,⟨[fg73r1,fg73r29,fg73r154,fg73r69,fg73r155,fg73r156,fg73r157,fg73r158],[2,2,-1,-6,2,1,3,2]⟩,⟨[fg73r46,fg73r149,fg73r150,fg73r151,fg73r159,fg73r153],[3,3,1,2,1,2]⟩,⟨[fg73r46,fg73r97,fg73r160,fg73r161,fg73r162,fg73r163,fg73r164],[3,1,1,2,1,3,2]⟩,⟨[fg73r46,fg73r56,fg73r57,fg73r165,fg73r166,fg73r167,fg73r168,fg73r169],[28,4,4,12,-3,12,8,20]⟩]
private theorem fg73k6:WidePrice73.allOkay73 7 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r1,fg73r56,fg73r122,fg73r123,fg73r170,fg73r171,fg73r172,fg73r173],[2,7,3,1,1,1,2,3]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r174,fg73r175,fg73r176,fg73r177,fg73r178],[1,5,5,5,-5,1,5,3]⟩,⟨[fg73r46,fg73r179,fg73r180,fg73r181,fg73r182,fg73r183,fg73r184,fg73r185],[5,5,5,-2,1,5,12,3]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r160,fg73r186,fg73r187,fg73r188,fg73r189,fg73r190],[2,5,5,2,1,8,5,8,2]⟩,⟨[fg73r46,fg73r191,fg73r149,fg73r150,fg73r151,fg73r187,fg73r153,fg73r192,fg73r189],[12,8,4,4,9,2,6,3,2]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r195,fg73r196,fg73r197,fg73r198],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r195,fg73r196,fg73r197,fg73r199],[14,6,1,2,2,5,-1,2,2]⟩,⟨[fg73r46,fg73r142,fg73r180,fg73r200,fg73r201,fg73r202,fg73r203],[3,1,3,1,2,2,1]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r204,fg73r205,fg73r206,fg73r207],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r204,fg73r205,fg73r206,fg73r208],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r209,fg73r205,fg73r206,fg73r210],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r209,fg73r205,fg73r206,fg73r211],[14,6,1,2,2,2,5,-1,1]⟩,⟨[fg73r46,fg73r191,fg73r149,fg73r150,fg73r151,fg73r212,fg73r213,fg73r214],[12,8,4,4,12,8,-3,12]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r204,fg73r206,fg73r215,fg73r216],[14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r46,fg73r191,fg73r149,fg73r150,fg73r151,fg73r212,fg73r217,fg73r218],[12,8,4,4,12,8,3,12]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r204,fg73r206,fg73r219,fg73r220],[14,6,6,2,2,12,-6,1,10]⟩]
private theorem fg73k7:WidePrice73.allOkay73 8 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r46,fg73r221,fg73r222,fg73r223,fg73r224,fg73r225,fg73r226,fg73r30,fg73r227,fg73r228],[30,25,30,-2,6,15,20,12,2,30]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r174,fg73r175,fg73r176,fg73r229,fg73r230,fg73r231,fg73r232],[7,5,5,5,-5,1,3,5,9,3]⟩,⟨[fg73r46,fg73r56,fg73r57,fg73r165,fg73r233,fg73r234,fg73r235,fg73r236,fg73r237,fg73r119],[7,1,1,3,2,1,5,4,2,3]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r238,fg73r239,fg73r240,fg73r241,fg73r242],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[fg73r46,fg73r191,fg73r193,fg73r123,fg73r194,fg73r238,fg73r239,fg73r240,fg73r241,fg73r243],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r123,fg73r244,fg73r245,fg73r246,fg73r247,fg73r248,fg73r249],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r46,fg73r56,fg73r57,fg73r165,fg73r233,fg73r236,fg73r250,fg73r251,fg73r237,fg73r252],[14,2,2,6,2,4,-1,6,2,8]⟩,⟨[fg73r1,fg73r56,fg73r193,fg73r253,fg73r204,fg73r254,fg73r255,fg73r256,fg73r257],[7,5,2,2,6,-3,1,1,3]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r123,fg73r244,fg73r245,fg73r246,fg73r247,fg73r258,fg73r259],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[fg73r46,fg73r56,fg73r193,fg73r260,fg73r204,fg73r261,fg73r262,fg73r263,fg73r264,fg73r265],[14,6,2,2,12,6,-6,1,6,16]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r123,fg73r170,fg73r204,fg73r254,fg73r263,fg73r266,fg73r267],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[fg73r1,fg73r56,fg73r193,fg73r253,fg73r204,fg73r254,fg73r263,fg73r266,fg73r257],[7,5,2,2,6,-3,1,1,3]⟩,⟨[fg73r1,fg73r56,fg73r122,fg73r123,fg73r244,fg73r245,fg73r268,fg73r269,fg73r270,fg73r271],[10,14,6,6,2,2,12,1,6,10]⟩,⟨[fg73r46,fg73r56,fg73r193,fg73r260,fg73r204,fg73r261,fg73r262,fg73r255,fg73r272,fg73r273],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem fg73k8:WidePrice73.allOkay73 9 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r274,fg73r275,fg73r46,fg73r193,fg73r276,fg73r277,fg73r278,fg73r279,fg73r280,fg73r281,fg73r282,fg73r283],[1,8341254,6980817,6853778,59186605,15487120,2704093,10006220534,4994591814,1549786,21297827,-3003201]⟩,⟨[fg73r284,fg73r275,fg73r193,fg73r276,fg73r277,fg73r285,fg73r286,fg73r287,fg73r281,fg73r282,fg73r283,fg73r288],[6,15498654,44212914,162410474,32139700,10035043,12317274,64275800,2529891,14517678,6771152,30024634548]⟩,⟨[fg73r284,fg73r275,fg73r289,fg73r193,fg73r244,fg73r277,fg73r290,fg73r280,fg73r291,fg73r287,fg73r283,fg73r292,fg73r293],[2,5166218,94406886,323354314,66536652,64850058,10007368219,843297,4105758,124859690,-55252064,4105758,161677006]⟩,⟨[fg73r284,fg73r275,fg73r46,fg73r276,fg73r290,fg73r279,fg73r286,fg73r281,fg73r283,fg73r184,fg73r294],[1,2583109,2420213,32425029,5004105758,29609507,2052879,15226402,8904755,18488863,18489463]⟩,⟨[fg73r284,fg73r275,fg73r276,fg73r290,fg73r279,fg73r291,fg73r281,fg73r282,fg73r283,fg73r292,fg73r44,fg73r295],[1,2583109,32425029,5004105758,24769081,16069250,12806189,2420213,-25653958,16069250,16069850,14016371]⟩,⟨[fg73r284,fg73r275,fg73r193,fg73r296,fg73r276,fg73r277,fg73r290,fg73r280,fg73r291,fg73r283,fg73r292,fg73r297,fg73r298],[6,15498654,906,51225058,161677006,32873168,30022104657,2529891,12317274,-4079186,12317274,53425462,37932950]⟩,⟨[fg73r284,fg73r275,fg73r193,fg73r276,fg73r290,fg73r280,fg73r291,fg73r287,fg73r282,fg73r283,fg73r292,fg73r299,fg73r141],[2,5166218,35403361,64850058,10007368219,843297,3262461,28876039,33716465,-22431877,3262461,843297,32139700]⟩,⟨[fg73r284,fg73r275,fg73r193,fg73r276,fg73r277,fg73r290,fg73r280,fg73r291,fg73r287,fg73r283,fg73r300,fg73r301,fg73r30],[2,5166218,40133656,47203443,17646615,10007368219,843297,4105758,30452804,30617797,34560660,19333209,20066677]⟩,⟨[fg73r284,fg73r275,fg73r276,fg73r290,fg73r280,fg73r291,fg73r302,fg73r283,fg73r301,fg73r303,fg73r58,fg73r298,fg73r304],[6,15498654,194550174,30022104657,2529891,71535239,7260639,-25367348,32137300,32140900,182716824,91358412,59217965]⟩,⟨[fg73r284,fg73r275,fg73r305,fg73r276,fg73r277,fg73r290,fg73r280,fg73r287,fg73r283,fg73r303,fg73r58,fg73r306],[2,5166218,22243386,58325136,6524922,10007368219,843297,8209418,11284588,17404160,26596502,4105758]⟩,⟨[fg73r284,fg73r275,fg73r296,fg73r276,fg73r290,fg73r286,fg73r307,fg73r308,fg73r119,fg73r309,fg73r310,fg73r311],[1,2583109,7164495,32425029,5004105758,2052879,9584708,4118893,843297,15226402,5642294,8904755]⟩,⟨[fg73r284,fg73r275,fg73r289,fg73r193,fg73r296,fg73r276,fg73r279,fg73r280,fg73r286,fg73r291,fg73r282,fg73r302,fg73r312],[2,5166218,1200,32140900,32138500,64850058,20014736438,10008211516,843297,3262461,30454004,3262461,9584708]⟩,⟨[fg73r284,fg73r275,fg73r305,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r286,fg73r287,fg73r313,fg73r314],[3,7749327,7258839,21019807,78785624,18489463,30022104657,15012317274,6158637,38420367,8702080,8463441]⟩]
private theorem fg73k9:WidePrice73.allOkay73 12 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r274,fg73r275,fg73r46,fg73r193,fg73r276,fg73r277,fg73r278,fg73r279,fg73r280,fg73r315,fg73r282,fg73r316,fg73r317],[2,16682508,10862062,1309268,121472782,27874668,5408186,20006241924,9989183628,6102773,45695226,6199144,6102773]⟩,⟨[fg73r274,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r278,fg73r279,fg73r280,fg73r315,fg73r287,fg73r313,fg73r318],[3,25023762,37209803,47626129,156261988,67759187,8112279,30009362886,14983775442,29766618,31333036,25947185,29766618]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r46,fg73r244,fg73r276,fg73r277,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r316],[1,2583109,3943164,6492,1529893,27632675,4792354,10007368219,5004105758,2052879,50,11283388,4112401]⟩,⟨[fg73r319,fg73r305,fg73r193,fg73r277,fg73r279,fg73r280,fg73r286,fg73r322,fg73r320,fg73r321,fg73r323,fg73r324,fg73r325,fg73r326],[1,18040725,103352021,12983317,10007368219,5004105758,2052879,2583109,22024871,42988133,9720856,39902200,-9720856,17911819]⟩,⟨[fg73r319,fg73r46,fg73r327,fg73r276,fg73r279,fg73r280,fg73r328,fg73r286,fg73r322,fg73r320,fg73r321,fg73r325,fg73r329,fg73r330],[1,17646765,750,32425029,10053046975,5004105758,15226252,2052879,2583109,33037163,15226552,-15227002,33716465,4792354]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r193,fg73r276,fg73r277,fg73r328,fg73r291,fg73r321,fg73r325,fg73r331,fg73r332,fg73r333,fg73r288],[1,2583109,647983,18404428,23925638,8499391,281099,2052879,14578569,1771780,3707037,8780490,3543510,5004105758]⟩,⟨[fg73r319,fg73r275,fg73r305,fg73r193,fg73r296,fg73r279,fg73r280,fg73r286,fg73r320,fg73r323,fg73r325,fg73r331,fg73r332,fg73r334],[2,5166218,3942950,128804140,60009632,20014736438,10008211516,4105758,64850158,32425029,-32425029,22840321,27871132,66821083]⟩,⟨[fg73r319,fg73r275,fg73r276,fg73r277,fg73r290,fg73r280,fg73r320,fg73r321,fg73r325,fg73r331,fg73r335,fg73r299,fg73r336,fg73r337],[6,15498654,161677157,32873017,30022104657,2529891,131501368,51224756,-65750534,4118893,65750534,12317274,40134556,78068261]⟩,⟨[fg73r319,fg73r275,fg73r193,fg73r276,fg73r277,fg73r290,fg73r280,fg73r291,fg73r321,fg73r325,fg73r331,fg73r333,fg73r336,fg73r338],[2,5166218,39033904,47386735,17463323,10007368219,843297,4105758,30086220,4105758,7878615,8211416,366884,19516801]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r46,fg73r276,fg73r277,fg73r290,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r339,fg73r304],[2,5166218,27395718,8237786,55265350,9584708,10007368219,843297,8224802,22566776,8224802,16449504,19509390,4119044]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r193,fg73r276,fg73r277,fg73r290,fg73r280,fg73r340,fg73r320,fg73r321,fg73r325,fg73r331,fg73r306],[2,5166218,8320358,15173482,51363472,13486586,10007368219,843297,3480832,6961764,22132746,-3480832,3901878,7586590]⟩,⟨[fg73r319,fg73r275,fg73r305,fg73r193,fg73r56,fg73r276,fg73r277,fg73r290,fg73r280,fg73r291,fg73r320,fg73r325,fg73r331,fg73r341],[2,5166218,45412796,46146866,8213614,36817316,36246356,10007368219,843297,4105758,67654484,-33827192,26661648,37932950]⟩,⟨[fg73r319,fg73r305,fg73r193,fg73r277,fg73r279,fg73r280,fg73r286,fg73r321,fg73r323,fg73r324,fg73r325,fg73r331,fg73r342,fg73r343],[1,18040725,103352021,12983317,10007368219,5004105758,2052879,42988133,9720856,39902200,-9720856,17911819,-22024871,-2583109]⟩,⟨[fg73r319,fg73r275,fg73r46,fg73r276,fg73r328,fg73r286,fg73r291,fg73r321,fg73r344,fg73r325,fg73r345,fg73r333,fg73r58,fg73r288],[6,15498654,38447660,194550174,1686594,843297,11473977,125075777,33716465,110936778,28754124,87007396,55954453,30024634548]⟩,⟨[fg73r319,fg73r275,fg73r276,fg73r290,fg73r280,fg73r286,fg73r340,fg73r325,fg73r345,fg73r333,fg73r58,fg73r346,fg73r347,fg73r348],[8,20664872,259400232,40029472876,3373188,78800674,62377642,42769031,38338832,85537662,233941580,95465821,9680852,45708299]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r46,fg73r276,fg73r290,fg73r280,fg73r291,fg73r325,fg73r345,fg73r333,fg73r58,fg73r346,fg73r349],[2,5166218,32139698,4840426,64850058,10007368219,843297,4105758,20542342,9584708,41084584,60905608,16436584,18123178]⟩,⟨[fg73r319,fg73r275,fg73r305,fg73r276,fg73r290,fg73r280,fg73r286,fg73r291,fg73r344,fg73r325,fg73r345,fg73r333,fg73r58,fg73r350],[12,30997308,9732797,389100348,60044209314,5059782,5059782,19574766,67432930,221873556,57508248,174014792,452061765,86628117]⟩,⟨[fg73r319,fg73r275,fg73r276,fg73r290,fg73r280,fg73r291,fg73r321,fg73r344,fg73r325,fg73r345,fg73r333,fg73r58,fg73r299,fg73r351],[2,5166218,64850058,10007368219,843297,3262461,48099869,17646765,56202756,19196623,41818352,12805739,843297,19223830]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r276,fg73r290,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r352,fg73r58,fg73r299,fg73r353],[18,46495962,113983084,583650522,90008125775,7589673,14815100,160094852,14815100,146005692,29094098,388055620,22136722,172524744]⟩,⟨[fg73r319,fg73r275,fg73r46,fg73r276,fg73r290,fg73r286,fg73r321,fg73r325,fg73r354,fg73r345,fg73r333,fg73r308,fg73r355,fg73r119],[3,7749327,19223830,97275087,15012317274,6158637,45679656,21751924,33716465,14377062,43503698,-89187104,21751924,2529891]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r276,fg73r279,fg73r328,fg73r286,fg73r321,fg73r344,fg73r325,fg73r345,fg73r333,fg73r356,fg73r288],[6,15498654,38447660,194550174,283206339,96088707,12317274,86628117,33716465,110936778,28754124,87007396,105876090,30024634548]⟩,⟨[fg73r319,fg73r275,fg73r276,fg73r290,fg73r279,fg73r328,fg73r286,fg73r321,fg73r344,fg73r325,fg73r345,fg73r333,fg73r356,fg73r348],[4,10332436,129700116,20016423032,159968481,54447223,8211516,67363993,25681615,73957852,19169416,45189044,51360230,19223830]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r46,fg73r276,fg73r290,fg73r279,fg73r328,fg73r286,fg73r325,fg73r345,fg73r333,fg73r356,fg73r349],[1,2583109,48943017,2420213,32425029,5004105758,90515115,30452804,2052879,18489463,4792354,36978876,48942267,33716465]⟩,⟨[fg73r319,fg73r275,fg73r305,fg73r276,fg73r290,fg73r279,fg73r328,fg73r286,fg73r344,fg73r325,fg73r345,fg73r333,fg73r356,fg73r350],[12,30997308,9732797,389100348,60049269096,1346065731,452061765,24634548,67432930,221873556,57508248,174014792,471636531,86628117]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r276,fg73r152,fg73r291,fg73r321,fg73r344,fg73r357,fg73r345,fg73r333,fg73r358,fg73r58,fg73r288],[15,38746635,96119150,486375435,12649455,30793185,244304487,1088579,55468389,71885310,217518490,34058922,212487573,75061586370]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r193,fg73r276,fg73r290,fg73r280,fg73r291,fg73r321,fg73r325,fg73r345,fg73r333,fg73r358,fg73r347],[6,15498654,105880590,5060688,194550174,30022104657,2529891,12317274,120344582,43503848,28754124,87007396,36246356,67432930]⟩,⟨[fg73r319,fg73r275,fg73r46,fg73r276,fg73r290,fg73r280,fg73r291,fg73r325,fg73r345,fg73r333,fg73r358,fg73r58,fg73r341,fg73r346],[18,46495962,91416598,583650522,90066313971,7589673,36951822,130511544,86262372,261022188,108739068,572076854,23926382,226225172]⟩,⟨[fg73r319,fg73r275,fg73r305,fg73r276,fg73r290,fg73r280,fg73r291,fg73r325,fg73r357,fg73r345,fg73r333,fg73r358,fg73r58,fg73r350],[18,46495962,31457428,583650522,90066313971,7589673,36951822,-4354316,67432930,86262372,261022188,41306138,694950880,146800408]⟩,⟨[fg73r319,fg73r275,fg73r276,fg73r290,fg73r280,fg73r340,fg73r321,fg73r325,fg73r357,fg73r345,fg73r333,fg73r58,fg73r306,fg73r359],[6,15498654,194550174,30022104657,2529891,17471297,113886797,-17471297,25681615,28754124,67783566,68830027,29788571,28835745]⟩,⟨[fg73r319,fg73r275,fg73r276,fg73r290,fg73r280,fg73r291,fg73r321,fg73r325,fg73r357,fg73r345,fg73r333,fg73r58,fg73r360,fg73r352],[10,25831090,324250290,49977263953,4216485,20528790,199740852,20528790,3084597,47923540,172549752,104787188,41306138,29788571]⟩,⟨[fg73r319,fg73r275,fg73r289,fg73r276,fg73r290,fg73r280,fg73r291,fg73r321,fg73r325,fg73r357,fg73r345,fg73r333,fg73r58,fg73r361],[18,46495962,115342980,583650522,90066313971,7589673,36951822,293600816,-4354316,67432930,86262372,261022188,254549656,41306138]⟩,⟨[fg73r319,fg73r289,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r286,fg73r321,fg73r344,fg73r325,fg73r354,fg73r342,fg73r343],[1,4810492,6113080,27632675,4792354,10007368219,5004105758,2052879,11276896,860836,2582508,1529893,-861487,-2583109]⟩]
private theorem fg73k10:WidePrice73.allOkay73 13 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r319,fg73r289,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r286,fg73r321,fg73r344,fg73r325,fg73r354,fg73r362,fg73r363],[3,14431476,18339240,82898025,14377062,30022104657,15012317274,6158637,33830688,2582508,7747524,4589679,-1352,2583109]⟩,⟨[fg73r319,fg73r289,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r286,fg73r322,fg73r321,fg73r344,fg73r325,fg73r354,fg73r364],[1,4810492,6113080,27632675,4792354,10007368219,5004105758,2052879,1721622,11276896,860836,2582508,1529893,861487]⟩,⟨[fg73r365,fg73r327,fg73r46,fg73r193,fg73r276,fg73r277,fg73r290,fg73r279,fg73r366,fg73r281,fg73r282,fg73r283,fg73r275,fg73r367],[1,3806295,8372054,1199,15675475,300,1827018,10004981890,5000000000,4981590,7303372,-6142106,317628,304500]⟩,⟨[fg73r368,fg73r327,fg73r46,fg73r193,fg73r276,fg73r277,fg73r290,fg73r279,fg73r366,fg73r281,fg73r282,fg73r283,fg73r275,fg73r367],[1,3846279,8451805,1199,15675475,300,1846210,10005061641,5000000000,5061341,7223621,-6142106,304833,307698]⟩,⟨[fg73r369,fg73r327,fg73r289,fg73r296,fg73r244,fg73r276,fg73r277,fg73r290,fg73r279,fg73r281,fg73r283,fg73r275,fg73r367,fg73r370],[3,12401061,3792189,11850143,5926873,88024073,9874963,5952498,24222309,20274219,-4583206,1435917,992073,15000000000]⟩,⟨[fg73r369,fg73r327,fg73r289,fg73r193,fg73r296,fg73r277,fg73r290,fg73r371,fg73r285,fg73r366,fg73r283,fg73r275,fg73r367,fg73r293],[2,8267374,65162090,325064000,125265526,65266024,3968332,9994557957,76150110,5442043,-61738186,957278,661382,176048146]⟩,⟨[fg73r369,fg73r327,fg73r46,fg73r244,fg73r276,fg73r290,fg73r371,fg73r285,fg73r366,fg73r282,fg73r275,fg73r367,fg73r294,fg73r58],[2,8267374,1738684,3423904,65266024,3968332,9994557957,7460182,5442043,3527838,957278,661382,16222088,54209946]⟩,⟨[fg73r369,fg73r327,fg73r289,fg73r296,fg73r244,fg73r276,fg73r277,fg73r279,fg73r281,fg73r283,fg73r275,fg73r372,fg73r373,fg73r370],[3,12401061,3792189,11850143,5926873,88024073,9874963,24222309,20274219,-4583206,1435917,5952498,992073,15000000000]⟩,⟨[fg73r369,fg73r327,fg73r289,fg73r193,fg73r296,fg73r277,fg73r371,fg73r285,fg73r366,fg73r283,fg73r275,fg73r372,fg73r373,fg73r293],[2,8267374,65162090,325064000,125265526,65266024,9994557957,76150110,5442043,-61738186,957278,3968332,661382,176048146]⟩,⟨[fg73r369,fg73r327,fg73r46,fg73r244,fg73r276,fg73r371,fg73r285,fg73r366,fg73r282,fg73r275,fg73r372,fg73r373,fg73r294,fg73r58],[2,8267374,1738684,3423904,65266024,9994557957,7460182,5442043,3527838,957278,3968332,661382,16222088,54209946]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r289,fg73r296,fg73r244,fg73r276,fg73r290,fg73r279,fg73r366,fg73r281,fg73r282,fg73r375,fg73r376],[2,8267374,957278,12403089,14483404,7242903,65266024,3968332,19996398280,10000000000,3641183,19749926,-4055522,661382]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r289,fg73r296,fg73r244,fg73r276,fg73r279,fg73r366,fg73r281,fg73r282,fg73r375,fg73r372,fg73r373],[2,8267374,957278,12403089,14483404,7242903,65266024,19996398280,10000000000,3641183,19749926,-4055522,3968332,661382]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r289,fg73r296,fg73r244,fg73r276,fg73r290,fg73r279,fg73r366,fg73r281,fg73r282,fg73r377,fg73r373],[2,8267374,957278,12403089,14483404,7242903,65266024,3968332,19996398280,10000000000,3641183,19749926,4055522,661382]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r289,fg73r296,fg73r276,fg73r277,fg73r290,fg73r378,fg73r379,fg73r376,fg73r380,fg73r58,fg73r370],[4,16534748,1914556,5702692,23056248,124621488,5910560,7936664,21768172,286279,1322764,27678732,75832756,20000000000]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r289,fg73r193,fg73r296,fg73r277,fg73r290,fg73r371,fg73r366,fg73r379,fg73r376,fg73r380,fg73r293],[4,16534748,1914556,130324180,650128000,250531052,130532048,7936664,19989115914,10884086,-30869093,1322764,152300220,352096292]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r46,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r379,fg73r376,fg73r380,fg73r58,fg73r294],[2,8267374,957278,5058654,65162090,103934,3968332,9994557957,5442043,855976,661382,10988020,60849886,19438124]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r46,fg73r276,fg73r290,fg73r371,fg73r379,fg73r376,fg73r381,fg73r308,fg73r382,fg73r119,fg73r309],[2,8267374,957278,5266522,65266024,3968332,10000000000,3602981,661382,26201092,61265622,15317006,10884086,10988020]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r46,fg73r276,fg73r290,fg73r279,fg73r366,fg73r379,fg73r376,fg73r380,fg73r383,fg73r384,fg73r58],[1,4133687,478639,2633261,32633012,1984166,9994557957,5000000000,427988,330691,5494010,9874963,9822996,20809815]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r289,fg73r46,fg73r276,fg73r290,fg73r279,fg73r366,fg73r385,fg73r379,fg73r376,fg73r383,fg73r386],[1,4133687,478639,9822996,2633261,32633012,1984166,10025190768,5000000000,30632811,-2027761,330691,9874963,15317006]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r193,fg73r296,fg73r276,fg73r279,fg73r366,fg73r287,fg73r307,fg73r313,fg73r379,fg73r372,fg73r373],[2,8267374,957278,3601720,14379470,65266024,19989115914,10000000000,10988020,19749926,10884086,3602981,3968332,661382]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r296,fg73r276,fg73r277,fg73r290,fg73r279,fg73r366,fg73r287,fg73r307,fg73r313,fg73r387,fg73r388],[2,8267374,957278,14379470,63465164,1800860,3968332,19989115914,10000000000,10988020,14347346,12684946,3602981,661382]⟩]
private theorem fg73k11:WidePrice73.allOkay73 13 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r390,fg73r276,fg73r278,fg73r279,fg73r280,fg73r391,fg73r392,fg73r58,fg73r311,fg73r393],[1,8341254,22847563,5431031,53821853,74673725,2704093,10003120962,4994591814,9922256,50,100789928,13937334,9922206]⟩,⟨[fg73r389,fg73r275,fg73r46,fg73r244,fg73r276,fg73r278,fg73r285,fg73r279,fg73r280,fg73r391,fg73r392,fg73r58,fg73r311,fg73r394],[2,16682508,118505768,61948580,149347450,5408186,45695126,20006241924,9989183628,100,100,201579856,135518374,33977441]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r193,fg73r277,fg73r279,fg73r280,fg73r391,fg73r392,fg73r395,fg73r396,fg73r304,fg73r30,fg73r11],[3,25023762,68542689,254969396,139334795,30009362886,14983775442,150,150,37878897,113747351,8112279,100979473,84686380]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r276,fg73r277,fg73r285,fg73r279,fg73r280,fg73r391,fg73r392,fg73r58,fg73r395,fg73r304,fg73r32],[6,50047524,52741892,429453648,135518374,84343486,60018725772,29967550884,300,300,62666072,33586051,16224558,116929672]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r279,fg73r280,fg73r391,fg73r392,fg73r58,fg73r395,fg73r304,fg73r303],[1,8341254,22847563,47602774,66144577,8529148,10003120962,4994591814,50,50,66673336,12626299,2704093,42171743]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r276,fg73r277,fg73r278,fg73r279,fg73r280,fg73r391,fg73r392,fg73r58,fg73r306,fg73r397,fg73r237],[2,16682508,56557188,115370009,33977441,30683629,20006241924,9989183628,100,100,65670092,25275443,10862062,33586051]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r278,fg73r279,fg73r280,fg73r391,fg73r392,fg73r58,fg73r395,fg73r298],[6,50047524,85191008,84480556,312523976,135518374,16224558,60018725772,29967550884,300,300,62666072,33586051,51894370]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r278,fg73r279,fg73r280,fg73r391,fg73r392,fg73r316,fg73r58,fg73r398],[2,16682508,45695126,10862062,121472782,27874668,5408186,20006241924,9989183628,6102873,100,51894370,90081184,6102773]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r378,fg73r391,fg73r392,fg73r308,fg73r295,fg73r393],[1,8341254,22847563,5431031,66144577,8529148,4994591814,56109077,42171743,12626349,50,66673336,2704093,12626299]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r290,fg73r279,fg73r391,fg73r392,fg73r308,fg73r399,fg73r295,fg73r383,fg73r394],[2,16682508,45695126,129322140,149347450,9989183628,27874668,100,100,201579856,118460078,5408186,135518374,33977441]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r391,fg73r392,fg73r308,fg73r395,fg73r295,fg73r400],[3,25023762,26370946,58464836,156261988,67759187,14983775442,41812002,150,150,31333036,37878897,8112279,42171743]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r391,fg73r392,fg73r316,fg73r308,fg73r355,fg73r398],[2,16682508,45695126,10862062,132289154,17058296,9989183628,27874668,5408186,16919245,100,84343486,133346672,5408186,16919145]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r391,fg73r392,fg73r323,fg73r325,fg73r401,fg73r402],[2,16682508,15747442,57064424,31629730,11604420,20006241924,9989183628,5408186,9344582,70711840,53056650,-58464836,30683629,23108966]⟩,⟨[fg73r389,fg73r275,fg73r46,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r391,fg73r392,fg73r325,fg73r58,fg73r401,fg73r403,fg73r404],[16,133460064,282968800,818975440,375804160,160049935392,79913469024,43265488,19761898,109746636,74719038,109422208,44992369,129591956,117984526]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r405,fg73r392,fg73r325,fg73r58,fg73r401,fg73r406,fg73r407],[1,32397989,17685550,51185965,23487760,10003120962,4994591814,2704093,8341254,23299916,-7479306,6838888,8886646,4775213,2814630]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r392,fg73r325,fg73r58,fg73r401,fg73r408,fg73r409],[2,16682508,26594274,35371100,102371930,46975520,20006241924,9989183628,5408186,29917324,-14958612,13677776,12998079,3921166,9550426]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r392,fg73r323,fg73r325,fg73r401,fg73r410,fg73r411],[2,16682508,6907838,57064424,31629730,11604420,20006241924,9989183628,5408186,47602874,53056650,-23801387,23801437,20899065,13764384]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r392,fg73r323,fg73r325,fg73r401,fg73r412,fg73r295],[10,83412540,144132144,138653796,8014528,408415312,169634966,100031209620,49945918140,168687472,84343486,-84343486,84091247,504978,27040930]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r392,fg73r325,fg73r401,fg73r412,fg73r299],[10,83412540,228475630,138653796,8014528,492758798,253978452,100031209620,49945918140,84343486,168687472,-84343486,84091247,504978,57302556]⟩,⟨[fg73r389,fg73r275,fg73r296,fg73r276,fg73r279,fg73r340,fg73r391,fg73r321,fg73r344,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r288],[2,16682508,1032470,149347450,27874668,5408186,214643,10571950,517740,-3854966,27874668,189975436,33977441,101717680,9989183628]⟩,⟨[fg73r389,fg73r275,fg73r46,fg73r276,fg73r290,fg73r279,fg73r340,fg73r391,fg73r344,fg73r325,fg73r58,fg73r413,fg73r414,fg73r346,fg73r347],[6,50047524,42079976,448042350,29967550884,83624004,16224558,643929,85177224,322931118,559562182,101932323,305153040,38446618,45177386]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r276,fg73r290,fg73r279,fg73r340,fg73r391,fg73r344,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r350],[2,16682508,6834680,149347450,9989183628,27874668,5408186,214643,517740,-3854966,27874668,207382066,33977441,101717680,5802210]⟩,⟨[fg73r389,fg73r275,fg73r289,fg73r276,fg73r290,fg73r279,fg73r340,fg73r391,fg73r321,fg73r344,fg73r325,fg73r58,fg73r413,fg73r414,fg73r415],[1,8341254,8775321,74673725,4994591814,13937334,2704093,5914544,5802210,23487760,74727854,94987718,20473054,55504618,6968667]⟩,⟨[fg73r389,fg73r275,fg73r289,fg73r276,fg73r290,fg73r279,fg73r321,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r416,fg73r417,fg73r418],[30,250237620,42896422,2240211750,149837754420,418120020,92943510,-75340341,406555122,2930754330,491846102,1475538306,39709315,81122790,35631026]⟩,⟨[fg73r389,fg73r275,fg73r276,fg73r290,fg73r279,fg73r291,fg73r391,fg73r325,fg73r58,fg73r413,fg73r414,fg73r419,fg73r416,fg73r417,fg73r141],[2,16682508,149347450,9989183628,27874668,135518374,84874127,8529148,136918786,33977441,17058196,64661070,126989226,140926560,402266536]⟩,⟨[fg73r389,fg73r275,fg73r289,fg73r46,fg73r276,fg73r290,fg73r279,fg73r340,fg73r325,fg73r58,fg73r413,fg73r414,fg73r420,fg73r421,fg73r422],[5,41706270,1222765399,323305350,373368625,24972959070,69686670,13520465,126932582,503949640,84621638,253864914,351672471,211219424,352316400]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r296,fg73r276,fg73r290,fg73r279,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r423,fg73r424,fg73r407],[20,166825080,15331552,61962340,1493474500,99891836280,278746680,-50226894,271036748,1953836220,314660963,983692204,50226894,54081860,39709315]⟩,⟨[fg73r389,fg73r275,fg73r296,fg73r276,fg73r290,fg73r279,fg73r340,fg73r321,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r416,fg73r408],[2,16682508,618278,149347450,9989183628,27874668,5408186,10986142,-5563508,28185312,189975436,33977441,101614132,155322,318191]⟩,⟨[fg73r389,fg73r275,fg73r276,fg73r290,fg73r279,fg73r340,fg73r391,fg73r321,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r423,fg73r297],[1,8341254,74673725,4994591814,13937334,2704093,42604,5802210,-2781754,14092656,94987718,16949890,50807066,77661,619783]⟩,⟨[fg73r389,fg73r275,fg73r276,fg73r290,fg73r279,fg73r340,fg73r391,fg73r392,fg73r325,fg73r58,fg73r413,fg73r419,fg73r425,fg73r426,fg73r141],[2,16682508,149347450,9989183628,27874668,5408186,225800687,123868364,-5408186,136918786,33977441,64661070,113051892,140926560,261339976]⟩,⟨[fg73r389,fg73r275,fg73r296,fg73r276,fg73r290,fg73r279,fg73r340,fg73r391,fg73r321,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r427],[2,16682508,618278,149347450,9989183628,27874668,5408186,318191,10986142,-5563508,28185312,189975436,33977441,101614132,155322]⟩,⟨[fg73r389,fg73r275,fg73r296,fg73r276,fg73r290,fg73r279,fg73r340,fg73r321,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r425,fg73r408],[2,16682508,618278,149347450,9989183628,27874668,5408186,10986142,-5408186,28185312,189975436,33977441,101614132,310644,318191]⟩]
private theorem fg73k12:WidePrice73.allOkay73 14 fg73c12=true:=by decide +kernel
@[reducible] private noncomputable def fg73c13:List FQ.C:=[⟨[fg73r389,fg73r275,fg73r305,fg73r296,fg73r276,fg73r290,fg73r279,fg73r340,fg73r344,fg73r325,fg73r58,fg73r413,fg73r414,fg73r428,fg73r420],[3,25023762,3583759,17406630,224021175,14983775442,41812002,8112279,70463280,224183562,284963154,55504618,166513854,11829088,9076913]⟩,⟨[fg73r389,fg73r275,fg73r296,fg73r276,fg73r290,fg73r279,fg73r340,fg73r321,fg73r344,fg73r325,fg73r357,fg73r58,fg73r413,fg73r414,fg73r408],[2,16682508,1032470,149347450,9989183628,27874668,5408186,10571950,517740,-3854966,27874668,189975436,33977441,101717680,214643]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r391,fg73r344,fg73r323,fg73r325,fg73r58,fg73r429,fg73r343],[12,171771190,115929807,673911735,185556327,120037451544,59935101768,32449116,66856048,84091247,18308319,201516306,394020552,-33428024,-100095048]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r193,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r405,fg73r391,fg73r323,fg73r325,fg73r430,fg73r431],[10,171173074,138653796,8014528,435456242,196675896,100031209620,49945918140,27040930,83412540,84248767,57302556,-84343486,-252100012,84091247]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r279,fg73r340,fg73r405,fg73r391,fg73r344,fg73r325,fg73r58,fg73r430,fg73r432,fg73r288],[2,26594274,16270248,121472782,27874668,27874668,5408186,16682508,31504,19100852,51894370,90081184,10702724,6102773,9989183628]⟩,⟨[fg73r389,fg73r305,fg73r276,fg73r277,fg73r279,fg73r340,fg73r405,fg73r391,fg73r344,fg73r323,fg73r325,fg73r58,fg73r430,fg73r433,fg73r288],[6,47242326,278990964,34813260,83624004,16224558,50047524,94512,61367258,67119063,100758153,197010276,-16714012,38643269,29967550884]⟩,⟨[fg73r389,fg73r46,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r344,fg73r323,fg73r325,fg73r58,fg73r430,fg73r433,fg73r347,fg73r11],[30,1046822220,149837754420,418120020,81122790,250237620,472560,316791418,509661615,431690307,912950922,-83570060,285227059,72100458,1220888520]⟩,⟨[fg73r389,fg73r305,fg73r276,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r323,fg73r325,fg73r58,fg73r430,fg73r432,fg73r346,fg73r32],[2,73569794,193492366,9989183628,27874668,5408186,16682508,31504,21294306,22466482,116402632,28250356,12683135,49168974,86733528]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r344,fg73r323,fg73r325,fg73r58,fg73r430,fg73r433,fg73r11],[6,24033486,209364444,29967550884,83624004,16224558,50047524,94512,72971678,101932323,100758153,197010276,-16714012,61852109,244177704]⟩,⟨[fg73r389,fg73r289,fg73r46,fg73r276,fg73r279,fg73r280,fg73r340,fg73r405,fg73r391,fg73r325,fg73r58,fg73r430,fg73r432,fg73r434,fg73r435],[2,38964358,129322140,149347450,20006241924,9989183628,5408186,16682508,31504,135518374,201579856,85035172,33977441,140926560,84659484]⟩,⟨[fg73r389,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r344,fg73r325,fg73r58,fg73r430,fg73r335,fg73r347],[18,78854956,1038330081,305796969,89902652652,250872012,48673674,150142572,283536,31097116,112194950,400951319,-50142036,122502233,190079509]⟩,⟨[fg73r389,fg73r305,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r344,fg73r58,fg73r430,fg73r335,fg73r436,fg73r437,fg73r11],[18,756366296,406555122,89902652652,250872012,48673674,150142572,283536,429453648,187998216,-318830444,1239687270,100758153,774563810,937571928]⟩,⟨[fg73r389,fg73r305,fg73r193,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r325,fg73r430,fg73r335,fg73r436,fg73r32],[10,228475630,8014528,631412594,253978452,49945918140,139373340,27040930,83412540,157520,-84343486,-252100012,57302556,84091247,138653796]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r325,fg73r58,fg73r430,fg73r436,fg73r438],[2,26594274,35371100,102371930,46975520,9989183628,27874668,5408186,16682508,19132356,-14958612,13677776,-46599832,12998079,9550426]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r408,fg73r439],[2,26594274,35371100,102371930,46975520,9989183628,27874668,5408186,16682508,-14958612,13677776,-46599832,12998079,19132356,9550426]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r412,fg73r440],[2,26594274,35371100,102371930,46975520,9989183628,27874668,5408186,16682508,-14958612,13677776,-46599832,12998079,19132356,9550426]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r441,fg73r442],[2,26594274,35371100,102371930,46975520,9989183628,27874668,5408186,16682508,-14958612,13677776,-46599832,12998079,19132356,9550426]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r443,fg73r444],[2,26594274,35371100,102371930,46975520,9989183628,27874668,5408186,16682508,-14958612,13677776,-46599832,12998079,19132356,9550426]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r445,fg73r446],[2,26594274,35371100,102371930,46975520,9989183628,27874668,5408186,16682508,-14958612,13677776,-46599832,12998079,19132356,9550426]⟩,⟨[fg73r389,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r447,fg73r448,fg73r449],[16,282968800,818975440,375804160,79913469024,222997344,43265488,133460064,74719038,109422208,-243206700,44992369,129591956,236221084,117984526]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r325,fg73r58,fg73r430,fg73r363,fg73r436,fg73r450,fg73r451],[1,32397989,17685550,51185965,23487760,4994591814,13937334,2704093,-7479306,6838888,-20519498,2780418,8886646,4775213,9534674]⟩,⟨[fg73r389,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r447,fg73r452,fg73r453],[16,282968800,818975440,375804160,79913469024,222997344,43265488,133460064,74719038,109422208,-243206700,44992369,129591956,236221084,117984526]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r325,fg73r58,fg73r430,fg73r363,fg73r436,fg73r454,fg73r455],[1,32397989,17685550,51185965,23487760,4994591814,13937334,2704093,-7479306,6838888,-20519498,2780418,8886646,4775213,9534674]⟩,⟨[fg73r389,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r447,fg73r456,fg73r457],[16,282968800,818975440,375804160,79913469024,222997344,43265488,133460064,74719038,109422208,-243206700,44992369,129591956,236221084,117984526]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r325,fg73r58,fg73r430,fg73r363,fg73r436,fg73r458,fg73r459],[1,32397989,17685550,51185965,23487760,4994591814,13937334,2704093,-7479306,6838888,-20519498,2780418,8886646,4775213,9534674]⟩,⟨[fg73r389,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r447,fg73r460,fg73r461],[16,282968800,818975440,375804160,79913469024,222997344,43265488,133460064,74719038,109422208,-243206700,44992369,129591956,236221084,117984526]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r325,fg73r58,fg73r430,fg73r363,fg73r436,fg73r462,fg73r463],[1,32397989,17685550,51185965,23487760,4994591814,13937334,2704093,-7479306,6838888,-20519498,2780418,8886646,4775213,9534674]⟩,⟨[fg73r389,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r447,fg73r464,fg73r465],[16,282968800,818975440,375804160,79913469024,222997344,43265488,133460064,74719038,109422208,-243206700,44992369,129591956,236221084,117984526]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r325,fg73r58,fg73r430,fg73r363,fg73r436,fg73r466,fg73r467],[1,32397989,17685550,51185965,23487760,4994591814,13937334,2704093,-7479306,6838888,-20519498,2780418,8886646,4775213,9534674]⟩,⟨[fg73r389,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r447,fg73r468,fg73r469],[16,282968800,818975440,375804160,79913469024,222997344,43265488,133460064,74719038,109422208,-243206700,44992369,129591956,236221084,117984526]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r325,fg73r58,fg73r430,fg73r363,fg73r436,fg73r470,fg73r471],[1,32397989,17685550,51185965,23487760,4994591814,13937334,2704093,-7479306,6838888,-20519498,2780418,8886646,4775213,9534674]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r325,fg73r58,fg73r430,fg73r436,fg73r447,fg73r472],[6,117984526,106113300,307115790,140926560,29967550884,83624004,16224558,50047524,-16224558,41033328,-120698644,38994237,19100852,94512]⟩]
private theorem fg73k13:WidePrice73.allOkay73 14 fg73c13=true:=by decide +kernel
@[reducible] private noncomputable def fg73c14:List FQ.C:=[⟨[fg73r389,fg73r296,fg73r276,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r321,fg73r344,fg73r325,fg73r357,fg73r58,fg73r430,fg73r473],[2,1032470,149347450,9989183628,27874668,5408186,16682508,34008945,10571950,517740,-3854966,27874668,189975436,85035172,33977441]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r279,fg73r280,fg73r340,fg73r405,fg73r391,fg73r344,fg73r323,fg73r325,fg73r58,fg73r474],[12,171771190,115929807,673911735,185556327,120037451544,59935101768,32449116,66667024,67045072,84091247,18308319,201516306,394020552,33428024]⟩,⟨[fg73r389,fg73r275,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r391,fg73r392,fg73r321,fg73r325,fg73r308,fg73r355,fg73r475],[4,33365016,199526758,230740018,67954882,19978367256,55749336,10816372,33838490,33838490,76792242,-16919145,54547942,77988474,84091247]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r392,fg73r325,fg73r308,fg73r355,fg73r401,fg73r408,fg73r295],[10,83412540,228475630,138653796,492758798,253978452,49945918140,139373340,168687472,-84343486,-8014528,-84343486,84091247,504978,27040930]⟩,⟨[fg73r389,fg73r275,fg73r305,fg73r46,fg73r276,fg73r290,fg73r279,fg73r340,fg73r391,fg73r325,fg73r354,fg73r308,fg73r355,fg73r413,fg73r414],[2,16682508,45695126,44662656,149347450,9989183628,27874668,5408186,214643,50858890,84659484,-137058080,56267076,33977441,101717680]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r391,fg73r325,fg73r354,fg73r308,fg73r355,fg73r429,fg73r343],[6,137085378,100010527,346110027,101932323,29967550884,83624004,16224558,33428024,16666906,84091247,-139354712,32891464,-16714012,-50047524]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r325,fg73r308,fg73r355,fg73r430,fg73r431],[10,228475630,138653796,492758798,253978452,49945918140,139373340,27040930,83412540,84248767,-84343486,-8014528,-57302556,-252100012,84091247]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r325,fg73r354,fg73r308,fg73r355,fg73r430,fg73r432],[2,45695126,44662656,149347450,9989183628,27874668,5408186,16682508,31504,50858890,84659484,-137058080,56267076,85035172,33977441]⟩,⟨[fg73r389,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r279,fg73r340,fg73r405,fg73r391,fg73r325,fg73r354,fg73r308,fg73r355,fg73r474],[6,137085378,100010527,346110027,101932323,29967550884,83624004,16224558,33333512,33522536,16666906,84091247,-139354712,32891464,16714012]⟩,⟨[fg73r365,fg73r327,fg73r46,fg73r193,fg73r276,fg73r277,fg73r279,fg73r366,fg73r476,fg73r281,fg73r282,fg73r283,fg73r275,fg73r477,fg73r478],[1,3806295,8372054,1199,15675475,300,10004981890,5000000000,18,4981590,7303372,-6142106,317628,1827018,304500]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r289,fg73r46,fg73r244,fg73r276,fg73r290,fg73r279,fg73r366,fg73r476,fg73r281,fg73r282,fg73r480,fg73r481],[2,7612590,635256,1,16743508,1199,31351550,3654036,20009960182,10000000000,97,9961381,14608544,-3071353,609000]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r289,fg73r46,fg73r193,fg73r276,fg73r279,fg73r366,fg73r476,fg73r281,fg73r282,fg73r480,fg73r477,fg73r478],[2,7612590,635256,1200,16743508,2398,31351550,20009962580,10000000000,2436133,9962580,14608544,-3071353,3654036,609000]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r289,fg73r46,fg73r276,fg73r290,fg73r279,fg73r366,fg73r476,fg73r281,fg73r282,fg73r316,fg73r482,fg73r478],[2,7612590,635256,1,16743508,31351550,3654036,20009962580,10000000000,1853450,9962580,14607345,1199,3071353,609000]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r378,fg73r476,fg73r483,fg73r481,fg73r484,fg73r58,fg73r370],[3,11418885,952884,19588034,27438244,44704343,2322982,5481054,14943870,258,4607142,913500,17266852,64417847,15000000000]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r46,fg73r193,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r476,fg73r483,fg73r481,fg73r381,fg73r297],[1,3806295,317628,3390464,1199,9532994,6142781,1827018,4997509355,2490645,86,1535714,304500,11124071,12284962]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r46,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r476,fg73r483,fg73r481,fg73r484,fg73r58,fg73r311],[1,3806295,317628,15675426,15675475,300,1827018,4997509355,2490645,86,1535714,304500,12284962,24568725,7303372]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r193,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r476,fg73r287,fg73r483,fg73r481,fg73r396,fg73r30],[1,3806295,317628,43637013,1695281,13980494,1827018,4997509355,2490645,86,12284962,1535714,304500,18961784,15675426]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r476,fg73r287,fg73r483,fg73r481,fg73r58,fg73r396,fg73r303],[1,3806295,317628,27960988,15675775,1827018,4997509355,2490645,86,12284962,1535714,304500,12284963,4981290,12285562]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r46,fg73r276,fg73r290,fg73r371,fg73r476,fg73r483,fg73r481,fg73r381,fg73r308,fg73r382,fg73r119,fg73r309],[1,3806295,317628,15676026,15675775,1827018,5000000000,86,1535714,304500,11124071,24569925,6142781,4981290,12284962]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r289,fg73r46,fg73r276,fg73r290,fg73r279,fg73r366,fg73r476,fg73r483,fg73r481,fg73r484,fg73r383,fg73r58],[1,3806295,317628,600,15676026,15675775,1827018,9995018710,5000000000,86,1535714,304500,12285562,7304272,24569925]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r289,fg73r46,fg73r276,fg73r290,fg73r371,fg73r476,fg73r483,fg73r481,fg73r383,fg73r308,fg73r119,fg73r400],[1,3806295,317628,600,15676026,15675775,1827018,5000000000,86,1535714,304500,7304272,24569925,4981290,12285562]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r46,fg73r276,fg73r277,fg73r279,fg73r366,fg73r476,fg73r287,fg73r307,fg73r313,fg73r483,fg73r477,fg73r478],[2,7612590,635256,31350852,29027969,2323581,19990037420,10000000000,2436208,24569924,7637801,12286161,3071428,3654036,609000]⟩,⟨[fg73r365,fg73r327,fg73r479,fg73r46,fg73r390,fg73r276,fg73r290,fg73r279,fg73r366,fg73r476,fg73r287,fg73r307,fg73r313,fg73r485,fg73r486],[2,7612590,635256,31350852,2323581,31351550,3654036,19990037420,10000000000,1853600,24569924,12284963,9962580,3071428,609000]⟩,⟨[fg73r368,fg73r327,fg73r46,fg73r193,fg73r276,fg73r277,fg73r279,fg73r366,fg73r476,fg73r281,fg73r282,fg73r283,fg73r275,fg73r477,fg73r478],[1,3846279,8451805,1199,15675475,300,10005061641,5000000000,22,5061341,7223621,-6142106,304833,1846210,307698]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r289,fg73r46,fg73r244,fg73r276,fg73r290,fg73r279,fg73r366,fg73r476,fg73r281,fg73r282,fg73r480,fg73r481],[2,7692558,609666,1,16903010,1199,31351550,3692420,20010119684,10000000000,103,10120883,14449042,-3071353,615396]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r289,fg73r46,fg73r193,fg73r276,fg73r279,fg73r366,fg73r476,fg73r281,fg73r282,fg73r480,fg73r477,fg73r478],[2,7692558,609666,1200,16903010,2398,31351550,20010122082,10000000000,2461731,10122082,14449042,-3071353,3692420,615396]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r289,fg73r46,fg73r276,fg73r290,fg73r279,fg73r366,fg73r476,fg73r281,fg73r282,fg73r316,fg73r482,fg73r478],[2,7692558,609666,1,16903010,31351550,3692420,20010122082,10000000000,1840664,10122082,14447843,1199,3071353,615396]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r378,fg73r476,fg73r483,fg73r481,fg73r484,fg73r58,fg73r370],[1,3846279,304833,6502761,9172665,14954615,721160,1846210,5061041,89,1535714,307698,5782201,21685285,5000000000]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r46,fg73r193,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r476,fg73r483,fg73r481,fg73r381,fg73r297],[2,7692558,609666,6780928,2398,19065988,12285562,3692420,9994938959,5061041,178,3071428,615396,22407644,24569924]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r46,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r476,fg73r483,fg73r481,fg73r484,fg73r58,fg73r311],[2,7692558,609666,31350852,31350950,600,3692420,9994938959,5061041,178,3071428,615396,24569924,49137450,14447242]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r193,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r476,fg73r287,fg73r483,fg73r481,fg73r396,fg73r30],[2,7692558,609666,87274026,3390562,27960988,3692420,9994938959,5061041,178,24569924,3071428,615396,38083070,31350852]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r476,fg73r287,fg73r483,fg73r481,fg73r58,fg73r396,fg73r303],[2,7692558,609666,55921976,31351550,3692420,9994938959,5061041,178,24569924,3071428,615396,24569926,10122082,24571124]⟩]
private theorem fg73k14:WidePrice73.allOkay73 14 fg73c14=true:=by decide +kernel
@[reducible] private noncomputable def fg73c15:List FQ.C:=[⟨[fg73r368,fg73r327,fg73r479,fg73r46,fg73r276,fg73r290,fg73r371,fg73r476,fg73r483,fg73r481,fg73r381,fg73r308,fg73r382,fg73r119,fg73r309],[1,3846279,304833,15676026,15675775,1846210,5000000000,89,1535714,307698,11203822,24569925,6142781,5061041,12284962]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r289,fg73r46,fg73r276,fg73r290,fg73r279,fg73r366,fg73r476,fg73r483,fg73r481,fg73r484,fg73r383,fg73r58],[1,3846279,304833,600,15676026,15675775,1846210,9994938959,5000000000,89,1535714,307698,12285562,7224521,24569925]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r289,fg73r46,fg73r276,fg73r290,fg73r371,fg73r476,fg73r483,fg73r481,fg73r383,fg73r308,fg73r119,fg73r400],[1,3846279,304833,600,15676026,15675775,1846210,5000000000,89,1535714,307698,7224521,24569925,5061041,12285562]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r46,fg73r276,fg73r277,fg73r279,fg73r366,fg73r476,fg73r287,fg73r307,fg73r313,fg73r483,fg73r477,fg73r478],[2,7692558,609666,31350852,29187471,2164079,19989877918,10000000000,2461806,24569924,7956805,12286161,3071428,3692420,615396]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r46,fg73r390,fg73r276,fg73r290,fg73r279,fg73r366,fg73r476,fg73r287,fg73r307,fg73r313,fg73r485,fg73r486],[2,7692558,609666,31350852,2164079,31351550,3692420,19989877918,10000000000,1840814,24569924,12284963,10122082,3071428,615396]⟩,⟨[fg73r369,fg73r327,fg73r46,fg73r276,fg73r290,fg73r371,fg73r283,fg73r275,fg73r367,fg73r487,fg73r308,fg73r488,fg73r119,fg73r309,fg73r310],[1,4133687,2633261,32633012,1984166,5000000000,-17986007,478639,330691,9874963,30632811,9874963,5442043,5494010,25191969]⟩,⟨[fg73r369,fg73r327,fg73r289,fg73r296,fg73r276,fg73r290,fg73r371,fg73r366,fg73r489,fg73r282,fg73r283,fg73r275,fg73r367,fg73r490,fg73r491],[8,33069496,42329990,65215982,261064096,15873328,39989155377,10844623,7282366,86282070,337238,3829112,2645528,65225590,28971612]⟩,⟨[fg73r369,fg73r327,fg73r46,fg73r276,fg73r371,fg73r283,fg73r275,fg73r372,fg73r373,fg73r487,fg73r308,fg73r488,fg73r119,fg73r309,fg73r310],[1,4133687,2633261,32633012,5000000000,-17986007,478639,1984166,330691,9874963,30632811,9874963,5442043,5494010,25191969]⟩,⟨[fg73r369,fg73r327,fg73r289,fg73r296,fg73r276,fg73r371,fg73r366,fg73r489,fg73r282,fg73r283,fg73r275,fg73r372,fg73r373,fg73r490,fg73r491],[8,33069496,42329990,65215982,261064096,39989155377,10844623,7282366,86282070,337238,3829112,15873328,2645528,65225590,28971612]⟩,⟨[fg73r369,fg73r327,fg73r374,fg73r305,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r287,fg73r379,fg73r376,fg73r58,fg73r490,fg73r491],[6,24802122,2871834,9263774,176048146,19749926,11904996,29983673871,16326129,23700286,23909489,1984146,81096876,104804368,52402184]⟩,⟨[fg73r492,fg73r493,fg73r305,fg73r296,fg73r390,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r372,fg73r495,fg73r496],[1,478639,5493960,12683745,4583206,30869093,1763919,1984166,10005451347,5000000000,10893390,4133687,11670740,330691,7205962]⟩,⟨[fg73r492,fg73r493,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r372,fg73r497,fg73r498,fg73r496],[6,2871834,32963760,76102470,176048146,19749926,11904996,59996042434,30000000000,28694692,24802122,88357264,2291603,1984146,52402184]⟩,⟨[fg73r492,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r321,fg73r499,fg73r500,fg73r501,fg73r367,fg73r498],[6,20708966,176048146,19749926,11904996,60048444618,30000000000,81096876,24802122,2991320,16447104,35955080,-2291603,2871834,1984146]⟩,⟨[fg73r492,fg73r493,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r499,fg73r500,fg73r502,fg73r503,fg73r498],[1,478639,2793101,2633261,32633012,1984166,10025190768,5000000000,30632811,4133687,2741184,2700859,9874963,2027761,330691]⟩,⟨[fg73r492,fg73r327,fg73r46,fg73r244,fg73r276,fg73r275,fg73r285,fg73r279,fg73r366,fg73r504,fg73r505,fg73r506,fg73r507,fg73r58,fg73r294],[1,4133687,869342,536056,32633012,1984166,5493960,9994557957,5000000000,587973,6874871,478639,330691,28280919,8111044]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r508,fg73r505,fg73r506,fg73r507,fg73r509],[1,4133687,5493960,12684946,12683745,24974509,7658503,1984166,9994557957,5000000000,7205962,6874871,478639,330691,13100546]⟩,⟨[fg73r492,fg73r327,fg73r296,fg73r276,fg73r277,fg73r275,fg73r371,fg73r321,fg73r508,fg73r505,fg73r506,fg73r507,fg73r308,fg73r119,fg73r298],[3,12401061,2130931,88024073,9874963,5952498,15000000000,9719212,-4583206,20624613,1435917,992073,40548438,16326129,26201092]⟩,⟨[fg73r492,fg73r327,fg73r493,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r505,fg73r510,fg73r511,fg73r58,fg73r349,fg73r512],[4,16534748,1914556,207668,10533044,130532048,7936664,39978231828,20000000000,27499484,1763919,1322764,122531244,21768172,39499852]⟩,⟨[fg73r492,fg73r327,fg73r493,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r505,fg73r510,fg73r511,fg73r360],[6,24802122,2871834,4261862,176048146,19749926,11904996,60048444618,30000000000,81096876,19438424,41249226,-2291603,1984146,52402184]⟩,⟨[fg73r513,fg73r327,fg73r193,fg73r56,fg73r277,fg73r290,fg73r279,fg73r366,fg73r514,fg73r281,fg73r282,fg73r283,fg73r275,fg73r367,fg73r515],[1,1820678,700,7950319,300,20,10004292591,5000000000,250,4292291,8365637,-5915581,395570,76939,103283]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r289,fg73r244,fg73r56,fg73r290,fg73r279,fg73r366,fg73r514,fg73r281,fg73r282,fg73r517,fg73r518],[4,7282712,1582280,307756,1000,1400,31800076,80,40017165164,20000000000,1000,17166564,33466148,2197993,413132]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r305,fg73r46,fg73r56,fg73r290,fg73r279,fg73r366,fg73r287,fg73r307,fg73r313,fg73r519,fg73r520],[4,7282712,1582280,307756,16299584,17165164,31800076,80,39982831036,20000000000,34333128,33466148,17168964,413132,2198145]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r305,fg73r46,fg73r56,fg73r277,fg73r290,fg73r378,fg73r519,fg73r380,fg73r521,fg73r58,fg73r370],[3,5462034,1186710,230817,21023515,750,27924353,4074296,60,12876723,309849,16951019,2589146,59651884,15000000000]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r390,fg73r56,fg73r290,fg73r371,fg73r366,fg73r519,fg73r380,fg73r521,fg73r381,fg73r58,fg73r522],[2,3641356,791140,153878,16733574,15900038,40,9995707759,4292241,206566,25316356,1046923,500,50632712,16732374]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r289,fg73r46,fg73r56,fg73r290,fg73r371,fg73r366,fg73r519,fg73r380,fg73r521,fg73r58,fg73r311],[4,7282712,1582280,307756,2400,33467148,31800076,80,19991415518,8584482,413132,50635112,10460633,101265424,33466148]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r193,fg73r56,fg73r290,fg73r371,fg73r366,fg73r287,fg73r307,fg73r519,fg73r380,fg73r396,fg73r10],[2,3641356,791140,153878,12129886,15900038,40,9995707759,4292241,20920066,20921266,206566,4396290,4188192,16732374]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r305,fg73r46,fg73r56,fg73r290,fg73r371,fg73r366,fg73r523,fg73r519,fg73r58,fg73r396,fg73r303],[4,7282712,1582280,307756,50632712,33467148,31800076,80,19991415518,8584482,2198145,413132,101265424,17168964,50635112]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r46,fg73r56,fg73r290,fg73r371,fg73r523,fg73r519,fg73r381,fg73r308,fg73r382,fg73r119,fg73r309],[4,7282712,1582280,307756,33467148,31800076,80,20000000000,2198145,413132,42486520,101265424,25317556,17168964,50632712]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r46,fg73r56,fg73r290,fg73r279,fg73r366,fg73r519,fg73r380,fg73r521,fg73r383,fg73r384,fg73r58],[4,7282712,1582280,307756,33467148,31800076,80,39982831036,20000000000,413132,50632712,10460033,33466148,2400,101263024]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r289,fg73r46,fg73r56,fg73r290,fg73r371,fg73r519,fg73r521,fg73r383,fg73r308,fg73r119,fg73r386],[4,7282712,1582280,307756,2400,33467148,31800076,80,20000000000,413132,10460633,33466148,101265424,17168964,50635112]⟩,⟨[fg73r524,fg73r327,fg73r193,fg73r296,fg73r244,fg73r276,fg73r277,fg73r290,fg73r285,fg73r281,fg73r283,fg73r275,fg73r367,fg73r515,fg73r370],[6,772626,25532646,23550344,6942556,48224378,11776222,120,10499133,5665467,1546718,1005000,88506,941784,30000000000]⟩,⟨[fg73r524,fg73r327,fg73r193,fg73r296,fg73r244,fg73r277,fg73r290,fg73r371,fg73r285,fg73r366,fg73r283,fg73r275,fg73r367,fg73r515,fg73r293],[2,257542,101182660,39999700,18388978,20000200,40,9998111511,5388200,1888489,-15559220,335000,29502,313928,48224378]⟩]
private theorem fg73k15:WidePrice73.allOkay73 14 fg73c15=true:=by decide +kernel
@[reducible] private noncomputable def fg73c16:List FQ.C:=[⟨[fg73r524,fg73r327,fg73r46,fg73r276,fg73r290,fg73r371,fg73r285,fg73r366,fg73r283,fg73r275,fg73r367,fg73r515,fg73r294,fg73r58,fg73r184],[2,257542,700,20000200,40,9998111511,5388200,1888489,4440980,335000,29502,313928,11776222,18817840,1611222]⟩,⟨[fg73r524,fg73r327,fg73r276,fg73r290,fg73r371,fg73r366,fg73r287,fg73r282,fg73r283,fg73r275,fg73r367,fg73r515,fg73r294,fg73r58,fg73r44],[2,257542,20000200,40,9998111511,1888489,2693750,2694450,1746530,335000,29502,313928,9081772,10735190,3776978]⟩,⟨[fg73r524,fg73r327,fg73r525,fg73r526,fg73r289,fg73r193,fg73r296,fg73r244,fg73r276,fg73r290,fg73r279,fg73r366,fg73r282,fg73r527,fg73r528],[4,515084,670000,59004,12776044,33020252,23551044,7553956,40000400,80,39992446044,20000000000,23552444,-3667621,627856]⟩,⟨[fg73r524,fg73r327,fg73r525,fg73r526,fg73r289,fg73r193,fg73r296,fg73r244,fg73r276,fg73r290,fg73r279,fg73r366,fg73r282,fg73r529,fg73r530],[4,515084,670000,59004,12776044,33020252,23551044,7553956,40000400,80,39992446044,20000000000,23552444,-3667621,627856]⟩,⟨[fg73r524,fg73r327,fg73r525,fg73r526,fg73r289,fg73r193,fg73r296,fg73r244,fg73r276,fg73r290,fg73r279,fg73r366,fg73r282,fg73r531,fg73r532],[4,515084,670000,59004,12776044,33020252,23551044,7553956,40000400,80,39992446044,20000000000,23552444,3667621,627856]⟩,⟨[fg73r524,fg73r327,fg73r525,fg73r526,fg73r296,fg73r390,fg73r276,fg73r290,fg73r279,fg73r366,fg73r287,fg73r307,fg73r313,fg73r533,fg73r534],[4,515084,670000,59004,20328600,20287104,40000400,80,39992446044,20000000000,10776400,3265340,7553956,2225411,627856]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r296,fg73r276,fg73r277,fg73r290,fg73r285,fg73r287,fg73r281,fg73r283,fg73r275,fg73r367,fg73r515,fg73r370],[3,892815,14477292,750,23541866,6458434,60,8435683,12915068,1977249,1376615,134061,230442,662412,15000000000]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r296,fg73r244,fg73r277,fg73r290,fg73r371,fg73r285,fg73r366,fg73r283,fg73r275,fg73r367,fg73r515,fg73r293],[1,297605,50591330,19999850,3542266,10000100,20,4999340917,7776000,659083,-7388417,44687,76814,220804,23541866]⟩,⟨[fg73r535,fg73r327,fg73r46,fg73r276,fg73r290,fg73r371,fg73r285,fg73r279,fg73r281,fg73r283,fg73r275,fg73r367,fg73r515,fg73r294,fg73r184],[1,297605,350,10000100,20,5000000000,3071540,8090754,4704460,2611683,44687,76814,220804,6458434,6457834]⟩,⟨[fg73r535,fg73r327,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r283,fg73r275,fg73r367,fg73r515,fg73r294,fg73r44,fg73r297,fg73r58],[1,297605,9999925,175,20,4999340917,659083,2611508,44687,76814,220804,6457909,1318341,7776000,9408220]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r276,fg73r290,fg73r371,fg73r366,fg73r287,fg73r282,fg73r283,fg73r275,fg73r367,fg73r515,fg73r44,fg73r141],[1,297605,9966032,10000100,20,4999340917,659083,6458084,6458434,-3846751,44687,76814,220804,1318166,5140518]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r296,fg73r276,fg73r277,fg73r285,fg73r287,fg73r281,fg73r283,fg73r275,fg73r367,fg73r536,fg73r537,fg73r370],[3,892815,14477292,750,23541866,6458434,8435683,12915068,1977249,1376615,134061,230442,60,662412,15000000000]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r296,fg73r244,fg73r277,fg73r371,fg73r285,fg73r366,fg73r283,fg73r275,fg73r367,fg73r536,fg73r537,fg73r293],[1,297605,50591330,19999850,3542266,10000100,4999340917,7776000,659083,-7388417,44687,76814,20,220804,23541866]⟩,⟨[fg73r535,fg73r327,fg73r46,fg73r276,fg73r371,fg73r285,fg73r279,fg73r281,fg73r283,fg73r275,fg73r367,fg73r536,fg73r537,fg73r294,fg73r184],[1,297605,350,10000100,5000000000,3071540,8090754,4704460,2611683,44687,76814,20,220804,6458434,6457834]⟩,⟨[fg73r535,fg73r327,fg73r276,fg73r277,fg73r371,fg73r366,fg73r283,fg73r275,fg73r367,fg73r536,fg73r537,fg73r294,fg73r44,fg73r297,fg73r58],[1,297605,9999925,175,4999340917,659083,2611508,44687,76814,20,220804,6457909,1318341,7776000,9408220]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r276,fg73r371,fg73r366,fg73r287,fg73r282,fg73r283,fg73r275,fg73r367,fg73r536,fg73r537,fg73r44,fg73r141],[1,297605,9966032,10000100,4999340917,659083,6458084,6458434,-3846751,44687,76814,20,220804,1318166,5140518]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r193,fg73r296,fg73r244,fg73r276,fg73r290,fg73r285,fg73r279,fg73r366,fg73r282,fg73r527,fg73r538],[4,1190420,178748,307256,39864128,25832336,2400,40000400,80,5270264,39994727336,20000000000,25833736,-3846751,883216]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r193,fg73r296,fg73r244,fg73r276,fg73r285,fg73r279,fg73r366,fg73r282,fg73r527,fg73r536,fg73r537],[4,1190420,178748,307256,39864128,25832336,2400,40000400,5270264,39994727336,20000000000,25833736,-3846751,80,883216]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r193,fg73r296,fg73r244,fg73r276,fg73r290,fg73r285,fg73r279,fg73r366,fg73r282,fg73r539,fg73r540],[4,1190420,178748,307256,39864128,25832336,2400,40000400,80,5270264,39994727336,20000000000,25833736,3846751,883216]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r193,fg73r296,fg73r276,fg73r277,fg73r290,fg73r279,fg73r366,fg73r287,fg73r313,fg73r541,fg73r542,fg73r543],[12,3571260,536244,83742904,3000,94167464,25833736,240,119984182008,60000000000,93312000,41651728,11789547,921768,2649648]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r193,fg73r296,fg73r276,fg73r277,fg73r279,fg73r366,fg73r287,fg73r313,fg73r541,fg73r536,fg73r537],[12,3571260,536244,921768,83742904,3000,94167464,25833736,119984182008,60000000000,93312000,41651728,11789547,240,2649648]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r193,fg73r296,fg73r276,fg73r277,fg73r290,fg73r279,fg73r366,fg73r287,fg73r313,fg73r544,fg73r545],[12,3571260,536244,921768,83742904,3000,94167464,25833736,240,119984182008,60000000000,93312000,41651728,2649648,9139899]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r289,fg73r193,fg73r276,fg73r277,fg73r290,fg73r378,fg73r287,fg73r546,fg73r544,fg73r547,fg73r370],[12,3571260,536244,921768,3000,26273184,99440128,20561072,240,15817992,56935936,45133,2649648,36379064,60000000000]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r289,fg73r193,fg73r277,fg73r290,fg73r371,fg73r366,fg73r287,fg73r544,fg73r547,fg73r548,fg73r293],[4,1190420,178748,307256,94168464,202365320,40000400,80,19997363668,2636332,79999400,883216,45273064,8271633,94167464]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r546,fg73r544,fg73r547,fg73r294,fg73r58,fg73r549],[4,1190420,178748,307256,1400,40000400,80,19997363668,2636332,1728467,883216,31104000,25833736,37635680,25831336]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r296,fg73r276,fg73r290,fg73r371,fg73r307,fg73r546,fg73r544,fg73r547,fg73r308,fg73r119,fg73r309],[4,1190420,178748,307256,25832336,40000400,80,20000000000,25833736,1728467,883216,5272664,-39864128,5272664,25831336]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r546,fg73r544,fg73r547,fg73r294,fg73r549,fg73r58],[4,1190420,178748,307256,1400,40000400,80,19997363668,2636332,1728467,883216,31104000,25833736,25831336,37635680]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r287,fg73r544,fg73r548,fg73r550,fg73r311,fg73r58],[4,1190420,178748,307256,31105400,40000400,80,19997363668,2636332,31104000,883216,4729967,31106400,25833736,6531680]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r546,fg73r544,fg73r294,fg73r550,fg73r297,fg73r58],[1,297605,44687,76814,9999925,175,20,4999340917,659083,432073,220804,6457909,1318341,7776000,9408220]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r287,fg73r546,fg73r544,fg73r396,fg73r141,fg73r303],[4,1190420,178748,307256,37637080,40000400,80,19997363668,2636332,37635680,3046633,883216,5272664,6531680,31106400]⟩,⟨[fg73r551,fg73r327,fg73r46,fg73r193,fg73r56,fg73r277,fg73r290,fg73r279,fg73r366,fg73r281,fg73r282,fg73r283,fg73r275,fg73r367,fg73r515],[1,2292444,251,1200,39840102,300,20,10016397815,5000000000,16397515,55501169,-34763603,1728489,518347,1975273]⟩,⟨[fg73r551,fg73r327,fg73r46,fg73r193,fg73r56,fg73r277,fg73r279,fg73r366,fg73r281,fg73r282,fg73r283,fg73r275,fg73r367,fg73r372,fg73r552],[1,2292444,251,1200,39840102,300,10016397815,5000000000,16397515,55501169,-34763603,1728489,518347,20,1975273]⟩]
private theorem fg73k16:WidePrice73.allOkay73 14 fg73c16=true:=by decide +kernel
@[reducible] private noncomputable def fg73c17:List FQ.C:=[⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r289,fg73r46,fg73r193,fg73r56,fg73r290,fg73r279,fg73r366,fg73r281,fg73r282,fg73r375,fg73r553],[4,9169776,6913956,2073388,2400,1004,4800,159359208,80,40065588860,20000000000,65588860,222008276,-34764203,7901092]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r289,fg73r46,fg73r193,fg73r56,fg73r279,fg73r366,fg73r281,fg73r282,fg73r375,fg73r372,fg73r552],[4,9169776,6913956,2073388,2400,1004,4800,159359208,40065588860,20000000000,65588860,222008276,-34764203,80,7901092]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r289,fg73r46,fg73r193,fg73r56,fg73r290,fg73r279,fg73r366,fg73r281,fg73r282,fg73r377,fg73r498],[4,9169776,6913956,2073388,2400,1004,4800,159359208,80,40065588860,20000000000,65588860,222008276,34764203,7901092]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r305,fg73r46,fg73r56,fg73r277,fg73r290,fg73r279,fg73r366,fg73r287,fg73r313,fg73r379,fg73r493,fg73r511],[12,27509328,20741868,25248896,418763468,700085900,222008276,240,119803233420,60000000000,837535312,418774856,111405243,6220164,23703276]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r305,fg73r46,fg73r56,fg73r277,fg73r279,fg73r366,fg73r287,fg73r313,fg73r379,fg73r372,fg73r552],[12,27509328,20741868,6220164,25248896,418763468,700085900,222008276,119803233420,60000000000,837535312,418774856,111405243,240,23703276]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r305,fg73r56,fg73r277,fg73r290,fg73r279,fg73r366,fg73r287,fg73r313,fg73r554,fg73r58,fg73r555],[12,27509328,20741868,6220164,444012364,700085900,222008276,240,119803233420,60000000000,418771844,418774856,23703276,418763468,87701967]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r305,fg73r46,fg73r56,fg73r277,fg73r290,fg73r378,fg73r554,fg73r556,fg73r58,fg73r557,fg73r370],[3,6877332,5185467,1555041,127399553,753,158624260,39104854,60,49191645,5925819,88296499,274972688,148633,15000000000]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r46,fg73r56,fg73r277,fg73r290,fg73r371,fg73r366,fg73r554,fg73r556,fg73r58,fg73r557,fg73r558],[12,27509328,20741868,6220164,3012,700085900,222008276,240,59901616710,98383290,23703276,862784208,837535312,16991747,444009352]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r46,fg73r56,fg73r290,fg73r371,fg73r366,fg73r313,fg73r554,fg73r556,fg73r58,fg73r557,fg73r311],[4,9169776,6913956,2073388,222006880,159359208,80,19967205570,32794430,2400,7901092,287594736,575189472,42664695,222008276]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r193,fg73r56,fg73r290,fg73r371,fg73r366,fg73r287,fg73r307,fg73r387,fg73r554,fg73r556,fg73r10],[2,4584888,3456978,1036694,45416478,79679604,40,9983602785,16397215,111002938,111004138,6418387,3950546,32794430,111003440]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r305,fg73r46,fg73r56,fg73r290,fg73r371,fg73r366,fg73r387,fg73r554,fg73r58,fg73r396,fg73r303],[4,9169776,6913956,2073388,287594736,222009280,159359208,80,19967205570,32794430,29233989,7901092,575189472,65588860,287597136]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r46,fg73r56,fg73r290,fg73r371,fg73r387,fg73r554,fg73r308,fg73r382,fg73r119,fg73r309,fg73r381],[4,9169776,6913956,2073388,222009280,159359208,80,20000000000,29233989,7901092,575189472,143798568,65588860,287594736,209387428]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r46,fg73r56,fg73r290,fg73r371,fg73r307,fg73r554,fg73r308,fg73r119,fg73r309,fg73r383,fg73r559],[1,2292444,1728489,518347,12837025,39839802,20,5000000000,42665295,1975273,58466778,16397215,42664695,12836774,29233989]⟩]
private theorem fg73k17:WidePrice73.allOkay73 14 fg73c17=true:=by decide +kernel
@[reducible] private noncomputable def fg73c18:List FQ.C:=[⟨[fg73r365,fg73r327,fg73r479,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r476,fg73r483,fg73r481,fg73r58,fg73r560,fg73r561],[6,22837770,1905768,73709772,64839068,79446106,14608544,10962108,29985056130,14943870,11124587,20338355,1827000,88985374,88992568,44496284]⟩,⟨[fg73r562,fg73r327,fg73r563,fg73r46,fg73r390,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r321,fg73r566,fg73r496],[1,3806295,317628,5572616,3819574,14514209,1161566,1827018,10012760219,5000000000,17741509,4303127,6447755,2182152,304500,6142856]⟩,⟨[fg73r562,fg73r327,fg73r563,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r321,fg73r497,fg73r567,fg73r496],[6,22837770,1905768,33435696,79446106,14608544,10962108,60046004722,30000000000,75892462,41097058,53964826,13092912,1909787,1827000,44496284]⟩,⟨[fg73r562,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r568,fg73r564,fg73r321,fg73r499,fg73r569,fg73r570,fg73r367,fg73r567],[6,110238292,79446106,14608544,10962108,60013698410,30000000000,43586150,22837770,2326116,45399224,12189972,32306312,-1909787,1905768,1827000]⟩,⟨[fg73r562,fg73r563,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r568,fg73r564,fg73r321,fg73r499,fg73r569,fg73r502,fg73r571,fg73r567],[2,635256,41615612,31351550,3654036,20028913710,10000000000,38876290,7612590,3211469,10263560,4063324,5899256,14608544,3071353,609000]⟩,⟨[fg73r562,fg73r327,fg73r289,fg73r46,fg73r572,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r564,fg73r508,fg73r573,fg73r574,fg73r575,fg73r576],[30,114188850,65464560,324188146,3597,397237724,73035526,54810540,299850561300,150000000000,1650,-38195740,222477823,175138710,9528840,9135000]⟩,⟨[fg73r562,fg73r327,fg73r563,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r321,fg73r354,fg73r577,fg73r574,fg73r578,fg73r567],[6,22837770,1905768,67969400,94054650,10962108,59970950046,30000000000,837786,7310975,17738876,32210722,2322982,44319670,9214059,1827000]⟩,⟨[fg73r562,fg73r327,fg73r563,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r321,fg73r354,fg73r577,fg73r574,fg73r567,fg73r579],[6,22837770,1905768,67969400,94054650,10962108,59970950046,30000000000,837786,16525034,17738876,32210722,2322982,44319670,1827000,9214059]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r305,fg73r46,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r476,fg73r483,fg73r481,fg73r58,fg73r560,fg73r561],[6,23077674,1828998,73709772,65158072,79605608,14449042,11077260,29984816877,15183123,11204356,20418106,1846188,89623382,89630576,44815288]⟩,⟨[fg73r580,fg73r327,fg73r563,fg73r305,fg73r46,fg73r390,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r566,fg73r496],[1,3846279,304833,12284912,3390464,3979076,14593960,1081815,1846210,10015181624,5000000000,20242665,4299933,6450954,307698,6142856]⟩,⟨[fg73r580,fg73r327,fg73r563,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r497,fg73r567,fg73r496],[3,11538837,914499,36854736,10171392,39802804,7224521,5538630,30029628568,15000000000,44811691,20857951,27311014,994769,923094,22407644]⟩,⟨[fg73r580,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r568,fg73r564,fg73r499,fg73r569,fg73r570,fg73r367,fg73r567],[3,20412529,32579036,39802804,7224521,5538630,30029628568,15000000000,44811691,11538837,1354344,5965437,16442207,-994769,914499,923094]⟩,⟨[fg73r580,fg73r563,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r568,fg73r564,fg73r499,fg73r569,fg73r502,fg73r571,fg73r567],[2,609666,18424700,31352052,31351550,3692420,20039017768,10000000000,49139850,7692558,3364583,3976958,6145124,14449042,3071353,615396]⟩,⟨[fg73r580,fg73r327,fg73r46,fg73r244,fg73r276,fg73r275,fg73r285,fg73r279,fg73r366,fg73r564,fg73r508,fg73r574,fg73r575,fg73r576,fg73r58,fg73r311],[1,3846279,15676026,650,15675775,1846210,12284912,9994938959,5000000000,44,-6142706,5834758,304833,307698,24569925,7224521]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r193,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r564,fg73r574,fg73r575,fg73r576,fg73r396,fg73r30],[1,3846279,6142056,6782127,7837762,7838013,1846210,6142856,9994938959,5000000000,44,5834758,304833,307698,6756198,9533320]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r564,fg73r508,fg73r574,fg73r575,fg73r576,fg73r58,fg73r396,fg73r303],[1,3846279,12284912,15676026,15675775,1846210,9994938959,5000000000,44,6142856,5834758,304833,307698,24569925,5061041,12285562]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r275,fg73r371,fg73r564,fg73r508,fg73r574,fg73r575,fg73r576,fg73r308,fg73r119,fg73r298,fg73r581],[1,3846279,7223871,15676026,15675775,1846210,5000000000,44,1081815,5834758,304833,307698,24569925,5061041,5061041,7224521]⟩,⟨[fg73r580,fg73r327,fg73r563,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r354,fg73r577,fg73r574,fg73r578,fg73r567],[2,7692558,609666,23127504,16903010,31351550,3692420,19995644800,10000000000,5766882,2643273,10843242,721160,14554156,3071353,615396]⟩,⟨[fg73r580,fg73r327,fg73r563,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r354,fg73r577,fg73r574,fg73r567,fg73r579],[2,7692558,609666,23127504,16903010,31351550,3692420,19995644800,10000000000,5766882,5714626,10843242,721160,14554156,615396,3071353]⟩,⟨[fg73r492,fg73r493,fg73r305,fg73r296,fg73r582,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r494,fg73r372,fg73r584,fg73r495,fg73r585],[10,4786390,54939600,74435266,22045092,275946182,50383938,19841660,100036650846,50000000000,30357092,41336870,77392528,4914359,3306910,52402184]⟩,⟨[fg73r492,fg73r493,fg73r305,fg73r296,fg73r582,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r494,fg73r372,fg73r586,fg73r498,fg73r585],[10,4786390,54939600,74435266,22045092,275946182,50383938,19841660,100036650846,50000000000,30357092,41336870,77392528,4914359,3306910,52402184]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r372,fg73r508,fg73r367,fg73r587,fg73r511,fg73r588],[3,12401061,16481880,38051235,88024073,9874963,5952498,29998021217,15000000000,14347346,31777571,-4583206,1435917,13100546,992073,13100546]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r372,fg73r508,fg73r589,fg73r590,fg73r552,fg73r588],[3,12401061,16481880,38051235,88024073,9874963,5952498,29998021217,15000000000,14347346,31777571,-4583206,13100546,1435917,992073,13100546]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r372,fg73r508,fg73r591,fg73r590,fg73r592,fg73r588],[3,12401061,16481880,38051235,88024073,9874963,5952498,29998021217,15000000000,14347346,31777571,-4583206,13100546,1435917,992073,13100546]⟩,⟨[fg73r492,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r508,fg73r573,fg73r593,fg73r594,fg73r595,fg73r588,fg73r596],[3,13975070,18690269,88024073,9874963,5952498,2506810,29983673871,15000000000,-4583206,16854156,1435917,5456700,992073,3420063,-12401061]⟩,⟨[fg73r492,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r508,fg73r593,fg73r595,fg73r588,fg73r597,fg73r598,fg73r599],[3,16481880,38051235,88024073,9874963,5952498,29998021217,15000000000,14347346,-4583206,1435917,992073,13100546,-1323013,4133687,9680483]⟩,⟨[fg73r492,fg73r46,fg73r244,fg73r276,fg73r275,fg73r285,fg73r279,fg73r366,fg73r504,fg73r595,fg73r597,fg73r598,fg73r600,fg73r601,fg73r58,fg73r294],[3,2608026,1608168,97899036,5952498,16481880,29983673871,15000000000,1763919,992073,-1323013,4133687,1435917,1984146,84842757,24333132]⟩,⟨[fg73r492,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r508,fg73r595,fg73r597,fg73r598,fg73r600,fg73r601,fg73r509],[3,16481880,38054838,38051235,74923527,22975509,5952498,29983673871,15000000000,21617886,992073,-1323013,4133687,1435917,1984146,39301638]⟩,⟨[fg73r492,fg73r296,fg73r276,fg73r277,fg73r275,fg73r371,fg73r321,fg73r508,fg73r595,fg73r597,fg73r598,fg73r600,fg73r601,fg73r308,fg73r119,fg73r298],[3,2130931,88024073,9874963,5952498,15000000000,9719212,-4583206,992073,-1323013,4133687,1435917,1984146,40548438,16326129,26201092]⟩,⟨[fg73r492,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r494,fg73r508,fg73r573,fg73r593,fg73r595,fg73r588,fg73r602],[3,13975070,18690269,88024073,9874963,5952498,2506810,29983673871,15000000000,6944361,-4583206,16854156,1435917,992073,3420063,5456700]⟩,⟨[fg73r492,fg73r327,fg73r193,fg73r296,fg73r277,fg73r275,fg73r279,fg73r366,fg73r372,fg73r321,fg73r603,fg73r324,fg73r604,fg73r501,fg73r367,fg73r498],[2,8267374,172763780,60103336,14499284,3968332,19989115914,10000000000,37016998,14395450,25383370,74514666,-25383370,15885805,957278,661382]⟩,⟨[fg73r492,fg73r327,fg73r493,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r372,fg73r603,fg73r604,fg73r605,fg73r552],[10,41336870,4786390,32894508,74435266,253901090,28338846,19841660,100036650846,50000000000,30357092,36055658,22045092,-52402184,4914359,3306910]⟩]
private theorem fg73k18:WidePrice73.allOkay73 15 fg73c18=true:=by decide +kernel
@[reducible] private noncomputable def fg73c19:List FQ.C:=[⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r372,fg73r603,fg73r604,fg73r606,fg73r367,fg73r607],[10,41336870,32894508,74435266,253901090,28338846,19841660,100036650846,50000000000,30357092,36055658,22045092,-52402184,4914359,4786390,3306910]⟩,⟨[fg73r492,fg73r327,fg73r493,fg73r296,fg73r276,fg73r277,fg73r275,fg73r583,fg73r321,fg73r604,fg73r505,fg73r510,fg73r511,fg73r58,fg73r349,fg73r370],[9,37203183,4307751,44487094,258630176,35066932,17857494,16326129,1947421,-16326129,29221581,-716383,2976219,72666927,51393061,45000000000]⟩,⟨[fg73r492,fg73r327,fg73r493,fg73r305,fg73r193,fg73r296,fg73r277,fg73r275,fg73r371,fg73r366,fg73r372,fg73r604,fg73r510,fg73r511,fg73r359,fg73r608],[2,8267374,957278,286934102,325064000,125265526,65266024,3968332,9994557957,5442043,338346550,-176048146,28577490,661382,275946182,176048146]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r609,fg73r604,fg73r354,fg73r505,fg73r610,fg73r367,fg73r498,fg73r58],[1,4133687,4016320,7241702,32633012,1984166,9994557957,5000000000,1477640,4432920,5442043,9830151,-2027761,478639,330691,1622937]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r276,fg73r275,fg73r371,fg73r604,fg73r354,fg73r505,fg73r610,fg73r367,fg73r498,fg73r308,fg73r611,fg73r119],[1,4133687,5493960,5764062,32633012,1984166,5000000000,1477640,8397323,9830151,-2027761,478639,330691,-8720543,1477640,5442043]⟩,⟨[fg73r492,fg73r327,fg73r493,fg73r305,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r609,fg73r604,fg73r354,fg73r577,fg73r505,fg73r612,fg73r498],[4,16534748,1914556,16065280,28966808,130532048,7936664,39978231828,20000000000,2664686,7994058,23391109,1622937,39320604,8111044,1322764]⟩,⟨[fg73r492,fg73r327,fg73r493,fg73r305,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r609,fg73r604,fg73r354,fg73r577,fg73r505,fg73r498,fg73r613],[4,16534748,1914556,16065280,28966808,130532048,7936664,39978231828,20000000000,2664686,7994058,23391109,1622937,39320604,1322764,8111044]⟩,⟨[fg73r492,fg73r493,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r603,fg73r604,fg73r354,fg73r614,fg73r596,fg73r615],[3,1435917,6919737,21347708,76170327,2604423,5952498,29990354946,15000000000,2227025,9562143,-11789168,4914359,-15354784,-12401061,992073]⟩,⟨[fg73r492,fg73r493,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r603,fg73r604,fg73r354,fg73r597,fg73r598,fg73r615],[3,1435917,6919737,21347708,76170327,2604423,5952498,29990354946,15000000000,2227025,9562143,-11789168,4914359,-11221097,4133687,992073]⟩,⟨[fg73r492,fg73r493,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r603,fg73r604,fg73r354,fg73r616,fg73r602,fg73r615],[3,1435917,6919737,21347708,76170327,2604423,5952498,29990354946,15000000000,2227025,9562143,-11789168,4914359,2953723,12401061,992073]⟩,⟨[fg73r617,fg73r275,fg73r46,fg73r193,fg73r276,fg73r277,fg73r367,fg73r279,fg73r280,fg73r286,fg73r281,fg73r282,fg73r283,fg73r515,fg73r582],[2,3572120,16066285,2396,32404915,599,40,20013596542,10004715676,2357838,8880267,16332715,-11610488,1116812,198446]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r289,fg73r46,fg73r193,fg73r276,fg73r367,fg73r279,fg73r280,fg73r286,fg73r281,fg73r282,fg73r517,fg73r619],[4,7144240,2233624,2396,32131372,4792,64811028,80,40027190688,20009431352,4715676,17759336,32669024,2233815,396892]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r46,fg73r276,fg73r367,fg73r279,fg73r280,fg73r378,fg73r286,fg73r287,fg73r307,fg73r313,fg73r620,fg73r520],[4,7144240,2233624,64798000,64811028,80,39999128058,20009431352,7456042,4715676,50425964,25212982,17759336,396892,2435435]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r305,fg73r46,fg73r276,fg73r367,fg73r328,fg73r378,fg73r291,fg73r302,fg73r620,fg73r380,fg73r521,fg73r58,fg73r288],[20,35721200,11168120,124082412,160656860,324055140,400,3953016,124094392,23578380,19625364,1984460,128047408,19834677,500306624,100047156760]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r46,fg73r390,fg73r276,fg73r367,fg73r290,fg73r280,fg73r286,fg73r620,fg73r380,fg73r521,fg73r58,fg73r522],[4,7144240,2233624,32131372,32669024,64811028,80,19995836008,13595344,4715676,396892,50425964,2004399,100851928,32666628]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r46,fg73r276,fg73r367,fg73r290,fg73r280,fg73r291,fg73r287,fg73r620,fg73r521,fg73r58,fg73r292,fg73r295,fg73r621],[4,7144240,2233624,115226360,64811028,80,19995836008,13595344,32669024,50425964,396892,18338911,50425964,32669024,27953348,83097384]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r289,fg73r46,fg73r276,fg73r367,fg73r290,fg73r280,fg73r620,fg73r380,fg73r521,fg73r58,fg73r299,fg73r311],[4,7144240,2233624,2396,64800396,64811028,80,19995836008,13595344,396892,50428360,10171655,100851928,4715676,32669024]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r305,fg73r46,fg73r193,fg73r276,fg73r277,fg73r367,fg73r290,fg73r280,fg73r523,fg73r620,fg73r299,fg73r396],[4,7144240,2233624,50425964,14372036,4792,39596848,25214180,80,19995836008,13595344,2435435,396892,4715676,42973516]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r305,fg73r46,fg73r276,fg73r277,fg73r367,fg73r290,fg73r280,fg73r291,fg73r523,fg73r620,fg73r58,fg73r300,fg73r301],[6,10716360,3350436,75638946,69247246,83239868,13976674,120,29993754012,20393016,7073514,17343829,595338,95371196,102451898,54762706]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r46,fg73r276,fg73r367,fg73r290,fg73r286,fg73r523,fg73r620,fg73r381,fg73r308,fg73r382,fg73r119,fg73r309],[4,7144240,2233624,64800396,64811028,80,20009431352,4715676,2435435,396892,42973516,100851928,25214180,27190688,50425964]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r46,fg73r276,fg73r367,fg73r279,fg73r280,fg73r286,fg73r620,fg73r380,fg73r521,fg73r383,fg73r384,fg73r58],[1,1786060,558406,16200099,16202757,20,9997918004,5002357838,1178919,99223,12606491,2542764,8167256,599,25212383]⟩,⟨[fg73r617,fg73r275,fg73r618,fg73r289,fg73r46,fg73r276,fg73r367,fg73r290,fg73r286,fg73r620,fg73r521,fg73r383,fg73r308,fg73r119,fg73r386],[4,7144240,2233624,2396,64800396,64811028,80,20009431352,4715676,396892,10171655,32669024,100851928,27190688,50428360]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r305,fg73r46,fg73r56,fg73r277,fg73r290,fg73r371,fg73r366,fg73r523,fg73r519,fg73r58,fg73r560,fg73r561],[12,21848136,4746840,923268,151898136,3000,128866376,33466148,240,59974246554,25753446,27837695,1239396,169931680,169946080,84973040]⟩,⟨[fg73r622,fg73r493,fg73r511,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r372,fg73r321,fg73r523,fg73r623,fg73r624],[12,4746840,923268,44745332,128866376,33466148,240,120033454748,60000000000,84961640,21848136,132855748,40224708,27837695,1239396,84973040]⟩,⟨[fg73r622,fg73r493,fg73r511,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r372,fg73r321,fg73r497,fg73r625,fg73r496],[12,4746840,923268,44745332,128866376,33466148,240,120033454748,60000000000,84961640,21848136,132855748,40224708,1015469,1239396,84973040]⟩,⟨[fg73r622,fg73r327,fg73r46,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r508,fg73r505,fg73r590,fg73r626,fg73r627,fg73r556],[3,5462034,31300187,32216594,8366537,60,29998306760,15000000000,11183483,31299437,-1015469,14734617,1186710,230817,309849,21243260]⟩,⟨[fg73r622,fg73r327,fg73r289,fg73r46,fg73r572,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r508,fg73r573,fg73r505,fg73r506,fg73r607,fg73r628],[3,5462034,10056177,750,360,32215874,8365817,60,29987123277,15000000000,-1015469,21242900,14734617,1186710,230817,309849]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r511,fg73r289,fg73r46,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r505,fg73r605,fg73r629,fg73r58,fg73r630],[12,21848136,4746840,923268,125197748,3000,128866376,33466148,240,119948493108,60000000000,58938468,-1015469,1239396,169931680,84973040]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r193,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r505,fg73r510,fg73r515,fg73r631,fg73r349,fg73r252],[8,14565424,3164560,178845292,127644500,64044348,160,79965662072,40000000000,125198748,39292312,-11110375,615512,826264,98382276,125200748]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r505,fg73r510,fg73r515,fg73r631,fg73r58,fg73r512,fg73r632,fg73r359],[1,1820678,395570,8366787,7950019,20,9995707759,5000000000,4911539,612589,76939,103283,25316356,8366537,7644300,3352059]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r289,fg73r46,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r505,fg73r510,fg73r515,fg73r631,fg73r58,fg73r360],[12,21848136,4746840,125197748,3000,128866376,33466148,240,119948493108,60000000000,58938468,-1015469,923268,1239396,169931680,84973040]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r511,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r354,fg73r577,fg73r505,fg73r612,fg73r633],[12,21848136,4746840,923268,56524892,95400228,240,119957145552,60000000000,8652444,56521892,59655484,8148592,91532836,17748543,1239396]⟩]
private theorem fg73k19:WidePrice73.allOkay73 15 fg73c19=true:=by decide +kernel
@[reducible] private noncomputable def fg73c20:List FQ.C:=[⟨[fg73r622,fg73r327,fg73r493,fg73r511,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r354,fg73r577,fg73r505,fg73r625,fg73r613],[12,21848136,4746840,923268,56524892,95400228,240,119957145552,60000000000,8652444,56521892,59655484,8148592,91532836,1239396,17748543]⟩,⟨[fg73r524,fg73r327,fg73r46,fg73r276,fg73r290,fg73r371,fg73r283,fg73r275,fg73r367,fg73r515,fg73r634,fg73r308,fg73r611,fg73r119,fg73r309,fg73r310],[1,128771,350,10000100,20,5000000000,-9555732,167500,14751,156964,5888111,9408920,5888111,1888489,2694100,13664711]⟩,⟨[fg73r524,fg73r327,fg73r193,fg73r296,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r287,fg73r283,fg73r275,fg73r367,fg73r515,fg73r560,fg73r561],[6,772626,14201712,7385744,48224378,11776222,120,29994334533,5665467,16164600,47761030,1005000,88506,941784,46214312,23107156]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r296,fg73r390,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r636,fg73r536,fg73r637,fg73r496],[1,167500,14751,2694050,7776250,4877345,9663178,336922,20,9998396493,5000000000,284982,128771,2465311,156964,2225411]⟩,⟨[fg73r635,fg73r542,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r536,fg73r527,fg73r638,fg73r515,fg73r496],[12,2010000,32328600,74617736,93315000,96448756,23552444,240,119977338132,60000000000,1545252,68602492,773359,1883568,177012,46214312]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r527,fg73r638,fg73r515,fg73r639,fg73r640,fg73r58,fg73r641],[2,257542,335000,1611122,700,20000200,40,19996223022,10000000000,1110245,313928,29502,3776978,4228564,18817840,11776222]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r305,fg73r193,fg73r296,fg73r277,fg73r275,fg73r279,fg73r366,fg73r527,fg73r638,fg73r515,fg73r640,fg73r642,fg73r169],[4,515084,670000,10776200,202365320,79999400,40000400,80,39992446044,20000000000,4108979,627856,59004,8457128,47554356,48894400]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r527,fg73r638,fg73r515,fg73r640,fg73r642,fg73r641],[12,1545252,2010000,32328600,37632880,101182660,18818540,240,119977338132,60000000000,12326937,1883568,177012,25371384,41480408,55682120]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r499,fg73r527,fg73r638,fg73r643],[12,2010000,177012,32328600,28403424,47100688,96448756,23552444,240,119977338132,60000000000,1545252,46214312,773359,1883568,22388180]⟩,⟨[fg73r635,fg73r543,fg73r305,fg73r276,fg73r275,fg73r279,fg73r366,fg73r636,fg73r321,fg73r644,fg73r499,fg73r645,fg73r502,fg73r539,fg73r646,fg73r367],[28,413028,115777296,242365720,560,279947122308,140000000000,3605588,112901440,37637080,55594308,34920464,14318788,20039783,4394992,4690000]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r636,fg73r321,fg73r644,fg73r499,fg73r502,fg73r646,fg73r531],[4,670000,59004,11550976,39612312,80,40027366508,20000000000,34920464,515084,1162864,388088,7942044,22000092,627856,5357145]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r636,fg73r644,fg73r499,fg73r502,fg73r647,fg73r648],[4,670000,59004,10388112,1162864,39612312,80,40027366508,20000000000,34920464,515084,388088,7942044,22000092,3473577,627856]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r636,fg73r644,fg73r499,fg73r502,fg73r649,fg73r638],[4,670000,59004,10388112,1162864,39612312,80,40027366508,20000000000,34920464,515084,388088,7942044,22000092,3473577,627856]⟩,⟨[fg73r635,fg73r327,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r508,fg73r640,fg73r650,fg73r651,fg73r652,fg73r237,fg73r58,fg73r294],[1,128771,9999925,175,20,2694050,9998111511,5000000000,1414929,2114282,167500,14751,156964,805386,9408220,5082200]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r371,fg73r504,fg73r640,fg73r650,fg73r651,fg73r652,fg73r308,fg73r119,fg73r310],[6,772626,16164300,24323703,48997737,11002863,120,30000000000,773359,12685692,1005000,88506,941784,-14975071,11330934,23107156]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r508,fg73r640,fg73r650,fg73r651,fg73r652,fg73r509],[1,128771,2694050,13920530,7776250,6111800,3888300,20,9998111511,5000000000,4108979,2114282,167500,14751,156964,5776789]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r543,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r640,fg73r653,fg73r654,fg73r655],[12,1545252,2010000,177012,28403424,33214976,96448756,23552444,240,119977338132,60000000000,13885712,25371384,773359,1883568,46214312]⟩,⟨[fg73r656,fg73r275,fg73r289,fg73r193,fg73r296,fg73r244,fg73r276,fg73r277,fg73r367,fg73r286,fg73r281,fg73r283,fg73r515,fg73r582,fg73r288],[6,6322488,66054225,33249564,22777168,13286207,48621742,11389634,2167584,4366434,10629441,-519524,1595562,351234,30008732868]⟩,⟨[fg73r656,fg73r275,fg73r289,fg73r193,fg73r296,fg73r244,fg73r277,fg73r367,fg73r290,fg73r280,fg73r286,fg73r283,fg73r515,fg73r582,fg73r293],[2,2107496,18474928,101240378,40006884,24179130,20003792,722528,9999367809,3543147,1455478,-16380422,531854,117078,48621742]⟩,⟨[fg73r656,fg73r275,fg73r289,fg73r244,fg73r572,fg73r276,fg73r367,fg73r290,fg73r280,fg73r286,fg73r283,fg73r515,fg73r582,fg73r294,fg73r58],[6,6322488,55424784,12526364,350,60011376,2167584,29998103427,10629441,4366434,10869410,1595562,351234,34166802,56345022]⟩,⟨[fg73r656,fg73r275,fg73r289,fg73r46,fg73r276,fg73r367,fg73r290,fg73r286,fg73r283,fg73r515,fg73r582,fg73r292,fg73r308,fg73r355,fg73r119,fg73r310],[1,1053748,9237464,350,10001896,361264,5001455478,727739,-9577949,265927,58539,5694817,9390837,5694817,3543147,13477303]⟩,⟨[fg73r656,fg73r275,fg73r289,fg73r193,fg73r296,fg73r276,fg73r277,fg73r367,fg73r290,fg73r280,fg73r291,fg73r283,fg73r515,fg73r582,fg73r300,fg73r301],[6,6322488,55424784,3257814,19866212,50077220,9934156,2167584,29998103427,10629441,4366434,54589162,1595562,351234,58019642,31193038]⟩,⟨[fg73r656,fg73r275,fg73r618,fg73r289,fg73r296,fg73r244,fg73r276,fg73r367,fg73r279,fg73r280,fg73r286,fg73r281,fg73r316,fg73r517,fg73r619],[1,1053748,265927,11085649,5694467,239484,10001896,361264,10003064179,5001455478,727739,1848185,5694817,443932,58539]⟩,⟨[fg73r656,fg73r275,fg73r618,fg73r289,fg73r296,fg73r276,fg73r367,fg73r279,fg73r280,fg73r378,fg73r286,fg73r307,fg73r313,fg73r620,fg73r520],[2,2107496,531854,18474928,15564272,20003792,722528,20008516551,10002910956,9780933,1455478,1608701,4175338,117078,661819]⟩,⟨[fg73r656,fg73r275,fg73r618,fg73r289,fg73r296,fg73r276,fg73r277,fg73r367,fg73r328,fg73r378,fg73r286,fg73r291,fg73r620,fg73r380,fg73r521,fg73r288],[3,3161244,797781,37285594,13773206,26695493,3310195,1083792,1158525,7153866,1024692,1158525,175617,9573202,1400572,15004366434]⟩,⟨[fg73r656,fg73r275,fg73r618,fg73r289,fg73r193,fg73r296,fg73r277,fg73r367,fg73r290,fg73r280,fg73r286,fg73r620,fg73r380,fg73r521,fg73r293],[4,4214992,1063708,85308116,202480756,80013768,40007584,1445056,19998735618,7086294,2910956,234156,48358260,10765927,97243484]⟩,⟨[fg73r656,fg73r275,fg73r618,fg73r289,fg73r276,fg73r367,fg73r290,fg73r280,fg73r286,fg73r313,fg73r620,fg73r380,fg73r521,fg73r294,fg73r58],[4,4214992,1063708,45299132,40007584,1445056,19998735618,7086294,2910956,1400,234156,8349276,763681,22779268,37563348]⟩,⟨[fg73r656,fg73r275,fg73r618,fg73r289,fg73r296,fg73r276,fg73r367,fg73r290,fg73r286,fg73r307,fg73r313,fg73r620,fg73r380,fg73r308,fg73r119],[1,1053748,265927,10561102,6458498,10001896,361264,5001455478,727739,5694817,764031,58539,1323638,-8457295,3543147]⟩,⟨[fg73r656,fg73r275,fg73r618,fg73r289,fg73r193,fg73r296,fg73r276,fg73r277,fg73r367,fg73r290,fg73r280,fg73r291,fg73r523,fg73r620,fg73r300,fg73r301],[12,12644976,3191124,110849568,6515628,39732424,100154440,19868312,4335168,59996206854,21258882,8732868,19567433,702468,116039284,62386076]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r287,fg73r282,fg73r283,fg73r275,fg73r367,fg73r515,fg73r560,fg73r561],[2,595210,12221287,17429941,2570259,40,9998681834,1318166,10345909,5206091,7860198,89374,153628,441608,10413182,5206591]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r276,fg73r277,fg73r371,fg73r366,fg73r287,fg73r282,fg73r283,fg73r275,fg73r367,fg73r536,fg73r537,fg73r560,fg73r561],[2,595210,12221287,17429941,2570259,9998681834,1318166,10345909,5206091,7860198,89374,153628,40,441608,10413182,5206591]⟩,⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r287,fg73r544,fg73r548,fg73r634,fg73r657,fg73r58,fg73r550],[4,1190420,178748,307256,31105400,40000400,80,19997363668,2636332,31104000,883216,11188401,25833736,25833736,6531680,56940136]⟩]
private theorem fg73k20:WidePrice73.allOkay73 15 fg73c20=true:=by decide +kernel
@[reducible] private noncomputable def fg73c21:List FQ.C:=[⟨[fg73r535,fg73r327,fg73r525,fg73r526,fg73r305,fg73r193,fg73r276,fg73r277,fg73r290,fg73r371,fg73r366,fg73r287,fg73r546,fg73r544,fg73r560,fg73r561],[12,3571260,536244,921768,41648728,42091176,94167464,25833736,240,59992091004,7908996,51663272,19552831,2649648,83303456,41651728]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r390,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r536,fg73r659,fg73r496],[1,44687,76814,1957332,5281198,7776250,1273033,8271633,1728467,20,9998681834,5000000000,297605,4666900,220804,3046633]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r321,fg73r499,fg73r645,fg73r660,fg73r654],[12,536244,921768,42091176,50615920,94167464,25833736,240,119984182008,60000000000,3571260,1047352,17116392,24535336,1376615,2649648]⟩,⟨[fg73r658,fg73r543,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r499,fg73r502,fg73r529,fg73r367,fg73r654,fg73r58],[4,307256,7829328,864200,39567600,432800,80,39994727336,20000000000,1190420,5705464,24535336,-3630351,178748,883216,35040280]⟩,⟨[fg73r658,fg73r543,fg73r296,fg73r276,fg73r277,fg73r275,fg73r371,fg73r636,fg73r321,fg73r499,fg73r645,fg73r529,fg73r367,fg73r654,fg73r308,fg73r119],[12,921768,50615920,94167464,25833736,240,60000000000,3571260,1047352,17116392,24535336,1376615,536244,2649648,-42091176,15817992]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r305,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r636,fg73r644,fg73r499,fg73r502,fg73r531,fg73r654],[4,178748,307256,7396528,1297000,39567600,80,40029334816,20000000000,34607480,1190420,432800,5705464,24102536,3630351,883216]⟩,⟨[fg73r658,fg73r327,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r508,fg73r640,fg73r650,fg73r651,fg73r661,fg73r237,fg73r58,fg73r294],[1,297605,9999925,175,20,1957332,9998681834,5000000000,1972517,1723971,44687,76814,220804,638991,9408220,5818918]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r371,fg73r504,fg73r640,fg73r650,fg73r651,fg73r661,fg73r308,fg73r119,fg73r310],[6,1785630,11743992,27208251,48460347,11540253,120,30000000000,1376615,10343826,268122,460884,1324824,-22422203,7908996,20825864]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r508,fg73r640,fg73r650,fg73r651,fg73r661,fg73r509],[1,297605,1957332,13920530,7776250,6111800,3888300,20,9998681834,5000000000,3929849,1723971,44687,76814,220804,5206466]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r640,fg73r662,fg73r367,fg73r663,fg73r664,fg73r665],[4,1190420,7829328,55682120,31105000,24447200,15553200,80,39994727336,20000000000,6895884,3929849,178748,307256,883216,20825864]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r305,fg73r46,fg73r56,fg73r277,fg73r290,fg73r371,fg73r366,fg73r387,fg73r554,fg73r58,fg73r560,fg73r561],[12,27509328,20741868,6220164,862784208,3012,700085900,222008276,240,59901616710,98383290,192395681,23703276,837535312,837549712,418774856]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r305,fg73r296,fg73r390,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r372,fg73r667,fg73r496],[1,1728489,518347,7580510,29233738,16991747,52676576,12836774,20,10046819319,5000000000,63216534,2292444,40439839,1975273,29233989]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r372,fg73r586,fg73r668,fg73r496],[12,20741868,6220164,90966120,418771844,700085900,222008276,240,120221996888,60000000000,418763468,27509328,621212044,6711529,23703276,418774856]⟩,⟨[fg73r666,fg73r511,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r372,fg73r501,fg73r367,fg73r668,fg73r496],[12,6220164,90966120,418771844,700085900,222008276,240,120221996888,60000000000,418763468,27509328,621212044,6711529,20741868,23703276,418774856]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r305,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r644,fg73r499,fg73r502,fg73r503,fg73r668],[4,6913956,2073388,23798344,195914496,165882904,80,40483505828,20000000000,549094688,9169776,6523696,72112556,195913492,31502355,7901092]⟩,⟨[fg73r666,fg73r327,fg73r244,fg73r572,fg73r56,fg73r275,fg73r285,fg73r279,fg73r366,fg73r514,fg73r504,fg73r505,fg73r506,fg73r607,fg73r627,fg73r58],[12,27509328,223516127,104292609,478077624,240,90963108,119803236432,60000000000,3012,13423058,243846996,20741868,6220164,23703276,1671876184]⟩,⟨[fg73r666,fg73r327,fg73r46,fg73r56,fg73r277,fg73r275,fg73r371,fg73r321,fg73r504,fg73r505,fg73r506,fg73r607,fg73r627,fg73r308,fg73r119,fg73r298],[6,13754664,163905874,343331421,104292609,120,30000000000,163904368,6711529,121923498,10370934,3110082,11851638,254863288,98383290,209387428]⟩,⟨[fg73r666,fg73r327,fg73r511,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r324,fg73r505,fg73r501,fg73r367,fg73r668,fg73r669],[4,9169776,2073388,30322040,119647328,273244744,113885536,80,39934411140,20000000000,119648332,81282332,22178565,6913956,7901092,179474396]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r193,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r505,fg73r510,fg73r515,fg73r670,fg73r349,fg73r252],[8,18339552,13827912,206535196,575994516,257276100,160,79868822280,40000000000,327809740,162564664,-22843293,4146776,15802184,388453820,327811748]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r305,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r505,fg73r510,fg73r515,fg73r670,fg73r58,fg73r512,fg73r632],[2,4584888,3456978,15161020,111004640,79679604,40,19967205570,10000000000,40641166,10368933,1036694,3950546,287594736,111004138,32794430]⟩,⟨[fg73r666,fg73r327,fg73r511,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r354,fg73r577,fg73r505,fg73r610,fg73r367,fg73r670],[12,27509328,6220164,65456308,478077624,240,120363443388,60000000000,560209968,65453296,274976288,78209708,556685828,-104292609,20741868,23703276]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r354,fg73r577,fg73r505,fg73r668,fg73r613],[12,27509328,20741868,6220164,65456308,478077624,240,120363443388,60000000000,560209968,65453296,274976288,78209708,556685828,23703276,104292609]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r354,fg73r577,fg73r597,fg73r598,fg73r671,fg73r672],[12,20741868,6220164,65456308,478077624,240,120363443388,60000000000,560209968,65453296,274976288,78209708,538346276,9169776,23703276,104292609]⟩]
private theorem fg73k21:WidePrice73.allOkay73 15 fg73c21=true:=by decide +kernel
@[reducible] private noncomputable def fg73c22:List FQ.C:=[⟨[fg73r365,fg73r327,fg73r479,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r673,fg73r476,fg73r483,fg73r481,fg73r484,fg73r58,fg73r634,fg73r674,fg73r141],[1,3806295,317628,15676026,15675775,1827018,4997509355,2490645,7304272,86,1535714,304500,19589834,24569925,7304272,7304272,7304872]⟩,⟨[fg73r562,fg73r327,fg73r563,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r565,fg73r321,fg73r584,fg73r566,fg73r676],[10,38062950,3176280,100222444,117578082,39179668,18270180,100106338726,50000000000,22662774,44496284,9166718,30612998,21821520,4233069,3045000,44496284]⟩,⟨[fg73r562,fg73r327,fg73r563,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r565,fg73r321,fg73r677,fg73r567,fg73r676],[10,38062950,3176280,100222444,117578082,39179668,18270180,100106338726,50000000000,22662774,44496284,4933649,30612998,21821520,4233069,3045000,44496284]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r321,fg73r508,fg73r367,fg73r678,fg73r679,fg73r680],[3,11418885,16717848,39723053,7304272,5481054,30023002361,15000000000,37946231,14031342,26982413,6546456,-3819574,952884,11124071,913500,11124071]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r321,fg73r508,fg73r681,fg73r682,fg73r683,fg73r680],[3,11418885,16717848,39723053,7304272,5481054,30023002361,15000000000,37946231,6640039,26982413,6546456,-3819574,11124071,952884,913500,11124071]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r321,fg73r508,fg73r684,fg73r685,fg73r686,fg73r680],[3,11418885,16717848,39723053,7304272,5481054,30023002361,15000000000,37946231,1910468,26982413,6546456,-3819574,952884,10171187,913500,11124071]⟩,⟨[fg73r562,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r568,fg73r564,fg73r321,fg73r508,fg73r684,fg73r687,fg73r688,fg73r680,fg73r689],[3,16717848,39723053,7304272,5481054,30023002361,15000000000,37946231,11418885,2367518,6546456,-3819574,952884,5024550,913500,11124071,8344187]⟩,⟨[fg73r562,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r564,fg73r321,fg73r508,fg73r573,fg73r687,fg73r688,fg73r680,fg73r600,fg73r690,fg73r596],[12,142763854,158892212,29217088,21924216,119940224520,60000000000,25580400,26185824,-15278296,75892462,20098200,3654000,6550053,3811536,757947,-45675540]⟩,⟨[fg73r562,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r568,fg73r564,fg73r321,fg73r508,fg73r573,fg73r688,fg73r680,fg73r600,fg73r690,fg73r691],[12,142763854,158892212,29217088,21924216,119940224520,60000000000,45675540,3060,26185824,-15278296,75892462,3654000,6550053,3811536,757947,-20098200]⟩,⟨[fg73r562,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r568,fg73r564,fg73r321,fg73r508,fg73r573,fg73r688,fg73r680,fg73r600,fg73r690,fg73r692],[12,142763854,158892212,29217088,21924216,119940224520,60000000000,25577340,40199460,26185824,-15278296,75892462,3654000,6550053,3811536,757947,20098200]⟩,⟨[fg73r562,fg73r327,fg73r193,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r564,fg73r565,fg73r321,fg73r693,fg73r324,fg73r694,fg73r570,fg73r367,fg73r567],[6,22837770,182422809,21491079,18590083,10962108,59970112260,30000000000,2326116,61927904,61570735,48477823,108900263,-48477823,24319894,1905768,1827000]⟩,⟨[fg73r562,fg73r327,fg73r563,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r565,fg73r321,fg73r693,fg73r694,fg73r695,fg73r683],[10,38062950,3176280,139402112,78398414,18270180,99988799722,50000000000,22662774,5316616,14737511,30612998,61001188,39179668,-44496284,4233069,3045000]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r696,fg73r697,fg73r321,fg73r603,fg73r604,fg73r698,fg73r367,fg73r699],[10,38062950,139402112,78398414,18270180,99988799722,50000000000,22662774,5316616,22815722,30612998,61001188,39179668,-44496284,4233069,3176280,3045000]⟩,⟨[fg73r562,fg73r327,fg73r563,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r565,fg73r321,fg73r693,fg73r694,fg73r700,fg73r679],[10,38062950,3176280,139402112,78398414,18270180,99988799722,50000000000,22662774,5316616,181373,30612998,61001188,39179668,-44496284,4233069,3045000]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r275,fg73r385,fg73r583,fg73r696,fg73r321,fg73r609,fg73r604,fg73r354,fg73r701,fg73r702,fg73r367,fg73r703,fg73r370],[54,205539930,611724600,846491850,98658972,209715582,19758026,24156,179407910,61571702,164957080,229473608,398877030,-82926531,17151912,16443000,270000000000]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r275,fg73r371,fg73r366,fg73r564,fg73r321,fg73r694,fg73r354,fg73r574,fg73r704,fg73r367,fg73r567,fg73r705,fg73r706],[12,45675540,136357693,188109300,21924216,59970112260,29887740,5368,18150575,9291928,69067408,88639340,-18428118,3811536,3654000,8873035,418893]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r582,fg73r276,fg73r275,fg73r371,fg73r366,fg73r696,fg73r609,fg73r604,fg73r701,fg73r702,fg73r367,fg73r703,fg73r350,fg73r58],[18,68513310,171225454,44831610,282163950,32886324,89955168390,44831610,8052,58769502,131476896,132959010,-27642177,5717304,5481000,32682746,474941396]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r275,fg73r371,fg73r366,fg73r564,fg73r321,fg73r707,fg73r694,fg73r574,fg73r704,fg73r367,fg73r567,fg73r708,fg73r419],[12,45675540,170891397,188109300,21924216,59970112260,29887740,5368,259886503,69067408,147426744,88639340,-18428118,3811536,3654000,59775480,34952597]⟩,⟨[fg73r562,fg73r563,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r321,fg73r693,fg73r694,fg73r354,fg73r709,fg73r596,fg73r710],[1,317628,13375802,9533069,1827018,9996904540,5000000000,1137459,249457,7684288,5253505,3071353,-3320810,1411023,-4609958,-3806295,304500]⟩,⟨[fg73r562,fg73r563,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r568,fg73r564,fg73r321,fg73r693,fg73r694,fg73r354,fg73r691,fg73r710],[1,317628,13375802,9533069,1827018,9996904540,5000000000,1137459,249457,3806295,8487951,5253505,3071353,-3320810,1411023,-4609958,304500]⟩,⟨[fg73r562,fg73r563,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r321,fg73r693,fg73r694,fg73r354,fg73r711,fg73r692,fg73r710],[1,317628,13375802,9533069,1827018,9996904540,5000000000,1137459,249457,16904204,5253505,3071353,-3320810,1411023,803663,3806295,304500]⟩,⟨[fg73r368,fg73r327,fg73r479,fg73r46,fg73r276,fg73r290,fg73r371,fg73r366,fg73r673,fg73r476,fg73r483,fg73r481,fg73r484,fg73r58,fg73r634,fg73r674,fg73r141],[2,7692558,609666,31352052,31351550,3692420,9994938959,5061041,14449042,178,3071428,615396,39020166,49139850,14449042,14449042,14450242]⟩,⟨[fg73r580,fg73r327,fg73r563,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r565,fg73r584,fg73r566,fg73r676],[5,19231395,1524165,61424560,39359964,58868792,19510083,9231050,50064319376,25000000000,22401649,22407644,4886393,15641498,2076659,1538490,22407644]⟩,⟨[fg73r580,fg73r327,fg73r563,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r565,fg73r677,fg73r567,fg73r676],[5,19231395,1524165,61424560,39359964,58868792,19510083,9231050,50064319376,25000000000,22401649,22407644,2809734,15641498,2076659,1538490,22407644]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r508,fg73r367,fg73r678,fg73r679,fg73r680],[3,11538837,36854736,10171392,39802804,7224521,5538630,30029628568,15000000000,44811691,14261004,27311014,-3979076,914499,11203822,923094,11203822]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r508,fg73r681,fg73r682,fg73r683,fg73r680],[3,11538837,36854736,10171392,39802804,7224521,5538630,30029628568,15000000000,44811691,6732368,27311014,-3979076,11203822,914499,923094,11203822]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r564,fg73r565,fg73r508,fg73r684,fg73r685,fg73r686,fg73r680],[3,11538837,36854736,10171392,39802804,7224521,5538630,30029628568,15000000000,44811691,1990204,27311014,-3979076,914499,10289323,923094,11203822]⟩,⟨[fg73r580,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r568,fg73r564,fg73r508,fg73r684,fg73r687,fg73r688,fg73r680,fg73r689],[3,36854736,10171392,39802804,7224521,5538630,30029628568,15000000000,44811691,11538837,2452045,-3979076,914499,5077311,923094,11203822,8443135]⟩,⟨[fg73r580,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r514,fg73r564,fg73r508,fg73r573,fg73r687,fg73r688,fg73r600,fg73r690,fg73r596],[6,73705875,65154475,79605608,14449042,11077260,59969637351,30000000000,3597,12924492,-7958152,44811691,10154622,1846188,1828998,3692376,-23077674]⟩,⟨[fg73r580,fg73r46,fg73r276,fg73r275,fg73r285,fg73r279,fg73r366,fg73r568,fg73r564,fg73r508,fg73r688,fg73r680,fg73r600,fg73r690,fg73r691,fg73r58,fg73r311],[1,15675376,15675775,1846210,12284912,9994938959,5000000000,3846279,240,-6142706,307698,325,304833,615071,-1692437,24569925,7224521]⟩,⟨[fg73r580,fg73r305,fg73r193,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r568,fg73r564,fg73r688,fg73r600,fg73r690,fg73r691,fg73r396,fg73r30],[1,6142056,6782127,7837762,7838013,1846210,6142856,9994938959,5000000000,3846279,240,307698,304833,615396,-1692437,6756198,9533320]⟩,⟨[fg73r580,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r568,fg73r564,fg73r508,fg73r688,fg73r600,fg73r690,fg73r691,fg73r58,fg73r396,fg73r303],[1,12284912,15676026,15675775,1846210,9994938959,5000000000,3846279,240,6142856,307698,304833,615396,-1692437,24569925,5061041,12285562]⟩]
private theorem fg73k22:WidePrice73.allOkay73 16 fg73c22=true:=by decide +kernel
@[reducible] private noncomputable def fg73c23:List FQ.C:=[⟨[fg73r580,fg73r305,fg73r46,fg73r276,fg73r275,fg73r371,fg73r568,fg73r564,fg73r508,fg73r688,fg73r600,fg73r690,fg73r691,fg73r308,fg73r119,fg73r298,fg73r581],[1,7223871,15676026,15675775,1846210,5000000000,3846279,240,1081815,307698,304833,615396,-1692437,24569925,5061041,5061041,7224521]⟩,⟨[fg73r580,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r514,fg73r568,fg73r564,fg73r508,fg73r573,fg73r688,fg73r600,fg73r690,fg73r692],[6,73705875,65154475,79605608,14449042,11077260,59969637351,30000000000,3597,12923052,20310684,-7958152,44811691,1846188,1828998,3692376,10154622]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r193,fg73r296,fg73r277,fg73r275,fg73r279,fg73r366,fg73r564,fg73r565,fg73r693,fg73r324,fg73r694,fg73r570,fg73r367,fg73r567],[1,3846279,5372640,12335067,1850980,1851231,1846210,9994938959,5000000000,451448,7989786,6912272,12153716,-6912272,2846075,304833,307698]⟩,⟨[fg73r580,fg73r327,fg73r563,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r565,fg73r693,fg73r694,fg73r695,fg73r683],[5,19231395,1524165,41914477,39359964,39358709,9231050,50025299210,25000000000,41911732,2897561,7887356,15641498,19510083,-22407644,2076659,1538490]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r696,fg73r697,fg73r603,fg73r604,fg73r698,fg73r367,fg73r699],[5,19231395,41914477,39359964,39358709,9231050,50025299210,25000000000,41911732,2897561,11950332,15641498,19510083,-22407644,2076659,1524165,1538490]⟩,⟨[fg73r580,fg73r327,fg73r563,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r565,fg73r693,fg73r694,fg73r700,fg73r679],[5,19231395,1524165,41914477,39359964,39358709,9231050,50025299210,25000000000,41911732,2897561,657058,15641498,19510083,-22407644,2076659,1538490]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r275,fg73r385,fg73r583,fg73r696,fg73r609,fg73r604,fg73r354,fg73r701,fg73r702,fg73r367,fg73r703,fg73r370],[2,7692558,22980448,16755954,31351550,3692420,9680914,147056,181586,1589376,4621072,9827970,14554156,-3071353,609666,615396,10000000000]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r275,fg73r371,fg73r564,fg73r694,fg73r354,fg73r574,fg73r704,fg73r367,fg73r567,fg73r308,fg73r712,fg73r119],[2,7692558,24569824,18345330,31351550,3692420,10000000000,181586,1442320,13006722,14554156,-3071353,609666,615396,-2887038,1442320,10122082]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r582,fg73r276,fg73r275,fg73r371,fg73r366,fg73r696,fg73r609,fg73r604,fg73r701,fg73r702,fg73r367,fg73r703,fg73r58],[2,7692558,18066463,11841969,5061041,31351550,3692420,9994938959,5061041,181586,6503361,14449042,14554156,-3071353,609666,615396,49139850]⟩,⟨[fg73r580,fg73r327,fg73r46,fg73r276,fg73r275,fg73r371,fg73r366,fg73r564,fg73r321,fg73r707,fg73r694,fg73r574,fg73r704,fg73r367,fg73r567,fg73r708,fg73r419],[4,15385116,13562607,62703100,7384840,19989877918,10122082,363172,72268105,23128804,49142248,29108312,-6142706,1219332,1230792,20244164,26011595]⟩,⟨[fg73r580,fg73r563,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r693,fg73r694,fg73r354,fg73r709,fg73r596,fg73r710],[3,914499,27640677,24446642,28599207,5538630,30006872890,15000000000,19332394,907873,23949979,9214059,-10121932,4153318,-14278427,-11538837,923094]⟩,⟨[fg73r580,fg73r563,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r568,fg73r564,fg73r693,fg73r694,fg73r354,fg73r691,fg73r710],[3,914499,27640677,24446642,28599207,5538630,30006872890,15000000000,19332394,907873,11538837,26689569,9214059,-10121932,4153318,-14278427,923094]⟩,⟨[fg73r580,fg73r563,fg73r305,fg73r46,fg73r276,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r564,fg73r693,fg73r694,fg73r354,fg73r711,fg73r692,fg73r710],[3,914499,27640677,24446642,28599207,5538630,30006872890,15000000000,19332394,907873,52506833,9214059,-10121932,4153318,2739590,11538837,923094]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r582,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r372,fg73r508,fg73r367,fg73r713,fg73r511,fg73r714],[5,20668435,27469800,37217633,11022546,137973091,25191969,9920830,50018325423,25000000000,15178546,18027829,9828718,2393195,6550273,1653455,6550273]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r582,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r372,fg73r508,fg73r715,fg73r590,fg73r552,fg73r714],[5,20668435,27469800,37217633,11022546,137973091,25191969,9920830,50018325423,25000000000,15178546,18027829,9828718,6550273,2393195,1653455,6550273]⟩,⟨[fg73r492,fg73r327,fg73r305,fg73r296,fg73r582,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r583,fg73r372,fg73r508,fg73r716,fg73r590,fg73r592,fg73r714],[5,20668435,27469800,37217633,11022546,137973091,25191969,9920830,50018325423,25000000000,15178546,18027829,9828718,6550273,2393195,1653455,6550273]⟩,⟨[fg73r492,fg73r305,fg73r296,fg73r582,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r583,fg73r494,fg73r508,fg73r717,fg73r594,fg73r718,fg73r714],[3,13081208,20970311,492318,83463989,14435047,5952498,3400672,30023237673,15000000000,13187934,12401061,4536962,1435917,19136952,992073,3420063]⟩,⟨[fg73r719,fg73r720,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r322,fg73r320,fg73r321,fg73r721,fg73r722,fg73r723],[5,2792030,36293577,70674311,62674874,18338911,100,50032131379,25011789190,14180453,5894595,8930300,35594271,38528813,496115,12177175,14180453]⟩,⟨[fg73r719,fg73r720,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r320,fg73r321,fg73r523,fg73r721,fg73r724],[12,6700872,7694048,214995796,161764060,32669024,240,119975016048,60028294056,14147028,21432720,130803700,171879688,28793063,1190676,85947032]⟩,⟨[fg73r719,fg73r720,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r322,fg73r320,fg73r321,fg73r523,fg73r721,fg73r723],[20,11168120,213366488,243730284,240957756,83097384,400,200216201176,100047156760,85947032,23578380,35721200,103410124,85923072,12177175,1984460,85947032]⟩,⟨[fg73r719,fg73r720,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r320,fg73r321,fg73r497,fg73r725,fg73r722],[12,6700872,7694048,214995796,161764060,32669024,240,119975016048,60028294056,14147028,21432720,130803700,171879688,1083017,1190676,85947032]⟩,⟨[fg73r719,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r322,fg73r320,fg73r321,fg73r644,fg73r500,fg73r725,fg73r726],[2,1116812,16328858,35296401,26599671,40,20016502588,10004715676,6888860,2357838,3572120,6929326,20313732,5805843,907791,198446,6888860]⟩,⟨[fg73r719,fg73r275,fg73r46,fg73r244,fg73r572,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r508,fg73r573,fg73r333,fg73r727,fg73r728],[3,5358180,68991963,2030374,4083628,48608271,60,29993754012,15007073514,3536757,44893434,-1083017,15372756,15630771,1675218,297669]⟩,⟨[fg73r719,fg73r275,fg73r193,fg73r56,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r323,fg73r324,fg73r325,fg73r501,fg73r582,fg73r729],[12,21432720,756268968,116409924,68095664,240,119975016048,60028294056,14147028,180224260,300947408,121373672,349027264,-121373672,77317139,6700872,1190676]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r193,fg73r56,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r320,fg73r321,fg73r323,fg73r325,fg73r605,fg73r730,fg73r731],[4,7144240,2233624,77576024,3330652,80,40098089984,20009431352,35472656,4715676,118245964,6671936,34070840,-69543496,11229577,396892,87256816]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r605,fg73r730,fg73r630,fg73r295],[4,7144240,2233624,42103368,165652324,64811028,80,39991672016,20009431352,32669024,100851928,32669024,86179076,-5805843,396892,83097384,27953348]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r321,fg73r333,fg73r605,fg73r730,fg73r630,fg73r299],[12,21432720,6700872,93641080,300942828,161764060,32669024,240,119975016048,60028294056,171879688,62523084,-1083017,1190676,85947032,14147028]⟩,⟨[fg73r719,fg73r275,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r320,fg73r321,fg73r323,fg73r325,fg73r606,fg73r582,fg73r732],[20,35721200,213366488,326827668,157860372,400,199966909024,100047156760,2849648,23578380,67688924,169020456,83097384,-85947032,12519477,11168120,1984460]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r193,fg73r56,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r320,fg73r321,fg73r323,fg73r325,fg73r510,fg73r733,fg73r734],[12,21432720,6700872,1105296232,184505588,240,120817810848,60028294056,280931600,14147028,878278788,369043072,189469336,-470400936,77317139,1190676,698054528]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r323,fg73r325,fg73r510,fg73r733,fg73r632,fg73r359,fg73r58],[4,7144240,2233624,32131372,32142004,80,39991672016,20009431352,4715676,11827996,16334512,-16334512,2361413,396892,77617248,76192424,35513880]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r510,fg73r733,fg73r360,fg73r295],[4,7144240,2233624,42103368,165652324,64811028,80,39991672016,20009431352,32669024,100851928,32669024,86179076,-5805843,396892,83097384,27953348]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r321,fg73r333,fg73r510,fg73r733,fg73r360,fg73r735,fg73r299],[4,7144240,2233624,9434344,165652324,64811028,80,39991672016,20009431352,100851928,20841028,-5805843,396892,50428360,32669024,4715676]⟩]
private theorem fg73k23:WidePrice73.allOkay73 16 fg73c23=true:=by decide +kernel
@[reducible] private noncomputable def fg73c24:List FQ.C:=[⟨[fg73r719,fg73r275,fg73r720,fg73r193,fg73r56,fg73r277,fg73r515,fg73r279,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r510,fg73r733,fg73r360,fg73r736],[4,7144240,2233624,527846732,43518984,108330012,80,39991672016,20009431352,4715676,195378612,4715676,30272380,-25900009,396892,135520700,297036688]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r510,fg73r733,fg73r737,fg73r738],[2,3572120,1116812,52080650,27281262,5124252,40,19995836008,10004715676,2357838,29928956,2357838,15136190,3990083,198446,18719596,17323514]⟩,⟨[fg73r719,fg73r275,fg73r46,fg73r276,fg73r515,fg73r328,fg73r286,fg73r291,fg73r321,fg73r344,fg73r325,fg73r354,fg73r333,fg73r610,fg73r582,fg73r739,fg73r288],[84,150029040,2036142780,1361031588,1680,190334816,40924740,58104456,1493614328,236598176,577564168,108485336,646397220,-121922703,46906104,8334732,420198058392]⟩,⟨[fg73r719,fg73r275,fg73r305,fg73r193,fg73r327,fg73r276,fg73r515,fg73r290,fg73r280,fg73r286,fg73r320,fg73r325,fg73r354,fg73r610,fg73r582,fg73r739,fg73r348],[4,7144240,51445892,158349656,32131372,64811028,80,19995836008,13595344,4715676,43421716,-32131372,64800396,-5805843,2233624,396892,111303804]⟩,⟨[fg73r719,fg73r275,fg73r289,fg73r46,fg73r276,fg73r515,fg73r290,fg73r280,fg73r286,fg73r325,fg73r333,fg73r610,fg73r582,fg73r739,fg73r346,fg73r349,fg73r58],[4,7144240,77617248,64800396,64811028,80,19995836008,13595344,4715676,16334512,53510052,-5805843,2233624,396892,16334512,34093848,100851928]⟩,⟨[fg73r719,fg73r275,fg73r46,fg73r276,fg73r515,fg73r290,fg73r286,fg73r321,fg73r325,fg73r333,fg73r610,fg73r582,fg73r739,fg73r349,fg73r308,fg73r355,fg73r119],[4,7144240,207755692,64811028,80,20009431352,4715676,142955296,32669024,86179076,-5805843,2233624,396892,83097384,-42103368,32669024,27190688]⟩,⟨[fg73r719,fg73r275,fg73r46,fg73r276,fg73r515,fg73r290,fg73r280,fg73r291,fg73r321,fg73r325,fg73r354,fg73r357,fg73r333,fg73r610,fg73r582,fg73r739,fg73r350],[4,7144240,79826331,64811028,80,19995836008,13595344,4715676,8713585,4715676,27317798,127110,30780820,-5805843,2233624,396892,17132849]⟩,⟨[fg73r719,fg73r275,fg73r46,fg73r276,fg73r515,fg73r290,fg73r280,fg73r321,fg73r344,fg73r325,fg73r333,fg73r610,fg73r582,fg73r739,fg73r740,fg73r419,fg73r299],[4,7144240,97085542,64811028,80,19995836008,13595344,100725566,22729232,50428360,30780820,-5805843,2233624,396892,17759336,126362,4715676]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r344,fg73r325,fg73r354,fg73r333,fg73r612,fg73r741],[4,7144240,2233624,35013224,61945956,64811028,80,39991672016,20009431352,4715676,29814584,4969896,14909688,17759336,30780820,5805843,396892]⟩,⟨[fg73r719,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r344,fg73r325,fg73r354,fg73r333,fg73r725,fg73r613],[4,7144240,2233624,35013224,61945956,64811028,80,39991672016,20009431352,4715676,29814584,4969896,14909688,17759336,30780820,396892,5805843]⟩,⟨[fg73r719,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r321,fg73r344,fg73r323,fg73r325,fg73r342,fg73r343,fg73r742],[4,2233624,24311398,80388906,41587656,80,40000893491,20009431352,3073825,4715676,51331359,4173159,11611686,-2166034,-7327916,-7144240,396892]⟩,⟨[fg73r719,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r321,fg73r344,fg73r323,fg73r325,fg73r362,fg73r363,fg73r742],[12,6700872,72934194,241166718,124762968,240,120002680473,60028294056,9221475,14147028,153994077,12519477,34835058,-6498102,-14839508,7144240,1190676]⟩,⟨[fg73r719,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r321,fg73r344,fg73r323,fg73r325,fg73r506,fg73r364,fg73r742],[4,2233624,24311398,80388906,41587656,80,40000893491,20009431352,3073825,4715676,51331359,4173159,11611686,-2166034,183676,7144240,396892]⟩,⟨[fg73r513,fg73r327,fg73r374,fg73r516,fg73r46,fg73r56,fg73r290,fg73r371,fg73r366,fg73r673,fg73r287,fg73r519,fg73r521,fg73r58,fg73r634,fg73r674,fg73r621],[2,3641356,791140,153878,42049930,15900038,40,9995707759,4292241,16733074,25316356,206566,9413585,25316356,16733074,16733074,42050630]⟩,⟨[fg73r622,fg73r493,fg73r511,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r494,fg73r372,fg73r321,fg73r623,fg73r496,fg73r743],[1,395570,76939,1775601,11715453,3765434,20,10006694249,5000000000,2197195,2929765,1820678,7164959,3352059,103283,2198145,2929765]⟩,⟨[fg73r622,fg73r493,fg73r511,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r494,fg73r372,fg73r321,fg73r523,fg73r623,fg73r743],[4,1582280,307756,3585372,3800,48620328,16820252,80,40033803460,20000000000,16990808,7282712,21625772,13408236,2198145,413132,16994608]⟩,⟨[fg73r622,fg73r493,fg73r511,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r385,fg73r675,fg73r494,fg73r372,fg73r321,fg73r644,fg73r500,fg73r625,fg73r676],[2,791140,153878,6326512,21816219,40,20018989144,10000000000,6778676,6931650,3641356,7681578,13257662,5916181,637363,206566,6931650]⟩,⟨[fg73r622,fg73r327,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r372,fg73r321,fg73r508,fg73r367,fg73r618,fg73r713,fg73r745,fg73r680],[3,5462034,11186333,32216594,8366537,60,30008363687,15000000000,21240410,27751903,10056177,-1015469,1186710,230817,10621630,309849,10621630]⟩,⟨[fg73r622,fg73r327,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r372,fg73r321,fg73r508,fg73r715,fg73r590,fg73r515,fg73r671,fg73r680],[3,5462034,11186333,32216594,8366537,60,30008363687,15000000000,21240410,27751903,10056177,-1015469,10621630,1186710,230817,309849,10621630]⟩,⟨[fg73r622,fg73r327,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r372,fg73r508,fg73r716,fg73r590,fg73r626,fg73r627,fg73r680,fg73r746],[3,5462034,11184233,42482920,32216594,8366537,60,29987123277,15000000000,70232723,-1015469,21241835,1186710,230817,309849,21241835,21240410]⟩,⟨[fg73r622,fg73r46,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r508,fg73r573,fg73r717,fg73r747,fg73r594,fg73r748,fg73r680,fg73r596],[3,4123383,32216594,8366537,60,29988930588,15000000000,1807311,10056177,-1015469,15309716,1186710,230817,2594505,309849,2966772,-5462034]⟩,⟨[fg73r622,fg73r305,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r321,fg73r508,fg73r717,fg73r747,fg73r748,fg73r680,fg73r597,fg73r598,fg73r749],[3,11186333,32216594,8366537,60,30008363687,15000000000,21240410,21242510,-1015469,1186710,230817,309849,10621630,-773827,1820678,7654858]⟩,⟨[fg73r622,fg73r289,fg73r46,fg73r572,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r508,fg73r573,fg73r747,fg73r748,fg73r597,fg73r598,fg73r600,fg73r690],[3,10056177,750,360,32215874,8365817,60,29987123277,15000000000,-1015469,21242900,230817,309849,-773827,1820678,1186710,1780062]⟩,⟨[fg73r622,fg73r46,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r321,fg73r508,fg73r573,fg73r717,fg73r747,fg73r748,fg73r680,fg73r602],[3,4123383,32216594,8366537,60,29988930588,15000000000,1807311,2867529,10056177,-1015469,15309716,1186710,230817,309849,2966772,2594505]⟩,⟨[fg73r622,fg73r327,fg73r511,fg73r296,fg73r744,fg73r56,fg73r275,fg73r279,fg73r366,fg73r675,fg73r372,fg73r321,fg73r693,fg73r694,fg73r501,fg73r367,fg73r670],[4,7282712,307756,3585372,3800,65440580,80,39983342704,20000000000,170556,14343060,30228488,16820252,-16994608,2493945,1582280,413132]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r511,fg73r56,fg73r275,fg73r279,fg73r366,fg73r372,fg73r693,fg73r694,fg73r605,fg73r629,fg73r58,fg73r750,fg73r731,fg73r2],[2,3641356,791140,153878,32633112,40,19991415518,10000000000,6909996,8366537,-8366537,1225178,206566,17166564,15288600,15070655,16732574]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r511,fg73r296,fg73r56,fg73r277,fg73r275,fg73r675,fg73r694,fg73r505,fg73r605,fg73r629,fg73r58,fg73r750,fg73r731,fg73r370],[12,21848136,4746840,923268,17165964,134589364,39189136,240,17168964,-17168964,24600540,1846025,1239396,112704800,96582808,40224708,60000000000]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r511,fg73r56,fg73r275,fg73r279,fg73r366,fg73r694,fg73r505,fg73r605,fg73r629,fg73r58,fg73r750,fg73r731,fg73r10,fg73r751],[4,7282712,1582280,307756,31800076,80,39982831036,20000000000,33466148,86578452,-5916181,413132,101265424,97509496,13408236,33467148,33466148]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r511,fg73r46,fg73r56,fg73r275,fg73r371,fg73r321,fg73r694,fg73r505,fg73r605,fg73r629,fg73r308,fg73r712,fg73r119,fg73r630],[4,7282712,1582280,307756,130976644,31800076,80,20000000000,97509496,33466148,86578452,-5916181,413132,3755928,33466148,17168964,84101260]⟩,⟨[fg73r622,fg73r327,fg73r296,fg73r744,fg73r56,fg73r275,fg73r279,fg73r366,fg73r675,fg73r372,fg73r321,fg73r693,fg73r694,fg73r606,fg73r367,fg73r618,fg73r671],[4,7282712,3585372,3800,65440580,80,39983342704,20000000000,170556,14343060,30228488,16820252,-16994608,2493945,1582280,307756,413132]⟩,⟨[fg73r622,fg73r327,fg73r493,fg73r46,fg73r56,fg73r275,fg73r371,fg73r321,fg73r694,fg73r505,fg73r510,fg73r515,fg73r631,fg73r308,fg73r712,fg73r119,fg73r360],[4,7282712,1582280,130976644,31800076,80,20000000000,97509496,33466148,86578452,-5916181,307756,413132,3755928,33466148,17168964,84101260]⟩,⟨[fg73r622,fg73r327,fg73r511,fg73r289,fg73r56,fg73r275,fg73r279,fg73r675,fg73r321,fg73r707,fg73r694,fg73r505,fg73r610,fg73r367,fg73r752,fg73r58,fg73r370],[12,21848136,923268,56524892,95400228,240,25753446,25753446,25750446,42050630,100398444,91532836,-17748543,4746840,1239396,252292380,60000000000]⟩]
private theorem fg73k24:WidePrice73.allOkay73 16 fg73c24=true:=by decide +kernel
@[reducible] private noncomputable def fg73c25:List FQ.C:=[⟨[fg73r622,fg73r327,fg73r511,fg73r744,fg73r56,fg73r275,fg73r371,fg73r366,fg73r694,fg73r505,fg73r610,fg73r367,fg73r752,fg73r58,fg73r705,fg73r706,fg73r348],[8,14565424,615512,80777922,63600152,160,39982831036,17168964,-6922813,25446686,-11832362,3164560,826264,169063700,40387961,33467148,53362807]⟩,⟨[fg73r622,fg73r327,fg73r511,fg73r289,fg73r46,fg73r56,fg73r275,fg73r371,fg73r366,fg73r694,fg73r505,fg73r610,fg73r367,fg73r752,fg73r58,fg73r705,fg73r349],[4,7282712,307756,30577200,33467148,31800076,80,19991415518,8584482,16733074,53112304,-5916181,1582280,413132,101265424,16733074,33902038]⟩,⟨[fg73r622,fg73r327,fg73r511,fg73r46,fg73r56,fg73r275,fg73r371,fg73r366,fg73r707,fg73r694,fg73r505,fg73r610,fg73r367,fg73r752,fg73r58,fg73r350,fg73r349],[36,65544408,2769804,250404496,286200684,720,179922739662,77260338,100398444,301195332,377612292,-53245629,14240520,3718188,1036586564,125197748,154520676]⟩,⟨[fg73r622,fg73r327,fg73r511,fg73r289,fg73r46,fg73r56,fg73r275,fg73r371,fg73r366,fg73r372,fg73r694,fg73r610,fg73r367,fg73r752,fg73r58,fg73r708,fg73r353],[2,3641356,153878,15288600,16733574,15900038,40,9995707759,4292241,7345886,-8584482,5517419,791140,206566,50632712,8584482,33902038]⟩,⟨[fg73r622,fg73r327,fg73r511,fg73r46,fg73r56,fg73r275,fg73r371,fg73r321,fg73r694,fg73r354,fg73r505,fg73r610,fg73r367,fg73r752,fg73r308,fg73r712,fg73r119],[12,21848136,923268,56524892,95400228,240,60000000000,40224708,16297184,84101260,91532836,-17748543,4746840,1239396,-72833476,16297184,51506892]⟩,⟨[fg73r622,fg73r493,fg73r511,fg73r289,fg73r193,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r354,fg73r614,fg73r596,fg73r668],[2,791140,153878,1532574,1900,26988263,744137,40,19991415518,10000000000,10343588,5172044,-5172044,4156575,-4162366,-3641356,206566]⟩,⟨[fg73r622,fg73r493,fg73r511,fg73r289,fg73r193,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r354,fg73r597,fg73r598,fg73r668],[6,2373420,461634,4597722,5700,80964789,2232411,120,59974246554,30000000000,31030764,15516132,-15516132,12469725,-8845742,3641356,619698]⟩,⟨[fg73r622,fg73r493,fg73r511,fg73r289,fg73r193,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r354,fg73r616,fg73r602,fg73r668],[2,791140,153878,1532574,1900,26988263,744137,40,19991415518,10000000000,10343588,5172044,-5172044,4156575,521010,3641356,206566]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r305,fg73r296,fg73r276,fg73r277,fg73r275,fg73r371,fg73r536,fg73r527,fg73r638,fg73r515,fg73r676,fg73r308,fg73r712,fg73r119],[20,2575420,3350000,53881000,109310688,145343156,54658844,400,100000000000,50142984,8991317,3139280,295020,46214312,-139767664,-46214312,37769780]⟩,⟨[fg73r635,fg73r542,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r527,fg73r638,fg73r515,fg73r676,fg73r753,fg73r596],[20,3350000,53881000,139767664,109310688,46214312,145343156,54658844,400,199962230220,100000000000,8991317,3139280,295020,46214312,-52718404,-2575420]⟩,⟨[fg73r635,fg73r542,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r527,fg73r638,fg73r515,fg73r676,fg73r754,fg73r598],[60,10050000,161643000,419302992,327932064,138642936,436029468,163976532,1200,599886690660,300000000000,26973951,9417840,885060,138642936,-155579792,2575420]⟩,⟨[fg73r635,fg73r542,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r527,fg73r638,fg73r515,fg73r676,fg73r755,fg73r756],[20,3350000,53881000,139767664,109310688,46214312,145343156,54658844,400,199962230220,100000000000,8991317,3139280,295020,46214312,50142984,2575420]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r367,fg73r663,fg73r757,fg73r758,fg73r680],[3,386313,8082150,18654434,23328750,24112189,5888111,60,29994334533,15000000000,16764310,773359,502500,44253,5776789,470892,5776789]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r759,fg73r760,fg73r515,fg73r761,fg73r680],[3,386313,8082150,18654434,23328750,24112189,5888111,60,29994334533,15000000000,16764310,773359,5776789,502500,44253,470892,5776789]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r762,fg73r760,fg73r763,fg73r652,fg73r680],[3,386313,8082150,18654434,23328750,24112189,5888111,60,29994334533,15000000000,16764310,773359,5776789,502500,44253,470892,5776789]⟩,⟨[fg73r635,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r636,fg73r508,fg73r764,fg73r765,fg73r643,fg73r766,fg73r680],[3,447430,11019714,15694030,24112189,5888111,60,7634720,29994334533,15000000000,386313,773359,502500,44253,1881183,470892,1959429]⟩,⟨[fg73r635,fg73r327,fg73r543,fg73r193,fg73r296,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r321,fg73r693,fg73r324,fg73r694,fg73r529,fg73r367,fg73r767],[4,515084,59004,107256608,43221244,8297496,80,39992446044,20000000000,23245776,5075252,15851452,33042948,-15851452,8406853,670000,627856]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r693,fg73r694,fg73r662,fg73r367,fg73r663,fg73r768],[20,2575420,7666688,139767664,109310688,99128844,8444532,400,199962230220,100000000000,50142984,46214312,-46214312,8991317,3350000,295020,3139280]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r693,fg73r694,fg73r769,fg73r515,fg73r770],[20,2575420,3350000,7666688,139767664,109310688,99128844,8444532,400,199962230220,100000000000,50142984,46214312,-46214312,8991317,295020,3139280]⟩,⟨[fg73r635,fg73r327,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r675,fg73r707,fg73r694,fg73r354,fg73r640,fg73r771,fg73r367,fg73r648,fg73r370],[12,1545252,177012,8776156,3069828,78207088,120001200,240,7553956,23552444,63103376,7553956,57368360,-11002863,2010000,1883568,60000000000]⟩,⟨[fg73r635,fg73r327,fg73r543,fg73r305,fg73r276,fg73r275,fg73r371,fg73r366,fg73r694,fg73r640,fg73r771,fg73r367,fg73r648,fg73r705,fg73r706,fg73r772,fg73r58],[4,515084,59004,3220144,40000400,80,19996223022,3776978,11776222,32009572,-3667621,670000,627856,11775522,700,19330178,37634980]⟩,⟨[fg73r635,fg73r327,fg73r543,fg73r305,fg73r296,fg73r276,fg73r275,fg73r371,fg73r694,fg73r354,fg73r640,fg73r771,fg73r367,fg73r648,fg73r308,fg73r712,fg73r119],[12,1545252,177012,32328600,54654644,120001200,240,60000000000,15998488,54658844,57368360,-11002863,2010000,1883568,-160382980,15998488,22661868]⟩,⟨[fg73r635,fg73r327,fg73r543,fg73r276,fg73r275,fg73r371,fg73r366,fg73r536,fg73r321,fg73r707,fg73r694,fg73r771,fg73r367,fg73r648,fg73r708,fg73r419,fg73r773],[36,4635756,531036,360003600,720,179966007198,33992802,3907960,253784428,27974548,15938040,32996301,6030000,5650704,67985604,84936692,264019560]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r640,fg73r649,fg73r774],[12,1545252,2010000,177012,16330112,48393564,70653132,120001200,240,119977338132,60000000000,15998488,47995464,22661868,57368360,11002863,1883568]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r640,fg73r638,fg73r775],[12,1545252,2010000,177012,16330112,48393564,70653132,120001200,240,119977338132,60000000000,15998488,47995464,22661868,57368360,1883568,11002863]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r693,fg73r694,fg73r753,fg73r596,fg73r768,fg73r776],[20,3350000,295020,7666688,139767664,109310688,99128844,8444532,400,199962230220,100000000000,46214312,-46214312,-52718404,-2575420,3139280,8991317]⟩,⟨[fg73r635,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r693,fg73r694,fg73r753,fg73r596,fg73r768,fg73r777,fg73r367],[20,295020,7666688,139767664,109310688,99128844,8444532,400,199962230220,100000000000,46214312,-46214312,-52718404,-2575420,3139280,8991317,3350000]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r753,fg73r596,fg73r768,fg73r778],[12,2010000,177012,16330112,48393564,70653132,120001200,240,119977338132,60000000000,15998488,47995464,22661868,55823108,-1545252,1883568,11002863]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r693,fg73r694,fg73r754,fg73r598,fg73r768,fg73r779],[60,10050000,885060,23000064,419302992,327932064,297386532,25333596,1200,599886690660,300000000000,138642936,-138642936,-155579792,2575420,9417840,26973951]⟩,⟨[fg73r635,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r693,fg73r694,fg73r754,fg73r598,fg73r768,fg73r780,fg73r367,fg73r663],[60,23000064,419302992,327932064,297386532,25333596,1200,599886690660,300000000000,138642936,-138642936,-155579792,2575420,9417840,26973951,10050000,885060]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r754,fg73r598,fg73r768,fg73r781],[12,2010000,177012,16330112,48393564,70653132,120001200,240,119977338132,60000000000,15998488,47995464,22661868,56338192,515084,1883568,11002863]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r693,fg73r694,fg73r354,fg73r755,fg73r756,fg73r768],[6,1005000,88506,829814,24196782,35326566,37994874,120,59988669066,30000000000,4331623,11002863,1992006,328071,656788,772626,941784]⟩]
private theorem fg73k25:WidePrice73.allOkay73 16 fg73c25=true:=by decide +kernel
@[reducible] private noncomputable def fg73c26:List FQ.C:=[⟨[fg73r782,fg73r720,fg73r289,fg73r193,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r322,fg73r320,fg73r321,fg73r721,fg73r722,fg73r723],[1,265927,3052760,8114231,7571163,2430733,361264,10004159955,5001455478,1597382,727739,1053748,4075966,6184754,58539,1323638,1597382]⟩,⟨[fg73r782,fg73r720,fg73r289,fg73r193,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r320,fg73r321,fg73r523,fg73r721,fg73r724],[6,1595562,8732268,35906330,48621742,11389634,2167584,59996206854,30008732868,4366434,6322488,37234852,46692816,7964369,351234,23915648]⟩,⟨[fg73r782,fg73r720,fg73r289,fg73r193,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r320,fg73r321,fg73r523,fg73r721,fg73r723],[10,2659270,38469428,67815766,23915648,73064354,26954606,3612640,99993678090,50014554780,7277390,10537480,30170556,53905712,3309095,585390,23915648]⟩,⟨[fg73r782,fg73r720,fg73r289,fg73r193,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r320,fg73r321,fg73r783,fg73r497,fg73r725],[6,1595562,32647916,11990682,48621742,11389634,2167584,59996206854,30008732868,4366434,6322488,13319204,22777168,23915648,129881,351234]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r244,fg73r572,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r508,fg73r333,fg73r727,fg73r728],[6,6322488,28651022,21917201,1998447,52618636,7392740,2167584,59996206854,30008732868,4366434,26774062,-519524,16918932,1595562,351234]⟩,⟨[fg73r782,fg73r275,fg73r193,fg73r327,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r323,fg73r324,fg73r325,fg73r501,fg73r582,fg73r729],[6,6322488,174529998,3970911,16947664,2167584,59996206854,30008732868,4366434,34086602,76956940,21531856,55766891,-25502767,13415062,1595562,351234]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r193,fg73r296,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r333,fg73r605,fg73r730,fg73r731,fg73r750],[6,6322488,1595562,11990682,22777168,48621742,11389634,2167584,59996206854,30008732868,4366434,16918932,-129881,351234,55425084,79340732]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r305,fg73r276,fg73r515,fg73r279,fg73r280,fg73r328,fg73r286,fg73r320,fg73r323,fg73r325,fg73r605,fg73r730,fg73r731,fg73r784],[2,2107496,531854,14910182,20003092,722528,20055076440,10002910956,18780274,1455478,31921604,350,-18780624,5600911,117078,33385560,30169208]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r605,fg73r730,fg73r630,fg73r295],[1,1053748,265927,13323980,9391187,10001896,361264,9999367809,5001455478,5694817,9390837,5694817,14209456,-970783,58539,13477303,4967078]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r289,fg73r193,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r340,fg73r320,fg73r321,fg73r325,fg73r605,fg73r730,fg73r299],[10,10537480,2659270,38469428,67815766,73064354,26954606,3612640,99993678090,50014554780,23915648,19633076,53905712,-23915648,3769473,585390,31193038]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r193,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r325,fg73r606,fg73r582,fg73r732],[10,10537480,38469428,67815766,23915648,73064354,26954606,3612640,99993678090,50014554780,7277390,19633076,53905712,-23915648,3769473,2659270,585390]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r193,fg73r296,fg73r276,fg73r277,fg73r515,fg73r328,fg73r291,fg73r325,fg73r333,fg73r510,fg73r733,fg73r632,fg73r359,fg73r288],[6,6322488,1595562,24516696,24590408,47715122,12296254,2167584,7086294,4366434,-2719860,11479212,323429,351234,74807632,55425084,30008732868]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r325,fg73r333,fg73r510,fg73r733,fg73r632,fg73r359,fg73r434,fg73r58],[1,1053748,265927,350,10001896,361264,9999367809,5001455478,727739,5694817,14209456,-970783,58539,22714817,9237514,5694817,9390837]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r305,fg73r193,fg73r296,fg73r277,fg73r515,fg73r290,fg73r280,fg73r291,fg73r320,fg73r325,fg73r510,fg73r733,fg73r359,fg73r335],[2,2107496,531854,54589326,101240378,40006884,20003792,722528,9999367809,3543147,1455478,91603840,-48621742,8060330,117078,73064354,50077220]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r510,fg73r733,fg73r360,fg73r295],[1,1053748,265927,13323980,9391187,10001896,361264,9999367809,5001455478,5694817,9390837,5694817,14209456,-970783,58539,13477303,4967078]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r289,fg73r46,fg73r276,fg73r515,fg73r279,fg73r280,fg73r321,fg73r333,fg73r510,fg73r733,fg73r360,fg73r735,fg73r299],[1,1053748,265927,7629163,9391187,10001896,361264,9999367809,5001455478,9390837,2819822,-970783,58539,7782486,5694817,727739]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r193,fg73r56,fg73r277,fg73r515,fg73r279,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r510,fg73r733,fg73r360,fg73r736],[8,8429984,2127416,482776732,11116460,91131628,2890112,79994942472,40011643824,5821912,193376916,5821912,34202400,-20615015,468312,119476804,233658260]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r291,fg73r321,fg73r325,fg73r333,fg73r510,fg73r733,fg73r737,fg73r738],[4,4214992,1063708,36644810,39854261,153323,1445056,39997471236,20005821912,2910956,36950056,2910956,17101200,4627093,234156,14325911,33734254]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r46,fg73r276,fg73r515,fg73r328,fg73r286,fg73r291,fg73r321,fg73r344,fg73r325,fg73r333,fg73r610,fg73r582,fg73r739,fg73r288],[6,6322488,19643659,8828919,60011376,2167584,7086294,3543147,823287,49258728,13477303,34168902,31347524,-5824698,1595562,351234,30008732868]⟩,⟨[fg73r782,fg73r275,fg73r305,fg73r276,fg73r515,fg73r290,fg73r279,fg73r328,fg73r286,fg73r321,fg73r354,fg73r333,fg73r610,fg73r582,fg73r739,fg73r346,fg73r348],[2,2107496,128202,20003792,722528,10002910956,21538053,9541449,1455478,1847485,1848185,5639644,-1941566,531854,117078,9541449,7214296]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r46,fg73r276,fg73r515,fg73r290,fg73r280,fg73r286,fg73r321,fg73r325,fg73r333,fg73r610,fg73r582,fg73r739,fg73r346,fg73r349],[2,2107496,3868692,18782374,20003792,722528,9999367809,3543147,1455478,18781674,5694817,17029278,-1941566,531854,117078,5694817,9870155]⟩,⟨[fg73r782,fg73r275,fg73r46,fg73r276,fg73r515,fg73r290,fg73r280,fg73r286,fg73r291,fg73r344,fg73r325,fg73r354,fg73r333,fg73r610,fg73r582,fg73r739,fg73r350],[150,158062200,216940376,1500284400,54189600,749952585675,265736025,27798572,81362278,98995122,378347644,475874906,783688100,-145617450,39889050,8780850,494874074]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r46,fg73r276,fg73r515,fg73r290,fg73r280,fg73r340,fg73r321,fg73r344,fg73r325,fg73r333,fg73r610,fg73r582,fg73r739,fg73r299],[6,6322488,12557365,15915213,60011376,2167584,29998103427,10629441,6263007,56345022,13477303,34168902,31347524,-5824698,1595562,351234,10629441]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r289,fg73r193,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r344,fg73r325,fg73r354,fg73r333,fg73r612,fg73r741],[3,3161244,797781,14236289,13962918,30005688,1083792,29998103427,15004366434,2183217,17083401,3607148,10821444,6263007,15673762,2912349,175617]⟩,⟨[fg73r782,fg73r275,fg73r720,fg73r289,fg73r193,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r344,fg73r325,fg73r354,fg73r333,fg73r725,fg73r613],[3,3161244,797781,14236289,13962918,30005688,1083792,29998103427,15004366434,2183217,17083401,3607148,10821444,6263007,15673762,175617,2912349]⟩,⟨[fg73r782,fg73r720,fg73r289,fg73r193,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r344,fg73r325,fg73r342,fg73r343,fg73r742],[2,531854,8196482,8285891,4029235,16120660,3883132,722528,19998735618,10002910956,1455478,11535037,1256491,-259762,-2013340,-2107496,117078]⟩,⟨[fg73r782,fg73r720,fg73r289,fg73r193,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r344,fg73r325,fg73r362,fg73r363,fg73r742],[6,1595562,24589446,24857673,12087705,48361980,11649396,2167584,59996206854,30008732868,4366434,34605111,3769473,-779286,-3932524,2107496,351234]⟩,⟨[fg73r782,fg73r720,fg73r289,fg73r193,fg73r327,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r321,fg73r344,fg73r323,fg73r325,fg73r364,fg73r742],[2,531854,12079614,8285891,146103,12237528,722528,19998735618,10002910956,1455478,94156,11535037,1256491,3883132,-259762,2013340,117078]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r276,fg73r290,fg73r371,fg73r366,fg73r673,fg73r287,fg73r282,fg73r283,fg73r275,fg73r367,fg73r515,fg73r634,fg73r44,fg73r674],[1,297605,2255255,10000100,20,4999340917,659083,2570259,3887825,3888175,-6417010,44687,76814,220804,2570259,6458684,2570259]⟩,⟨[fg73r535,fg73r327,fg73r193,fg73r276,fg73r371,fg73r366,fg73r673,fg73r287,fg73r282,fg73r283,fg73r275,fg73r367,fg73r536,fg73r537,fg73r634,fg73r44,fg73r674],[1,297605,2255255,10000100,4999340917,659083,2570259,3887825,3888175,-6417010,44687,76814,20,220804,2570259,6458684,2570259]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r536,fg73r584,fg73r659,fg73r676],[20,893740,1536280,39146640,153455416,113873272,41651728,143061864,56940136,400,199973636680,100000000000,5952100,54776136,4820233,4416080,41651728]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r367,fg73r663,fg73r757,fg73r648,fg73r680],[3,892815,5871996,20935726,23328750,23541866,6458434,60,29996045502,15000000000,15653951,1376615,134061,230442,5206466,662412,5206466]⟩]
private theorem fg73k26:WidePrice73.allOkay73 16 fg73c26=true:=by decide +kernel
@[reducible] private noncomputable def fg73c27:List FQ.C:=[⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r759,fg73r760,fg73r515,fg73r785,fg73r680],[3,892815,5871996,20935726,23328750,23541866,6458434,60,29996045502,15000000000,15653951,1376615,5206466,134061,230442,662412,5206466]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r762,fg73r760,fg73r763,fg73r661,fg73r680],[3,892815,5871996,20935726,23328750,23541866,6458434,60,29996045502,15000000000,15653951,1376615,5206466,134061,230442,662412,5206466]⟩,⟨[fg73r658,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r636,fg73r321,fg73r508,fg73r764,fg73r765,fg73r643,fg73r786,fg73r680],[3,13901448,15132190,23541866,6458434,60,7034278,29996045502,15000000000,892815,1162282,1376615,134061,230442,2478210,662412,1689327]⟩,⟨[fg73r658,fg73r327,fg73r543,fg73r193,fg73r296,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r321,fg73r693,fg73r324,fg73r694,fg73r529,fg73r367,fg73r654],[12,3571260,921768,335457576,127666992,29455072,240,119984182008,60000000000,69858476,21785080,45273064,101410136,-45273064,25823815,536244,2649648]⟩,⟨[fg73r658,fg73r327,fg73r542,fg73r543,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r321,fg73r693,fg73r694,fg73r653,fg73r768],[20,5952100,893740,1536280,153455416,111368184,101410136,15288408,400,199973636680,100000000000,48824036,2505088,41651728,-41651728,9236313,4416080]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r275,fg73r279,fg73r366,fg73r536,fg73r693,fg73r694,fg73r367,fg73r663,fg73r664,fg73r787],[2,595210,67913,4261966,7692802,4012947,12306698,40,19997363668,10000000000,12271454,3846751,-7859698,89374,153628,441608,9236313]⟩,⟨[fg73r658,fg73r327,fg73r542,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r321,fg73r693,fg73r694,fg73r769,fg73r515,fg73r770],[20,5952100,893740,153455416,111368184,101410136,15288408,400,199973636680,100000000000,48824036,2505088,41651728,-41651728,9236313,1536280,4416080]⟩,⟨[fg73r658,fg73r327,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r640,fg73r771,fg73r367,fg73r770],[12,3571260,921768,2926912,27861936,77497008,120001200,240,119984182008,60000000000,20561072,61683216,15817992,61809796,-11540253,536244,2649648]⟩,⟨[fg73r658,fg73r327,fg73r542,fg73r543,fg73r296,fg73r276,fg73r275,fg73r385,fg73r675,fg73r321,fg73r707,fg73r694,fg73r354,fg73r640,fg73r649,fg73r654,fg73r370],[36,10713780,1608732,2765304,241271760,360003600,720,3774048,14559976,5779240,76243192,214169600,18334024,185429388,34620759,7948944,180000000000]⟩,⟨[fg73r658,fg73r327,fg73r542,fg73r543,fg73r305,fg73r276,fg73r275,fg73r371,fg73r366,fg73r694,fg73r640,fg73r649,fg73r654,fg73r705,fg73r706,fg73r772,fg73r58],[4,1190420,178748,307256,2554564,40000400,80,19997363668,2636332,12916868,32729620,3846751,883216,12916168,700,18189532,37634980]⟩,⟨[fg73r658,fg73r327,fg73r542,fg73r543,fg73r305,fg73r296,fg73r276,fg73r275,fg73r371,fg73r694,fg73r354,fg73r640,fg73r649,fg73r654,fg73r308,fg73r712,fg73r119],[12,3571260,536244,921768,23487984,56935936,120001200,240,60000000000,20561072,56940136,61809796,11540253,2649648,-171789440,20561072,15817992]⟩,⟨[fg73r658,fg73r327,fg73r542,fg73r543,fg73r276,fg73r275,fg73r371,fg73r366,fg73r321,fg73r707,fg73r694,fg73r640,fg73r654,fg73r788,fg73r708,fg73r419,fg73r789],[36,10713780,1608732,2765304,360003600,720,179976273012,23726988,255781168,29971288,42459888,27097580,7948944,24753669,47453976,82939952,237497712]⟩,⟨[fg73r658,fg73r327,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r640,fg73r654,fg73r775],[12,3571260,536244,921768,2926912,27861936,77497008,120001200,240,119984182008,60000000000,20561072,61683216,15817992,61809796,2649648,11540253]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r753,fg73r596,fg73r664,fg73r776],[20,893740,1536280,153455416,111368184,101410136,15288408,400,199973636680,100000000000,2505088,41651728,-41651728,-54776136,-5952100,4416080,9236313]⟩,⟨[fg73r658,fg73r543,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r753,fg73r596,fg73r664,fg73r777,fg73r367],[20,1536280,153455416,111368184,101410136,15288408,400,199973636680,100000000000,2505088,41651728,-41651728,-54776136,-5952100,4416080,9236313,893740]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r753,fg73r596,fg73r664,fg73r778],[12,536244,921768,2926912,27861936,77497008,120001200,240,119984182008,60000000000,20561072,61683216,15817992,58238536,-3571260,2649648,11540253]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r754,fg73r598,fg73r664,fg73r779],[60,2681220,4608840,460366248,334104552,304230408,45865224,1200,599920910040,300000000000,7515264,124955184,-124955184,-158376308,5952100,13248240,27708939]⟩,⟨[fg73r658,fg73r305,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r675,fg73r693,fg73r694,fg73r754,fg73r598,fg73r664,fg73r780,fg73r367,fg73r663,fg73r370],[60,18848056,486729568,341619816,330593728,72228544,1200,26363320,98591864,-124955184,-158376308,5952100,13248240,27708939,2681220,4608840,300000000000]⟩,⟨[fg73r658,fg73r305,fg73r276,fg73r275,fg73r371,fg73r366,fg73r694,fg73r754,fg73r598,fg73r664,fg73r780,fg73r367,fg73r663,fg73r705,fg73r706,fg73r790,fg73r58],[12,7663692,120001200,240,59992091004,7908996,38750604,95808020,1190420,2649648,-11540253,536244,921768,38748504,2100,54568596,112904940]⟩,⟨[fg73r658,fg73r305,fg73r296,fg73r276,fg73r275,fg73r371,fg73r694,fg73r354,fg73r754,fg73r598,fg73r664,fg73r780,fg73r367,fg73r663,fg73r308,fg73r712,fg73r119],[12,23487984,56935936,120001200,240,60000000000,20561072,56940136,59428956,1190420,2649648,-11540253,536244,921768,-171789440,20561072,15817992]⟩,⟨[fg73r658,fg73r46,fg73r275,fg73r371,fg73r366,fg73r707,fg73r693,fg73r694,fg73r754,fg73r598,fg73r664,fg73r780,fg73r367,fg73r663,fg73r350,fg73r58,fg73r11],[12,15947152,240,59992091004,7908996,15288408,15817992,30047232,17247644,1190420,2649648,-3631257,536244,921768,2539472,52174544,88365216]⟩,⟨[fg73r658,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r371,fg73r366,fg73r321,fg73r694,fg73r754,fg73r598,fg73r664,fg73r780,fg73r367,fg73r663,fg73r708],[12,541911912,116802984,10864008,109137192,240,59992091004,7908996,101467200,-124955184,-231603556,1190420,2649648,43028343,536244,921768,124955184]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r276,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r754,fg73r598,fg73r664,fg73r781],[12,536244,921768,2926912,27861936,77497008,120001200,240,119984182008,60000000000,20561072,61683216,15817992,59428956,1190420,2649648,11540253]⟩,⟨[fg73r658,fg73r542,fg73r543,fg73r193,fg73r296,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r321,fg73r707,fg73r693,fg73r694,fg73r756,fg73r664],[4,178748,307256,17760245,22889391,25823815,1210419,80,39994727336,20000000000,87260,1732526,3078771,6483083,2753230,1103160,883216]⟩,⟨[fg73r551,fg73r327,fg73r374,fg73r516,fg73r46,fg73r56,fg73r290,fg73r371,fg73r366,fg73r673,fg73r287,fg73r554,fg73r58,fg73r557,fg73r634,fg73r674,fg73r791],[2,4584888,3456978,1036694,254802008,79679604,40,9983602785,16397215,111004138,143797368,3950546,143797368,49083682,111004138,111004138,254802706]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r305,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r494,fg73r372,fg73r584,fg73r667,fg73r676],[20,34569780,10366940,151610200,418769836,18980,1306401452,509605412,400,200928323328,100000000000,418755876,45848880,476986932,41476231,39505460,418774856]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r305,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r494,fg73r372,fg73r586,fg73r668,fg73r676],[20,34569780,10366940,151610200,418769836,18980,1306401452,509605412,400,200928323328,100000000000,418755876,45848880,476986932,80981691,39505460,418774856]⟩,⟨[fg73r666,fg73r511,fg73r289,fg73r744,fg73r56,fg73r275,fg73r279,fg73r366,fg73r494,fg73r372,fg73r644,fg73r502,fg73r501,fg73r367,fg73r668,fg73r676,fg73r58],[4,2073388,25180280,60545590,214861528,80,39934411140,20000000000,9169776,48978624,55502320,60544586,-7013043,6913956,7901092,60545590,353180192]⟩,⟨[fg73r666,fg73r511,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r371,fg73r494,fg73r501,fg73r367,fg73r668,fg73r676,fg73r308,fg73r712,fg73r119,fg73r792],[2,1036694,15161020,18027637,122690363,43010759,40,10000000000,4584888,4123278,3456978,3950546,18028139,97524063,-18028139,32794430,39748911]⟩,⟨[fg73r666,fg73r327,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r372,fg73r504,fg73r367,fg73r618,fg73r713,fg73r793,fg73r680],[6,13754664,45483060,209385922,343331421,104292609,120,60110998444,30000000000,209381734,296851358,6711529,10370934,3110082,104693714,11851638,104693714]⟩,⟨[fg73r666,fg73r327,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r372,fg73r504,fg73r715,fg73r590,fg73r515,fg73r794,fg73r680],[6,13754664,45483060,209385922,343331421,104292609,120,60110998444,30000000000,209381734,296851358,6711529,104693714,10370934,3110082,11851638,104693714]⟩,⟨[fg73r666,fg73r327,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r372,fg73r504,fg73r716,fg73r590,fg73r626,fg73r627,fg73r680],[6,13754664,45483060,209385922,343331421,104292609,120,60110998444,30000000000,209381734,296851358,6711529,104693714,10370934,3110082,11851638,104693714]⟩]
private theorem fg73k27:WidePrice73.allOkay73 16 fg73c27=true:=by decide +kernel
@[reducible] private noncomputable def fg73c28:List FQ.C:=[⟨[fg73r666,fg73r305,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r494,fg73r508,fg73r573,fg73r717,fg73r747,fg73r594,fg73r795,fg73r680],[3,22741530,37183539,175021475,55502069,60,29987989800,15000000000,37181445,6877332,6711529,67509422,5185467,1555041,20284167,5925819,18592146]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r372,fg73r321,fg73r693,fg73r694,fg73r605,fg73r631,fg73r339,fg73r58],[16,36679104,27655824,8293552,1151989032,186740452,320,159737644560,80000000000,2682420,327807732,163905874,-163905874,36266351,31604368,285190018,570364852]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r46,fg73r56,fg73r275,fg73r371,fg73r321,fg73r694,fg73r505,fg73r605,fg73r631,fg73r308,fg73r712,fg73r119,fg73r630],[4,9169776,6913956,2073388,701292652,159359208,80,20000000000,479283372,222008276,525298884,-34764203,7901092,95906100,222008276,65588860,509605412]⟩,⟨[fg73r666,fg73r327,fg73r193,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r372,fg73r321,fg73r693,fg73r694,fg73r606,fg73r367,fg73r618,fg73r671],[20,45848880,18980,570380036,1725176308,90830556,400,199672055700,100000000000,431138052,267164656,418774856,-418774856,80981691,34569780,10366940,39505460]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r46,fg73r56,fg73r275,fg73r371,fg73r321,fg73r694,fg73r505,fg73r510,fg73r515,fg73r670,fg73r308,fg73r712,fg73r119,fg73r360],[4,9169776,6913956,701292652,159359208,80,20000000000,479283372,222008276,525298884,-34764203,2073388,7901092,95906100,222008276,65588860,509605412]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r289,fg73r56,fg73r275,fg73r675,fg73r321,fg73r707,fg73r694,fg73r354,fg73r505,fg73r612,fg73r668,fg73r58,fg73r370],[12,27509328,20741868,6220164,65456308,478077624,240,65588860,65585848,222008276,600435968,65588860,556685828,104292609,23703276,1332038268,60000000000]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r193,fg73r744,fg73r56,fg73r275,fg73r371,fg73r366,fg73r694,fg73r354,fg73r505,fg73r612,fg73r668,fg73r706,fg73r348],[20,45848880,34569780,10366940,257026964,5020,796796040,400,99836027850,163972150,186739448,736557464,779890556,173821015,39505460,186744468,221878736]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r289,fg73r46,fg73r56,fg73r275,fg73r371,fg73r366,fg73r694,fg73r505,fg73r612,fg73r668,fg73r58,fg73r705,fg73r349],[4,9169776,6913956,2073388,35266820,222009280,159359208,80,19967205570,32794430,111004138,303290608,34764203,7901092,575189472,111004138,176592998]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r46,fg73r744,fg73r56,fg73r275,fg73r371,fg73r366,fg73r707,fg73r694,fg73r505,fg73r612,fg73r668,fg73r58,fg73r350],[36,82527984,62225604,18660492,32532338,295149870,1434232872,720,179704850130,295149870,764408118,1998074484,1670057484,312877827,71109828,5340541834,163836586]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r289,fg73r56,fg73r275,fg73r371,fg73r366,fg73r321,fg73r707,fg73r694,fg73r505,fg73r612,fg73r668,fg73r58,fg73r708],[12,27509328,20741868,6220164,65456308,478077624,240,59901616710,98383290,393530148,353185996,862791408,556685828,104292609,23703276,1332038268,196766580]⟩,⟨[fg73r666,fg73r327,fg73r493,fg73r511,fg73r305,fg73r46,fg73r56,fg73r275,fg73r371,fg73r694,fg73r354,fg73r505,fg73r612,fg73r668,fg73r308,fg73r712,fg73r119],[12,27509328,20741868,6220164,90966120,156422428,478077624,240,60000000000,156419416,509605412,556685828,104292609,23703276,-312853232,156419416,196766580]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r193,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r614,fg73r596,fg73r671,fg73r796],[20,34569780,10366940,18980,570380036,1725176308,90830556,400,199672055700,100000000000,267164656,418774856,-418774856,-476986932,-45848880,39505460,80981691]⟩,⟨[fg73r666,fg73r511,fg73r193,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r614,fg73r596,fg73r671,fg73r797,fg73r367],[20,10366940,18980,570380036,1725176308,90830556,400,199672055700,100000000000,267164656,418774856,-418774856,-476986932,-45848880,39505460,80981691,34569780]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r289,fg73r46,fg73r56,fg73r275,fg73r279,fg73r366,fg73r707,fg73r694,fg73r354,fg73r614,fg73r596,fg73r671,fg73r798,fg73r58],[12,20741868,6220164,65453296,3012,478077624,240,119803233420,60000000000,156419416,469258248,196766580,529176500,-27509328,23703276,104292609,938502096]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r305,fg73r46,fg73r56,fg73r275,fg73r371,fg73r694,fg73r354,fg73r614,fg73r596,fg73r671,fg73r798,fg73r308,fg73r712,fg73r119],[12,20741868,6220164,90966120,156422428,478077624,240,60000000000,156419416,509605412,529176500,-27509328,23703276,104292609,-312853232,156419416,196766580]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r193,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r321,fg73r693,fg73r694,fg73r597,fg73r598,fg73r671,fg73r799],[20,34569780,10366940,18980,570380036,1725176308,90830556,400,199672055700,100000000000,267164656,418774856,-418774856,-461703972,15282960,39505460,80981691]⟩,⟨[fg73r666,fg73r56,fg73r275,fg73r279,fg73r366,fg73r321,fg73r707,fg73r693,fg73r694,fg73r354,fg73r597,fg73r598,fg73r671,fg73r800,fg73r367,fg73r618,fg73r58],[8,384174724,160,79868822280,40000000000,65454300,93370226,32728154,247382524,98449566,271622440,6113184,15802184,-53164329,13827912,4146776,560213764]⟩,⟨[fg73r666,fg73r305,fg73r46,fg73r56,fg73r275,fg73r371,fg73r694,fg73r354,fg73r597,fg73r598,fg73r671,fg73r800,fg73r367,fg73r618,fg73r308,fg73r712,fg73r119],[12,90966120,156422428,478077624,240,60000000000,156419416,509605412,538346276,9169776,23703276,-104292609,20741868,6220164,-312853232,156419416,196766580]⟩,⟨[fg73r666,fg73r493,fg73r511,fg73r193,fg73r296,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r494,fg73r321,fg73r693,fg73r694,fg73r354,fg73r602,fg73r671],[2,3456978,1036694,1898,35442886,134726175,14481835,40,19967205570,10000000000,76430,5121348,20282368,-20282368,26993897,4508458,3950546]⟩]
private theorem fg73k28:WidePrice73.allOkay73 16 fg73c28=true:=by decide +kernel
@[reducible] private noncomputable def fg73c29:List FQ.C:=[⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r696,fg73r697,fg73r321,fg73r508,fg73r367,fg73r801,fg73r802,fg73r803],[10,38062950,100222444,117578082,39179668,18270180,100106338726,50000000000,22662774,44496284,13398927,30612998,21821520,16932276,3176280,11124071,3045000,11124071]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r696,fg73r697,fg73r321,fg73r508,fg73r804,fg73r805,fg73r806,fg73r803],[10,38062950,100222444,117578082,39179668,18270180,100106338726,50000000000,22662774,44496284,14717416,30612998,21821520,16932276,11124071,3176280,3045000,11124071]⟩,⟨[fg73r562,fg73r327,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r696,fg73r697,fg73r321,fg73r504,fg73r807,fg73r805,fg73r808,fg73r803],[10,38062950,91756306,126044220,30713530,18270180,100106338726,50000000000,22662774,44496284,24908345,30612998,21821520,8466138,11124071,3176280,3045000,11124071]⟩,⟨[fg73r562,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r809,fg73r696,fg73r321,fg73r504,fg73r573,fg73r810,fg73r811,fg73r812,fg73r803],[3,29756241,37813266,9214059,5481054,30022984221,15000000000,4569483,11119536,11418885,16262403,6546456,1796725,3715582,952884,16144086,913500,2779884]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r696,fg73r697,fg73r508,fg73r367,fg73r801,fg73r802,fg73r803],[5,19231395,61424560,39359964,58868792,19510083,9231050,50064319376,25000000000,22401649,22407644,6962607,15641498,8306636,1524165,5601911,1538490,5601911]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r696,fg73r697,fg73r508,fg73r804,fg73r805,fg73r806,fg73r803],[5,19231395,61424560,39359964,58868792,19510083,9231050,50064319376,25000000000,22401649,22407644,7486006,15641498,8306636,5601911,1524165,1538490,5601911]⟩,⟨[fg73r580,fg73r327,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r696,fg73r697,fg73r504,fg73r810,fg73r807,fg73r808,fg73r803],[5,19231395,61424560,35206646,63022110,15356765,9231050,50064319376,25000000000,22401649,22407644,12653525,15641498,4153318,1524165,4077746,1538490,5601911]⟩,⟨[fg73r580,fg73r305,fg73r46,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r385,fg73r583,fg73r809,fg73r696,fg73r504,fg73r573,fg73r810,fg73r811,fg73r812,fg73r803],[3,36854736,23525826,37813266,9214059,5538630,30028984272,15000000000,11039151,11042748,11538837,16094406,1691378,4003064,914499,16120059,923094,2760687]⟩,⟨[fg73r580,fg73r327,fg73r46,fg73r276,fg73r275,fg73r371,fg73r366,fg73r813,fg73r814,fg73r815,fg73r609,fg73r604,fg73r816,fg73r817,fg73r367,fg73r818,fg73r819,fg73r58],[6,23077674,17459444,94054650,11077260,29984816877,15183123,33249586,33249586,544758,1443620,7214200,43662468,-9214059,1828998,1846188,36132926,111286624]⟩,⟨[fg73r719,fg73r275,fg73r289,fg73r46,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r582,fg73r820,fg73r821,fg73r822],[10,17860600,63709728,164838658,42973516,120478878,41548692,200,99979180040,50023578380,11789190,33844462,85935052,25038954,5584060,10743379,992230,10743379]⟩,⟨[fg73r719,fg73r275,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r582,fg73r820,fg73r821,fg73r823],[3,5358180,1923512,53748949,40441015,8167256,60,29993754012,15007073514,3536757,27342745,42969922,-1083017,1675218,10743379,297669,10743379]⟩,⟨[fg73r719,fg73r275,fg73r289,fg73r46,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r824,fg73r825,fg73r732,fg73r822],[10,17860600,63709728,164838658,42973516,120478878,41548692,200,99979180040,50023578380,11789190,33844462,85935052,25038954,10743379,5584060,992230,10743379]⟩,⟨[fg73r719,fg73r275,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r824,fg73r825,fg73r732,fg73r823],[3,5358180,1923512,53748949,40441015,8167256,60,29993754012,15007073514,3536757,27342745,42969922,-1083017,10743379,1675218,297669,10743379]⟩,⟨[fg73r719,fg73r275,fg73r289,fg73r46,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r826,fg73r825,fg73r827,fg73r822],[10,17860600,63709728,164838658,42973516,120478878,41548692,200,99979180040,50023578380,11789190,33844462,85935052,25038954,10743379,5584060,992230,10743379]⟩,⟨[fg73r719,fg73r275,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r826,fg73r825,fg73r827,fg73r823],[3,5358180,1923512,53748949,40441015,8167256,60,29993754012,15007073514,3536757,27342745,42969922,-1083017,10743379,1675218,297669,10743379]⟩,⟨[fg73r719,fg73r289,fg73r46,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r321,fg73r504,fg73r573,fg73r828,fg73r590,fg73r829,fg73r822],[6,39177048,90915903,25308504,79799013,17417529,120,59987508024,30014147028,7073514,10716360,50609820,7353151,792676,3350436,30071826,595338,6327126]⟩,⟨[fg73r719,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r508,fg73r573,fg73r828,fg73r590,fg73r829,fg73r823,fg73r343],[3,32242776,38589317,40441015,8167256,60,29993754012,15007073514,3536757,12650658,-1083017,15159632,1675218,2381661,297669,3163563,-5358180]⟩,⟨[fg73r719,fg73r193,fg73r56,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r508,fg73r828,fg73r829,fg73r823,fg73r362,fg73r363,fg73r830],[3,1923512,55672461,96113476,8167256,60,29993754012,15007073514,3536757,44893434,-1083017,1675218,297669,10743379,-595601,1786060,7579816]⟩,⟨[fg73r719,fg73r46,fg73r244,fg73r572,fg73r276,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r508,fg73r573,fg73r829,fg73r362,fg73r363,fg73r831,fg73r832],[3,68991963,2030374,4083628,48608271,60,29993754012,15007073514,3536757,44893434,-1083017,15372756,297669,-595601,1786060,1675218,1488345]⟩,⟨[fg73r719,fg73r289,fg73r46,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r321,fg73r508,fg73r573,fg73r828,fg73r829,fg73r823,fg73r364],[3,32242776,38589317,40441015,8167256,60,29993754012,15007073514,3536757,2976519,12650658,-1083017,15159632,1675218,297669,3163563,2381661]⟩,⟨[fg73r622,fg73r327,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r372,fg73r321,fg73r508,fg73r367,fg73r618,fg73r820,fg73r745,fg73r833],[1,1820678,896343,950,12155082,4205063,20,10008450865,5000000000,4247702,3585765,3352059,2493945,395570,76939,1062163,103283,1062163]⟩,⟨[fg73r622,fg73r327,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r372,fg73r321,fg73r508,fg73r824,fg73r590,fg73r515,fg73r671,fg73r833],[1,1820678,896343,950,12155082,4205063,20,10008450865,5000000000,4247702,3585765,3352059,2493945,1062163,395570,76939,103283,1062163]⟩,⟨[fg73r622,fg73r327,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r372,fg73r321,fg73r508,fg73r826,fg73r590,fg73r626,fg73r627,fg73r833],[1,1820678,896343,950,12155082,4205063,20,10008450865,5000000000,4247702,3585765,3352059,2493945,1062163,395570,76939,103283,1062163]⟩,⟨[fg73r622,fg73r296,fg73r56,fg73r277,fg73r275,fg73r285,fg73r279,fg73r366,fg73r675,fg73r494,fg73r321,fg73r504,fg73r573,fg73r834,fg73r835,fg73r594,fg73r836,fg73r833],[2,1205824,21816219,5916181,40,950,20015149694,10000000000,7911392,3641356,6705068,2298641,975570,791140,153878,9641062,206566,1977848]⟩,⟨[fg73r622,fg73r327,fg73r511,fg73r56,fg73r275,fg73r371,fg73r366,fg73r837,fg73r321,fg73r707,fg73r694,fg73r505,fg73r610,fg73r367,fg73r752,fg73r58,fg73r838,fg73r351],[8,14565424,615512,63600152,160,39982831036,17168964,17168964,73691856,46875384,123457188,98705152,-25963585,3164560,826264,128838992,17168964,56524892]⟩,⟨[fg73r635,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r390,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r839,fg73r837,fg73r636,fg73r536,fg73r637,fg73r676],[1,167500,14751,2694050,6391251,5550839,426523,7437767,2562333,20,9998111511,5000000000,2225411,2225411,128771,2465311,156964,2225411]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r367,fg73r663,fg73r840,fg73r758,fg73r833],[10,1287710,26940500,69883832,54655344,23107156,72671578,27329422,200,99981115110,50000000000,25071492,17982634,1675000,147510,5776789,1569640,5776789]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r841,fg73r760,fg73r515,fg73r761,fg73r833],[10,1287710,26940500,69883832,54655344,23107156,72671578,27329422,200,99981115110,50000000000,25071492,17982634,5776789,1675000,147510,1569640,5776789]⟩,⟨[fg73r635,fg73r327,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r842,fg73r760,fg73r763,fg73r652,fg73r833],[10,1287710,26940500,69883832,54655344,23107156,72671578,27329422,200,99981115110,50000000000,25071492,17982634,5776789,1675000,147510,1569640,5776789]⟩,⟨[fg73r635,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r508,fg73r367,fg73r663,fg73r843,fg73r643,fg73r844,fg73r833],[10,26940500,69883832,54655344,23107156,72671578,27329422,200,99981115110,50000000000,1287710,17982634,607131,147510,1067869,26359202,1569640,5776789]⟩,⟨[fg73r635,fg73r327,fg73r542,fg73r543,fg73r305,fg73r193,fg73r296,fg73r275,fg73r279,fg73r366,fg73r839,fg73r837,fg73r536,fg73r693,fg73r694,fg73r653,fg73r654,fg73r845],[4,515084,670000,59004,36118156,82364120,39999000,80,39992446044,20000000000,16447956,16447956,64439184,20000200,-36448156,6332479,627856,45342156]⟩,⟨[fg73r635,fg73r327,fg73r543,fg73r305,fg73r276,fg73r275,fg73r371,fg73r366,fg73r839,fg73r837,fg73r707,fg73r694,fg73r640,fg73r771,fg73r367,fg73r648,fg73r350,fg73r58],[12,1545252,177012,127975277,120001200,240,59988669066,11330934,11330934,11330934,27329422,70657332,57368360,-11002863,2010000,1883568,40992033,153899073]⟩]
private theorem fg73k29:WidePrice73.allOkay73 17 fg73c29=true:=by decide +kernel
@[reducible] private noncomputable def fg73c30:List FQ.C:=[⟨[fg73r782,fg73r275,fg73r289,fg73r193,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r582,fg73r820,fg73r821,fg73r822],[5,5268740,19234714,33907883,11957824,36532177,13477303,1806320,49996839045,25007277390,3638695,9816538,26952856,7538946,1329635,2989456,292695,2989456]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r193,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r582,fg73r820,fg73r821,fg73r823],[3,3161244,4366134,17953165,24310871,5694817,1083792,29998103427,15004366434,2183217,15456182,23346408,-259762,797781,5978912,175617,5978912]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r193,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r824,fg73r825,fg73r732,fg73r822],[5,5268740,19234714,33907883,11957824,36532177,13477303,1806320,49996839045,25007277390,3638695,9816538,26952856,7538946,2989456,1329635,292695,2989456]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r193,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r824,fg73r825,fg73r732,fg73r823],[3,3161244,4366134,17953165,24310871,5694817,1083792,29998103427,15004366434,2183217,15456182,23346408,-259762,5978912,797781,175617,5978912]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r193,fg73r327,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r826,fg73r825,fg73r827,fg73r822],[5,5268740,19234714,33907883,11957824,36532177,13477303,1806320,49996839045,25007277390,3638695,9816538,26952856,7538946,2989456,1329635,292695,2989456]⟩,⟨[fg73r782,fg73r275,fg73r289,fg73r193,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r320,fg73r321,fg73r508,fg73r826,fg73r825,fg73r827,fg73r823],[3,3161244,4366134,17953165,24310871,5694817,1083792,29998103427,15004366434,2183217,15456182,23346408,-259762,5978912,797781,175617,5978912]⟩,⟨[fg73r782,fg73r289,fg73r193,fg73r327,fg73r572,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r321,fg73r504,fg73r828,fg73r590,fg73r829,fg73r822],[3,8179607,16794572,6703464,785384,25751758,4253930,1083792,29998103427,15004366434,2183217,3161244,19532935,2104607,797781,8108706,175617,1675866]⟩,⟨[fg73r782,fg73r289,fg73r193,fg73r244,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r508,fg73r828,fg73r590,fg73r829,fg73r823,fg73r343],[3,12972226,9347073,8606092,24310871,5694817,1083792,29998103427,15004366434,2183217,14740316,-259762,797781,1405242,175617,1675866,-3161244]⟩,⟨[fg73r782,fg73r193,fg73r56,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r508,fg73r828,fg73r829,fg73r823,fg73r362,fg73r363,fg73r830],[3,22319299,4366134,28677005,5694817,1083792,29998103427,15004366434,2183217,27712542,-259762,797781,175617,5978912,-351494,1053748,4303046]⟩,⟨[fg73r782,fg73r289,fg73r244,fg73r572,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r321,fg73r508,fg73r829,fg73r362,fg73r363,fg73r831,fg73r832],[6,28651022,21917201,1998447,52618636,7392740,2167584,59996206854,30008732868,4366434,26774062,-519524,351234,-702988,2107496,1595562,1756170]⟩,⟨[fg73r782,fg73r289,fg73r193,fg73r244,fg73r276,fg73r277,fg73r515,fg73r279,fg73r280,fg73r286,fg73r322,fg73r321,fg73r508,fg73r828,fg73r829,fg73r823,fg73r364],[3,12972226,9347073,8606092,24310871,5694817,1083792,29998103427,15004366434,2183217,1756002,14740316,-259762,797781,175617,1675866,1405242]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r367,fg73r663,fg73r840,fg73r648,fg73r833],[5,1488025,9786660,38363854,28468318,10412932,35765466,14235034,100,49993409170,25000000000,12206009,9236313,223435,384070,2603233,1104020,2603233]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r841,fg73r760,fg73r515,fg73r785,fg73r833],[5,1488025,9786660,38363854,28468318,10412932,35765466,14235034,100,49993409170,25000000000,12206009,9236313,2603233,223435,384070,1104020,2603233]⟩,⟨[fg73r658,fg73r327,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r536,fg73r508,fg73r842,fg73r760,fg73r763,fg73r661,fg73r833],[5,1488025,9786660,38363854,28468318,10412932,35765466,14235034,100,49993409170,25000000000,12206009,9236313,2603233,223435,384070,1104020,2603233]⟩,⟨[fg73r658,fg73r305,fg73r193,fg73r296,fg73r744,fg73r276,fg73r277,fg73r275,fg73r279,fg73r366,fg73r636,fg73r508,fg73r663,fg73r843,fg73r846,fg73r643,fg73r847,fg73r833],[5,9786660,38363854,28468318,10412932,35765466,14235034,100,49993409170,25000000000,1488025,9236313,212312,223435,171758,13694034,1104020,2603233]⟩,⟨[fg73r658,fg73r327,fg73r542,fg73r543,fg73r305,fg73r276,fg73r275,fg73r371,fg73r366,fg73r839,fg73r837,fg73r707,fg73r694,fg73r640,fg73r649,fg73r654,fg73r350,fg73r58],[12,3571260,536244,921768,123126922,120001200,240,59992091004,7908996,7908996,7908996,28470068,77501208,61809796,11540253,2649648,42703002,155610042]⟩,⟨[fg73r666,fg73r327,fg73r305,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r372,fg73r504,fg73r367,fg73r618,fg73r820,fg73r793,fg73r833],[10,22924440,75805100,209384918,9490,572219035,173821015,200,100464161664,50000000000,209377938,215569026,80981691,17284890,5183470,52346857,19752730,52346857]⟩,⟨[fg73r666,fg73r327,fg73r305,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r372,fg73r504,fg73r824,fg73r590,fg73r515,fg73r794,fg73r833],[10,22924440,75805100,209384918,9490,572219035,173821015,200,100464161664,50000000000,209377938,215569026,80981691,52346857,17284890,5183470,19752730,52346857]⟩,⟨[fg73r666,fg73r327,fg73r305,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r372,fg73r504,fg73r826,fg73r590,fg73r626,fg73r627,fg73r833],[10,22924440,75805100,209384918,9490,572219035,173821015,200,100464161664,50000000000,209377938,215569026,80981691,52346857,17284890,5183470,19752730,52346857]⟩,⟨[fg73r666,fg73r305,fg73r296,fg73r744,fg73r56,fg73r277,fg73r275,fg73r279,fg73r366,fg73r675,fg73r494,fg73r504,fg73r367,fg73r618,fg73r834,fg73r594,fg73r848,fg73r833],[10,75805100,209384918,9490,572219035,173821015,200,100464161664,50000000000,209377938,22924440,80981691,4443493,5183470,12841397,238493466,19752730,52346857]⟩]
private theorem fg73k30:WidePrice73.allOkay73 17 fg73c30=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE256gapx67 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨139334795,64661070,-100789928,33977441,25252598,-22847613,-33781746,-2704093,8341254,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.oddLimit un ut ezr erz d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.oddLimit un ut hmin erz hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut hmin ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (0) with d1x0|d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.oddLimit un ut hmin hg d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 1 ζ h.q.hc h.q.hi h.q.hr h.bi h.oddLimit re un ut hmin hg d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so un ut hmin hg d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 3 ζ h.q.hc h.q.he.2 h.bi h.so re un ut hmin hg d0x0 d1x0 d3x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut hmin hg d0x0 d1x0 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·rcases step53 w (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 5 ζ h.q.hc h.q.he.2 h.bi h.so h.oddLimit un ut hmin hg d0x0 d3x0 d4x0 d5x0
       ·exact False.elim (WidePrice73.f8 fg73k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d1x0 d4x0 d5x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut hmin hg d0x0 d1x0 d4x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut hmin hg hw d0x0 d1x0
  ·rcases splitMultiple53 hb0 (by omega) (0) with d1x0|d1x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un uk hmin hg d0x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hmin hg d0x0 d0x2 d2x0 d3x0 d4x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f3 fg73k2 0 h.q.he.2 d0x3 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un hmin hg d0x0 d1x0 d2x0 d4x0
    ·exact False.elim (WidePrice73.f2 fg73k1 0 ya d0x1 d2x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya hmin hg hw d0x0 d0x1 d1x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 htri (by decide) (51) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut ya hmin hg la high.eq d1x0 d2x0
    ·rcases splitMultiple53 hkpe (by decide) (39) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 13 ζ h.q.hc h.q.hi h.bi h.so un ut ya hmin hg high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 14 ζ h.q.he.2 h.q.hi h.bi h.so un ut ya cm hg high.eq d0x0 d1x0 d3x0 d4x0
      ·rcases splitMultiple53 hgap (by decide) (27) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut ya hg high.eq d0x0 d1x0 d4x0 d5x0
       ·rcases splitMultiple53 hkpe (by decide) (42) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 16 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut ya hg la high.eq d1x0 d5x0 d6x0
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·exact False.elim (WidePrice73.f6 fg73k5 0 h.q.he.2 d1x0 d5x0 d6x0 d7x0)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut hg la high.eq d1x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut ya hg high.eq d1x0 d7x0 d8x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 19 ζ h.q.hc h.q.hv.2 h.bi un ya hmin ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hmin lm high.eq d0x0 d1x0 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 21 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ya hmin lm high.eq high.w5 d0x0 d1x0 d2x0 d3x1
     ·rcases splitMultiple53 hgap (by decide) (42) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 22 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya hmin ie lm high.eq d0x0 d1x0 d2x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 23 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 24 ζ h.q.hc h.bi h.pay.pole.1 un ay hmin high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
       ·rcases splitMultiple53 htri (by decide) (3) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 ya high.eq high.w5 d5x0 d6x0)
        ·rcases splitMultiple53 hkpe (by decide) (55) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases splitMultiple53 hgre (by decide) (-5) with d9x0|d9x0
           ·rcases step53 k (213) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f9 fg73k8 0 h.q.hv.1 hmin ie high.eq high.w5 d1x0 d2x0 d8x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d7x0 d9x0 d10x0
           ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 ya ie high.eq high.w5 d5x0 d8x0 d9x0)
          ·exact False.elim (WidePrice73.f7 fg73k6 0 hmin high.eq d1x0 d2x0 d6x0 d7x0 d8x0)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 26 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·exact False.elim (WidePrice73.f7 fg73k6 1 h.q.he.1 ay hg high.eq d3x1 d4x0 d8x0 d9x0)
          ·rcases splitMultiple53 hrp (by decide) (-41) with d9x0|d9x0
           ·rcases splitMultiple53 h.hd (by decide) (16) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f9 fg73k8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 ya high.eq high.w5 d2x0 d8x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 27 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d10x0
           ·rcases step53 w (347) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 28 ζ h.q.hc h.bi h.pay.pole.1 un ya hmin ie high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 29 ζ h.q.hc h.bi h.pay.pole.1 un ya hmin hg high.eq d0x0 d1x0 d3x2 d9x0 d10x0 d11x0
            ·rcases splitMultiple53 h.hd (by decide) (16) with d11x0|d11x0
             ·rcases splitMultiple53 hgap (by decide) (39) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 30 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya hmin ie high.eq high.w5 d0x0 d1x0 d2x0 d12x0
              ·exact False.elim (WidePrice73.f8 fg73k7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq high.w5 d2x0 d10x0 d11x0 d12x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 31 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
      ·rcases splitMultiple53 hkpe (by decide) (55) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ya lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f8 fg73k7 4 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d4x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 1 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0
     ·rcases splitMultiple53 hgap (by decide) (42) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 22 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya hmin ie lm high.eq d0x0 d1x0 d2x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 23 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 24 ζ h.q.hc h.bi h.pay.pole.1 un ay hmin high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
       ·rcases splitMultiple53 htri (by decide) (3) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f8 fg73k7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 ya high.eq high.w5 d5x0 d6x0)
        ·rcases splitMultiple53 hkpe (by decide) (55) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases splitMultiple53 hgre (by decide) (-5) with d9x0|d9x0
           ·rcases step53 k (213) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f9 fg73k8 0 h.q.hv.1 hmin ie high.eq high.w5 d1x0 d2x0 d8x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d7x0 d9x0 d10x0
           ·exact False.elim (WidePrice73.f8 fg73k7 2 h.q.hv.1 ya ie high.eq high.w5 d5x0 d8x0 d9x0)
          ·exact False.elim (WidePrice73.f7 fg73k6 0 hmin high.eq d1x0 d2x0 d6x0 d7x0 d8x0)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 26 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·exact False.elim (WidePrice73.f7 fg73k6 1 h.q.he.1 ay hg high.eq d3x1 d4x0 d8x0 d9x0)
          ·rcases splitMultiple53 hrp (by decide) (-41) with d9x0|d9x0
           ·rcases splitMultiple53 h.hd (by decide) (16) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f9 fg73k8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 ya high.eq high.w5 d2x0 d8x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 27 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d10x0
           ·rcases step53 w (347) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 28 ζ h.q.hc h.bi h.pay.pole.1 un ya hmin ie high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 29 ζ h.q.hc h.bi h.pay.pole.1 un ya hmin hg high.eq d0x0 d1x0 d3x2 d9x0 d10x0 d11x0
            ·rcases splitMultiple53 h.hd (by decide) (16) with d11x0|d11x0
             ·rcases splitMultiple53 hgap (by decide) (39) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 30 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya hmin ie high.eq high.w5 d0x0 d1x0 d2x0 d12x0
              ·exact False.elim (WidePrice73.f8 fg73k7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq high.w5 d2x0 d10x0 d11x0 d12x0)
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k12 31 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
      ·rcases splitMultiple53 hkpe (by decide) (55) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ya lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f8 fg73k7 4 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d4x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 1 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 2 ζ h.q.he.2 h.q.hi h.bi h.so un ut ya hmin lm la high.eq d0x0 d2x0 d2x1
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut ya cm hmin la high.eq d2x0 d3x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 4 ζ h.q.he.2 h.q.hi h.bi h.so un ya cm hmin lm high.eq d0x0 d2x0 d3x0 d4x0
      ·rcases splitMultiple53 htri (by decide) (0) with d5x0|d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 5 ζ h.q.he.2 h.bi h.so un ya cm hmin lm la high.eq d0x0 d2x0 d5x0 d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 6 ζ h.q.hi h.pay.pole.1 un ya cm hmin lm la high.eq d0x0 d2x0 d5x0 d6x2 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 7 ζ h.q.he.2 h.bi h.pay.pole.1 un ya cm hmin la high.eq d0x0 d2x0 d3x0 d6x1 d7x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 8 ζ h.q.he.2 h.q.hi h.pay.pole.1 un ya cm hmin lm la high.eq d0x0 d2x0 d5x0 d7x0
         ·exact False.elim (WidePrice73.f4 fg73k3 0 h.q.he.2 h.bi d0x0 d6x1 d7x0)
        ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.hv.1 ie lm high.eq d4x0 d6x1)
        ·exact False.elim (WidePrice73.f7 fg73k6 2 h.q.hv.1 ie lm high.eq d4x0 d6x1)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 9 ζ h.q.he.1 h.q.hi h.bi un ut ya cm hmin high.eq d0x0 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 10 ζ h.q.hi h.bi h.so h.pay.pole.1 un ya cm hmin lm high.eq d0x0 d2x0 d4x1 d4x2
      ·rcases splitMultiple53 hb0 (by omega) (8) with d5x0|d5x0
       ·rcases splitMultiple53 htri (by decide) (1) with d6x0|d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 11 ζ h.q.he.2 h.so h.pay.pole.1 un ya cm hmin lm d0x0 d2x0 d4x1 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 12 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ya cm hmin high.eq d2x0 d4x1 d5x0 d7x0
        ·rcases splitMultiple53 hgap (by decide) (127) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 13 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm hmin high.eq d0x0 d2x0 d5x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact False.elim (WidePrice73.f6 fg73k5 1 h.q.he.2 high.eq d2x0 d6x0 d7x0 d8x0)
          ·rcases splitMultiple53 hgap (by decide) (135) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 14 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d8x0 d9x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact False.elim (WidePrice73.f6 fg73k5 2 h.q.he.2 high.eq d2x0 d6x0 d9x0 d10x0)
            ·rcases splitMultiple53 hgap (by decide) (143) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 15 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d10x0 d11x0
             ·rcases splitMultiple53 h.hd (by decide) (18) with d12x0|d12x0
              ·exact False.elim (WidePrice73.f6 fg73k5 3 h.q.he.2 high.eq d2x0 d6x0 d11x0 d12x0)
              ·rcases splitMultiple53 hgap (by decide) (151) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 16 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d12x0 d13x0
               ·rcases splitMultiple53 h.hd (by decide) (19) with d14x0|d14x0
                ·exact False.elim (WidePrice73.f6 fg73k5 4 h.q.he.2 high.eq d2x0 d6x0 d13x0 d14x0)
                ·rcases splitMultiple53 hgap (by decide) (159) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 17 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d14x0 d15x0
                 ·rcases splitMultiple53 h.hd (by decide) (20) with d16x0|d16x0
                  ·exact False.elim (WidePrice73.f6 fg73k5 5 h.q.he.2 high.eq d2x0 d6x0 d15x0 d16x0)
                  ·rcases splitMultiple53 hgap (by decide) (167) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 18 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d16x0 d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (21) with d18x0|d18x0
                    ·exact False.elim (WidePrice73.f6 fg73k5 6 h.q.he.2 high.eq d2x0 d6x0 d17x0 d18x0)
                    ·rcases splitMultiple53 hkpe (by decide) (177) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 19 ζ h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d6x0 d18x0 d19x0
                     ·rcases splitMultiple53 h.hd (by decide) (22) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 20 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya high.eq d0x0 d2x0 d2x1 d5x0 d19x0 d20x0
                      ·rcases splitMultiple53 hkpe (by decide) (185) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 21 ζ h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d6x0 d20x0 d21x0
                       ·rcases splitMultiple53 h.hd (by decide) (23) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 22 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya high.eq d0x0 d2x0 d2x1 d5x0 d21x0 d22x0
                        ·rcases splitMultiple53 hkpe (by decide) (193) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 23 ζ h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d6x0 d22x0 d23x0
                         ·rcases splitMultiple53 h.hd (by decide) (24) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 24 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya high.eq d0x0 d2x0 d2x1 d5x0 d23x0 d24x0
                          ·rcases splitMultiple53 hkpe (by decide) (201) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 25 ζ h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d6x0 d24x0 d25x0
                           ·rcases splitMultiple53 h.hd (by decide) (25) with d26x0|d26x0
                            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 26 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya high.eq d0x0 d2x0 d2x1 d5x0 d25x0 d26x0
                            ·rcases splitMultiple53 hkpe (by decide) (209) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 27 ζ h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d6x0 d26x0 d27x0
                             ·rcases splitMultiple53 h.hd (by decide) (26) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 28 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya high.eq d0x0 d2x0 d2x1 d5x0 d27x0 d28x0
                              ·rcases splitMultiple53 hkpe (by decide) (217) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 29 ζ h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d6x0 d28x0 d29x0
                               ·rcases splitMultiple53 h.hd (by decide) (27) with d30x0|d30x0
                                ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 30 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya high.eq d0x0 d2x0 d2x1 d5x0 d29x0 d30x0
                                ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k13 31 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm high.eq d0x0 d2x0 d5x0 d6x0 d30x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 0 ζ h.q.hv.2 h.bi h.pay.pole.1 un ya cm hmin ie lm high.eq high.w5 d0x0 d2x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 1 ζ h.q.he.2 h.q.hi h.bi h.so un ut ya cm hmin lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hgap (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 2 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ya hmin hg ie high.eq d0x0 d0x1 d2x0
    ·rcases splitMultiple53 hkpe (by decide) (40) with d3x0|d3x0
     ·exact False.elim (WidePrice73.f7 fg73k6 3 h.q.he.2 hg high.eq d0x1 d0x3 d1x0 d2x0 d3x0)
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f6 fg73k5 7 h.q.he.2 d1x0 d2x0 d3x0 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un hg high.eq d0x0 d0x1 d1x0 d4x0 d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 0 ya d0x1 d5x0)
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya hmin high.eq high.w2 d0x0 d0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 5 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya hmin high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 6 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm hmin high.eq d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 7 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya cm hmin high.eq high.w2 d0x0 d0x1 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 8 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya cm hmin high.eq high.w2 d0x0 d0x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE256gap67

section UnitBranchE32rangei0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceE32rangei0b0x68:EvenRules53 32 ⟨34845242,2420213,-30452804,9584708,5642294,-15226402,-8904755,2052879,2583109,30452954,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 1 ζ h.q.hc h.q.hv.1 h.bi h.so re yn ez ezr erz d0x0 d1x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 4 ζ h.q.hc h.bi h.pay.pole.1 un ay ezr erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f2 fg73k1 1 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay d0x0 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 6 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 9 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 10 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 9 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 10 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 9 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 10 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 9 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 10 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f5 fg73k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 9 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 10 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f12 fg73k9 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so un ut yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 3 ζ h.q.he.2 h.q.hv.1 h.so un ut yn cm hg ie la hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 4 ζ h.q.hi h.q.ha h.bi un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 5 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so av ay ie high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f9 fg73k8 2 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0)
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 un ut yn hg la high.eq d0x0 d1x0 d5x0
       ·exact False.elim (WidePrice73.f5 fg73k4 1 high.eq d1x0 d2x0 d3x0 d4x0 d5x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (WidePrice73.f2 fg73k1 2 ay d3x1 d4x0)
      ·rcases splitGap53 h.q.hp (by decide) (13) with d5x0|d5x0
       ·rcases step53 w (39) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 7 ζ h.q.hc h.bi h.so h.pay.pole.1 ut hg ie high.eq d0x0 d3x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ie high.eq d0x0 d2x0 d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.pay.pole.1 ut ay ie high.eq d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ya hg ie high.eq d0x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay hg high.eq d0x0 d3x2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 12 ζ h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq d0x0 d2x0 d2x1
    ·exact False.elim (WidePrice73.f8 fg73k7 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d2x0)
    ·exact False.elim (WidePrice73.f8 fg73k7 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d2x0)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d2x0|d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 13 ζ h.q.hc h.q.hi h.bi av yn ay ie lm high.eq d0x0 d1x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 14 ζ h.q.hc h.bi h.pay.pole.1 ut yn ya high.eq d0x0 d1x0 d3x0 d4x1 d4x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d3x0 d4x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 16 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn ay lm high.eq d0x0 d1x0 d3x0 d4x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d4x1 d5x0)
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 17 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 18 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie high.eq d1x0 d2x0 d3x0 d5x0 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d4x1 d5x0)
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 17 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 18 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie high.eq d1x0 d2x0 d3x0 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn ie high.eq high.w2 d0x0 d1x0 d3x0 d3x1 d3x5
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 20 ζ h.q.hc h.q.he.1 h.bi un av yn ie lm high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 21 ζ h.q.hc h.bi h.pay.pole.1 un av yn ie lm high.eq d0x0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un av yn high.eq d0x0 d1x0 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 23 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un av yn lm high.eq d0x0 d1x0 d2x0 d3x1
     ·exact False.elim (WidePrice73.f7 fg73k6 4 h.q.hv.1 ie lm high.eq d2x0 d3x1)
     ·exact False.elim (WidePrice73.f7 fg73k6 4 h.q.hv.1 ie lm high.eq d2x0 d3x1)
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 24 ζ h.q.hc h.q.he.1 h.bi um ay ie lm high.w5 d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 25 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d2x0 d4x2
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact False.elim (WidePrice73.f1 fg73k0 1 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 27 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d3x0 d5x1
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 3 ay d2x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 28 ζ h.q.hc h.bi h.pay.pole.1 ut ya ie high.eq high.w5 d0x0 d1x0 d3x0 d6x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 29 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d1x0 d3x0 d7x0 d8x0
          ·exact False.elim (WidePrice73.f7 fg73k6 5 h.q.hi ie high.eq d1x0 d4x2 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 30 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d1x0 d3x0 d8x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact False.elim (WidePrice73.f2 fg73k1 3 ay d2x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 28 ζ h.q.hc h.bi h.pay.pole.1 ut ya ie high.eq high.w5 d0x0 d1x0 d3x0 d6x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 29 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d1x0 d3x0 d7x0 d8x0
          ·exact False.elim (WidePrice73.f7 fg73k6 5 h.q.hi ie high.eq d1x0 d4x2 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 30 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d1x0 d3x0 d8x0
     ·exact False.elim (WidePrice73.f1 fg73k0 2 d2x0 d3x1)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k10 31 ζ h.q.he.1 h.q.hv.1 h.bi h.so un ut yn ie lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 0 ζ h.q.he.1 h.q.hv.1 h.bi h.so un ut yn ie lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 1 ζ h.q.he.1 h.q.hv.1 h.bi h.so un ut yn cm ie lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchE32rangei0b068

section UnitBranchA128Cert0x66
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperA1280x66 {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1161566,0,3806295,14467114,0,5000000000,-5837957,1827018,317628,0,304500⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 2 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 9 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut hmin ezr erz z0x0 z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f5 fg73k4 2 h.q.hv.1 ez kwz d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz uk hmin z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d1x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ay hmin z0x0 z0x2 d0x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d0x0 d2x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 16 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut hmin ez z0x0 z0x2 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ez z0x0 z0x2 d2x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 18 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin z0x0 z0x2 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitMultiple53 hwke (by decide) (0) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f4 fg73k3 1 d1x1 d2x0 ve d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 hmin z0x0 z0x2 d1x0 d2x0 d2x5 d3x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.so un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 22 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 3 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 4 ζ h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 0 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 3 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 1 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 4 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 2 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 5 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk lmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so h.cz un ut hmin hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 3 ζ h.q.hi h.bi h.so h.cz un ut uv av cm hmin ie hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 6 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f2 fg73k1 4 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 7 ζ h.q.hi h.bi h.so h.cz un ut hmin ie hk rv g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 8 ζ h.q.hi h.bi h.so h.cz un ut cm hmin ie hk rv y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 9 ζ h.q.hi h.bi h.so h.cz un ut cm hmin ie hk rv y d0x0 d1x0 d1x1 d2x1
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
   ·exact False.elim (WidePrice73.f9 fg73k8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f9 fg73k8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 10 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 11 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv av hmin hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 12 ζ h.q.hc h.q.hi h.bi h.cz un ut uv av hmin hg ie la high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv av hmin hg ie la high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 14 ζ h.q.hc h.q.hi h.bi h.cz uv av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 15 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 16 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 18 ζ h.q.hL h.q.hi h.bi h.cz un ut uv av hmin ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 19 ζ h.q.hL h.q.hi h.bi h.cz un ut uv av cm hmin ie la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 20 ζ h.q.hL h.q.hi h.bi h.cz un ut uv av hmin ie la high.eq high.w2 g0x0 g0x1 y
theorem upperA1281x66 {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨31351801,15676026,-24569925,6142706,6142856,-12284962,-1081815,0,3846279,50,0,5000000000,-5834758,1846210,304833,0,307698⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 3 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 23 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut hmin ezr erz z0x0 z0x1 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f5 fg73k4 2 h.q.hv.1 ez kwz d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz uk hmin z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 28 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d1x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ay hmin z0x0 z0x2 d0x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 29 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d0x0 d2x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 30 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut hmin ez z0x0 z0x2 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k14 31 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ez z0x0 z0x2 d2x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut hmin z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin z0x0 z0x2 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases splitMultiple53 hwke (by decide) (0) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f4 fg73k3 1 d1x1 d2x0 ve d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 hmin z0x0 z0x2 d1x0 d2x0 d2x5 d3x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.so un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz un ut hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 11 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hmin gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 12 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk lmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 13 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut hmin hk g0x0 wax0 wax2 d0x0 d1x0
     ·rcases step53 k (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.cz re un ut hmin g0x0 wax0 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut hmin hk g0x0 wax0 wax2 d0x0 d1x0 d2x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 5 h.q.he.2 vr d1x0)
     ·rcases step53 k (2) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 9 h.q.hi ie hk d0x0 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin hk g0x0 wax0 wax2 d0x0 d0x5 d1x0 d2x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 27 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hmin hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f2 fg73k1 4 hmin g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 28 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut ue hmin hk rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 29 ζ h.q.hi h.bi h.cz re un ut cm hmin hk y d0x0 d1x0 d1x1 d2x0 d3x0 d4x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 30 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.cz re un ut cm hmin y d1x0 d1x1 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k22 31 ζ h.q.he.2 h.q.hi h.bi h.cz un ut cm hmin hk y d1x0 d1x1 d2x0 d3x0 d4x0 d5x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 5 h.q.he.2 vr d4x0)
       ·rcases step53 k (2) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k5 9 h.q.hi ie hk d3x0 d3x3 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 0 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 cm hmin hk y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 1 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut ue cm hmin hk rv y d1x0 d1x1 d2x1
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
   ·exact False.elim (WidePrice73.f9 fg73k8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f9 fg73k8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz un ut hmin hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin hg la high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz uv av hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 8 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya hmin lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d1x0
     ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 9 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 9 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 10 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 11 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av cm hmin la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 12 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv av hmin la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchA128Cert0x66

section UnitBranchA32Cert0x66
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planA32rangex66:Rules53 .a 32 ⟨35266273,2633261,-30632811,8111044,7205962,-5494010,-1763919,0,4133687,50,0,5000000000,-6874871,1984166,478639,0,330691⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 4 ζ h.q.hc h.q.he.1 h.q.hv.2 h.q.hr h.bi h.so h.cz un ezr z0x0 z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 5 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 re ut z0x0 z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 6 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 re ut erz z0x1 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 5 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 6 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 6 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 6 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 6 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 6 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 7 ζ h.q.hc h.q.he.1 h.q.hv.2 h.q.hr h.bi h.so un ezr z0x0 z0x1 z0x3 z0x4 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 8 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 re ut z0x0 z0x1 z0x3 z0x4 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 9 ζ h.q.hc h.q.hi h.q.hr h.bi h.pay.pole.1 re ut erz z0x1 z0x3 z0x4 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 z0x0 z0x1 z0x3 z0x4 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.pay.pole.1 ut av erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 10 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.so h.cz uk z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x2 d0x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 9 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 9 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 9 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 9 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 9 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 16 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut z0x0 z0x2 d0x0 d1x0 d1x1 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (WidePrice73.f5 fg73k4 3 z0x0 d1x1 d2x0 d3x0 ve)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut uv z0x0 z0x2 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 19 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi un ut ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f13 fg73k11 20 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 10 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 19 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 11 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 20 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 12 ζ h.q.hv.2 h.bi h.so h.cz un ut uv cm ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 21 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 23 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 11 h.q.hv.1 h.q.hs re ie hk d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 14 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut hs g0x0 wax0 wax2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 5 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 16 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 16 ζ h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz re un ut av cm hk lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 3 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 24 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 25 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hk lmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (1) with d4x0|d4x0
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f6 fg73k5 11 h.q.hv.1 h.q.hs re ie hk d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 26 ζ h.q.hi h.q.hr h.bi h.cz re un ut hs y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 27 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f2 fg73k1 5 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 28 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 29 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut cm hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 30 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k18 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 1 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz av ie high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·rcases step53 k (20) with d4x0|d4x0
        ·exact False.elim (WidePrice73.f9 fg73k8 6 h.q.hv.1 h.b0 h.so ie high.eq g0x0 wax0 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut g0x0 wax0 wax2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut hg high.eq wax0 wax2 d0x0 d3x1
       ·exact False.elim (WidePrice73.f9 fg73k8 7 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d0x0 d3x2)
     ·exact False.elim (WidePrice73.f6 fg73k5 12 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 18 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 high.w5 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 7 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 8 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 9 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut av la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchA32Cert0x66
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperF320x66:Rules53 .f 32 ⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 10 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut yn ezr erz t0 l0 y0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut yn ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 13 h.q.hv.1 ez kwz tf d0x0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 12 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uk yn ez kz kwz y0 d1x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz av uk ay az y0 d0x0 d1x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 14 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pole.1 ut yn y0 d0x0 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ay ez y0 d1x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut y0 d0x0 d1x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut tf y0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d3x0 d4x1 d4x2
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 yn tf y0 d2x0 d3x0 d3x3 d3x5 ve
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 20 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut yn y0 d0x0 d1x0 d2x0 d2x1 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (4) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f5 fg73k4 4 tf d2x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 yn y0 d1x0 d2x0 d3x0 d3x5 d4x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 17 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 18 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 19 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 18 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 20 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 21 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut av yn cm hg ie ef her z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 22 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut yn ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 15 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut yn cm ie hs rv lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 3 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 16 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn ie hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 17 ζ h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn ie hk lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 18 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz un ut yn ie hk rv y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 19 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut yn cm ie hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 23 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz un ut yn hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 24 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz un ut av yn hg ie la high.eq wax0 wax1 d0x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut ie g0x0 wax0 wax1 d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz un ut av yn hg ie la high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 28 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz un ut av yn hg ie la high.eq wax0 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 29 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut yn hg la high.eq wax0 wax2 d0x0 d1x0 d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 12 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3)
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k23 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ie g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d2x0 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 2 ζ h.q.hc h.q.hi h.bi h.cz av yn ay ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut yn hg high.eq high.w2 wax0 wax1 wax2 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 5 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d2x5
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ay ie high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 7 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 7 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 10 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut av yn ie lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 11 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut av yn ie lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 12 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut av yn ie lm la high.eq g0x0 g0x1 y
theorem upperF321x66:Rules53 .f 32 ⟨8366787,16316806,-25316356,5916181,6742597,-12658178,-2450356,0,1820678,16010237,0,5000000000,-4911539,20,395570,76939,103283⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 19 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz un ut ue ezr erz t0 l0 x0 y0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz un ut ue ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 13 h.q.hv.1 ez kwz tf d0x0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz un ut ez kz kwz y0 d1x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz uk y0 d0x0 d1x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 23 ζ h.q.hc h.q.hL h.q.hX h.q.hK h.b0 h.cz h.pay.pole.1 ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ez y0 d1x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut y0 d0x0 d1x0 d3x0 d6x0
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact False.elim (WidePrice73.f5 fg73k4 5 h.q.hv.1 h.b0 h.so d6x0 d7x0 d8x0)
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pole.1 ut ez kz y0 d0x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ut tf y0 d3x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut tf y0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut tf y0 d3x0 d4x1 d4x2
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 tf y0 d2x0 d3x0 d3x3 d3x5 ve
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 28 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut y0 d0x0 d1x0 d2x0 d2x1 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (4) with d4x0|d4x0
       ·exact False.elim (WidePrice73.f5 fg73k4 4 tf d2x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 y0 d1x0 d2x0 d3x0 d3x5 d4x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 14 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.so h.cz un ut uv av cm hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 23 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 15 ζ h.q.hL h.q.hX h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av cm hg ie z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 23 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg ie z0x0 z0x1 d1x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 24 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 16 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv av cm hg ie ef her z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 20 ζ h.q.hc h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg ie hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 17 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz un ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 21 ζ h.q.hc h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 18 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz un ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 22 ζ h.q.hc h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 19 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 25 ζ h.q.hc h.q.hi h.b0 h.so h.cz un ut uv ie hk g0x0 wax1 wax2 wax3 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 23 ζ h.q.hv.2 h.b0 h.so h.cz re un ut av cm ie hs rv lmu xmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 3 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 20 ζ h.q.hi h.b0 h.so h.cz un ut uv ie hk rv lmu xmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 21 ζ h.q.he.2 h.b0 h.so h.cz un ut uv ie hk lmu xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 22 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz un ut hk rv xmu y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 23 ζ h.q.hi h.b0 h.so h.cz un ut uv cm ie hk rv lmu xmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 24 ζ h.q.hc h.q.hX h.q.hv.2 h.q.ha h.b0 h.cz un ut av hg ie la high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (13) with d0x0|d0x0
    ·exact False.elim (WidePrice73.f9 fg73k8 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (28) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f9 fg73k8 9 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d2x0)
      ·rcases splitGap53 h.q.hp (by decide) (14) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 25 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz un ut hg la high.eq wax0 wax1 d1x0 d2x0 d3x0 d4x0
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.so h.cz av high.eq g0x0 wax0 wax1 d1x0 d2x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 27 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz un ut high.eq g0x0 wax0 wax1 d1x0 d2x0 d3x0 d4x0 d5x0
         ·exact False.elim (WidePrice73.f9 fg73k8 10 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d3x0 d5x1)
         ·exact False.elim (WidePrice73.f9 fg73k8 11 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d3x0 d5x2)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz un ut g0x0 wax0 wax1 d1x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 14 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 28 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 29 ζ h.q.hc h.q.hv.2 h.q.ha h.b0 h.cz un ut av hg ie la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
    ·exact False.elim (WidePrice73.f9 fg73k8 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (20) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 28 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ie g0x0 wax0 wax1 wax2 d0x0 d2x0
      ·rcases step53 r (22) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f5 fg73k4 6 h.q.ha hg high.eq wax0 d2x0 d3x0)
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 29 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz un ut g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz un ut g0x0 wax0 wax1 wax2 d1x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 15 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 30 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k24 31 ζ h.q.hc h.q.hX h.q.he.1 h.b0 h.cz un av ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 0 ζ h.q.hc h.q.hX h.q.ha h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 16 h.q.he.2 h.q.ha hg lm d0x0 d1x1 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 2 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
      ·rcases step53 k (26) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 24 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ya ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut hg high.eq wax0 wax1 wax2 d0x0 d1x1 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
      ·rcases step53 k (26) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 24 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ya ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut hg high.eq wax0 wax1 wax2 d0x0 d1x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 4 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k19 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv ie high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
section UnitBranchG64lowi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceG64lowi0b0x68:Rules53 .g 64 ⟨10000450,350,-9408920,3667621,4108979,-2694100,-2220490,0,128771,50,0,5000000000,-2114282,20,167500,14751,156964⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 30 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so h.cz re ezr z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k15 31 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pole.1 re ut z0x0 z0x1 z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re ut z0x0 z0x1 z0x2 z0x3 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 1 ζ h.q.hc h.bi h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 d1x0 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 1 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hK h.bi h.cz un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 25 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut yn ya cm hg z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 4 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hg z0x0 z0x1 d0x0 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (34) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f9 fg73k8 12 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg z0x0 d1x0 d2x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases step53 w (58) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 k (28) with d6x0|d6x0
         ·exact False.elim (WidePrice73.f7 fg73k6 6 h.q.hv.1 h.b0 h.so ie z0x0 d2x0 d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut z0x0 z0x1 d0x0 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hg z0x0 z0x1 d0x0 d1x0 d5x0 d5x1 d5x5
       ·rcases step53 k (28) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz un ut z0x0 z0x1 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 9 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 10 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 11 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f3 fg73k2 1 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 9 ζ h.q.hX h.q.he.2 h.bi h.cz un ut cm ie ef gr her hw z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 10 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.cz un ut uv cm ie ef gr hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv cm ef gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 27 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 28 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases step53 w (1) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 11 h.q.hv.1 h.q.hs re ie hk d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 13 ζ h.q.hc h.bi h.so h.cz re un ut hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d1x0 d1x5 vr
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk g0x0 wax0 wax1 wax2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 29 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hk hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 15 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz re un ut cm hk lmu xmu g0x0 y d0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 10 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 16 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (28) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz un ut yn ya hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ie g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f6 fg73k5 17 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 20 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k29 31 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn ya lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
     ·rcases step53 k (52) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 12 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 22 ζ h.q.hc h.q.hX h.bi h.cz h.pay.pole.1 ut hg ie lm high.eq wax0 wax1 wax2 d0x1 d0x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
     ·rcases step53 k (52) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 12 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 22 ζ h.q.hc h.q.hX h.bi h.cz h.pay.pole.1 ut hg ie lm high.eq wax0 wax1 wax2 d0x1 d0x2 d2x0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 25 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 26 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 27 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 29 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k25 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchG64lowi0b068

section UnitBranchF32lowi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceF32lowi0b0x68:Rules53 .f 32 ⟨10002246,350,-9390837,3883132,3899354,9237464,-1811685,727739,1053748,50,0,5000000000,-2819822,361264,265927,0,58539⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 17 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so h.cz yn ezr t0 l0 y0 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 18 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pole.1 ut yn t0 l0 y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 19 ζ h.q.hc h.q.he.1 h.q.hr h.q.hs h.bi h.cz h.pay.pole.1 ut yn t0 l0 y0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 yn t0 l0 y0 d0x1 d2x0 d2x1 d2x5 vr
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay t0 l0 y0 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz un ut yn ezr hz.hw t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 13 h.q.hv.1 ez kwz tf d0x0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz un ut uk yn kz kwz y0 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.so h.cz av uk yn ay y0 d0x0 d1x0 d2x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut yn y0 d0x0 d1x0 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 26 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.pay.pole.1 ut yn kwz y0 d0x0 d1x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 yn kz kwz y0 d0x0 d4x0 d4x5
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ay tf y0 d2x1 d2x2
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 0 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut av yn cm hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 1 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 2 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 1 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 3 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut yn cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg ie hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut yn hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 3 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 5 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut yn hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 4 ζ h.q.hc h.q.he.1 h.q.hr h.q.hs h.bi h.so h.cz un ut yn ie hk g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 6 ζ h.q.he.1 h.q.hv.1 h.q.ha h.q.hs h.bi h.so h.cz un ut yn cm ie hs lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 3 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 7 ζ h.q.he.1 h.q.hv.1 h.q.hr h.bi h.so h.cz un ut yn ie hk lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 8 ζ h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn ie hk lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 9 ζ h.q.he.1 h.q.hr h.q.hs h.bi h.so h.cz un ut yn ie hk y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 10 ζ h.q.he.1 h.q.hv.1 h.q.hr h.bi h.so h.cz un ut yn cm ie hk lmu y d0x0 d1x1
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
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 5 ζ h.q.hc h.q.hv.1 h.q.ha h.so h.cz un ut yn hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 k (17) with d1x0|d1x0
     ·rcases step53 r (28) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f8 fg73k7 13 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn g0x0 wax0 wax1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 7 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz un ut av yn hg la high.eq wax0 wax1 d0x0 d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.so h.cz un ut ya hg ie high.eq wax0 wax1 d1x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg ie high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f9 fg73k8 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (WidePrice73.f9 fg73k8 13 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av ay high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 12 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut yn high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact False.elim (WidePrice73.f6 fg73k5 12 h.q.he.2 hg high.eq wax0 d1x0 d3x1 d3x3)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax2 d1x0 d2x1
      ·exact False.elim (WidePrice73.f9 fg73k8 7 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d1x0 d2x2)
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut ie g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 16 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d2x0 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz av yn ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 19 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 un av yn ie high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut yn ie high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 21 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut yn ay lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ya ie lm high.eq g0x0 wax0 wax1 wax2 d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ya ie lm high.eq g0x0 wax0 wax1 wax2 d1x0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz un ut yn ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 25 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 26 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 27 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz un ut yn cm ie lm la high.eq g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchF32lowi0b068
end
section
section UnitBranchP64lowi0b068
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceP64lowi0b0x68:Rules53 .p 64 ⟨10000450,350,-9408920,3846751,3929849,-7776000,-2611683,0,297605,5818668,0,5000000000,-1723971,20,44687,76814,220804⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz re ez ezr z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.cz h.pay.pole.1 re ut z0x0 z0x1 z0x2 z0x3 d1x0
    ·rcases step53 r (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 8 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 re un ezr z0x0 z0x1 z0x2 z0x3 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 28 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay ez erz z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 9 ζ h.q.hc h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 z0x3 d1x0 d2x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact False.elim (WidePrice73.f2 fg73k1 6 ya d3x0 d5x1)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 10 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 d2x0 d4x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 29 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 29 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 29 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 29 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 29 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 11 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so re ez ezr z0x0 z0x1 z0x2 z0x3 z0x4 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 12 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 re ut z0x0 z0x1 z0x2 z0x3 z0x4 d1x0
    ·rcases step53 r (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 re un ezr z0x0 z0x1 z0x2 z0x3 z0x4 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 29 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 14 ζ h.q.hc h.bi h.so h.pay.pole.1 ut z0x0 z0x1 z0x2 z0x3 z0x4 d1x0 d2x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact False.elim (WidePrice73.f2 fg73k1 6 ya d3x0 d5x1)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 15 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d2x0 d4x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 30 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 30 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 30 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 30 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 30 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 17 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi re un ut erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 19 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so un ut ez kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 18 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases splitMultiple53 hb0 (by decide) (-3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 21 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ez kwz z0x1 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.so h.cz uk ez z0x0 z0x1 d0x0 d2x0
     ·rcases step53 k (-1) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.so h.cz h.pay.pole.1 ut ez z0x1 d0x0 d1x0 d3x0
      ·rcases step53 a (1) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (32) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut z0x0 z0x1 d0x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k20 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ez z0x1 d1x0 d2x1 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 kz z0x0 z0x1 d0x0 d5x0 d5x5 ve
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact False.elim (WidePrice73.f2 fg73k1 7 ay d4x0 d5x0)
        ·rcases step53 r (32) with d6x0|d6x0
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut z0x0 z0x1 d0x0 d3x0 d6x0 d7x0
          ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d7x0
           exact False.elim (WidePrice73.f1 fg73k0 4 d4x0 d7x1)
         ·rcases step53 w (0) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ez z0x1 d1x0 d6x0 d7x0 d8x0
           ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d8x0
            exact False.elim (WidePrice73.f1 fg73k0 4 d4x0 d8x1)
          ·rcases step53 e (0) with d8x0|d8x0
           ·rcases h.vCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4,d9x5⟩
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 28 ζ h.q.hc h.q.hL h.q.hX h.bi h.so h.cz h.pay.pole.1 ut z0x0 z0x1 d3x0 d6x0 d8x0 d9x0
            ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d9x0
             exact False.elim (WidePrice73.f3 fg73k2 2 d2x1 d7x0 d9x1 d9x3)
           ·rcases step53 k (0) with d9x0|d9x0
            ·exact False.elim (WidePrice73.f6 fg73k5 19 h.q.hv.1 h.b0 h.so ez d7x0 d8x0 d9x0)
            ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 29 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ez z0x0 z0x1 d7x0 d8x0 d9x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d2x1 d2x2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 2 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm ie gr her z0x1 z0x2
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 3 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut cm gr hw z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 4 ζ h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm ie gr her z0x0 z0x1 z0x2 d0x0 d0x5
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k26 31 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases step53 w (1) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 11 h.q.hv.1 h.q.hs re ie hk d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 6 ζ h.q.hc h.bi h.so h.cz re un ut hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d1x0 d1x5 vr
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hk g0x0 wax0 wax1 wax2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 14 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 2 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz re un ut cm ie hk lmu xmu g0x0 y d0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 10 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1
   ·rcases step53 w (77) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz un ut hg la high.eq wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut g0x0 wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz uv av ie lm high.eq high.w2 g0x0 wax0 wax1 d0x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 17 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x1 d0x2 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn ya lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
      ·rcases step53 k (68) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 14 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 11 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax1 eq7 d0x1 d0x2 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·exact False.elim (WidePrice73.f8 fg73k7 7 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
      ·rcases step53 k (68) with d2x0|d2x0
       ·exact False.elim (WidePrice73.f8 fg73k7 14 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 11 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax1 eq7 d0x1 d0x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 13 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 14 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 16 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut ie la high.eq g0x0 g0x1 y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 17 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f6 fg73k5 20 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 18 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 19 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 20 ζ h.q.hi h.cz h.pay.pole.1 ut lm la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x1 d2x0 d3x0
      ·exact False.elim (WidePrice73.f4 fg73k3 2 h.q.he.2 h.bi d1x1 d2x0 d3x0)
     ·exact False.elim (WidePrice73.f6 fg73k5 8 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 21 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x1
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 21 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x1
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 23 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm ie lm la high.eq g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchP64lowi0b068

section UnitBranchP32variationi0b268
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem priceP32variationi0b2x68:Rules53 .p 32 ⟨55502320,95342122,-143797368,34764203,37135081,-71898684,-20737866,0,2292444,64318174,0,5000000000,-20320583,20,1728489,518347,1975273⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 30 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k16 31 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so un ut ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so un ut ez kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact False.elim (WidePrice73.f6 fg73k5 21 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz un ut ez kwz z0x1 d1x0 d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz uk z0x1 d0x0 d1x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x1 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ut ay ez z0x1 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ut kwz z0x1 d0x0 d1x0 d2x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact False.elim (WidePrice73.f5 fg73k4 5 h.q.hv.1 h.b0 h.so d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pole.1 ut ez kz z0x0 z0x1 d0x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ut z0x0 z0x1 d1x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 d1x0 d3x1 d3x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d1x3 d1x5 ve d2x0
     ·rcases splitGap53 h.q.hp (by decide) (8) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f5 fg73k4 7 z0x0 d1x0 ve d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k17 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 kz z0x1 d1x0 d1x5 ve d2x0 d3x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.b0 h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 25 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 26 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 13 ζ h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 27 ζ h.q.hX h.q.he.1 h.q.ha h.b0 h.cz un ut cm hg ef hw z0x0 z0x1 z0x2 d0x0 d1x0
    ·rcases step53 r (33) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f5 fg73k4 8 hg z0x0 d0x0 d1x1 d1x3 d2x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 28 ζ h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d2x0
  ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz un ut uv cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 16 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 17 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 30 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 18 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k27 31 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 15 ζ h.q.hc h.q.hr h.q.hs h.b0 h.cz re un ut ue hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (WidePrice73.f2 fg73k1 5 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 16 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pole.1 ie hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k30 19 ζ h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av cm hs hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 0 ζ h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact False.elim (WidePrice73.f8 fg73k7 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (WidePrice73.f8 fg73k7 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases step53 r (31) with d0x0|d0x0
    ·exact False.elim (WidePrice73.f8 fg73k7 15 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut hw g0x0 wax0 wax1 wax2 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (13) with d0x0|d0x0
    ·exact False.elim (WidePrice73.f9 fg73k8 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 1 ζ h.q.hc h.q.hL h.q.hX h.b0 h.so h.cz un ut hg ie la high.eq wax0 wax1 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 14 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
    ·exact False.elim (WidePrice73.f9 fg73k8 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (20) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 18 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ie g0x0 wax0 wax1 wax2 d0x0 d2x0
      ·rcases step53 r (22) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f5 fg73k4 6 h.q.ha hg high.eq wax0 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact False.elim (WidePrice73.f6 fg73k5 15 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 20 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz un ut uv ie high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 d0x0 d1x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 ut high.eq high.w2 g0x0 wax0 wax1 d1x2 d2x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x0 d1x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 d0x0 d1x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d0x0 d1x1
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d0x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x1 d0x5
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 11 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 12 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz un ut lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 15 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 16 ζ h.b0 h.cz un ut ie lm la high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 17 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k21 22 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv ie high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k28 18 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz un ut cm ie la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitBranchP32variationi0b268
end
